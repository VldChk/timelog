#ifndef TL_SNAPSHOT_H
#define TL_SNAPSHOT_H

#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "../storage/tl_manifest.h"
#include "../delta/tl_memview.h"

/*===========================================================================
 * Snapshot: Complete Point-in-Time View
 *
 * A snapshot captures a consistent view of the timelog at a moment in
 * time:
 *   - the manifest (pinned via acquire, released on destroy)
 *   - the memview (owned, captured at acquisition time)
 *
 * Once acquired, the snapshot is fully immutable; queries run against
 * it without holding any timelog locks.
 *
 * Acquisition holds writer_mu, which also serialises every publisher.
 * That mutual exclusion is what makes the captured manifest and
 * memview a single consistent state, so no seqlock retry loop is
 * needed. The OOO head sort is performed after writer_mu is released,
 * then cached only if the memtable epoch is still unchanged.
 *
 * Thread Safety:
 * - Acquisition handles its own internal locking.
 * - After acquisition, fully immutable; no synchronisation needed.
 * - The snapshot object itself is single-owner. Do not call release twice or
 *   race release with readers; share by creating independent snapshots or by
 *   serialising ownership externally. The manifest/memview objects referenced
 *   by a snapshot are internally refcounted.
 *===========================================================================*/

/* Forward declaration (opaque). */
struct tl_timelog;

struct tl_snapshot {
    tl_manifest_t*  manifest;        /* Pinned via acquire */
    tl_memview_shared_t* memview;    /* Shared, captured at acquisition */

    tl_seq_t        op_seq;          /* Tombstone watermark at capture time */

    /* Cached bounds (computed at acquisition) */
    tl_ts_t         min_ts;          /* Global min across manifest + memview */
    tl_ts_t         max_ts;          /* Global max across manifest + memview */
    bool            has_data;        /* True if any visible data exists */

    const struct tl_timelog* parent;  /* For debug state checks */
    tl_alloc_ctx_t* alloc;           /* Allocator (borrowed) */

#ifdef TL_DEBUG
    tl_atomic_u32   iter_count;      /* Outstanding iterator count (debug, F-034) */
#endif
};

/*===========================================================================
 * Internal API (for query components)
 *===========================================================================*/

/** Get manifest from snapshot. */
TL_INLINE const tl_manifest_t* tl_snapshot_manifest(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    return snap->manifest;
}

/** Get memview from snapshot. */
TL_INLINE const tl_memview_t* tl_snapshot_memview(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(snap->memview != NULL);
    return tl_memview_shared_view(snap->memview);
}

/** Get op_seq watermark captured with the snapshot. */
TL_INLINE tl_seq_t tl_snapshot_seq(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    return snap->op_seq;
}

/** Check if snapshot has any data. */
TL_INLINE bool tl_snapshot_has_data(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    return snap->has_data;
}

/** Get minimum timestamp. Only valid if has_data is true. */
TL_INLINE tl_ts_t tl_snapshot_min_ts(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(snap->has_data);
    return snap->min_ts;
}

/** Get maximum timestamp. Only valid if has_data is true. */
TL_INLINE tl_ts_t tl_snapshot_max_ts(const tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(snap->has_data);
    return snap->max_ts;
}

#ifdef TL_DEBUG
/** Track iterator creation (debug only). */
void tl_snapshot_iter_created(tl_snapshot_t* snap);

/** Track iterator destruction (debug only). */
void tl_snapshot_iter_destroyed(tl_snapshot_t* snap);
#endif

/*===========================================================================
 * Internal Acquisition
 *
 * The public entry points tl_snapshot_acquire / tl_snapshot_release are
 * declared in timelog.h and implemented as thin wrappers around the
 * internal functions below.
 *===========================================================================*/

/**
 * Acquire a snapshot under writer_mu.
 * Caller validates tl != NULL.
 */
tl_status_t tl_snapshot_acquire_internal(struct tl_timelog* tl,
                                          tl_alloc_ctx_t* alloc,
                                          tl_snapshot_t** out);

/** Release snapshot. Safe to call on NULL. */
void tl_snapshot_release_internal(tl_snapshot_t* snap);

/**
 * The snapshot's tombstones that overlap [t1, t2) or [t1, +inf), for a read.
 *
 * A piecewise-max tombstone map across the active memview, its sealed
 * memruns and the L0 segments (L1 holds none), unclipped: its first and last
 * interval may reach past the range. Each source's intervals over the range
 * come from two binary searches (F-102). When one source holds them all,
 * *out views that source's array, which lives as long as the snapshot, and
 * nothing is copied; otherwise *out views their union, built in acc.
 *
 * @param snap         Snapshot (must outlive *out)
 * @param acc          Empty interval set (initialized by caller, who
 *                     destroys it once done with *out)
 * @param out          The canonical view
 * @return TL_OK on success, TL_ENOMEM on failure
 */
tl_status_t tl_snapshot_tombstones(const tl_snapshot_t* snap,
                                   tl_intervals_t* acc,
                                   tl_intervals_imm_t* out,
                                   tl_ts_t t1, tl_ts_t t2,
                                   bool t2_unbounded);

/**
 * Collect tombstones from snapshot into a mutable interval set.
 *
 * The set of tl_snapshot_tombstones, as a copy the caller owns (flush and
 * compaction clip it in place). The output set is cleared first.
 *
 * @param snap         Snapshot (must remain valid)
 * @param out          Output interval set (initialized by caller)
 * @param t1           Range start (inclusive)
 * @param t2           Range end (exclusive) - ONLY used if !t2_unbounded
 * @param t2_unbounded True => [t1, +inf)
 * @return TL_OK on success, TL_ENOMEM/TL_EOVERFLOW on failure
 */
tl_status_t tl_snapshot_collect_tombstones(const tl_snapshot_t* snap,
                                            tl_intervals_t* out,
                                            tl_ts_t t1, tl_ts_t t2,
                                            bool t2_unbounded);


/**
 * Count visible records in a snapshot range [t1, t2) or [t1, +inf).
 *
 * Semantics are identical to read-path filtering:
 * - half-open range bounds [t1, t2)
 * - record dropped only when tomb_seq(ts) > row_watermark
 *
 * @param snap         Snapshot to query
 * @param t1           Range start (inclusive)
 * @param t2           Range end (exclusive) - ONLY used if !t2_unbounded
 * @param t2_unbounded True => [t1, +inf)
 * @param out          Output count
 * @return TL_OK on success, TL_EINVAL for invalid args, other errors on
 *         allocation/iterator init failures
 */
tl_status_t tl_snapshot_count_range_internal(const tl_snapshot_t* snap,
                                              tl_ts_t t1, tl_ts_t t2,
                                              bool t2_unbounded,
                                              uint64_t* out);

#endif /* TL_SNAPSHOT_H */
