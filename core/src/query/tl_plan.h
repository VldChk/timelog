#ifndef TL_PLAN_H
#define TL_PLAN_H

#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "tl_snapshot.h"
#include "tl_segment_iter.h"
#include "tl_delta_iter.h"

/*===========================================================================
 * Query Plan
 *
 * Built from a snapshot for a given range [t1, t2) or [t1, +inf), the
 * plan identifies every source (segment, sealed memrun, active
 * memview) that overlaps the range and primes iterators for them. The
 * plan is then fed to the K-way merge iterator, which produces a
 * single sorted record stream.
 *
 * Range semantics:
 * - t2_unbounded == true means [t1, +inf); the t2 field is ignored.
 * - Otherwise the query is the half-open interval [t1, t2).
 *
 * Thread Safety:
 * - Not thread-safe; one plan per query per thread.
 * - Snapshot must remain valid for the lifetime of the plan.
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Iterator Source Types
 *
 * Tagged-union envelope that lets the merge iterator drive segment and
 * delta (sealed memrun / active memview) iterators through one
 * polymorphic API.
 *---------------------------------------------------------------------------*/

typedef enum tl_iter_kind {
    TL_ITER_SEGMENT,    /* Segment iterator */
    TL_ITER_DELTA       /* Delta iterator (sealed memrun or active memview) */
} tl_iter_kind_t;

typedef struct tl_iter_source {
    tl_iter_kind_t kind;

    union {
        tl_segment_iter_t segment;
        tl_delta_iter_t   delta;
    } iter;

    /* For priority in merge: newer sources have higher priority.
     * Segments: use generation (higher = newer below its 32-bit wrap)
     * Memruns: index in sealed queue (0 = oldest)
     * Active: always highest priority (youngest data) */
    uint32_t priority;

    /* Tombstone watermark for immutable sources (segments/memruns). */
    tl_seq_t watermark;

    /* The L1 source (F-089), NULL for every other source. L1 is sorted and
     * disjoint, so one segment source walks the segments a range overlaps in
     * window order: on EOF it opens segment l1_next, a seek binary-searches
     * the catalog. priority and watermark follow the segment it reads. */
    const tl_manifest_t* l1;
    size_t               l1_next;
} tl_iter_source_t;

/**
 * Point the L1 source src (src->l1 set) at the first segment from index i on
 * that holds a record in [t1, t2), or [t1, +inf) when t2_unbounded: its
 * segment iterator, priority (generation) and watermark (applied_seq). It
 * stops at the first segment that starts at or past t2. Returns false when no
 * segment is left; the source is then exhausted.
 */
bool tl_iter_source_l1_open(tl_iter_source_t* src, size_t i,
                            tl_ts_t t1, tl_ts_t t2, bool t2_unbounded);

/*---------------------------------------------------------------------------
 * Query Plan Structure
 *---------------------------------------------------------------------------*/

typedef struct tl_plan {
    /* Allocator for dynamic allocations */
    tl_alloc_ctx_t* alloc;

    /* Query range */
    tl_ts_t         t1;
    tl_ts_t         t2;              /* ONLY valid if !t2_unbounded */
    bool            t2_unbounded;

    /* Source snapshot (must remain valid) */
    tl_snapshot_t*  snapshot;

    /* Array of iterator sources (dynamically allocated) */
    tl_iter_source_t* sources;
    size_t          source_count;
    size_t          source_capacity;

    /* The deletes over the range, canonical and unclipped (F-102): when one
     * source holds them all, tombs views that source's array, which lives as
     * long as the snapshot; otherwise it views their union in tomb_buf. */
    tl_intervals_imm_t tombs;
    tl_intervals_t     tomb_buf;

    /* True iff the active memview was added as a source (per-record
     * watermarks). Set ONLY when the active source is actually added
     * (an immediately-exhausted active memview is dropped and must not
     * disable the merge iterator's skip-ahead optimization). */
    bool            has_active_source;
} tl_plan_t;

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

/**
 * Build a query plan from a snapshot.
 *
 * This function:
 * 1. Prunes segments that don't overlap [t1, t2); all of L1 is one source
 *    that starts at the first segment reaching t1 (F-089)
 * 2. Prunes memruns that don't overlap [t1, t2)
 * 3. Creates iterators for overlapping sources
 * 4. Collects the tombstone intervals over the range (L1 holds none), in
 *    place when one source holds them (tl_snapshot_tombstones)
 *
 * @param plan         Plan to initialize
 * @param snapshot     Source snapshot (must remain valid)
 * @param alloc        Allocator for plan's dynamic data
 * @param t1           Range start (inclusive)
 * @param t2           Range end (exclusive) - ONLY used if !t2_unbounded
 * @param t2_unbounded True => [t1, +inf), t2 is ignored
 * @return TL_OK on success, error code on failure
 */
tl_status_t tl_plan_build(tl_plan_t* plan,
                           tl_snapshot_t* snapshot,
                           tl_alloc_ctx_t* alloc,
                           tl_ts_t t1, tl_ts_t t2,
                           bool t2_unbounded);

/**
 * Destroy a query plan, freeing its sources and tombstone arrays.
 *
 * Does NOT release the snapshot; that is the caller's responsibility.
 *
 * Idempotent and safe on NULL, on a zero-initialised plan, and on an
 * already-destroyed plan (internal pointers are nulled after free).
 * Callers can therefore unconditionally call destroy() in cleanup
 * paths without tracking initialisation state.
 */
void tl_plan_destroy(tl_plan_t* plan);

/*===========================================================================
 * Accessors
 *===========================================================================*/

/** Get the number of sources in the plan. */
TL_INLINE size_t tl_plan_source_count(const tl_plan_t* plan) {
    TL_ASSERT(plan != NULL);
    return plan->source_count;
}

/** Get a source by index. */
TL_INLINE tl_iter_source_t* tl_plan_source(tl_plan_t* plan, size_t idx) {
    TL_ASSERT(plan != NULL);
    TL_ASSERT(idx < plan->source_count);
    return &plan->sources[idx];
}

/** Get tombstone intervals. */
TL_INLINE const tl_interval_t* tl_plan_tombstones(const tl_plan_t* plan) {
    TL_ASSERT(plan != NULL);
    return plan->tombs.data;
}

/** Get tombstone count. */
TL_INLINE size_t tl_plan_tomb_count(const tl_plan_t* plan) {
    TL_ASSERT(plan != NULL);
    return plan->tombs.len;
}

/** Check if plan is empty (no data sources). */
TL_INLINE bool tl_plan_is_empty(const tl_plan_t* plan) {
    TL_ASSERT(plan != NULL);
    return plan->source_count == 0;
}

#endif /* TL_PLAN_H */
