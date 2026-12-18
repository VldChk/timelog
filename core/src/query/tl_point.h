#ifndef TL_POINT_H
#define TL_POINT_H

#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "tl_snapshot.h"

/*===========================================================================
 * Point Lookup Fast Path
 *
 * Dedicated single-timestamp lookup that skips the K-way merge by
 * binary-searching each component directly for the exact timestamp.
 *
 * Algorithm:
 * 1. Compute tomb_seq(ts) across the sources that hold tombstones (memview,
 *    sealed memruns, L0; L1 holds none); a row is dropped iff
 *    tomb_seq(ts) > row_watermark.
 * 2. L1: binary-search the window catalog, then the page catalog,
 *    then within the page.
 * 3. L0: same, repeated for each overlapping segment.
 * 4. Memview: binary-search the active sorted run, the OOO head, each
 *    OOO run, and each sealed memrun.
 * 5. Concatenate results. Duplicates are preserved; order is unspecified.
 *
 * Complexity is O(log S1) for the L1 window lookup plus a binary search of
 * every L0 segment and memrun that can hold ts (O(log P) in the page catalog,
 * O(log rows) in a page): cheaper than building the merge for one timestamp.
 * The result holds at most TL_POINT_EAGER_MAX matches.
 *
 * Thread Safety:
 * - Snapshot must remain valid for the lifetime of the result.
 * - The result array is owned by the caller.
 *===========================================================================*/

/* The matches a point lookup holds (F-049): past them tl_point_lookup returns
 * TL_EOVERFLOW and tl_iter_point streams [ts, ts + 1) through the range
 * iterator instead, as tl_iter_equal does. Not a knob; set at compile time only
 * so that the oracle builds (8) reach the fallback. */
#ifndef TL_POINT_EAGER_MAX
#define TL_POINT_EAGER_MAX 256
#endif

/**
 * Result of point lookup.
 * Contains array of matching records (caller must free).
 */
typedef struct tl_point_result {
    tl_record_t*    records;    /* Array of matching records (owned) */
    size_t          count;      /* Number of records */
    size_t          capacity;   /* Allocated capacity */
    tl_alloc_ctx_t* alloc;      /* Allocator for cleanup */
} tl_point_result_t;

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

/**
 * Find every visible record at exactly `ts` in the snapshot.
 *
 * Watermark semantics: a row is treated as deleted only when
 * tomb_seq(ts) > row_watermark.
 *
 * @param result  Output result (caller-allocated, zero-initialised)
 * @param snap    Snapshot to search
 * @param ts      Timestamp to find
 * @param alloc   Allocator for result records
 * @return TL_OK on success (even when no records match),
 *         TL_EOVERFLOW when more than TL_POINT_EAGER_MAX records match (the
 *         result is then empty; read them with a range iterator),
 *         TL_ENOMEM on allocation failure
 */
tl_status_t tl_point_lookup(tl_point_result_t* result,
                             const tl_snapshot_t* snap,
                             tl_ts_t ts,
                             tl_alloc_ctx_t* alloc);

/**
 * Destroy point result and free records array.
 * Safe to call on zero-initialized or empty result.
 * After this call, result is in a zero-initialized state.
 */
void tl_point_result_destroy(tl_point_result_t* result);

/*===========================================================================
 * Accessors
 *===========================================================================*/

/** Get record by index. */
TL_INLINE const tl_record_t* tl_point_result_get(const tl_point_result_t* result,
                                                  size_t idx) {
    TL_ASSERT(idx < result->count);
    return &result->records[idx];
}

#endif /* TL_POINT_H */
