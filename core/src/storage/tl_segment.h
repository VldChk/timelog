#ifndef TL_SEGMENT_H
#define TL_SEGMENT_H

#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "../internal/tl_atomic.h"
#include "../internal/tl_intervals.h"
#include "tl_page.h"

/*===========================================================================
 * Segment Level
 *
 * Segments are classified by their level:
 * - L0 (delta layer): Flush outputs, may overlap, may carry tombstones
 * - L1 (main layer): Compaction outputs, non-overlapping, no tombstones
 *===========================================================================*/

typedef enum tl_segment_level {
    TL_SEG_L0 = 0,              /* Delta layer (flush output) */
    TL_SEG_L1 = 1               /* Main layer (compaction output) */
} tl_segment_level_t;

/*===========================================================================
 * Tombstones (Immutable Interval Set)
 *
 * Segment holds a POINTER to this struct (NULL if no tombstones).
 *
 * Invariants:
 * - Intervals are sorted by start
 * - Non-overlapping
 * - Coalesced (no adjacent intervals with equal max_seq)
 *===========================================================================*/

typedef struct tl_tombstones {
    uint32_t       n;           /* Number of intervals */
    tl_interval_t* v;           /* Sorted, non-overlapping, coalesced */
} tl_tombstones_t;

/*===========================================================================
 * Segment Structure
 *
 * Immutable after construction.
 *
 * L0 Segment Rules:
 * - level = TL_SEG_L0
 * - window_start = window_end = 0
 * - tombstones allowed (may be non-NULL)
 *
 * L1 Segment Rules:
 * - level = TL_SEG_L1
 * - window_start/window_end set to partition boundaries
 * - tombstones must be NULL (tombstones folded during compaction)
 * - All records satisfy: window_start <= ts < window_end
 *
 * Tombstone-Only Segment (L0 only):
 * - page_count = 0, record_count = 0
 * - tombstones != NULL && tombstones->n > 0
 * - min_ts/max_ts derived from tombstones
 *===========================================================================*/

typedef struct tl_segment {
    /* Bounds (for pruning) - max_ts is INCLUSIVE for pruning purposes */
    tl_ts_t   min_ts;           /* Minimum timestamp (inclusive) */
    tl_ts_t   max_ts;           /* Maximum timestamp (inclusive) */

    /* Record-only bounds (valid when page_count > 0) */
    tl_ts_t   record_min_ts;    /* First record ts (inclusive) */
    tl_ts_t   record_max_ts;    /* Last record ts (inclusive) */

    /* Tombstone-only bounds (valid when tombstones exist) */
    tl_ts_t   tomb_min_ts;      /* Min tombstone start */
    tl_ts_t   tomb_max_ts;      /* Max tombstone end-1 (or TL_TS_MAX if unbounded) */

    /* Counts */
    uint64_t  record_count;     /* Cached total; validated vs page catalog */
    uint32_t  page_count;       /* Number of pages (0 for tombstone-only) */

    /* Level and generation */
    uint32_t  level;            /* tl_segment_level_t */
    uint32_t  generation;       /* Grows per flush and compaction step, wraps */
    /*
     * Tombstone watermark for this segment.
     *
     * Contract: for an immutable source with applied_seq = X, every tombstone
     * with seq <= X was already physically applied to that source's records
     * at build time. A surviving record therefore falls into one of:
     *   - tomb_seq <= X: a tombstone visible at build time did not cover it,
     *     so the record is permanently live for that tombstone set.
     *   - tomb_seq > X:  a newer tombstone exists and the read path must
     *     re-check it at query time.
     *
     * Invariants:
     *   - applied_seq >= max(tombstones[i].max_seq) for every tombstone
     *     stored in this segment.
     *   - For L0 segments emitted in flush order, applied_seq is
     *     non-decreasing in publication order because the flush assigns
     *     op_seq at seal time.
     *
     * During flush, applied_seq and the tombstone set must originate from
     * the same snapshot or the watermark guarantee above breaks.
     */
    tl_seq_t  applied_seq;

    /* Window bounds (L1 only, 0 for L0) */
    tl_ts_t   window_start;     /* Inclusive start (L1 only) */
    tl_ts_t   window_end;       /* Exclusive end (L1 only) */
    bool      window_end_unbounded; /* True if window extends to +infinity (L1 only) */

    /* Page catalog */
    tl_page_catalog_t catalog;

    /* Optional prefix sums over page counts, length = page_count + 1.
     * page_prefix_counts[i] = total records in pages [0, i).
     * NULL when page_count == 0. */
    uint64_t* page_prefix_counts;

    /* Tombstones (L0 only, NULL for L1) */
    tl_tombstones_t* tombstones;

    /* Reference counting for snapshot safety */
    tl_atomic_u32 refcnt;

    /* Allocator (for destruction) */
    tl_alloc_ctx_t* alloc;
} tl_segment_t;

/*===========================================================================
 * Segment Builder API
 *===========================================================================*/

/**
 * Build an L0 segment from sorted records and optional tombstones.
 *
 * Used by flush builder.
 *
 * @param alloc             Allocator context
 * @param records           Sorted record array (may be NULL if tombstone-only)
 * @param record_count      Number of records (may be 0)
 * @param tombstones        Tombstone array (borrowed, copied into segment)
 * @param tombstones_len    Number of tombstones (must be <= UINT32_MAX)
 * @param target_page_bytes Target page size
 * @param generation        Generation counter for diagnostics
 * @param out               Output segment pointer
 * @return TL_OK on success,
 *         TL_ENOMEM on allocation failure,
 *         TL_EINVAL if both record_count == 0 and tombstones_len == 0,
 *         TL_EINVAL if tombstones_len > UINT32_MAX,
 *         TL_EINVAL if tombstones_len > 0 but tombstones == NULL,
 *         TL_EINVAL if record_count > 0 but records == NULL
 *
 * Segment bounds for tombstone-only segments:
 * - min_ts = min(tombstones[i].start)
 * - max_ts = max(tombstones[i].end - 1) for bounded, TL_TS_MAX for unbounded
 *
 * Returned segment has refcnt = 1 (caller owns reference).
 */
tl_status_t tl_segment_build_l0(tl_alloc_ctx_t* alloc,
                                 const tl_record_t* records, size_t record_count,
                                 const tl_interval_t* tombstones, size_t tombstones_len,
                                 size_t target_page_bytes,
                                 uint32_t generation,
                                 tl_seq_t applied_seq,
                                 tl_segment_t** out);

/**
 * Build an L1 segment from sorted records within a window.
 *
 * Used by tests only: compaction builds L1 segments from page lists
 * (tl_segment_build_l1_pages).
 *
 * @param alloc               Allocator context
 * @param records             Sorted record array (must not be NULL, count > 0)
 * @param record_count        Number of records
 * @param target_page_bytes   Target page size
 * @param window_start        Window start (inclusive)
 * @param window_end          Window end (exclusive); TL_TS_MAX when unbounded
 * @param window_end_unbounded True if window extends to +infinity
 * @param generation          Generation counter
 * @param out                 Output segment pointer (set to NULL on error)
 * @return TL_OK on success,
 *         TL_ENOMEM on allocation failure,
 *         TL_EINVAL if records empty or NULL,
 *         TL_EINVAL if window_end_unbounded is true but window_end != TL_TS_MAX
 *
 * Precondition: All records satisfy window_start <= ts < window_end
 *               (or ts >= window_start if window_end_unbounded).
 * Invariant: window_end_unbounded implies window_end == TL_TS_MAX.
 *            This is enforced at runtime (returns TL_EINVAL on violation).
 *
 * Returned segment has refcnt = 1 (caller owns reference).
 */
tl_status_t tl_segment_build_l1(tl_alloc_ctx_t* alloc,
                                 const tl_record_t* records, size_t record_count,
                                 size_t target_page_bytes,
                                 tl_ts_t window_start, tl_ts_t window_end,
                                 bool window_end_unbounded,
                                 uint32_t generation,
                                 tl_seq_t applied_seq,
                                 tl_segment_t** out);

/**
 * Build an L1 segment from a page list (F-103): the pages a compaction keeps
 * from the window's old segment, then the pages its merge built. The segment
 * takes its own reference to each page; the caller keeps its references.
 *
 * Checked in release builds: the records are sorted across every page edge
 * (each page is sorted inside) and lie inside the window; TL_EINVAL
 * otherwise. Same window and watermark rules and return codes as
 * tl_segment_build_l1, with TL_EINVAL for an empty list.
 */
tl_status_t tl_segment_build_l1_pages(tl_alloc_ctx_t* alloc,
                                       tl_page_t* const* pages, size_t n_pages,
                                       tl_ts_t window_start, tl_ts_t window_end,
                                       bool window_end_unbounded,
                                       uint32_t generation,
                                       tl_seq_t applied_seq,
                                       tl_segment_t** out);

/*===========================================================================
 * Reference Counting
 *
 * Memory ordering for reference counting (see TL_REFCOUNT_RELEASE):
 * - Acquire (increment): relaxed is sufficient for the fetch-add itself
 * - Release (decrement): acq_rel — the release half makes all prior writes
 *   visible before a potential destruction; the acquire half on the final
 *   (->0) decrement synchronizes with every other releaser so destruction
 *   observes their writes. (Folded into the RMW rather than release plus a
 *   standalone acquire fence, which GCC ThreadSanitizer does not model.)
 *
 * Pattern for release:
 *   uint32_t old = tl_atomic_fetch_sub_u32(&refcnt, 1, TL_MO_ACQ_REL);
 *   if (old == 1) {
 *       destroy(obj);
 *   }
 *
 *===========================================================================*/

/**
 * Increment reference count (pin segment).
 * Returns the segment for convenience.
 */
tl_segment_t* tl_segment_acquire(tl_segment_t* seg);

/**
 * Decrement reference count. Destroys segment when refcnt reaches 0.
 */
void tl_segment_release(tl_segment_t* seg);

/**
 * Get current reference count (for debugging).
 */
TL_INLINE uint32_t tl_segment_refcnt(const tl_segment_t* seg) {
    return tl_atomic_load_relaxed_u32(&((tl_segment_t*)seg)->refcnt);
}

/*===========================================================================
 * Accessors
 *===========================================================================*/

TL_INLINE bool tl_segment_is_l0(const tl_segment_t* seg) {
    return seg->level == TL_SEG_L0;
}

TL_INLINE bool tl_segment_is_l1(const tl_segment_t* seg) {
    return seg->level == TL_SEG_L1;
}

TL_INLINE bool tl_segment_is_tombstone_only(const tl_segment_t* seg) {
    return seg->page_count == 0 && seg->tombstones != NULL && seg->tombstones->n > 0;
}

TL_INLINE bool tl_segment_has_records(const tl_segment_t* seg) {
    return seg->page_count > 0;
}

TL_INLINE bool tl_segment_has_tombstones(const tl_segment_t* seg) {
    return seg->tombstones != NULL && seg->tombstones->n > 0;
}

TL_INLINE tl_ts_t tl_segment_record_min_ts(const tl_segment_t* seg) {
    return seg->record_min_ts;
}

TL_INLINE tl_ts_t tl_segment_record_max_ts(const tl_segment_t* seg) {
    return seg->record_max_ts;
}

TL_INLINE tl_ts_t tl_segment_tomb_min_ts(const tl_segment_t* seg) {
    return seg->tomb_min_ts;
}

TL_INLINE tl_ts_t tl_segment_tomb_max_ts(const tl_segment_t* seg) {
    return seg->tomb_max_ts;
}

TL_INLINE tl_seq_t tl_segment_applied_seq(const tl_segment_t* seg) {
    return seg->applied_seq;
}

TL_INLINE const tl_page_catalog_t* tl_segment_catalog(const tl_segment_t* seg) {
    return &seg->catalog;
}

TL_INLINE uint64_t tl_segment_page_prefix_sum(const tl_segment_t* seg,
                                              size_t first,
                                              size_t last) {
    TL_ASSERT(seg != NULL);
    TL_ASSERT(first <= last);
    TL_ASSERT(last <= seg->page_count);

    if (first == last) {
        return 0;
    }

    /* Builders either allocate prefix counts or fail wholesale, so any
     * published segment with pages carries a non-NULL prefix array. */
    TL_ASSERT(seg->page_prefix_counts != NULL);
    return seg->page_prefix_counts[last] - seg->page_prefix_counts[first];
}

/**
 * Get immutable view of tombstones for read path.
 * Returns empty view if tombstones is NULL.
 */
TL_INLINE tl_intervals_imm_t tl_segment_tombstones_imm(const tl_segment_t* seg) {
    tl_intervals_imm_t imm;
    if (seg->tombstones != NULL) {
        imm.data = seg->tombstones->v;
        imm.len = seg->tombstones->n;
    } else {
        imm.data = NULL;
        imm.len = 0;
    }
    return imm;
}

/*===========================================================================
 * Validation
 *===========================================================================*/

/**
 * Validate segment invariants.
 * @return true if valid, false if invariants violated
 *
 * Checks:
 * - L0: window_start == window_end == 0
 * - L1: tombstones == NULL, records within window bounds
 * - Tombstone-only: page_count == 0, tombstones non-empty
 * - Page catalog valid
 * - min_ts/max_ts correct
 */
bool tl_segment_validate(const tl_segment_t* seg);

#endif /* TL_SEGMENT_H */
