#include "tl_manifest.h"
#include "../internal/tl_refcount.h"
#include "../internal/tl_sort.h"
#include <stdlib.h>  /* bsearch */

#ifdef TL_TEST_HOOKS
tl_atomic_u32 tl_test_l1_visits_on;   /* tl_manifest.h: the L1 segments a read visits */
tl_atomic_u64 tl_test_l1_visits;
#endif

/*===========================================================================
 * Internal: Destroy Manifest (called when refcnt hits 0)
 *===========================================================================*/

static void manifest_destroy(tl_manifest_t* m) {
    TL_ASSERT(m != NULL);
    tl_alloc_ctx_t* alloc = m->alloc;

    for (uint32_t i = 0; i < m->n_l0; i++) {
        tl_segment_release(m->l0[i]);
    }
    for (uint32_t i = 0; i < m->n_l1; i++) {
        tl_segment_release(m->l1[i]);
    }

    if (m->l0 != NULL) {
        TL_FREE(alloc, m->l0);
    }
    if (m->l1 != NULL) {
        TL_FREE(alloc, m->l1);
    }
    if (m->l1_prefix != NULL) {
        TL_FREE(alloc, m->l1_prefix);
    }
    TL_FREE(alloc, m);
}

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

tl_status_t tl_manifest_create(tl_alloc_ctx_t* alloc, tl_manifest_t** out) {
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(out != NULL);

    tl_manifest_t* m = TL_NEW(alloc, tl_manifest_t);
    if (m == NULL) {
        return TL_ENOMEM;
    }

    /* TL_NEW is calloc-backed: pointer/count/bounds fields start zeroed. */
    m->version = 1;
    m->alloc = alloc;
    tl_atomic_init_u32(&m->refcnt, 1);

    *out = m;
    return TL_OK;
}

/*===========================================================================
 * Reference Counting
 *===========================================================================*/

tl_manifest_t* tl_manifest_acquire(tl_manifest_t* m) {
    if (m == NULL) {
        return NULL;
    }
    TL_REFCOUNT_ACQUIRE(&m->refcnt,
                        "manifest acquire after final release",
                        "manifest refcount overflow");
    return m;
}

void tl_manifest_release(tl_manifest_t* m) {
    if (m == NULL) {
        return;
    }

    TL_REFCOUNT_RELEASE(&m->refcnt,
                        manifest_destroy(m),
                        "manifest double-release: refcnt was 0 before decrement");
}

/*===========================================================================
 * Navigation
 *===========================================================================*/

size_t tl_manifest_l1_find_first_overlap(const tl_manifest_t* m, tl_ts_t t1) {
    TL_ASSERT(m != NULL);

    if (m->n_l1 == 0) {
        return 0;
    }

    /* L1 segments are non-overlapping and sorted by window_start, which forces
     * max_ts to be monotonically non-decreasing across the array. That makes
     * a plain lower_bound on max_ts correct for finding the first segment
     * that can still contain timestamps >= t1. */
    size_t lo = 0;
    size_t hi = m->n_l1;

    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (m->l1[mid]->max_ts < t1) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    return lo;
}

size_t tl_manifest_l1_find_window(const tl_manifest_t* m, tl_ts_t ts) {
    TL_ASSERT(m != NULL);

    /* The last segment whose window starts at or before ts, if its window
     * reaches ts: windows are sorted by start and disjoint. */
    size_t lo = 0;
    size_t hi = m->n_l1;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (m->l1[mid]->window_start <= ts) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if (lo == 0) {
        return m->n_l1;
    }
    const tl_segment_t* seg = m->l1[lo - 1];
    return (seg->window_end_unbounded || ts < seg->window_end) ? lo - 1 : m->n_l1;
}

/*===========================================================================
 * Builder: Lifecycle
 *
 * Ownership semantics:
 * - Builder does NOT own segments in add/remove arrays (just stores pointers)
 * - Segments must remain valid until build() completes or builder is destroyed
 * - On build() success: new manifest acquires refs; caller may release originals
 * - On build() failure: caller still owns segments, must handle cleanup
 * - build() sorts the removal lists in place by address, add_l1 by address
 *   and then by window
 * - destroy() frees internal arrays only, does NOT release segments
 *
 * Rollback safety:
 * - All array allocations happen before segment acquisitions in build()
 * - If allocation fails, no segment refs have been modified
 * - Caller can retry build() or destroy builder and handle segments
 *===========================================================================*/

void tl_manifest_builder_init(tl_manifest_builder_t* mb,
                               tl_alloc_ctx_t* alloc,
                               const tl_manifest_t* base) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(alloc != NULL);

    mb->alloc = alloc;
    mb->base = base;

    mb->add_l0 = NULL;
    mb->add_l0_len = 0;
    mb->add_l0_cap = 0;

    mb->add_l1 = NULL;
    mb->add_l1_len = 0;
    mb->add_l1_cap = 0;

    mb->remove_l0 = NULL;
    mb->remove_l0_len = 0;
    mb->remove_l0_cap = 0;

    mb->remove_l1 = NULL;
    mb->remove_l1_len = 0;
    mb->remove_l1_cap = 0;
}

void tl_manifest_builder_destroy(tl_manifest_builder_t* mb) {
    if (mb == NULL) {
        return;
    }

    if (mb->add_l0 != NULL) {
        TL_FREE(mb->alloc, mb->add_l0);
    }
    if (mb->add_l1 != NULL) {
        TL_FREE(mb->alloc, mb->add_l1);
    }
    if (mb->remove_l0 != NULL) {
        TL_FREE(mb->alloc, mb->remove_l0);
    }
    if (mb->remove_l1 != NULL) {
        TL_FREE(mb->alloc, mb->remove_l1);
    }

    mb->add_l0 = NULL;
    mb->add_l1 = NULL;
    mb->remove_l0 = NULL;
    mb->remove_l1 = NULL;

    mb->add_l0_len = 0;
    mb->add_l0_cap = 0;
    mb->add_l1_len = 0;
    mb->add_l1_cap = 0;
    mb->remove_l0_len = 0;
    mb->remove_l0_cap = 0;
    mb->remove_l1_len = 0;
    mb->remove_l1_cap = 0;

    mb->alloc = NULL;
    mb->base = NULL;
}

/*===========================================================================
 * Builder: Internal Helpers
 *===========================================================================*/

/* Manifests typically hold tens of segments, so a small initial capacity
 * avoids wasted memory while still amortising the doubling. */
static const size_t MANIFEST_MIN_CAPACITY = 8;

static tl_status_t ensure_capacity(tl_alloc_ctx_t* alloc,
                                    tl_segment_t*** arr,
                                    const size_t* len,
                                    size_t* cap) {
    if (*len < *cap) {
        return TL_OK;
    }

    size_t new_cap = tl__grow_capacity(*cap, *len + 1, MANIFEST_MIN_CAPACITY);
    if (new_cap == 0 || tl__alloc_would_overflow(new_cap, sizeof(tl_segment_t*))) {
        return TL_ENOMEM;
    }

    tl_segment_t** new_arr = (tl_segment_t**)tl__realloc(alloc,
                                                          (void*)*arr,
                                                          new_cap * sizeof(tl_segment_t*));
    if (new_arr == NULL) {
        return TL_ENOMEM;
    }

    *arr = new_arr;
    *cap = new_cap;
    return TL_OK;
}

/* build() sorts the lists whose order does not matter by address, so a
 * membership test is a bsearch, not a scan (F-047: a compaction that removed
 * and re-added 100k L1 segments took 13 s). */
static int compare_seg_addr(const void* a, const void* b) {
    uintptr_t x = (uintptr_t)*(tl_segment_t* const*)a;
    uintptr_t y = (uintptr_t)*(tl_segment_t* const*)b;
    return (x > y) - (x < y);
}

static void sort_by_addr(tl_segment_t** arr, size_t len) {
    tl__sort((void*)arr, len, sizeof(*arr), compare_seg_addr);
}

static bool in_sorted(const tl_segment_t* seg, tl_segment_t* const* arr, size_t len) {
    return len > 0 && bsearch(&seg, arr, len, sizeof(*arr), compare_seg_addr) != NULL;
}

/*===========================================================================
 * Builder: Add/Remove Operations
 *===========================================================================*/

tl_status_t tl_manifest_builder_add_l0(tl_manifest_builder_t* mb,
                                        tl_segment_t* seg) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(seg != NULL);
    if (seg->level != TL_SEG_L0) {
        return TL_EINVAL;
    }

    tl_status_t st = ensure_capacity(mb->alloc, &mb->add_l0,
                                      &mb->add_l0_len, &mb->add_l0_cap);
    if (st != TL_OK) {
        return st;
    }

    mb->add_l0[mb->add_l0_len++] = seg;
    return TL_OK;
}

tl_status_t tl_manifest_builder_add_l1(tl_manifest_builder_t* mb,
                                        tl_segment_t* seg) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(seg != NULL);
    if (seg->level != TL_SEG_L1) {
        return TL_EINVAL;
    }

    tl_status_t st = ensure_capacity(mb->alloc, &mb->add_l1,
                                      &mb->add_l1_len, &mb->add_l1_cap);
    if (st != TL_OK) {
        return st;
    }

    mb->add_l1[mb->add_l1_len++] = seg;
    return TL_OK;
}

tl_status_t tl_manifest_builder_remove_l0(tl_manifest_builder_t* mb,
                                           tl_segment_t* seg) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(seg != NULL);

    tl_status_t st = ensure_capacity(mb->alloc, &mb->remove_l0,
                                      &mb->remove_l0_len, &mb->remove_l0_cap);
    if (st != TL_OK) {
        return st;
    }

    mb->remove_l0[mb->remove_l0_len++] = seg;
    return TL_OK;
}

tl_status_t tl_manifest_builder_remove_l1(tl_manifest_builder_t* mb,
                                           tl_segment_t* seg) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(seg != NULL);

    tl_status_t st = ensure_capacity(mb->alloc, &mb->remove_l1,
                                      &mb->remove_l1_len, &mb->remove_l1_cap);
    if (st != TL_OK) {
        return st;
    }

    mb->remove_l1[mb->remove_l1_len++] = seg;
    return TL_OK;
}

/*===========================================================================
 * Builder: Comparator for L1 Sorting
 *===========================================================================*/

#ifdef TL_TEST_HOOKS
/* Calls of compare_l1_by_window_start: a test counts the sort work of a
 * build's L1 placement (F-047, CP5-A-4). */
tl_atomic_u64 tl_test_l1_order_compares;
#endif

static int compare_l1_by_window_start(const void* a, const void* b) {
#ifdef TL_TEST_HOOKS
    tl_atomic_fetch_add_u64(&tl_test_l1_order_compares, 1, TL_MO_RELAXED);
#endif
    const tl_segment_t* sa = *(const tl_segment_t**)a;
    const tl_segment_t* sb = *(const tl_segment_t**)b;

    if (sa->window_start < sb->window_start) return -1;
    if (sa->window_start > sb->window_start) return 1;
    return 0;
}

/*===========================================================================
 * Builder: Validate Removal Lists
 *
 * Returns TL_EINVAL if:
 * - Any removal target doesn't exist in base
 * - Removal list contains duplicates
 *===========================================================================*/

/*
 * Each removal must reference a distinct segment present in the base list;
 * *kept is the number of base segments that survive, which sizes the new
 * array. remove_arr is sorted by address, so duplicates are adjacent, and as
 * base entries are distinct, every removal exists iff remove_len of them are
 * found. This is also the presence check of a compaction that rebased onto a
 * newer manifest (F-044): its inputs must all still be there.
 */
static tl_status_t validate_removals(tl_segment_t* const* base_arr, uint32_t base_len,
                                      tl_segment_t* const* remove_arr, size_t remove_len,
                                      size_t* kept) {
    size_t found = 0;
    for (uint32_t k = 0; k < base_len; k++) {
        found += in_sorted(base_arr[k], remove_arr, remove_len);
    }
    *kept = base_len - found;

    for (size_t i = 1; i < remove_len; i++) {
        if (remove_arr[i] == remove_arr[i - 1]) {
            return TL_EINVAL;
        }
    }
    return (found == remove_len) ? TL_OK : TL_EINVAL;
}

/*
 * Reject additions that would violate manifest invariants: wrong level,
 * duplicates within the same add list, a segment that is simultaneously
 * being removed, or a segment that already exists in the base manifest. The
 * level checks also keep a segment out of both add lists, and a removal (a
 * base segment) or a base segment of the other level can never match, so
 * each list is checked against its own level only. add_l1 and the removal
 * lists are sorted by address; add_l0 keeps its order.
 */
static tl_status_t validate_adds(const tl_manifest_builder_t* mb) {
    const tl_manifest_t* base = mb->base;

    /* ponytail: add_l0 holds a flush's segment or a compaction's residual,
     * so its checks stay linear in its length. */
    for (size_t i = 0; i < mb->add_l0_len; i++) {
        const tl_segment_t* seg = mb->add_l0[i];
        if (seg == NULL || seg->level != TL_SEG_L0 ||
            in_sorted(seg, mb->remove_l0, mb->remove_l0_len)) {
            return TL_EINVAL;
        }
        for (size_t j = 0; j < i; j++) {
            if (mb->add_l0[j] == seg) {
                return TL_EINVAL;
            }
        }
        for (uint32_t k = 0; base != NULL && k < base->n_l0; k++) {
            if (base->l0[k] == seg) {
                return TL_EINVAL;
            }
        }
    }

    for (size_t i = 0; i < mb->add_l1_len; i++) {
        const tl_segment_t* seg = mb->add_l1[i];
        if (seg == NULL || seg->level != TL_SEG_L1 ||
            (i > 0 && mb->add_l1[i - 1] == seg) ||
            in_sorted(seg, mb->remove_l1, mb->remove_l1_len)) {
            return TL_EINVAL;
        }
    }
    for (uint32_t k = 0; base != NULL && k < base->n_l1; k++) {
        if (in_sorted(base->l1[k], mb->add_l1, mb->add_l1_len)) {
            return TL_EINVAL;
        }
    }

    return TL_OK;
}

/*===========================================================================
 * Builder: Build
 *===========================================================================*/

/* Generation a was allocated after b. The 32-bit counter wraps, and the live
 * L0 span stays far below 2^31 (F-197; tl_manifest_validate). */
static bool gen_after(uint32_t a, uint32_t b) {
    uint32_t step = a - b;
    return step != 0 && step <= UINT32_MAX / 2;
}

tl_status_t tl_manifest_builder_build(tl_manifest_builder_t* mb,
                                       tl_manifest_t** out) {
    TL_ASSERT(mb != NULL);
    TL_ASSERT(out != NULL);

    tl_alloc_ctx_t* alloc = mb->alloc;
    tl_status_t st = TL_OK;

    /* The order of these lists does not matter (add_l1 is sorted by window
     * once validated); add_l0 keeps its order. */
    sort_by_addr(mb->remove_l0, mb->remove_l0_len);
    sort_by_addr(mb->remove_l1, mb->remove_l1_len);
    sort_by_addr(mb->add_l1, mb->add_l1_len);

    size_t kept_l0 = 0, kept_l1 = 0;
    if (mb->base != NULL) {
        st = validate_removals(mb->base->l0, mb->base->n_l0,
                               mb->remove_l0, mb->remove_l0_len, &kept_l0);
        if (st == TL_OK) {
            st = validate_removals(mb->base->l1, mb->base->n_l1,
                                   mb->remove_l1, mb->remove_l1_len, &kept_l1);
        }
    } else if (mb->remove_l0_len > 0 || mb->remove_l1_len > 0) {
        st = TL_EINVAL;   /* An initial build has nothing to remove from. */
    }
    if (st == TL_OK) {
        st = validate_adds(mb);
    }
    if (st != TL_OK) {
        return st;
    }

    size_t new_l0_count = kept_l0 + mb->add_l0_len;
    size_t new_l1_count = kept_l1 + mb->add_l1_len;

    if (new_l0_count > UINT32_MAX || new_l1_count > UINT32_MAX) {
        return TL_EOVERFLOW;
    }

    tl_manifest_t* m = TL_NEW(alloc, tl_manifest_t);
    if (m == NULL) {
        return TL_ENOMEM;
    }

    m->alloc = alloc;
    m->version = (mb->base != NULL) ? mb->base->version + 1 : 1;
    tl_atomic_init_u32(&m->refcnt, 1);

    /* TL_NEW is calloc-backed: l0/l1/n_l0/n_l1 start zeroed. */
    if (new_l0_count > 0) {
        m->l0 = TL_NEW_ARRAY(alloc, tl_segment_t*, new_l0_count);
        if (m->l0 == NULL) {
            TL_FREE(alloc, m);
            return TL_ENOMEM;
        }
    }

    if (new_l1_count > 0) {
        m->l1 = TL_NEW_ARRAY(alloc, tl_segment_t*, new_l1_count);
        m->l1_prefix = tl__mallocarray(alloc, new_l1_count + 1, sizeof(uint64_t));
        if (m->l1 == NULL || m->l1_prefix == NULL) {
            if (m->l0 != NULL) TL_FREE(alloc, m->l0);
            if (m->l1 != NULL) TL_FREE(alloc, m->l1);
            if (m->l1_prefix != NULL) TL_FREE(alloc, m->l1_prefix);
            TL_FREE(alloc, m);
            return TL_ENOMEM;
        }
    }

    /* L0 is in generation order, oldest first: surviving base segments keep
     * theirs, and each addition goes in by its generation. Appending put
     * generations out of order when a compaction's residual met a newer L0
     * segment: one a flush published while the compaction merged (F-044's
     * rebase), or a flush that started before the compaction selected. */
    if (new_l0_count > 0) {
        if (mb->base != NULL) {
            for (uint32_t i = 0; i < mb->base->n_l0; i++) {
                const tl_segment_t* seg = mb->base->l0[i];
                if (!in_sorted(seg, mb->remove_l0, mb->remove_l0_len)) {
                    m->l0[m->n_l0++] = tl_segment_acquire((tl_segment_t*)seg);
                }
            }
        }
        for (size_t i = 0; i < mb->add_l0_len; i++) {
            tl_segment_t* seg = mb->add_l0[i];
            uint32_t pos = m->n_l0++;
            while (pos > 0 && gen_after(m->l0[pos - 1]->generation, seg->generation)) {
                m->l0[pos] = m->l0[pos - 1];
                pos--;
            }
            m->l0[pos] = tl_segment_acquire(seg);
        }
    } else {
        TL_ASSERT(mb->add_l0_len == 0);
    }

    /* L1 in window order: the kept base L1 is in window order already, so the
     * additions, sorted by window, are merged into it. A flush adds none and
     * sorts nothing (CP5-A-4: 1.4.0 re-sorted all of L1 on every build). */
    if (new_l1_count > 0) {
        tl__sort((void*)mb->add_l1, mb->add_l1_len, sizeof(*mb->add_l1), compare_l1_by_window_start);
        size_t j = 0;
        for (uint32_t i = 0; mb->base != NULL && i < mb->base->n_l1; i++) {
            tl_segment_t* seg = mb->base->l1[i];
            if (in_sorted(seg, mb->remove_l1, mb->remove_l1_len)) {
                continue;
            }
            while (j < mb->add_l1_len && mb->add_l1[j]->window_start < seg->window_start) {
                m->l1[m->n_l1++] = tl_segment_acquire(mb->add_l1[j++]);
            }
            m->l1[m->n_l1++] = tl_segment_acquire(seg);
        }
        while (j < mb->add_l1_len) {
            m->l1[m->n_l1++] = tl_segment_acquire(mb->add_l1[j++]);
        }
    } else {
        TL_ASSERT(mb->add_l1_len == 0);
    }

    /* L1 segments must partition the time domain into non-overlapping
     * windows. The check runs in release builds because a violation here
     * would silently corrupt range queries. */
    if (m->n_l1 > 1) {
        for (uint32_t i = 1; i < m->n_l1; i++) {
            const tl_segment_t* prev = m->l1[i - 1];
            const tl_segment_t* curr = m->l1[i];

            /* An unbounded window must be the final L1 segment. */
            if (prev->window_end_unbounded) {
                tl_manifest_release(m);
                return TL_EINVAL;
            }
            if (curr->window_start < prev->window_end) {
                tl_manifest_release(m);
                return TL_EINVAL;
            }
        }
    }

    /* L1 summaries (F-089): a count takes the segments inside its range from
     * the prefix sums, stats the page total, and the merge iterator the largest
     * watermark of its one L1 source. */
    if (m->n_l1 > 0) {
        m->l1_prefix[0] = 0;
        for (uint32_t i = 0; i < m->n_l1; i++) {
            const tl_segment_t* seg = m->l1[i];
            m->l1_prefix[i + 1] = m->l1_prefix[i] + seg->record_count;
            m->l1_pages_total += seg->page_count;
            m->l1_max_applied_seq = TL_MAX(m->l1_max_applied_seq, seg->applied_seq);
        }
    }

    m->has_bounds = false;
    if (m->n_l0 > 0 || m->n_l1 > 0) {
        tl_ts_t global_min = TL_TS_MAX;
        tl_ts_t global_max = TL_TS_MIN;

        for (uint32_t i = 0; i < m->n_l0; i++) {
            if (m->l0[i]->min_ts < global_min) global_min = m->l0[i]->min_ts;
            if (m->l0[i]->max_ts > global_max) global_max = m->l0[i]->max_ts;
        }
        for (uint32_t i = 0; i < m->n_l1; i++) {
            if (m->l1[i]->min_ts < global_min) global_min = m->l1[i]->min_ts;
            if (m->l1[i]->max_ts > global_max) global_max = m->l1[i]->max_ts;
        }

        if (global_min <= global_max) {
            m->has_bounds = true;
            m->min_ts = global_min;
            m->max_ts = global_max;
        }
    }

    *out = m;
    return TL_OK;
}

/*===========================================================================
 * Validation
 *===========================================================================*/

bool tl_manifest_validate(const tl_manifest_t* m) {
    if (m == NULL) {
        return false;
    }

    /* L0: generation order (the builder places each addition by generation),
     * so generations are non-decreasing modulo 2^32: the 32-bit counter
     * wraps, and the live L0 span stays far below 2^31 (compaction always
     * takes the oldest L0 segments first, F-197). */
    for (uint32_t i = 0; i < m->n_l0; i++) {
        if (m->l0[i] == NULL) {
            return false;
        }
        if (m->l0[i]->level != TL_SEG_L0) {
            return false;
        }

        if (i > 0 &&
            (uint32_t)(m->l0[i]->generation - m->l0[i - 1]->generation) > UINT32_MAX / 2) {
            return false;
        }

        if (!tl_segment_validate(m->l0[i])) {
            return false;
        }
    }

    /* L1: sorted by window_start, windows non-overlapping, and any unbounded
     * window must be the very last entry. */
    tl_ts_t prev_window_end = TL_TS_MIN;
    bool prev_window_unbounded = false;
    uint64_t l1_records = 0;
    uint64_t l1_pages = 0;
    tl_seq_t l1_max_seq = 0;

    for (uint32_t i = 0; i < m->n_l1; i++) {
        if (m->l1[i] == NULL || m->l1_prefix[i] != l1_records) {
            return false;
        }
        l1_records += m->l1[i]->record_count;
        l1_pages += m->l1[i]->page_count;
        l1_max_seq = TL_MAX(l1_max_seq, m->l1[i]->applied_seq);
        if (m->l1[i]->level != TL_SEG_L1) {
            return false;
        }

        if (prev_window_unbounded) {
            return false;
        }

        if (i > 0) {
            if (m->l1[i]->window_start < m->l1[i - 1]->window_start) {
                return false;
            }
        }

        if (m->l1[i]->window_start < prev_window_end) {
            return false;
        }

        if (!tl_segment_validate(m->l1[i])) {
            return false;
        }

        prev_window_end = m->l1[i]->window_end;
        prev_window_unbounded = m->l1[i]->window_end_unbounded;
    }
    if ((m->n_l1 > 0 && m->l1_prefix[m->n_l1] != l1_records) ||
        m->l1_pages_total != l1_pages || m->l1_max_applied_seq != l1_max_seq) {
        return false;
    }

    /* Cached bounds, if present, must match a fresh scan of the segments. */
    if (m->has_bounds && (m->n_l0 > 0 || m->n_l1 > 0)) {
        tl_ts_t computed_min = TL_TS_MAX;
        tl_ts_t computed_max = TL_TS_MIN;

        for (uint32_t i = 0; i < m->n_l0; i++) {
            if (m->l0[i]->min_ts < computed_min) computed_min = m->l0[i]->min_ts;
            if (m->l0[i]->max_ts > computed_max) computed_max = m->l0[i]->max_ts;
        }
        for (uint32_t i = 0; i < m->n_l1; i++) {
            if (m->l1[i]->min_ts < computed_min) computed_min = m->l1[i]->min_ts;
            if (m->l1[i]->max_ts > computed_max) computed_max = m->l1[i]->max_ts;
        }

        if (m->min_ts != computed_min || m->max_ts != computed_max) {
            return false;
        }
    }

    return true;
}
