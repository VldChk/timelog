#include "tl_plan.h"
#include "../internal/tl_range.h"
#include "../internal/tl_intervals.h"
#include "../internal/tl_tombstone_utils.h"
#include "../storage/tl_manifest.h"
#include <string.h>
#include <stdlib.h>

/*===========================================================================
 * Constants
 *===========================================================================*/

/* Initial capacity for source array */
#define TL_PLAN_INIT_SOURCES 8

/*===========================================================================
 * Internal Helpers
 *===========================================================================*/

/** Grow source array if at capacity. */
static tl_status_t ensure_source_capacity(tl_plan_t* plan) {
    if (plan->source_count < plan->source_capacity) {
        return TL_OK;
    }

    size_t new_cap;
    if (plan->source_capacity == 0) {
        new_cap = TL_PLAN_INIT_SOURCES;
    } else {
        /* Overflow guard for capacity doubling */
        if (plan->source_capacity > SIZE_MAX / 2) {
            return TL_ENOMEM;
        }
        new_cap = plan->source_capacity * 2;
    }

    /* Overflow guard for allocation size */
    if (new_cap > SIZE_MAX / sizeof(tl_iter_source_t)) {
        return TL_ENOMEM;
    }

    tl_iter_source_t* new_arr = tl__malloc(plan->alloc,
                                            new_cap * sizeof(tl_iter_source_t));
    if (new_arr == NULL) {
        return TL_ENOMEM;
    }

    if (plan->sources != NULL) {
        memcpy(new_arr, plan->sources,
               plan->source_count * sizeof(tl_iter_source_t));
        tl__free(plan->alloc, plan->sources);
    }

    plan->sources = new_arr;
    plan->source_capacity = new_cap;
    return TL_OK;
}

/** Add a segment source to the plan. */
static tl_status_t add_segment_source(tl_plan_t* plan,
                                       const tl_segment_t* seg,
                                       uint32_t priority) {
    tl_status_t st = ensure_source_capacity(plan);
    if (st != TL_OK) {
        return st;
    }

    tl_iter_source_t* src = &plan->sources[plan->source_count];
    src->kind = TL_ITER_SEGMENT;
    src->priority = priority;
    src->watermark = tl_segment_applied_seq(seg);
    src->l1 = NULL;

    tl_segment_iter_init(&src->iter.segment, seg,
                         plan->t1, plan->t2, plan->t2_unbounded);

    /* Only add if not immediately exhausted */
    if (!tl_segment_iter_done(&src->iter.segment)) {
        plan->source_count++;
    }

    return TL_OK;
}

bool tl_iter_source_l1_open(tl_iter_source_t* src, size_t i,
                            tl_ts_t t1, tl_ts_t t2, bool t2_unbounded) {
    const tl_manifest_t* m = src->l1;
    /* At most two rounds: a segment that reaches t1 but holds nothing in the
     * range has its last record at or past t2, so the next one starts past t2. */
    for (; i < tl_manifest_l1_count(m); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(m, i);
        if (!t2_unbounded && seg->min_ts >= t2) {
            break;   /* L1 is sorted: the rest starts past the range */
        }
        src->l1_next = i + 1;
        src->priority = seg->generation;
        src->watermark = tl_segment_applied_seq(seg);

        tl_segment_iter_init(&src->iter.segment, seg, t1, t2, t2_unbounded);
        if (!tl_segment_iter_done(&src->iter.segment)) {
            return true;
        }
    }
    return false;
}

/** Add the L1 source: one for all of L1, from the first segment that reaches t1. */
static tl_status_t add_l1_source(tl_plan_t* plan, const tl_manifest_t* m) {
    tl_status_t st = ensure_source_capacity(plan);
    if (st != TL_OK) {
        return st;
    }

    tl_iter_source_t* src = &plan->sources[plan->source_count];
    src->kind = TL_ITER_SEGMENT;
    src->l1 = m;
    if (tl_iter_source_l1_open(src, tl_manifest_l1_find_first_overlap(m, plan->t1),
                               plan->t1, plan->t2, plan->t2_unbounded)) {
        plan->source_count++;
    }

    return TL_OK;
}

/** Add a memrun source to the plan. */
static tl_status_t add_memrun_source(tl_plan_t* plan,
                                      const tl_memrun_t* mr,
                                      uint32_t priority) {
    tl_status_t st = ensure_source_capacity(plan);
    if (st != TL_OK) {
        return st;
    }

    tl_iter_source_t* src = &plan->sources[plan->source_count];
    src->kind = TL_ITER_DELTA;
    src->priority = priority;
    src->watermark = tl_memrun_applied_seq(mr);
    src->l1 = NULL;

    tl_status_t init_st = tl_delta_iter_init_memrun(&src->iter.delta, mr,
                                                    plan->t1, plan->t2,
                                                    plan->t2_unbounded,
                                                    plan->alloc);
    if (init_st != TL_OK) {
        tl_delta_iter_destroy(&src->iter.delta);
        return init_st;
    }

    /* Only add if not immediately exhausted */
    if (!tl_delta_iter_done(&src->iter.delta)) {
        plan->source_count++;
    } else {
        tl_delta_iter_destroy(&src->iter.delta);
    }

    return TL_OK;
}

/** Add the active memview source to the plan. */
static tl_status_t add_active_source(tl_plan_t* plan,
                                      const tl_memview_t* mv) {
    tl_status_t st = ensure_source_capacity(plan);
    if (st != TL_OK) {
        return st;
    }

    tl_iter_source_t* src = &plan->sources[plan->source_count];
    src->kind = TL_ITER_DELTA;
    src->priority = UINT32_MAX;  /* Active is always highest priority */
    src->watermark = 0;
    src->l1 = NULL;

    tl_status_t init_st = tl_delta_iter_init_memview(&src->iter.delta, mv,
                                                     plan->t1, plan->t2,
                                                     plan->t2_unbounded,
                                                     plan->alloc);
    if (init_st != TL_OK) {
        tl_delta_iter_destroy(&src->iter.delta);
        return init_st;
    }

    /* Only add if not immediately exhausted. has_active_source is set
     * ONLY here: an immediately-exhausted active memview must not
     * disable the merge iterator's skip-ahead optimization. */
    if (!tl_delta_iter_done(&src->iter.delta)) {
        plan->source_count++;
        plan->has_active_source = true;
    } else {
        tl_delta_iter_destroy(&src->iter.delta);
    }

    return TL_OK;
}

/*===========================================================================
 * Lifecycle
 *
 * Allocation and cleanup semantics:
 * - tl_plan_build() begins with memset(0), so partial allocations on
 *   failure leave the plan in a safe NULL-pointer state.
 * - On any allocation failure, build() calls tl_plan_destroy() before
 *   returning the error; callers do not need to clean up on failure.
 * - tl_plan_destroy() tolerates NULL arrays (checked before free).
 * - On success the caller MUST call tl_plan_destroy() to release the
 *   sources and tombstone arrays.
 *===========================================================================*/

tl_status_t tl_plan_build(tl_plan_t* plan,
                           tl_snapshot_t* snapshot,
                           tl_alloc_ctx_t* alloc,
                           tl_ts_t t1, tl_ts_t t2,
                           bool t2_unbounded) {
    TL_ASSERT(plan != NULL);
    TL_ASSERT(snapshot != NULL);
    TL_ASSERT(alloc != NULL);

    memset(plan, 0, sizeof(*plan));
    plan->alloc = alloc;
    plan->t1 = t1;
    plan->t2 = t2;
    plan->t2_unbounded = t2_unbounded;
    plan->snapshot = snapshot;

    const tl_manifest_t* manifest = snapshot->manifest;
    const tl_memview_t* mv = tl_snapshot_memview(snapshot);
    tl_intervals_t tombs;
    tl_intervals_init(&tombs, alloc);
    tl_status_t st;

    /* Empty range short-circuit (unbounded ranges are never empty). */
    if (tl_range_is_empty(t1, t2, t2_unbounded)) {
        return TL_OK;
    }

    /* L1: non-overlapping, sorted by window_start, so one source walks the
     * segments the range overlaps (F-089); it opens each when it reads it.
     * L1 segments hold no tombstones (both L1 builders, tl_segment_validate). */
    if (tl_manifest_l1_count(manifest) > 0) {
        st = add_l1_source(plan, manifest);
        if (st != TL_OK) goto fail;
    }

    /* L0: segments may overlap each other; merge priority comes from
     * generation (newer flushes have higher generation). */
    for (size_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(manifest, i);

        bool overlaps = false;
        if (tl_segment_has_records(seg)) {
            overlaps |= tl_range_overlaps(seg->record_min_ts, seg->record_max_ts,
                                          t1, t2, t2_unbounded);
        }
        if (tl_segment_has_tombstones(seg)) {
            overlaps |= tl_range_overlaps(seg->tomb_min_ts, seg->tomb_max_ts,
                                          t1, t2, t2_unbounded);
        }
        if (!overlaps) {
            continue;
        }

        st = add_segment_source(plan, seg, seg->generation);
        if (st != TL_OK) goto fail;

        st = tl_tombstones_add_intervals(&tombs, tl_segment_tombstones_imm(seg),
                                         t1, t2, t2_unbounded);
        if (st != TL_OK) goto fail;
    }

    /* Memruns rank above any L0 segment by starting from one past the
     * newest L0 generation, then ordering memruns among themselves by
     * FIFO index. Loop-invariant: depends only on the manifest. */
    uint32_t memrun_base_priority = 0;
    if (tl_manifest_l0_count(manifest) > 0) {
        uint32_t newest_gen = tl_manifest_l0_get(
            manifest, tl_manifest_l0_count(manifest) - 1)->generation;
        memrun_base_priority = (newest_gen == UINT32_MAX) ? UINT32_MAX
                                                          : (newest_gen + 1);
    }

    /* Sealed memruns: held in FIFO order, so a higher index means a
     * newer memrun, which gets higher merge priority. */
    size_t sealed_len = tl_memview_sealed_len(mv);
    for (size_t i = 0; i < sealed_len; i++) {
        const tl_memrun_t* mr = tl_memview_sealed_get(mv, i);

        if (!tl_memrun_has_records(mr) && !tl_memrun_has_tombstones(mr)) {
            continue;
        }

        if (!tl_range_overlaps(tl_memrun_min_ts(mr), tl_memrun_max_ts(mr),
                               t1, t2, t2_unbounded)) {
            continue;
        }

        /* Saturating addition keeps relative ordering correct even at
         * the extreme upper end of the priority space. */
        uint32_t priority =
            (memrun_base_priority > UINT32_MAX - (uint32_t)i)
                ? UINT32_MAX
                : (memrun_base_priority + (uint32_t)i);

        st = add_memrun_source(plan, mr, priority);
        if (st != TL_OK) goto fail;

        st = tl_tombstones_add_intervals(&tombs, tl_memrun_tombs_imm(mr),
                                         t1, t2, t2_unbounded);
        if (st != TL_OK) goto fail;
    }

    /* Active memview holds the most recent writes; always max priority. */
    if (mv->has_data && tl_memview_overlaps(mv, t1, t2, t2_unbounded)) {
        size_t active_run_len = tl_memview_run_len(mv);
        size_t active_ooo_len = tl_memview_ooo_total_len(mv);

        if (active_run_len > 0 || active_ooo_len > 0) {
            st = add_active_source(plan, mv);
            if (st != TL_OK) goto fail;
        }

        st = tl_tombstones_add_intervals(&tombs, tl_memview_tombs_imm(mv),
                                         t1, t2, t2_unbounded);
        if (st != TL_OK) goto fail;
    }

    /* Clip the accumulated tombstones to the query range so the
     * filter pass never visits intervals that cannot affect output. */
    if (!tl_intervals_is_empty(&tombs)) {
        if (t2_unbounded) {
            tl_intervals_clip_lower(&tombs, t1);
        } else {
            tl_intervals_clip(&tombs, t1, t2);
        }
    }

    plan->tombstones = tl_intervals_take(&tombs, &plan->tomb_count);

    tl_intervals_destroy(&tombs);

    return TL_OK;

fail:
    tl_intervals_destroy(&tombs);
    tl_plan_destroy(plan);
    return st;
}

void tl_plan_destroy(tl_plan_t* plan) {
    if (plan == NULL) {
        return;
    }

    if (plan->sources != NULL) {
        for (size_t i = 0; i < plan->source_count; i++) {
            tl_iter_source_t* src = &plan->sources[i];
            if (src->kind == TL_ITER_DELTA) {
                tl_delta_iter_destroy(&src->iter.delta);
            }
        }
        tl__free(plan->alloc, plan->sources);
        plan->sources = NULL;
    }
    plan->source_count = 0;
    plan->source_capacity = 0;
    plan->has_active_source = false;

    if (plan->tombstones != NULL) {
        tl__free(plan->alloc, plan->tombstones);
        plan->tombstones = NULL;
    }
    plan->tomb_count = 0;
}
