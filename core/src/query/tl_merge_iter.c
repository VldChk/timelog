#include "tl_merge_iter.h"
#include <string.h>

/*===========================================================================
 * Internal Helpers
 *===========================================================================*/

/* When > 0, source_next() decrements this counter and returns
 * TL_EINTERNAL instead of advancing, used to exercise error
 * propagation through the merge. Test-only. */
#ifdef TL_TEST_HOOKS
volatile int tl_test_kmerge_force_error_count = 0;
#endif

/* MSVC C4702: LTCG proves the defensive enum fallbacks below are
 * unreachable. They are kept for safety against future enum additions. */
#ifdef _MSC_VER
#pragma warning(push)
#pragma warning(disable: 4702)
#endif

/** Advance a source iterator and get the next record. */
static tl_status_t source_next(tl_iter_source_t* src, tl_record_t* out,
                               tl_seq_t* out_watermark) {
#ifdef TL_TEST_HOOKS
    if (tl_test_kmerge_force_error_count > 0) {
        tl_test_kmerge_force_error_count--;
        return TL_EINTERNAL;
    }
#endif
    if (src->kind == TL_ITER_SEGMENT) {
        tl_segment_iter_t* si = &src->iter.segment;
        tl_status_t st = tl_segment_iter_next(si, out);
        /* The L1 source goes on with its next segment (F-089). */
        if (st == TL_EOF && src->l1 != NULL &&
            tl_iter_source_l1_open(src, src->l1_next, si->t1, si->t2, si->t2_unbounded)) {
            st = tl_segment_iter_next(si, out);
        }
        if (st == TL_OK && out_watermark != NULL) {
            *out_watermark = src->watermark;
        }
        return st;
    }
    if (src->kind == TL_ITER_DELTA) {
        return tl_delta_iter_next(&src->iter.delta, out, out_watermark);
    }
    /* Should never reach here - all enum values handled above */
    TL_ASSERT(false && "Invalid source kind");
    return TL_EINVAL;
}

/** Check if a source is done. */
static bool source_done(const tl_iter_source_t* src) {
    if (src->kind == TL_ITER_SEGMENT) {
        return tl_segment_iter_done(&src->iter.segment);
    }
    if (src->kind == TL_ITER_DELTA) {
        return tl_delta_iter_done(&src->iter.delta);
    }
    /* Should never reach here - all enum values handled above */
    TL_ASSERT(false && "Invalid source kind");
    return true;
}

/** Seek a source to target timestamp (forward-only). */
static tl_status_t source_seek(tl_iter_source_t* src, tl_ts_t target) {
    if (src->kind == TL_ITER_SEGMENT) {
        tl_segment_iter_t* si = &src->iter.segment;
        tl_segment_iter_seek(si, target);
        /* Past its segment the L1 source binary-searches for the first one
         * that reaches target, never one before its next (F-089). Afterwards
         * it is done only when L1 holds nothing more in the range, so
         * source_done stays exact. A seek target lies past the range start. */
        if (src->l1 != NULL && tl_segment_iter_done(si)) {
            size_t i = tl_manifest_l1_find_first_overlap(src->l1, target);
            (void)tl_iter_source_l1_open(src, TL_MAX(i, src->l1_next),
                                         target, si->t2, si->t2_unbounded);
        }
        return TL_OK;
    }
    if (src->kind == TL_ITER_DELTA) {
        return tl_delta_iter_seek(&src->iter.delta, target);
    }
    /* Should never reach here - all enum values handled above */
    TL_ASSERT(false && "Invalid source kind");
    return TL_EINVAL;
}

#ifdef _MSC_VER
#pragma warning(pop)
#endif

/** Prime a source with next() and push initial entry onto heap. */
static tl_status_t push_initial_entry(tl_heap_t* h,
                                       tl_iter_source_t* src) {
    if (source_done(src)) {
        return TL_OK;
    }

    tl_record_t rec;
    tl_seq_t watermark = 0;
    tl_status_t st = source_next(src, &rec, &watermark);

    if (st == TL_EOF) {
        return TL_OK;
    }
    if (st != TL_OK) {
        return st;
    }

    tl_heap_entry_t entry = {
        .ts = rec.ts,
        .tie_break_key = src->priority,
        .handle = rec.handle,
        .watermark = watermark,
        .iter = src
    };

    return tl_heap_push(h, &entry);
}

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

tl_status_t tl_kmerge_iter_init(tl_kmerge_iter_t* it,
                                 tl_plan_t* plan,
                                 tl_alloc_ctx_t* alloc) {
    TL_ASSERT(it != NULL);
    TL_ASSERT(plan != NULL);
    TL_ASSERT(alloc != NULL);

    memset(it, 0, sizeof(*it));
    it->plan = plan;
    it->error = TL_OK;

    tl_heap_init(&it->heap, alloc);

    /* Handle empty plan */
    if (plan->source_count == 0) {
        it->done = true;
        return TL_OK;
    }

    /* Compute skip-ahead metadata. The plan records whether the active
     * memview was added as a source (per-record watermarks); its
     * source-level watermark is set to 0 at plan build, so folding it
     * unconditionally cannot raise the max. The L1 source's watermark
     * follows its segment, so it stays out of the max: a skip asks
     * tl_kmerge_iter_l1_stop about the segments it would pass (F-233). */
    it->max_watermark = 0;
    it->has_variable_watermark = plan->has_active_source;
    it->l1_src = NULL;
    for (size_t i = 0; i < plan->source_count; i++) {
        const tl_iter_source_t* src = tl_plan_source(plan, i);
        if (src->l1 != NULL) {
            it->l1_src = src;
        } else if (src->watermark > it->max_watermark) {
            it->max_watermark = src->watermark;
        }
    }

    /* Reserve heap capacity */
    tl_status_t st = tl_heap_reserve(&it->heap, plan->source_count);
    if (st != TL_OK) {
        return st;
    }

    /* Prime each source and push initial entries */
    for (size_t i = 0; i < plan->source_count; i++) {
        tl_iter_source_t* src = tl_plan_source(plan, i);
        st = push_initial_entry(&it->heap, src);
        if (st != TL_OK) {
            tl_heap_destroy(&it->heap);
            return st;
        }
    }

    /* Check if all sources were empty */
    if (tl_heap_is_empty(&it->heap)) {
        it->done = true;
    }

    return TL_OK;
}

void tl_kmerge_iter_destroy(tl_kmerge_iter_t* it) {
    if (it == NULL) {
        return;
    }

    tl_heap_destroy(&it->heap);
    it->plan = NULL;
    it->done = true;
    it->error = TL_OK;
    it->max_watermark = 0;
    it->has_variable_watermark = false;
    it->l1_src = NULL;
}

/*===========================================================================
 * Iteration
 *===========================================================================*/

tl_status_t tl_kmerge_iter_next(tl_kmerge_iter_t* it, tl_record_t* out,
                                 tl_seq_t* out_watermark) {
    TL_ASSERT(it != NULL);
    TL_ASSERT(out != NULL);

    if (it->error != TL_OK) {
        return it->error;
    }
    if (it->done) {
        return TL_EOF;
    }

    /* Peek + replace_top: a pop/push pair would risk losing a record
     * if push failed after we had already dropped the heap entry. */
    const tl_heap_entry_t* peek = tl_heap_peek(&it->heap);
    if (peek == NULL) {
        it->done = true;
        return TL_EOF;
    }

    out->ts = peek->ts;
    out->handle = peek->handle;
    if (out_watermark != NULL) {
        *out_watermark = peek->watermark;
    }

    tl_iter_source_t* src = (tl_iter_source_t*)peek->iter;

    tl_record_t next_rec;
    tl_seq_t next_watermark = 0;
    tl_status_t st = source_next(src, &next_rec, &next_watermark);

    if (st == TL_OK) {
        /* The tie key is the source's priority after the read: the L1
         * source's follows the segment it reads (F-089). */
        tl_heap_entry_t new_entry = {
            .ts = next_rec.ts,
            .tie_break_key = src->priority,
            .handle = next_rec.handle,
            .watermark = next_watermark,
            .iter = src
        };
        tl_heap_replace_top(&it->heap, &new_entry);
    } else if (st == TL_EOF) {
        tl_heap_entry_t discard;
        (void)tl_heap_pop(&it->heap, &discard);
    } else {
        it->error = st;
        it->done = true;
        tl_heap_clear(&it->heap);
        return st;
    }

    if (tl_heap_is_empty(&it->heap)) {
        it->done = true;
    }

    return TL_OK;
}

bool tl_kmerge_iter_l1_stop(const tl_kmerge_iter_t* it, tl_seq_t tomb_seq,
                            tl_ts_t ts, bool bounded, tl_ts_t* target) {
    const tl_iter_source_t* src = it->l1_src;
    if (src == NULL || tomb_seq > src->l1->l1_max_applied_seq) {
        return false;   /* every L1 segment is older than the delete */
    }
    const tl_plan_t* plan = it->plan;
    for (size_t i = src->l1_next - 1; i < tl_manifest_l1_count(src->l1); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(src->l1, i);
        if ((bounded && seg->min_ts >= *target) ||
            (!plan->t2_unbounded && seg->min_ts >= plan->t2)) {
            return false;   /* L1 is sorted: the rest starts past the skip */
        }
        if (tl_segment_applied_seq(seg) >= tomb_seq) {
            *target = TL_MAX(seg->min_ts, ts);
            return true;
        }
    }
    return false;
}

/*===========================================================================
 * Seek
 *===========================================================================*/

void tl_kmerge_iter_seek(tl_kmerge_iter_t* it, tl_ts_t target) {
    TL_ASSERT(it != NULL);
    TL_ASSERT(it->plan != NULL);

    if (it->error != TL_OK) {
        return;
    }
    if (it->done) {
        return;
    }

    /* Forward-only: no-op if target is at or before current min. */
    const tl_ts_t* current_min = tl_kmerge_iter_peek_ts(it);
    if (current_min != NULL && target <= *current_min) {
        return;
    }

    /* Pop entries with ts < target, re-seek their sources, push the
     * replacements. Entries with ts >= target stay in place: source
     * iterators are forward-only and cannot re-yield a record they've
     * already returned. The min-heap property lets us stop the scan
     * once peek()->ts >= target. */
    while (!tl_heap_is_empty(&it->heap)) {
        const tl_heap_entry_t* min = tl_heap_peek(&it->heap);
        if (min->ts >= target) {
            break;
        }

        tl_heap_entry_t popped;
        (void)tl_heap_pop(&it->heap, &popped);

        tl_iter_source_t* src = (tl_iter_source_t*)popped.iter;

        tl_status_t seek_st = source_seek(src, target);
        if (seek_st != TL_OK) {
            it->error = seek_st;
            it->done = true;
            tl_heap_clear(&it->heap);
            return;
        }

        if (source_done(src)) {
            continue;
        }

        tl_record_t rec;
        tl_seq_t watermark = 0;
        tl_status_t st = source_next(src, &rec, &watermark);

        if (st == TL_EOF) {
            continue;
        }

        if (st != TL_OK) {
            it->error = st;
            it->done = true;
            tl_heap_clear(&it->heap);
            return;
        }

        tl_heap_entry_t entry = {
            .ts = rec.ts,
            .tie_break_key = src->priority,
            .handle = rec.handle,
            .watermark = watermark,
            .iter = src
        };

        tl_status_t push_st = tl_heap_push(&it->heap, &entry);
        if (push_st != TL_OK) {
            it->error = push_st;
            it->done = true;
            tl_heap_clear(&it->heap);
            return;
        }
    }

    if (tl_heap_is_empty(&it->heap)) {
        it->done = true;
    }
}
