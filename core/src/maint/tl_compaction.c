#include "tl_compaction.h"
#include "tl_adaptive.h"
#include "../internal/tl_timelog_internal.h"
#include "../internal/tl_locks.h"
#include "../internal/tl_seqlock.h"
#include "../internal/tl_heap.h"
#include "../internal/tl_tombstone_utils.h"
#include "../query/tl_segment_iter.h"
#include "../query/tl_snapshot.h"
#include "../storage/tl_window.h"
#include <string.h>

/*===========================================================================
 * Test Hooks (Debug/Test Builds Only)
 *
 * TL_TEST_HOOKS enables deterministic failpoints for testing error paths.
 * Defined only for test builds via CMake compile definitions.
 *===========================================================================*/

#ifdef TL_TEST_HOOKS
/* When > 0, tl_compact_publish() decrements this counter and returns
 * TL_EBUSY instead of publishing: a failed compaction step for the tests of
 * the worker's backoff and of tl_maint_step's pending request (a publish no
 * longer loses to a flush, CP5-A-1).
 *
 * volatile: keeps the compiler from caching the value across publish
 * call boundaries even though tests are single-threaded. Modify only
 * from single-threaded test code. */
volatile int tl_test_force_ebusy_count = 0;

/* When set, tl_compact_publish() calls it between its manifest build and the
 * compare under writer_mu, the window a concurrent flush can land in (F-044,
 * CP5-A-1). Set and cleared while no other thread publishes. */
void (*tl_test_publish_hook)(tl_timelog_t* tl) = NULL;

/* flushes_total when tl_compact_publish() last asked for flush_mu: the hook
 * above counts the flushes published since (F-214). Written and read on the
 * publishing thread only. */
uint64_t tl_test_publish_flushes0 = 0;

/* When nonzero, compaction shares no page of an L1 input with its output and
 * rewrites each window whole, as 1.4.0 did: a test compares the two (F-103).
 * Set and cleared while no compaction runs. */
volatile int tl_test_no_page_sharing = 0;
#endif

/*===========================================================================
 * Context Lifecycle
 *===========================================================================*/

void tl_compact_ctx_init(tl_compact_ctx_t* ctx,
                          tl_timelog_t* tl,
                          tl_alloc_ctx_t* alloc,
                          tl_ts_t window_size) {
    TL_ASSERT(ctx != NULL);
    TL_ASSERT(tl != NULL);
    TL_ASSERT(alloc != NULL);

    memset(ctx, 0, sizeof(*ctx));
    ctx->tl = tl;
    ctx->alloc = alloc;

    /* Copy config values */
    tl_grid_init(&ctx->grid, window_size, tl->config.window_origin);
    ctx->target_page_bytes = tl->config.target_page_bytes;

    /* Copy callback if configured (matches tl_config_t field names) */
    ctx->on_drop_handle = tl->config.on_drop_handle;
    ctx->on_drop_ctx = tl->config.on_drop_ctx;

    tl_intervals_init(&ctx->tombs, alloc);
    tl_intervals_init(&ctx->tombs_clipped, alloc);
}

void tl_compact_ctx_destroy(tl_compact_ctx_t* ctx) {
    if (ctx == NULL) return;

    /* Release pinned input segments */
    for (size_t i = 0; i < ctx->input_l0_len; i++) {
        if (ctx->input_l0[i] != NULL) {
            tl_segment_release(ctx->input_l0[i]);
        }
    }
    tl__free(ctx->alloc, (void*)ctx->input_l0);
    ctx->input_l0 = NULL;
    ctx->input_l0_len = 0;

    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        if (ctx->input_l1[i] != NULL) {
            tl_segment_release(ctx->input_l1[i]);
        }
    }
    tl__free(ctx->alloc, (void*)ctx->input_l1);
    ctx->input_l1 = NULL;
    ctx->input_l1_len = 0;

    /* Release pinned base manifest */
    if (ctx->base_manifest != NULL) {
        tl_manifest_release(ctx->base_manifest);
        ctx->base_manifest = NULL;
    }

    /* Release pinned snapshot */
    if (ctx->snapshot != NULL) {
        tl_snapshot_release_internal(ctx->snapshot);
        ctx->snapshot = NULL;
    }

    /* Destroy tombstone sets */
    tl_intervals_destroy(&ctx->tombs);
    tl_intervals_destroy(&ctx->tombs_clipped);

    /* Release unpublished output L1 segments */
    for (size_t i = 0; i < ctx->output_l1_len; i++) {
        if (ctx->output_l1[i] != NULL) {
            tl_segment_release(ctx->output_l1[i]);
        }
    }
    tl__free(ctx->alloc, (void*)ctx->output_l1);
    ctx->output_l1 = NULL;
    ctx->output_l1_len = 0;
    ctx->output_l1_cap = 0;

    /* Release residual tombstone segment if not published */
    if (ctx->residual_tomb != NULL) {
        tl_segment_release(ctx->residual_tomb);
        ctx->residual_tomb = NULL;
    }

    /* Free deferred drop records (fired only if the publish succeeded) */
    if (ctx->dropped_records != NULL) {
        tl__free(ctx->alloc, ctx->dropped_records);
        ctx->dropped_records = NULL;
    }
    ctx->dropped_len = 0;
    ctx->dropped_cap = 0;
}

/*===========================================================================
 * Debug Validation (Debug/Test Builds Only)
 *===========================================================================*/

#ifndef NDEBUG
/**
 * Assert that L0 segments are ordered by ascending generation, modulo 2^32
 * (the counter wraps; see tl_manifest_validate, F-197).
 *
 * The manifest builder places each L0 addition by generation (F-044), and
 * merge tie-breaking relies on this ordering to choose the newer record on
 * timestamp ties.
 */
static void tl__validate_l0_generation_order(const tl_manifest_t* m) {
    uint32_t n = tl_manifest_l0_count(m);
    if (n <= 1) {
        return;
    }

    uint32_t prev_gen = tl_manifest_l0_get(m, 0)->generation;
    for (uint32_t i = 1; i < n; i++) {
        uint32_t gen = tl_manifest_l0_get(m, i)->generation;
        uint32_t step = gen - prev_gen;
        TL_ASSERT(step != 0 && step <= UINT32_MAX / 2 &&
                  "L0 must be ordered by generation");
        prev_gen = gen;
    }
}

/**
 * Assert the L1 non-overlap invariant: L1 segments partition the time
 * domain by window and no two L1 windows intersect.
 *
 * The manifest builder keeps L1 sorted by window_start, so an O(n)
 * adjacent-pair scan is sufficient: an overlap exists iff
 * prev.window_end > curr.window_start.
 */
static void tl__validate_l1_non_overlap(const tl_manifest_t* m) {
    uint32_t n = tl_manifest_l1_count(m);
    if (n <= 1) {
        return;
    }

    for (uint32_t i = 1; i < n; i++) {
        const tl_segment_t* prev = tl_manifest_l1_get(m, i - 1);
        const tl_segment_t* curr = tl_manifest_l1_get(m, i);

        /* An unbounded window can only ever be the last L1 segment. */
        TL_ASSERT(!prev->window_end_unbounded && "Unbounded L1 window must be last");

        TL_ASSERT(prev->window_end <= curr->window_start && "L1 overlap detected");
    }
}
#endif /* NDEBUG */

/*===========================================================================
 * Delete Debt Computation (Internal)
 *===========================================================================*/

/** Compute max delete debt ratio across the windows of grid g. */
static double tl__compute_delete_debt(const tl_timelog_t* tl,
                                       const tl_manifest_t* m,
                                       const tl_grid_t* g) {
    tl_intervals_t tombs;
    tl_intervals_init(&tombs, (tl_alloc_ctx_t*)&tl->alloc);

    for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(m, i);
        if (tl_segment_has_tombstones(seg)) {
            tl_intervals_imm_t seg_tombs = tl_segment_tombstones_imm(seg);
            tl_status_t union_st = tl_tombstones_add_intervals(&tombs, seg_tombs,
                                                               TL_TS_MIN, 0, true);
            if (union_st != TL_OK) {
                tl_intervals_destroy(&tombs);
                return 1.0;
            }
        }
    }

    if (tl_intervals_is_empty(&tombs)) {
        tl_intervals_destroy(&tombs);
        return 0.0;
    }

    double max_ratio = 0.0;

    /* Short-circuit on an unbounded tombstone [t, +inf): it implicates
     * every future window, and an honest scan would walk to TL_TS_MAX.
     * Returning maximum debt forces compaction immediately. */
    const tl_interval_t* last_tomb = tl_intervals_get(&tombs, tl_intervals_len(&tombs) - 1);
    if (last_tomb->end_unbounded) {
        tl_intervals_destroy(&tombs);
        return 1.0;
    }

    /* tomb_max = end - 1: half-open [start, end) covers up to end-1 */
    tl_ts_t tomb_min = tl_intervals_get(&tombs, 0)->start;
    tl_ts_t tomb_max = (last_tomb->end > TL_TS_MIN) ? (last_tomb->end - 1) : TL_TS_MIN;

    /* At most TL_MAX_DEBT_WINDOWS + 1 windows, from tomb_min's to tomb_max's;
     * more, or a span past 2^64 windows, reads as high debt. */
    uint64_t n_windows = tl_grid_span(g, tomb_min, tomb_max);
    if (n_windows > (uint64_t)TL_MAX_DEBT_WINDOWS + 1) {
        tl_intervals_destroy(&tombs);
        return 1.0;
    }

    size_t tomb_len = tl_intervals_len(&tombs);
    size_t idx = 0;

    /* The n_windows windows from tomb_min's, each starting at the last one's
     * end. */
    tl_ts_t from = tomb_min;
    for (uint64_t k = 0; k < n_windows; k++) {
        tl_ts_t w_start, w_end;
        bool w_unbounded;
        tl_grid_window(g, from, &w_start, &w_end, &w_unbounded);

        /* Skip unbounded windows for delete debt (infinite debt is meaningless):
         * only the last window is unbounded */
        if (w_unbounded) {
            break;
        }
        from = w_end;

        uint64_t covered = 0;
        size_t i = idx;

        while (i < tomb_len) {
            const tl_interval_t* t = tl_intervals_get(&tombs, i);

            /* Skip intervals that end before the window */
            if (!t->end_unbounded && t->end <= w_start) {
                i++;
                continue;
            }

            /* If interval starts after window end, we're done for this window */
            if (t->start >= w_end) {
                break;
            }

            tl_ts_t overlap_start = (t->start > w_start) ? t->start : w_start;
            tl_ts_t overlap_end = t->end_unbounded ? w_end :
                                  ((t->end < w_end) ? t->end : w_end);

            if (overlap_end > overlap_start) {
                int64_t diff;
                if (tl_sub_overflow_i64(overlap_end, overlap_start, &diff)) {
                    tl_intervals_destroy(&tombs);
                    return 1.0;
                }
                covered += (uint64_t)diff;
            }

            if (!t->end_unbounded && t->end > w_end) {
                break; /* Interval continues into next window */
            }

            i++;
        }

        idx = i;

        /* The window's own length: an epoch's last window ends at the next
         * epoch's start, and the window of TL_TS_MIN starts there. */
        double ratio = (double)covered / (double)((uint64_t)w_end - (uint64_t)w_start);
        if (ratio > max_ratio) {
            max_ratio = ratio;
        }
    }

    tl_intervals_destroy(&tombs);
    return max_ratio;
}

#ifdef TL_TEST_HOOKS
double tl_test_compute_delete_debt(const tl_timelog_t* tl,
                                   const tl_manifest_t* m) {
    tl_timelog_t* tl_mut = (tl_timelog_t*)tl;
    tl_grid_t grid;
    TL_LOCK_MAINT(tl_mut);
    grid = tl_mut->grid;
    TL_UNLOCK_MAINT(tl_mut);
    return tl__compute_delete_debt(tl, m, &grid);
}

uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap) {
    TL_LOCK_MAINT(tl);
    tl_grid_t g = tl->grid;
    TL_UNLOCK_MAINT(tl);
    *origin = g.origin;
    for (uint32_t i = 0; i < g.n && i < cap; i++) {
        start[i] = g.e[i].start;
        size[i] = g.e[i].size;
    }
    return g.n;
}
#endif

/*===========================================================================
 * Trigger Logic
 *===========================================================================*/

bool tl_compact_needed(const tl_timelog_t* tl) {
    /*
     * Pin the manifest under writer_mu before reading: a concurrent
     * publish could otherwise free the manifest between our load and
     * use. This is an advisory check; the selection phase re-pins for
     * the authoritative decision.
     */
    tl_timelog_t* tl_mut = (tl_timelog_t*)tl;
    TL_LOCK_WRITER(tl_mut);

    /* Pin manifest to prevent UAF */
    tl_manifest_t* m = tl_manifest_acquire(tl_mut->manifest);

    TL_UNLOCK_WRITER(tl_mut);

    /* Now we can safely read from the pinned manifest */
    bool needed = false;
    tl_grid_t grid;

    TL_LOCK_MAINT(tl_mut);
    grid = tl_mut->grid;
    TL_UNLOCK_MAINT(tl_mut);

    if (tl_manifest_l0_count(m) >= tl->config.max_delta_segments) {
        needed = true;
        goto done;
    }

    /* Pending tombstones (F-102): every read pays for each one, so fold them
     * once the L0 segments hold TL_COMPACT_TOMBSTONE_TRIGGER, however few
     * segments that is (an idle log would otherwise keep them for good). */
    uint64_t tombs = 0;
    for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
        tombs += tl_segment_tombstones_imm(tl_manifest_l0_get(m, i)).len;
    }
    if (tombs >= TL_COMPACT_TOMBSTONE_TRIGGER) {
        needed = true;
        goto done;
    }

    if (tl->config.delete_debt_threshold > 0.0) {
        if (tl__compute_delete_debt(tl, m, &grid) >=
                tl->config.delete_debt_threshold) {
            needed = true;
            goto done;
        }
    }

done:
    tl_manifest_release(m);
    return needed;
}

/*===========================================================================
 * Selection
 *
 * tl_compact_select() pins the manifest and invokes greedy L0 selection,
 * which in turn calls the L1 helper to pull in the L1 segments the merge
 * changes.
 *===========================================================================*/

/* Mark L1 segment k for selection. */
static void tl__pick_l1(bool* pick, size_t* n_pick, size_t k) {
    if (!pick[k]) {
        pick[k] = true;
        (*n_pick)++;
    }
}

/**
 * Select the L1 segments the merge changes (F-045):
 * (a) the segment whose window holds an input record: one lookup per window
 *     an input L0 segment touches, then a seek past that window. Window
 *     containment, not record bounds (guide pitfall 6): left out, the
 *     segment would meet a second L1 output for its window;
 * (b) the segment whose records an input tombstone newer than the segment's
 *     watermark covers: the merge consumes that tombstone.
 * Any other L1 segment inside the output range is unaffected: the merge
 * emits nothing in its window, and every input tombstone over its records
 * was applied when it was built. v1.4.0 took every L1 segment inside the
 * range, which an input tombstone widens: a cutoff next to fresh appends
 * rewrote the whole retained history at every compaction.
 */
static tl_status_t tl__compact_select_l1(tl_compact_ctx_t* ctx,
                                          const tl_manifest_t* m) {
    uint32_t n_l1 = tl_manifest_l1_count(m);
    if (n_l1 == 0) {
        return TL_OK;
    }

    /* ponytail: one mark per L1 segment and one pass to collect them in
     * window order, O(n_l1); the manifest build of the publish copies every
     * L1 pointer anyway. */
    bool* pick = (bool*)tl__calloc(ctx->alloc, n_l1, sizeof(bool));
    if (pick == NULL) {
        return TL_ENOMEM;
    }
    size_t n_pick = 0;
    tl_status_t st = TL_OK;

    for (size_t i = 0; i < ctx->input_l0_len && st == TL_OK; i++) {
        const tl_segment_t* seg = ctx->input_l0[i];

        tl_segment_iter_t it;
        tl_record_t rec;
        tl_segment_iter_init(&it, seg, TL_TS_MIN, 0, true);
        while (tl_segment_iter_next(&it, &rec) == TL_OK) {
            size_t k = tl_manifest_l1_find_window(m, rec.ts);
            if (k < n_l1) {
                tl__pick_l1(pick, &n_pick, k);
            }
            tl_ts_t w_start, w_end;
            bool w_unbounded;
            tl_grid_window(&ctx->grid, rec.ts, &w_start, &w_end, &w_unbounded);
            if (w_unbounded) {
                break;
            }
            tl_segment_iter_seek(&it, w_end);
        }

        tl_intervals_imm_t tombs = tl_segment_tombstones_imm(seg);
        for (size_t t = 0; t < tombs.len; t++) {
            const tl_interval_t* iv = &tombs.data[t];
            for (size_t k = tl_manifest_l1_find_first_overlap(m, iv->start); k < n_l1; k++) {
                const tl_segment_t* l1 = tl_manifest_l1_get(m, k);
                if (!iv->end_unbounded && l1->min_ts >= iv->end) {
                    break;
                }
                if (iv->max_seq > tl_segment_applied_seq(l1)) {
                    tl__pick_l1(pick, &n_pick, k);
                }
            }
        }
    }

    if (st == TL_OK && n_pick > 0) {
        ctx->input_l1 = (tl_segment_t**)tl__mallocarray(ctx->alloc, n_pick, sizeof(tl_segment_t*));
        if (ctx->input_l1 == NULL) {
            st = TL_ENOMEM;
        }
    }
    for (uint32_t k = 0; st == TL_OK && k < n_l1; k++) {
        if (pick[k]) {
            ctx->input_l1[ctx->input_l1_len++] = tl_segment_acquire(tl_manifest_l1_get(m, k));
        }
    }
    tl__free(ctx->alloc, pick);
    return st;
}

/* Saturating size arithmetic (C17 + MSVC, so no <stdckdint.h>). The estimate
 * feeds only the greedy byte cap in selection, so clamping to SIZE_MAX on
 * overflow is exact enough: the exact saturation point is unobservable. */
static size_t tl__sat_add(size_t a, size_t b) {
    return (a > SIZE_MAX - b) ? SIZE_MAX : a + b;
}

/* uint64_t count input: record_count is uint64_t; the u64 comparison is also
 * correct for the narrower page/tombstone counts on 32-bit size_t hosts. */
static size_t tl__sat_mul_u64(uint64_t count, size_t elem_size) {
    return (count > SIZE_MAX / elem_size) ? SIZE_MAX
                                          : (size_t)count * elem_size;
}

static size_t tl__segment_estimate_bytes(const tl_segment_t* seg) {
    size_t est = tl__sat_mul_u64(seg->record_count, sizeof(tl_record_t));
    est = tl__sat_add(est, tl__sat_mul_u64(seg->page_count,
                                           sizeof(tl_page_meta_t)));
    if (seg->tombstones != NULL) {
        est = tl__sat_add(est, tl__sat_mul_u64(seg->tombstones->n,
                                               sizeof(tl_interval_t)));
        est = tl__sat_add(est, sizeof(tl_tombstones_t));
    }
    return tl__sat_add(est, sizeof(tl_segment_t));
}

/**
 * Greedy L0 selection: accumulate L0 segments until an input/window/byte cap
 * is hit. Caller has already pinned manifest and incremented next_gen.
 */
static tl_status_t tl__compact_select_greedy(tl_compact_ctx_t* ctx,
                                               const tl_manifest_t* m,
                                               size_t max_inputs) {
    tl_timelog_t* tl = ctx->tl;
    uint32_t n_l0 = tl_manifest_l0_count(m);

    if (n_l0 == 0) {
        return TL_EOF;
    }

    /* Allocate L0 input array */
    size_t l0_count = (size_t)n_l0;
    if (l0_count > SIZE_MAX / sizeof(tl_segment_t*)) {
        return TL_EOVERFLOW;
    }
    ctx->input_l0 = (tl_segment_t**)tl__malloc(ctx->alloc,
                                                l0_count * sizeof(tl_segment_t*));
    if (ctx->input_l0 == NULL) {
        return TL_ENOMEM;
    }

    /* Greedy L0 selection bounded by three caps: maximum input count,
     * maximum compaction window span, and target output bytes. A value
     * of 0 for any cap means unlimited. */
    tl_ts_t min_ts = TL_TS_MAX;
    tl_ts_t max_ts = TL_TS_MIN;
    size_t est_bytes = 0;

    uint64_t max_windows = (uint64_t)tl->config.max_compaction_windows;
    size_t target_bytes = tl->config.compaction_target_bytes;

    for (uint32_t i = 0; i < n_l0; i++) {
        if (max_inputs > 0 && ctx->input_l0_len >= max_inputs) {
            break;
        }

        tl_segment_t* seg = tl_manifest_l0_get(m, i);

        /* Candidate bounds if we include this segment */
        tl_ts_t cand_min = (ctx->input_l0_len == 0) ? seg->min_ts : TL_MIN(min_ts, seg->min_ts);
        tl_ts_t cand_max = (ctx->input_l0_len == 0) ? seg->max_ts : TL_MAX(max_ts, seg->max_ts);

        /* A span past 2^64 windows saturates: over any cap, not an error
         * (F-110); the first segment is always accepted (see below). */
        bool windows_exceed = max_windows > 0 &&
                              tl_grid_span(&ctx->grid, cand_min, cand_max) > max_windows;

        size_t seg_bytes = 0;
        bool bytes_exceed = false;
        if (target_bytes > 0) {
            seg_bytes = tl__segment_estimate_bytes(seg);

            if (seg_bytes > SIZE_MAX - est_bytes) {
                bytes_exceed = true;
            } else {
                bytes_exceed = ((est_bytes + seg_bytes) > target_bytes);
            }
        }

        /* Caps apply only after at least one segment is selected: this
         * guarantees forward progress if a single segment exceeds a
         * cap on its own. */
        if (ctx->input_l0_len > 0 && (windows_exceed || bytes_exceed)) {
            break;
        }

        ctx->input_l0[ctx->input_l0_len++] = tl_segment_acquire(seg);
        min_ts = cand_min;
        max_ts = cand_max;
        if (target_bytes > 0) {
            if (seg_bytes > SIZE_MAX - est_bytes) {
                est_bytes = SIZE_MAX;
            } else {
                est_bytes += seg_bytes;
            }
        }
    }

    if (ctx->input_l0_len == 0) {
        return TL_EOF;
    }

    /* A cap stopped selection with L0 segments left over (F-155). */
    ctx->capped = (ctx->input_l0_len < (size_t)n_l0);

    ctx->output_min_ts = min_ts;
    ctx->output_max_ts = max_ts;

    /* L1 selection using shared helper */
    return tl__compact_select_l1(ctx, m);
}

/*===========================================================================
 * Selection - Entry Point
 *===========================================================================*/

tl_status_t tl_compact_select(tl_compact_ctx_t* ctx) {
    tl_timelog_t* tl = ctx->tl;
    tl_status_t st;

    tl_atomic_inc_u64(&tl->compaction_select_calls);

    /* Snapshot pins a consistent tombstone view and op_seq watermark. */
    st = tl_snapshot_acquire_internal(tl, &tl->alloc, &ctx->snapshot);
    if (st != TL_OK) {
        return st;
    }

    ctx->applied_seq = tl_snapshot_seq(ctx->snapshot);
    ctx->base_manifest = tl_manifest_acquire(ctx->snapshot->manifest);

    /* next_gen is protected by writer_mu per lock hierarchy. */
    TL_LOCK_WRITER(tl);
    ctx->generation = tl->next_gen++;
    TL_UNLOCK_WRITER(tl);

    const tl_manifest_t* m = ctx->base_manifest;
    uint32_t n_l0 = tl_manifest_l0_count(m);

    /* Nothing to compact. base_manifest stays pinned; the caller's
     * tl_compact_ctx_destroy() releases it regardless of return path. */
    if (n_l0 == 0) {
        tl_atomic_inc_u64(&tl->compaction_select_no_work);
        return TL_EOF;
    }

    size_t max_inputs = (size_t)tl->config.max_compaction_inputs;
    st = tl__compact_select_greedy(ctx, m, max_inputs);
    if (st == TL_OK) {
        tl_atomic_fetch_add_u64(&tl->compaction_select_l0_inputs,
                                (uint64_t)ctx->input_l0_len, TL_MO_RELAXED);
        tl_atomic_fetch_add_u64(&tl->compaction_select_l1_inputs,
                                (uint64_t)ctx->input_l1_len, TL_MO_RELAXED);
    }
    return st;
}

/*===========================================================================
 * Merge Helpers
 *===========================================================================*/

/**
 * Grow a dynamic array to satisfy required element capacity.
 *
 * Uses shared growth policy helpers and optionally zeroes the newly exposed tail.
 */
static tl_status_t tl__grow_array(tl_alloc_ctx_t* alloc,
                                   void** arr,
                                   size_t* cap,
                                   size_t required,
                                   size_t elem_size,
                                   size_t min_cap,
                                   bool zero_new) {
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(arr != NULL);
    TL_ASSERT(cap != NULL);
    TL_ASSERT(elem_size > 0);
    TL_ASSERT(min_cap > 0);

    if (*cap >= required) {
        return TL_OK;
    }

    size_t old_cap = *cap;
    size_t new_cap = tl__grow_capacity(old_cap, required, min_cap);
    if (new_cap == 0 || tl__alloc_would_overflow(new_cap, elem_size)) {
        return TL_EOVERFLOW;
    }

    void* new_arr = tl__realloc(alloc, *arr, new_cap * elem_size);
    if (new_arr == NULL) {
        return TL_ENOMEM;
    }

    if (zero_new && new_cap > old_cap) {
        memset((char*)new_arr + (old_cap * elem_size), 0,
               (new_cap - old_cap) * elem_size);
    }

    *arr = new_arr;
    *cap = new_cap;
    return TL_OK;
}

/**
 * Ensure output_l1 array has capacity for at least one more segment.
 * Grows the array geometrically (2x) when needed.
 */
static tl_status_t tl__ensure_output_capacity(tl_compact_ctx_t* ctx) {
    return tl__grow_array(ctx->alloc,
                          (void**)&ctx->output_l1,
                          &ctx->output_l1_cap,
                          ctx->output_l1_len + 1,
                          sizeof(tl_segment_t*),
                          16,
                          true);
}

/**
 * Push a dropped record to the deferred drop list.
 * Grows the array geometrically (2x) when needed.
 */
static tl_status_t tl__push_dropped_record(tl_compact_ctx_t* ctx,
                                            tl_ts_t ts,
                                            tl_handle_t handle) {
    tl_status_t st = tl__grow_array(ctx->alloc,
                                    (void**)&ctx->dropped_records,
                                    &ctx->dropped_cap,
                                    ctx->dropped_len + 1,
                                    sizeof(tl_record_t),
                                    64,
                                    false);
    if (st != TL_OK) {
        return st;
    }

    /* Append record */
    ctx->dropped_records[ctx->dropped_len].ts = ts;
    ctx->dropped_records[ctx->dropped_len].handle = handle;
    ctx->dropped_len++;

    return TL_OK;
}

/**
 * The pages of each L1 input that its window's output keeps as they are
 * (F-103; D7: a prefix). keep[i] counts the pages of input_l1[i] before the
 * first one whose last record is at or after lo, the window's smallest input
 * record: every kept record is below lo, so none ties with an input record,
 * and the output is the record stream of a full rewrite. 0 when a tombstone
 * of the merge's filter set newer than the segment overlaps its records (a
 * delete rewrites the window, D19), or when the window has no input record.
 * A short page is never kept: only a segment's last page is short, so the
 * output keeps the page layout of a full rewrite (plan-b-7).
 */
static void tl__keep_pages(const tl_compact_ctx_t* ctx, size_t* keep) {
#ifdef TL_TEST_HOOKS
    if (tl_test_no_page_sharing) {
        return;
    }
#endif
    const size_t cap = tl_page_builder_compute_capacity(ctx->target_page_bytes);
    const tl_intervals_t* tombs = &ctx->tombs_clipped;
    size_t t = 0;   /* the inputs ascend by window, so the tombstones scan once */
    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        const tl_segment_t* s = ctx->input_l1[i];
        while (t < tl_intervals_len(tombs) && !tl_intervals_get(tombs, t)->end_unbounded &&
               tl_intervals_get(tombs, t)->end <= s->min_ts) {
            t++;
        }
        bool deleted = false;
        for (size_t j = t; j < tl_intervals_len(tombs) && !deleted &&
                           tl_intervals_get(tombs, j)->start <= s->max_ts; j++) {
            deleted = tl_intervals_get(tombs, j)->max_seq > s->applied_seq;
        }
        bool found = false;
        tl_ts_t lo = TL_TS_MAX;
        for (size_t k = 0; k < ctx->input_l0_len && !deleted; k++) {
            tl_segment_iter_t it;
            tl_record_t rec;
            tl_segment_iter_init(&it, ctx->input_l0[k], s->window_start, s->window_end,
                                 s->window_end_unbounded);
            if (tl_segment_iter_next(&it, &rec) == TL_OK && (!found || rec.ts < lo)) {
                lo = rec.ts;
                found = true;
            }
        }
        if (found) {
            size_t p = tl_page_catalog_find_first_ge(&s->catalog, lo);
            while (p > 0 && s->catalog.pages[p - 1].count < cap) {
                p--;
            }
            keep[i] = p;
        }
    }
}

/**
 * The merge's output for its current window (F-108): the records are cut into
 * pages as they come, so the merge holds at most one page of them, not the
 * window. pages[0, n_pages) are the window's new pages, one reference each.
 */
typedef struct {
    tl_record_t* buf;        /* records of the next page */
    size_t       buf_len;
    size_t       cap;        /* records per page */
    tl_page_t**  pages;
    size_t       n_pages;
    size_t       pages_cap;
} tl__out_t;

/* Make room for n page pointers. */
static tl_status_t tl__out_reserve(tl_compact_ctx_t* ctx, tl__out_t* out, size_t n) {
    return tl__grow_array(ctx->alloc, (void**)&out->pages, &out->pages_cap, n,
                          sizeof(tl_page_t*), 16, false);
}

/* Build a page from the buffered records. */
static tl_status_t tl__out_page(tl_compact_ctx_t* ctx, tl__out_t* out) {
    tl_status_t st = tl__out_reserve(ctx, out, out->n_pages + 1);
    if (st == TL_OK) {
        st = tl_page_build(ctx->alloc, out->buf, out->buf_len, &out->pages[out->n_pages]);
    }
    if (st == TL_OK) {
        out->n_pages++;
        out->buf_len = 0;
    }
    return st;
}

/**
 * Emit the L1 segment of one window that got records: the pages kept from the
 * window's L1 input, if any (*l1 walks the inputs, which ascend by window),
 * then the window's new pages; that input's keep becomes 0. A window that got
 * no record emits nothing, and its input, if it keeps pages, keeps its count.
 *
 * When end_unbounded is true, tl_grid_window() sets window_end to
 * TL_TS_MAX. That value is passed through to segment build unchanged:
 * every record with ts < TL_TS_MAX belongs to the window, and
 * TL_TS_MAX itself is the maximum representable timestamp.
 */
static tl_status_t tl__flush_window(tl_compact_ctx_t* ctx, tl__out_t* out,
                                     size_t* keep, size_t* l1,
                                     tl_ts_t window_start,
                                     tl_ts_t window_end,
                                     bool end_unbounded) {
    tl_status_t st = TL_OK;
    if (out->buf_len > 0) {
        st = tl__out_page(ctx, out);   /* the window's last page, short */
    }
    size_t n_new = out->n_pages;
    if (st != TL_OK || n_new == 0) {
        return st;
    }

    while (*l1 < ctx->input_l1_len && ctx->input_l1[*l1]->window_start < window_start) {
        (*l1)++;
    }
    const tl_segment_t* old = NULL;
    size_t n_kept = 0;
    if (*l1 < ctx->input_l1_len && ctx->input_l1[*l1]->window_start == window_start) {
        old = ctx->input_l1[*l1];
        n_kept = keep[*l1];
        keep[*l1] = 0;
    }

    st = tl__ensure_output_capacity(ctx);
    if (st == TL_OK) {
        st = tl__out_reserve(ctx, out, n_kept + n_new);
    }
    if (st != TL_OK) {
        return st;
    }

    /* The kept pages go first; the segment takes its own references. */
    memmove(out->pages + n_kept, out->pages, n_new * sizeof(*out->pages));
    for (size_t i = 0; i < n_kept; i++) {
        out->pages[i] = old->catalog.pages[i].page;
    }
    tl_segment_t* seg = NULL;
    st = tl_segment_build_l1_pages(ctx->alloc, out->pages, n_kept + n_new,
                                   window_start, window_end, end_unbounded,
                                   ctx->generation, ctx->applied_seq, &seg);
    for (size_t i = n_kept; i < n_kept + n_new; i++) {
        tl_page_release(out->pages[i], ctx->alloc);
    }
    out->n_pages = 0;
    if (st != TL_OK) {
        return st;
    }

    TL_ASSERT(ctx->output_l1_len < ctx->output_l1_cap);
    ctx->output_l1[ctx->output_l1_len++] = seg;
    return TL_OK;
}

/**
 * Build a tombstone-only L0 segment for tombstones that extend beyond
 * the compaction output window range.
 *
 * A tombstone is partially outside the output range when:
 * - it starts before the first output window, or
 * - it ends after the last output window, or
 * - it is unbounded (always extends past any bounded last window).
 *
 * The outside portions cannot be folded into output L1 segments (they
 * cover ranges outside this compaction's scope) and must therefore
 * survive as a fresh L0 tombstone-only segment.
 */
static tl_status_t tl__build_residual_tombstones(tl_compact_ctx_t* ctx) {
    tl_intervals_t residual;
    tl_intervals_init(&residual, ctx->alloc);

    /* Bounds of the first and last output windows. */
    tl_ts_t first_w_start, first_w_end;
    bool first_w_unbounded;
    tl_grid_window(&ctx->grid, ctx->output_min_ts, &first_w_start, &first_w_end, &first_w_unbounded);

    tl_ts_t last_w_start, last_w_end;
    bool last_w_unbounded;
    tl_grid_window(&ctx->grid, ctx->output_max_ts, &last_w_start, &last_w_end, &last_w_unbounded);

    for (size_t i = 0; i < tl_intervals_len(&ctx->tombs); i++) {
        const tl_interval_t* t = tl_intervals_get(&ctx->tombs, i);

        /* Portion strictly before the first output window. */
        if (t->start < first_w_start) {
            tl_ts_t res_end = TL_MIN(t->end_unbounded ? first_w_start : t->end, first_w_start);
            if (t->start < res_end) {
                tl_status_t st = tl_intervals_insert(&residual, t->start, res_end,
                                                     t->max_seq);
                if (st != TL_OK) {
                    tl_intervals_destroy(&residual);
                    return st;
                }
            }
        }

        /* Portion past the last output window (only meaningful when the
         * last window is bounded). */
        if (!last_w_unbounded) {
            if (t->end_unbounded) {
                /* Use max(t->start, last_w_end) so an unbounded
                 * tombstone whose start lies past last_w_end is not
                 * widened to begin at last_w_end. Widening would
                 * silently delete records in [last_w_end, t->start)
                 * that the original tombstone never covered. */
                tl_ts_t res_start = TL_MAX(t->start, last_w_end);
                tl_status_t st = tl_intervals_insert_unbounded(&residual, res_start,
                                                               t->max_seq);
                if (st != TL_OK) {
                    tl_intervals_destroy(&residual);
                    return st;
                }
            } else if (t->end > last_w_end) {
                tl_ts_t res_start = TL_MAX(t->start, last_w_end);
                if (res_start < t->end) {
                    tl_status_t st = tl_intervals_insert(&residual, res_start, t->end,
                                                         t->max_seq);
                    if (st != TL_OK) {
                        tl_intervals_destroy(&residual);
                        return st;
                    }
                }
            }
        }
    }

    if (!tl_intervals_is_empty(&residual)) {
        size_t tomb_len;
        tl_interval_t* tomb_data = tl_intervals_take(&residual, &tomb_len);

        tl_segment_t* seg = NULL;
        tl_status_t st = tl_segment_build_l0(
            ctx->alloc,
            NULL, 0,           /* No records */
            tomb_data, tomb_len,
            ctx->target_page_bytes,
            ctx->generation,
            ctx->applied_seq,
            &seg
        );

        tl__free(ctx->alloc, tomb_data);

        if (st != TL_OK) {
            tl_intervals_destroy(&residual);
            return st;
        }

        ctx->residual_tomb = seg;
    }

    tl_intervals_destroy(&residual);
    return TL_OK;
}

/*===========================================================================
 * Merge
 *===========================================================================*/

tl_status_t tl_compact_merge(tl_compact_ctx_t* ctx) {
    tl_status_t st;
    if (ctx->applied_seq == 0) {
        return TL_EINVAL;
    }

    /* Build the "input tombstone" set used for residual computation:
     * the union of tombstones from selected input segments only,
     * unclipped. clear(), not init(): ctx_init() already initialised it. */
    tl_intervals_clear(&ctx->tombs);

    for (size_t i = 0; i < ctx->input_l0_len; i++) {
        const tl_segment_t* seg = ctx->input_l0[i];
        if (tl_segment_has_tombstones(seg)) {
            tl_intervals_imm_t seg_tombs = tl_segment_tombstones_imm(seg);
            st = tl_tombstones_add_intervals(&ctx->tombs, seg_tombs,
                                             TL_TS_MIN, 0, true);
            if (st != TL_OK) return st;
        }
    }

    /* L1 inputs should be tombstone-free by invariant, but collect
     * defensively to remain correct if that ever changes. */
    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        const tl_segment_t* seg = ctx->input_l1[i];
        if (tl_segment_has_tombstones(seg)) {
            tl_intervals_imm_t seg_tombs = tl_segment_tombstones_imm(seg);
            st = tl_tombstones_add_intervals(&ctx->tombs, seg_tombs,
                                             TL_TS_MIN, 0, true);
            if (st != TL_OK) return st;
        }
    }
    for (size_t i = 0; i < tl_intervals_len(&ctx->tombs); i++) {
        if (tl_intervals_get(&ctx->tombs, i)->max_seq > ctx->applied_seq) {
            return TL_EINVAL;
        }
    }

    /* Build the "filter tombstone" set: tombstones from the snapshot
     * (the global view, including ones that don't live in the input
     * segments), clipped to the output window range. Filtering must use
     * the snapshot set so a delete issued outside the input scope still
     * suppresses records during merge. */
    tl_intervals_clear(&ctx->tombs_clipped);

    tl_ts_t first_start, first_end;
    bool first_unbounded;
    tl_grid_window(&ctx->grid, ctx->output_min_ts, &first_start, &first_end, &first_unbounded);

    tl_ts_t last_start, last_end;
    bool last_unbounded;
    tl_grid_window(&ctx->grid, ctx->output_max_ts, &last_start, &last_end, &last_unbounded);

    st = tl_snapshot_collect_tombstones(ctx->snapshot, &ctx->tombs_clipped,
                                        first_start,
                                        last_unbounded ? 0 : last_end,
                                        last_unbounded);
    if (st != TL_OK) {
        return st;
    }

    if (!tl_intervals_is_empty(&ctx->tombs_clipped)) {
        if (!last_unbounded) {
            tl_intervals_clip(&ctx->tombs_clipped, first_start, last_end);
        } else {
            tl_intervals_clip_lower(&ctx->tombs_clipped, first_start);
        }
    }
    for (size_t i = 0; i < tl_intervals_len(&ctx->tombs_clipped); i++) {
        if (tl_intervals_get(&ctx->tombs_clipped, i)->max_seq > ctx->applied_seq) {
            return TL_EINVAL;
        }
    }

    /* Build segment iterators for K-way merge (direct, not via
     * tl_kmerge_iter_t which is tied to the query plan). */
    size_t total_inputs = ctx->input_l0_len + ctx->input_l1_len;

    /* tie_break_key is uint32_t. */
    if (total_inputs > UINT32_MAX) {
        return TL_EOVERFLOW;
    }

    /* The window's output pages (F-108) and the pages each L1 input keeps
     * (F-103). The page buffer holds no more records than the inputs do. */
    tl__out_t out = {0};
    out.cap = tl_page_builder_compute_capacity(ctx->target_page_bytes);
    uint64_t n_in = 1;
    for (size_t i = 0; i < ctx->input_l0_len; i++) {
        n_in += ctx->input_l0[i]->record_count;
    }
    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        n_in += ctx->input_l1[i]->record_count;
    }
    out.buf = (tl_record_t*)tl__mallocarray(ctx->alloc, (size_t)TL_MIN((uint64_t)out.cap, n_in),
                                            sizeof(tl_record_t));
    size_t* keep = (size_t*)tl__calloc(ctx->alloc, ctx->input_l1_len + 1, sizeof(size_t));
    size_t l1 = 0;   /* the L1 input of the next window flushed */
    tl_heap_t heap;
    tl_heap_init(&heap, ctx->alloc);
    tl_segment_iter_t* iters = tl__calloc(ctx->alloc, total_inputs,
                                           sizeof(tl_segment_iter_t));
    if (iters == NULL || keep == NULL || out.buf == NULL) {
        st = TL_ENOMEM;
        goto cleanup;
    }
    tl__keep_pages(ctx, keep);

    /* Iterate every record of each input but the pages an L1 input keeps. */
    size_t iter_idx = 0;
    for (size_t i = 0; i < ctx->input_l0_len; i++) {
        tl_segment_iter_init(&iters[iter_idx], ctx->input_l0[i],
                              TL_TS_MIN, 0, true);  /* [TL_TS_MIN, +inf) */
        iter_idx++;
    }
    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        tl_segment_iter_init_pages(&iters[iter_idx], ctx->input_l1[i], keep[i]);
        iter_idx++;
    }

    /* Build heap for K-way merge */
    st = tl_heap_reserve(&heap, total_inputs);
    if (st != TL_OK) {
        goto cleanup;
    }

    /* Prime heap with first record from each iterator. The per-source
     * watermark is just the segment's applied_seq (trivial inline); heap
     * refills below reuse min_entry.watermark, so no side array is needed. */
    for (size_t i = 0; i < total_inputs; i++) {
        tl_record_t rec;
        if (tl_segment_iter_next(&iters[i], &rec) == TL_OK) {
            tl_heap_entry_t entry = {
                .ts = rec.ts,
                .handle = rec.handle,
                .tie_break_key = (uint32_t)i,
                .watermark = tl_segment_applied_seq(iters[i].seg),
                .iter = &iters[i]
            };
            st = tl_heap_push(&heap, &entry);
            if (st != TL_OK) {
                goto cleanup;
            }
        }
    }

    /* K-way merge with tombstone filtering and window partitioning.
     * Filter against the clipped tombstone set (the global view), not
     * the input-only set. */
    tl_intervals_cursor_t tomb_cursor;
    tl_intervals_cursor_init(&tomb_cursor, tl_intervals_as_imm(&ctx->tombs_clipped));

    tl_ts_t current_window_start, current_window_end;
    bool current_end_unbounded;
    tl_grid_window(&ctx->grid, ctx->output_min_ts,
                   &current_window_start, &current_window_end, &current_end_unbounded);

    /* Process merged stream */
    while (!tl_heap_is_empty(&heap)) {
        tl_heap_entry_t min_entry;
        st = tl_heap_pop(&heap, &min_entry);
        if (st != TL_OK) {
            goto cleanup;
        }

        /* Refill heap from the source that produced this record */
        tl_segment_iter_t* source_iter = (tl_segment_iter_t*)min_entry.iter;
        tl_record_t next_rec;
        if (tl_segment_iter_next(source_iter, &next_rec) == TL_OK) {
            tl_heap_entry_t refill = {
                .ts = next_rec.ts,
                .handle = next_rec.handle,
                .tie_break_key = min_entry.tie_break_key,
                .watermark = min_entry.watermark,
                .iter = min_entry.iter
            };
            st = tl_heap_push(&heap, &refill);
            if (st != TL_OK) {
                goto cleanup;
            }
        }

        /* A record is deleted when the strongest tombstone covering its
         * timestamp was applied AFTER the record was written. The
         * watermark is the applied-seq the iterator carries with the
         * record; the tombstone cursor returns the maximum max_seq at
         * this timestamp. */
        tl_seq_t tomb_seq = 0;
        if (ctx->tombs_clipped.len > 0) {
            tomb_seq = tl_intervals_cursor_max_seq(&tomb_cursor, min_entry.ts);
        }
        if (tomb_seq > min_entry.watermark) {
            /* Defer the drop callback until publish succeeds; if merge
             * or publish then fails, the record is still visible and
             * firing now would let user code free a live payload. */
            if (ctx->on_drop_handle != NULL) {
                st = tl__push_dropped_record(ctx, min_entry.ts, min_entry.handle);
                if (st != TL_OK) {
                    goto cleanup;
                }
            }
            continue;
        }

        /* Window advance: jump directly to the window containing this
         * record, emitting the current window's segment first. Skipping
         * over empty intermediate windows keeps work O(records) instead of
         * O(window span): a TL_TS_MAX record at a 1-hour default window
         * size spans trillions of windows. The window is recomputed only
         * when ts crosses out of the current window's end bound: the
         * windows tile the time line in order, so its window lies past. */
        if (!current_end_unbounded && min_entry.ts >= current_window_end) {
            st = tl__flush_window(ctx, &out, keep, &l1,
                                  current_window_start, current_window_end,
                                  current_end_unbounded);
            if (st != TL_OK) {
                goto cleanup;
            }
            tl_grid_window(&ctx->grid, min_entry.ts,
                           &current_window_start, &current_window_end, &current_end_unbounded);
        }

        out.buf[out.buf_len].ts = min_entry.ts;
        out.buf[out.buf_len].handle = min_entry.handle;
        if (++out.buf_len == out.cap) {
            st = tl__out_page(ctx, &out);
            if (st != TL_OK) {
                goto cleanup;
            }
        }
    }

    /* The trailing window. */
    st = tl__flush_window(ctx, &out, keep, &l1,
                          current_window_start, current_window_end,
                          current_end_unbounded);
    if (st != TL_OK) {
        goto cleanup;
    }

    /* An L1 input that kept every page and whose window got no record (they
     * were deleted) had no segment emitted: it stays in the manifest as it
     * is. Any other input's records were merged into its window, which was
     * then emitted (C-10: its window is a window of this grid). */
    size_t n_l1 = 0;
    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        if (keep[i] == 0) {
            ctx->input_l1[n_l1++] = ctx->input_l1[i];
        } else {
            TL_ASSERT(keep[i] == ctx->input_l1[i]->page_count);
            tl_segment_release(ctx->input_l1[i]);
        }
    }
    ctx->input_l1_len = n_l1;

    /* Tombstones that extend beyond the merged window range survive as
     * a residual L0 segment. */
    st = tl__build_residual_tombstones(ctx);
    if (st != TL_OK) {
        goto cleanup;
    }

    st = TL_OK;

cleanup:
    for (size_t i = 0; i < out.n_pages; i++) {
        tl_page_release(out.pages[i], ctx->alloc);
    }
    tl__free(ctx->alloc, (void*)out.pages);
    tl__free(ctx->alloc, out.buf);
    tl__free(ctx->alloc, keep);
    tl_heap_destroy(&heap);
    tl__free(ctx->alloc, iters);
    return st;
}

/** Build a manifest with compaction changes applied (off-lock). */
static tl_status_t tl__build_compaction_manifest(tl_compact_ctx_t* ctx,
                                                   const tl_manifest_t* base,
                                                   tl_manifest_t** out) {
    tl_status_t st;
    tl_manifest_builder_t builder;
    tl_manifest_builder_init(&builder, ctx->alloc, base);

    /* Remove input segments, add output segments */
    for (size_t i = 0; i < ctx->input_l0_len; i++) {
        st = tl_manifest_builder_remove_l0(&builder, ctx->input_l0[i]);
        if (st != TL_OK) {
            tl_manifest_builder_destroy(&builder);
            return st;
        }
    }

    for (size_t i = 0; i < ctx->input_l1_len; i++) {
        st = tl_manifest_builder_remove_l1(&builder, ctx->input_l1[i]);
        if (st != TL_OK) {
            tl_manifest_builder_destroy(&builder);
            return st;
        }
    }

    for (size_t i = 0; i < ctx->output_l1_len; i++) {
        st = tl_manifest_builder_add_l1(&builder, ctx->output_l1[i]);
        if (st != TL_OK) {
            tl_manifest_builder_destroy(&builder);
            return st;
        }
    }

    if (ctx->residual_tomb != NULL) {
        st = tl_manifest_builder_add_l0(&builder, ctx->residual_tomb);
        if (st != TL_OK) {
            tl_manifest_builder_destroy(&builder);
            return st;
        }
    }

    st = tl_manifest_builder_build(&builder, out);
    tl_manifest_builder_destroy(&builder);
    return st;
}

/*===========================================================================
 * Publication
 *===========================================================================*/

/* The publish's end: give flush_mu back and wake the flushes that let it go
 * first (F-214, flush_let_publish_first). */
static void publish_unlock_flush(tl_timelog_t* tl) {
    tl_atomic_fetch_sub_u32(&tl->publish_waiting, 1, TL_MO_SEQ_CST);
    tl_cond_broadcast(&tl->publish_done);
    TL_UNLOCK_FLUSH(tl);
}

tl_status_t tl_compact_publish(tl_compact_ctx_t* ctx) {
    tl_timelog_t* tl = ctx->tl;
    tl_status_t st;

#ifdef TL_TEST_HOOKS
    if (tl_test_force_ebusy_count > 0) {
        tl_test_force_ebusy_count--;
        return TL_EBUSY;
    }
#endif

    /* flush_mu from the build to the swap: a flush, the only other publisher,
     * waits for this publish instead of landing between its build and its
     * compare (CP5-A-1). One that published during the merge moved the
     * manifest: rebase and build again, which no flush can overtake now, so
     * the loop runs at most twice and the merge is never thrown away. A
     * flush holding flush_mu sees this publish waiting, finishes the memrun
     * it publishes and lets the publish go first (F-214): at most one flush
     * publishes between this request and the swap. */
    tl_atomic_fetch_add_u32(&tl->publish_waiting, 1, TL_MO_SEQ_CST);
#ifdef TL_TEST_HOOKS
    tl_test_publish_flushes0 = tl_atomic_load_u64(&tl->flushes_total, TL_MO_SEQ_CST);
#endif
    TL_LOCK_FLUSH(tl);
    tl_manifest_t* new_manifest = NULL;
    for (;;) {
        /* Build off writer_mu. */
        st = tl__build_compaction_manifest(ctx, ctx->base_manifest, &new_manifest);
        if (st != TL_OK) {
            publish_unlock_flush(tl);
            return st;
        }
#ifdef TL_TEST_HOOKS
        if (tl_test_publish_hook != NULL) {
            tl_test_publish_hook(tl);
        }
#endif
        /* Compare and swap under writer_mu: no allocation beyond this point. */
        TL_LOCK_WRITER(tl);
        if (tl->manifest == ctx->base_manifest) {
            break;
        }

        /* The flush added L0 segments newer than every input and whose
         * tombstones up to applied_seq the merge applied, so the merge stays
         * valid: rebase onto the live manifest (F-044). The rebuild's
         * validate_removals is the presence check: every input must still be
         * there, or TL_EINVAL (only a second, out-of-contract compactor). */
        tl_manifest_t* live = tl_manifest_acquire(tl->manifest);
        TL_UNLOCK_WRITER(tl);
        tl_manifest_release(new_manifest);
        tl_manifest_release(ctx->base_manifest);
        ctx->base_manifest = live;
        tl_atomic_inc_u64(&tl->compaction_publish_ebusy);   /* the lost compare */
        tl_atomic_inc_u64(&tl->compaction_retries);         /* and the build after it */
    }

    /* The manifest swap inside the view_seq write window, as every
     * publication does. No reader retries on it: snapshot acquisition takes
     * writer_mu, which is held here (tl_seqlock.h). */
    tl_seqlock_write_begin(&tl->view_seq);

    tl_manifest_t* old_manifest = tl->manifest;
    tl->manifest = new_manifest;

    tl_seqlock_write_end(&tl->view_seq);

#ifndef NDEBUG
    /* Pin what we published before releasing writer_mu: a concurrent
     * flush could otherwise replace and release it before validation
     * runs below. */
    tl_manifest_t* validate_m = tl_manifest_acquire(new_manifest);
#endif

    TL_UNLOCK_WRITER(tl);
    publish_unlock_flush(tl);

    tl_manifest_release(old_manifest);

#ifndef NDEBUG
    /* Validate the manifest we published, not the current tl->manifest
     * (which may have moved on already). */
    tl__validate_l1_non_overlap(validate_m);
    tl__validate_l0_generation_order(validate_m);
    tl_manifest_release(validate_m);
#endif

    /* ctx_destroy releases the ctx's refs; manifest holds its own. */
    return TL_OK;
}

/*===========================================================================
 * Main Entry Point
 *===========================================================================*/

/* The widest default window a first compaction picks: 24 x 1 hour (D6). A
 * wider window costs a rewrite of up to that many hours of records each time
 * a delete or a late record lands in it. */
#define TL_SPARSE_WINDOW_CAP 24

/* The windows of size w that the records of m's L0 segments touch, counted up
 * to stop: from each counted window, the next record past it on any segment.
 * Distinct across segments, which overlap in time. ponytail: one binary
 * search per segment and window, at most stop x L0 count of them; a heap over
 * the segments if a first compaction ever meets hundreds of them. */
static uint64_t tl__l0_windows(const tl_manifest_t* m, tl_ts_t w, tl_ts_t origin,
                                uint64_t stop) {
    uint64_t count = 0;
    tl_ts_t from = TL_TS_MIN;
    while (count < stop) {
        bool found = false;
        tl_ts_t next = TL_TS_MAX;
        for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
            tl_segment_iter_t it;
            tl_record_t rec;
            tl_segment_iter_init(&it, tl_manifest_l0_get(m, i), from, 0, true);
            if (tl_segment_iter_next(&it, &rec) == TL_OK && rec.ts <= next) {
                next = rec.ts;
                found = true;
            }
        }
        int64_t wid;
        tl_ts_t w_start, w_end;
        bool unbounded;
        if (!found || tl_window_id_for_ts(next, w, origin, &wid) != TL_OK) {
            break;
        }
        count++;
        tl_window_bounds(wid, w, origin, &w_start, &w_end, &unbounded);
        if (unbounded) {
            break;
        }
        from = w_end;
    }
    return count;
}

/**
 * The default window for the first compaction (F-104, D31): w doubled while
 * the L0 records touch more windows than they fill pages, at most
 * TL_SPARSE_WINDOW_CAP x the default. It counts the windows the records touch,
 * not their span, so one far record adds one window (F-205), and reads
 * records only: a cutoff's tombstone says nothing about density. Below a page
 * it widens, straight to the cap, only when every record (two at least) sits
 * alone in its window: a log flushed early would otherwise keep one hour for
 * good (CP5-B-2). v1.4.0 kept one hour, so one record per hour made one L1
 * segment per record.
 */
static tl_ts_t tl__sparse_window(tl_timelog_t* tl, tl_ts_t w) {
    TL_LOCK_WRITER(tl);
    tl_manifest_t* m = tl_manifest_acquire(tl->manifest);
    TL_UNLOCK_WRITER(tl);

    uint64_t n = 0;
    for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
        n += tl_manifest_l0_get(m, i)->record_count;
    }
    uint64_t pages = n / tl_page_builder_compute_capacity(tl->config.target_page_bytes);
    tl_ts_t limit = TL_SPARSE_WINDOW_CAP * tl_window_default_size(tl->config.time_unit);
    tl_ts_t origin = tl->config.window_origin;
    if (pages == 0) {
        if (n >= 2 && tl__l0_windows(m, w, origin, n) == n) {
            w = limit;
        }
    } else {
        while (w < limit && tl__l0_windows(m, w, origin, pages + 1) > pages) {
            w = (w > limit / 2) ? limit : 2 * w;
        }
    }
    tl_manifest_release(m);
    return w;
}

tl_status_t tl_compact_cut_init(tl_compact_ctx_t* ctx, tl_timelog_t* tl, tl_segment_t* old, tl_ts_t end) {
    TL_ASSERT(old != NULL && old->page_count > 0 && end > old->max_ts);
    tl_compact_ctx_init(ctx, tl, &tl->alloc, 1);
    tl_page_t** pages = (tl_page_t**)tl__mallocarray(ctx->alloc, old->page_count, sizeof *pages);
    ctx->input_l1 = (tl_segment_t**)tl__malloc(ctx->alloc, sizeof *ctx->input_l1);
    ctx->output_l1 = (tl_segment_t**)tl__malloc(ctx->alloc, sizeof *ctx->output_l1);
    if (pages == NULL || ctx->input_l1 == NULL || ctx->output_l1 == NULL) {
        tl__free(ctx->alloc, pages);
        return TL_ENOMEM;
    }
    ctx->input_l1[ctx->input_l1_len++] = tl_segment_acquire(old);
    ctx->output_l1_cap = 1;
    for (uint32_t i = 0; i < old->page_count; i++) {
        pages[i] = old->catalog.pages[i].page;
    }
    /* old's generation keeps the read path's tie order; its watermark keeps
     * a newer delete still in L0 applying to its records (CP6d 2.5). */
    tl_status_t st = tl_segment_build_l1_pages(ctx->alloc, pages, old->page_count, old->window_start, end,
                                               false, old->generation, old->applied_seq, &ctx->output_l1[0]);
    tl__free(ctx->alloc, pages);
    if (st != TL_OK) {
        return st;
    }
    ctx->output_l1_len = 1;
    TL_LOCK_WRITER(tl);
    ctx->base_manifest = tl_manifest_acquire(tl->manifest);
    TL_UNLOCK_WRITER(tl);
    return TL_OK;
}

/* The switch (F-104): g with a new epoch of windows of w in the L1 gap that
 * holds head, the median L0 record, so a few far records cannot place it.
 * lo: the last L1 segment that starts at or below head; hi: the next one.
 * The epoch covers [b, c): b past lo's last record, or TL_TS_MIN without lo;
 * c at hi's window, where g's grid resumes, or open-ended without hi. When
 * lo's window reaches past b, *cut gets lo, to be cut to end at b. False, g
 * unchanged: no gap, or the grid is full. */
static bool tl__switch_epoch(const tl_manifest_t* m, tl_ts_t head, tl_ts_t w, tl_grid_t* g,
                             tl_segment_t** cut) {
    uint32_t n_l1 = tl_manifest_l1_count(m);
    /* ponytail: a linear scan, once per estimate; a binary search on min_ts
     * if the warm-up's L1 ever holds millions of segments. */
    uint32_t j = n_l1;
    for (uint32_t i = 0; i < n_l1 && tl_manifest_l1_get(m, i)->min_ts <= head; i++) {
        j = i;
    }
    tl_segment_t* lo = (j < n_l1) ? tl_manifest_l1_get(m, j) : NULL;
    const tl_segment_t* hi = (j < n_l1) ? ((j + 1 < n_l1) ? tl_manifest_l1_get(m, j + 1) : NULL)
                                        : tl_manifest_l1_get(m, 0);
    if (lo != NULL && lo->max_ts == TL_TS_MAX) {
        return false;   /* no b past TL_TS_MAX (F-222): the grid stays */
    }
    tl_ts_t b = (lo == NULL) ? TL_TS_MIN : lo->max_ts + 1;
    tl_ts_t c = (hi == NULL) ? TL_TS_MAX : hi->window_start;
    tl_grid_t ng;
    if ((hi != NULL && b >= c) || !tl_grid_split(g, b, c, hi != NULL, w, &ng)) {
        return false;
    }
    *g = ng;
    if (lo != NULL && (lo->window_end_unbounded || lo->window_end > b)) {
        *cut = tl_segment_acquire(lo);
    }
    return true;
}

tl_status_t tl_compact_one(tl_timelog_t* tl, bool* capped) {
    TL_ASSERT(tl != NULL);
    if (capped != NULL) {
        *capped = false;
    }

    /* The window state, read once: this compactor is its only writer. */
    TL_LOCK_MAINT(tl);
    tl_ts_t original_window = tl->effective_window_size;
    tl_ts_t candidate_window = original_window;
    uint64_t basis = tl->window_basis;
    tl_grid_t grid = tl->grid;   /* the windows of this compaction */
    bool pick = false;
    bool sparse_check = false;
    if (!tl->window_grid_frozen && tl->config.adaptive.target_records > 0) {
        pick = true;   /* the warm-up of adaptive sizing (CP6d) */
    } else if (!tl->window_grid_frozen && tl->config.window_size == 0) {
        sparse_check = true;   /* the default window, before the first L1 segment */
    }
    TL_UNLOCK_MAINT(tl);

    /* The estimate: the picker's window, as one epoch while L1 is empty, or
     * as a switch when it moves more than 2x from the epoch that holds the
     * median L0 record. It commits at once, before this compaction, or after
     * its cut's publish: a cut segment's window is a window of the new grid
     * only, so the grid commits with it. Only this compactor changes L1, so
     * the estimate stays valid whatever the compaction then does. */
    bool commit = false;
    bool freeze = false;
    tl_segment_t* cut = NULL;
    if (pick) {
        const tl_adaptive_config_t* a = &tl->config.adaptive;
        uint64_t target = a->target_records ? a->target_records : TL_WINDOW_TARGET;
        uint64_t w16 = (target > UINT64_MAX / 16) ? UINT64_MAX : 16 * target;
        uint64_t warm = TL_MIN(w16, TL_MAX(TL_WINDOW_WARMUP, target));   /* W: 2^20 at the default target */
        TL_LOCK_WRITER(tl);
        tl_manifest_t* m = tl_manifest_acquire(tl->manifest);
        TL_UNLOCK_WRITER(tl);
        uint32_t n_l1 = tl_manifest_l1_count(m);
        uint64_t total = 0;
        for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
            total += tl_manifest_l0_get(m, i)->record_count;
        }
        for (uint32_t i = 0; i < n_l1; i++) {
            total += tl_manifest_l1_get(m, i)->record_count;
        }
        tl_status_t pst = TL_OK;
        /* ponytail: estimates at the first compaction, at each doubling and once at the warm-up's end */
        if (basis == 0 || total / 2 >= basis || (total >= warm && basis < warm)) {
            tl_ts_t w = 0;
            tl_ts_t head = 0;
            pst = tl_adaptive_window(m, n_l1 > 0, target, a, &tl->alloc, &w, &head);
            if (pst == TL_OK && w > 0) {
                commit = true;
                basis = total;
                freeze = total >= warm;
                if (n_l1 == 0) {
                    candidate_window = w;
                    tl_grid_init(&grid, w, tl->config.window_origin);
                } else {
                    uint64_t x = (uint64_t)w;
                    uint64_t y = (uint64_t)grid.e[tl_grid_epoch(&grid, head)].size;
                    if ((x > 2 * y || y > 2 * x) && tl__switch_epoch(m, head, w, &grid, &cut)) {
                        candidate_window = w;
                    }
                }
            }
        }
        tl_manifest_release(m);
        if (pst != TL_OK) {
            return pst;   /* no memory: nothing committed; tl_maint_step keeps the request armed, the worker backs off */
        }
    }
    if (cut != NULL) {
        /* The cut publishes alone, before this compaction. */
        tl_compact_ctx_t c;
        tl_status_t cst = tl_compact_cut_init(&c, tl, cut, cut->max_ts + 1);
        if (cst == TL_OK) {
            cst = tl_compact_publish(&c);
        }
        tl_compact_ctx_destroy(&c);
        tl_segment_release(cut);
        if (cst != TL_OK) {
            return cst;   /* nothing committed: the next compaction estimates again */
        }
    }
    if (commit) {
        TL_LOCK_MAINT(tl);
        tl->grid = grid;
        tl->effective_window_size = candidate_window;
        tl->window_basis = basis;
        if (freeze) {
            tl->window_grid_frozen = true;
        }
        TL_UNLOCK_MAINT(tl);
    }

    /* D6: the default window, widened for sparse data, commits only with the
     * freeze at the first L1 segment, after the publish below. */
    if (sparse_check) {
        candidate_window = tl__sparse_window(tl, original_window);
        tl_grid_init(&grid, candidate_window, tl->config.window_origin);
    }

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, candidate_window);
    ctx.grid = grid;

    tl_status_t st = tl_compact_select(&ctx);
    if (st == TL_OK) {
        st = tl_compact_merge(&ctx);
    }
    if (st != TL_OK) {
        tl_compact_ctx_destroy(&ctx);
        return st;
    }

    /* One publish: it rebases over a flush instead of losing to it (F-044), so
     * the merge is never thrown away. TL_EBUSY comes only from the test
     * failpoint; any failure propagates as-is. */
    st = tl_compact_publish(&ctx);
    if (st == TL_OK) {
        /* Drop callbacks fire only after publish succeeds: at this point the
         * records are truly retired from the live manifest. Firing earlier
         * would let user code free a payload that is still visible to
         * readers. */
        if (ctx.on_drop_handle != NULL) {
            for (size_t i = 0; i < ctx.dropped_len; i++) {
                ctx.on_drop_handle(ctx.on_drop_ctx,
                                   ctx.dropped_records[i].ts,
                                   ctx.dropped_records[i].handle);
            }
        }

        tl_atomic_inc_u64(&tl->compactions_total);
        if (capped != NULL) {
            *capped = ctx.capped;
        }

        /* A log that does not pick freezes its grid at its first L1
         * segment, with the window this merge used: the default widened for
         * sparse data (F-104) commits only with the freeze. */
        if (!pick && ctx.output_l1_len > 0) {
            TL_LOCK_MAINT(tl);
            tl->window_grid_frozen = true;
            tl->effective_window_size = candidate_window;
            tl->grid = grid;
            TL_UNLOCK_MAINT(tl);
        }
    }
    tl_compact_ctx_destroy(&ctx);
    return st;
}
