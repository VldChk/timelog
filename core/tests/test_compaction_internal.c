/*===========================================================================
 * test_compaction_internal.c - Compaction Internal Tests
 *
 * These tests verify internal invariants and internal API behavior for
 * the compaction subsystem: selection, merge, publication, and retry logic.
 *
 * CLASSIFICATION: Internal
 * These are IMPLEMENTATION tests, not SPEC tests.
 *
 * If these tests fail, the cause could be:
 * 1. A bug in the implementation (likely)
 * 2. An intentional internal refactor (update test accordingly)
 *
 * These tests do NOT verify public API contracts - see test_functional.c.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"

/* Internal headers - NOT public API */
#include "internal/tl_alloc.h"
#include "internal/tl_sync.h"
#include "internal/tl_timelog_internal.h"  /* For tl->alloc access */
#include "tl_compaction.h"
#include "tl_segment.h"
#include "query/tl_segment_iter.h"
#include "tl_manifest.h"
#include "tl_snapshot.h"  /* For tl_snapshot_manifest */
#include "tl_window.h"

#include <string.h>
#include <math.h>
#include <stdint.h>
#include <stdbool.h>

/*===========================================================================
 * Helper Functions
 *===========================================================================*/

/**
 * Helper to flush N times with specified base timestamp and records per flush.
 * Creates a deterministic pattern of L0 segments for testing.
 *
 * NOTE: Asserts on status to catch silent failures under backpressure/fault injection.
 */
static void compact_flush_n_times(tl_timelog_t* tl, int n, tl_ts_t base_ts, int records_per_flush) {
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < records_per_flush; j++) {
            tl_ts_t ts = base_ts + (tl_ts_t)(i * 1000) + j;
            tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
            TEST_ASSERT_STATUS(TL_OK, st);
        }
        tl_status_t st = tl_flush(tl);
        TEST_ASSERT_STATUS(TL_OK, st);
    }
}

static tl_status_t test_segment_build_l0(tl_alloc_ctx_t* alloc,
                                          const tl_record_t* records,
                                          size_t record_count,
                                          const tl_interval_t* tombstones,
                                          size_t tombstones_len,
                                          size_t target_page_bytes,
                                          uint32_t generation,
                                          tl_segment_t** out) {
    tl_seq_t applied_seq = (generation == 0) ? 1 : (tl_seq_t)generation;
    return tl_segment_build_l0(alloc, records, record_count,
                               tombstones, tombstones_len,
                               target_page_bytes, generation, applied_seq, out);
}

static tl_status_t test_segment_build_l0_with_seq(tl_alloc_ctx_t* alloc,
                                                   const tl_record_t* records,
                                                   size_t record_count,
                                                   const tl_interval_t* tombstones,
                                                   size_t tombstones_len,
                                                   size_t target_page_bytes,
                                                   uint32_t generation,
                                                   tl_seq_t applied_seq,
                                                   tl_segment_t** out) {
    return tl_segment_build_l0(alloc, records, record_count,
                               tombstones, tombstones_len,
                               target_page_bytes, generation, applied_seq, out);
}

#define tl_segment_build_l0 test_segment_build_l0

#ifdef TL_TEST_HOOKS
static double delete_debt_reference(tl_ts_t window_size,
                                    tl_ts_t origin,
                                    const tl_interval_t* tombs,
                                    size_t tombs_len) {
    if (tombs_len == 0) {
        return 0.0;
    }

    for (size_t i = 0; i < tombs_len; i++) {
        if (tombs[i].end_unbounded) {
            return 1.0;
        }
    }

    tl_ts_t min_ts = tombs[0].start;
    tl_ts_t max_ts = (tombs[0].end > TL_TS_MIN) ? (tombs[0].end - 1) : TL_TS_MIN;
    for (size_t i = 1; i < tombs_len; i++) {
        if (tombs[i].start < min_ts) {
            min_ts = tombs[i].start;
        }
        if (tombs[i].end > TL_TS_MIN) {
            tl_ts_t tomb_max = tombs[i].end - 1;
            if (tomb_max > max_ts) {
                max_ts = tomb_max;
            }
        }
    }

    int64_t min_wid = 0;
    int64_t max_wid = 0;
    if (tl_window_id_for_ts(min_ts, window_size, origin, &min_wid) != TL_OK) {
        return 1.0;
    }
    if (tl_window_id_for_ts(max_ts, window_size, origin, &max_wid) != TL_OK) {
        return 1.0;
    }

    double max_ratio = 0.0;
    for (int64_t wid = min_wid; wid <= max_wid; wid++) {
        tl_ts_t w_start, w_end;
        bool w_unbounded;
        tl_window_bounds(wid, window_size, origin, &w_start, &w_end, &w_unbounded);
        if (w_unbounded) {
            continue;
        }

        uint64_t covered = 0;
        for (size_t i = 0; i < tombs_len; i++) {
            tl_ts_t overlap_start = (tombs[i].start > w_start) ? tombs[i].start : w_start;
            tl_ts_t overlap_end = (tombs[i].end < w_end) ? tombs[i].end : w_end;
            if (overlap_end > overlap_start) {
                covered += (uint64_t)(overlap_end - overlap_start);
            }
        }

        double ratio = (double)covered / (double)window_size;
        if (ratio > max_ratio) {
            max_ratio = ratio;
        }
    }

    return max_ratio;
}
#endif

/*===========================================================================
 * Compaction Trigger Tests (Internal API)
 *
 * These test the internal tl_compact_needed() function which determines
 * if compaction should be triggered based on L0 segment count.
 *===========================================================================*/

TEST_DECLARE(cint_needed_empty) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Empty timelog should not need compaction */
    TEST_ASSERT(!tl_compact_needed(tl));

    tl_close(tl);
}

TEST_DECLARE(cint_needed_below_threshold) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.max_delta_segments = 4;  /* Require 4 L0 segments to trigger */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments (below threshold) */
    compact_flush_n_times(tl, 2, 1000, 10);

    /* Should NOT need compaction yet */
    TEST_ASSERT(!tl_compact_needed(tl));

    tl_close(tl);
}

/* Manual mode (F-178): with the default background worker, the second flush
 * wakes the worker, which can compact before the check and failed this test
 * under load. The neighbours keep the worker: below their thresholds (and
 * with delete debt off) it has nothing to compact. */
TEST_DECLARE(cint_needed_at_threshold) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 2;  /* Low threshold for testing */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments (at threshold) */
    compact_flush_n_times(tl, 2, 1000, 10);

    /* Should need compaction now; one compaction step clears it */
    TEST_ASSERT(tl_compact_needed(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));
    TEST_ASSERT(!tl_compact_needed(tl));

    tl_close(tl);
}

/*===========================================================================
 * Compaction Selection Tests (Internal API)
 *
 * These test the internal tl_compact_select() function which determines
 * which L0 and L1 segments to include in a compaction round.
 *===========================================================================*/

TEST_DECLARE(cint_select_no_l0) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    /* Should return EOF when no L0 segments exist */
    TEST_ASSERT_STATUS(TL_EOF, tl_compact_select(&ctx));

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

TEST_DECLARE(cint_select_selects_all_l0) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 3 L0 segments */
    compact_flush_n_times(tl, 3, 1000, 10);

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));

    /* Should have selected all 3 L0 segments */
    TEST_ASSERT_EQ(3, ctx.input_l0_len);

    /* Should have no L1 inputs (none exist) */
    TEST_ASSERT_EQ(0, ctx.input_l1_len);

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/*===========================================================================
 * Compaction Merge Tests (Internal API)
 *
 * These test the internal tl_compact_merge() function which performs the
 * actual merge of L0 segments into L1 output segments.
 *===========================================================================*/

TEST_DECLARE(cint_merge_basic) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments with non-overlapping records */
    compact_flush_n_times(tl, 2, 1000, 5);

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));

    /* Should have at least 1 output L1 segment */
    TEST_ASSERT(ctx.output_l1_len > 0);

    /* Verify output L1 segments are valid */
    for (size_t i = 0; i < ctx.output_l1_len; i++) {
        TEST_ASSERT_NOT_NULL(ctx.output_l1[i]);
        TEST_ASSERT(tl_segment_is_l1(ctx.output_l1[i]));
        /* L1 segments must have no tombstones */
        TEST_ASSERT(!tl_segment_has_tombstones(ctx.output_l1[i]));
    }

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

TEST_DECLARE(cint_merge_with_tombstones) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records */
    for (int i = 0; i < 10; i++) {
        tl_append(tl, 100 + i * 10, i + 1);
    }

    /* Delete some records in the middle */
    tl_delete_range(tl, 130, 170);

    tl_flush(tl);

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));

    /* Should have output L1 segments */
    TEST_ASSERT(ctx.output_l1_len > 0);

    /* L1 segments must be tombstone-free */
    for (size_t i = 0; i < ctx.output_l1_len; i++) {
        TEST_ASSERT(!tl_segment_has_tombstones(ctx.output_l1[i]));
    }

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/**
 * Test compaction with multi-window output.
 *
 * This test verifies that compaction correctly handles inputs spanning
 * multiple windows and produces properly aligned L1 outputs with correct
 * window_start/window_end values.
 *
 * This catches regressions in window alignment or residual tombstone emission.
 */
TEST_DECLARE(cint_merge_multi_window) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;  /* Small windows for testing */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /*
     * Insert records spanning 3 windows:
     * - Window 0: [0, 1000) - records at 100, 200, 300
     * - Window 1: [1000, 2000) - records at 1100, 1200, 1300
     * - Window 2: [2000, 3000) - records at 2100, 2200, 2300
     */
    for (int w = 0; w < 3; w++) {
        for (int i = 0; i < 3; i++) {
            tl_ts_t ts = (tl_ts_t)(w * 1000 + 100 + i * 100);
            tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
            TEST_ASSERT_STATUS(TL_OK, st);
        }
    }

    /* Add a tombstone spanning windows 0-1 boundary */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 800, 1200));

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));

    /* Should produce multiple L1 segments (one per window with data) */
    TEST_ASSERT(ctx.output_l1_len >= 2);  /* At least 2 windows have surviving data */

    /* Verify L1 segments have correct window alignment and are sorted */
    tl_ts_t prev_window_end = TL_TS_MIN;
    for (size_t i = 0; i < ctx.output_l1_len; i++) {
        tl_segment_t* seg = ctx.output_l1[i];
        TEST_ASSERT_NOT_NULL(seg);
        TEST_ASSERT(tl_segment_is_l1(seg));
        TEST_ASSERT(!tl_segment_has_tombstones(seg));  /* L1 is tombstone-free */

        /* Windows should be non-overlapping and sorted */
        TEST_ASSERT(seg->window_start >= prev_window_end);
        TEST_ASSERT(seg->window_start < seg->window_end);
        prev_window_end = seg->window_end;
    }

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/* The residual of a compaction capped to the output window [0, 100) (window
 * size 100) whose only input is one tombstone: tl_compact_merge on a context
 * built by hand, since selection never caps the output this way (F-041). It
 * must be the single tombstone-only interval want. */
static void residual_case(tl_interval_t tomb, tl_interval_t want) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 100;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire_internal(tl, &tl->alloc, &ctx.snapshot));
    ctx.applied_seq = TL_MAX((tl_seq_t)1, tl_snapshot_seq(ctx.snapshot));

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc, NULL, 0, &tomb, 1,
                                                   cfg.target_page_bytes, 1, &seg));
    ctx.input_l0 = tl__malloc(ctx.alloc, sizeof(tl_segment_t*));
    TEST_ASSERT_NOT_NULL(ctx.input_l0);
    ctx.input_l0[0] = seg;
    ctx.input_l0_len = 1;
    ctx.output_min_wid = 0;
    ctx.output_max_wid = 0;
    ctx.generation = 1;

    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));

    TEST_ASSERT_NOT_NULL(ctx.residual_tomb);
    TEST_ASSERT(tl_segment_is_tombstone_only(ctx.residual_tomb));
    tl_intervals_imm_t res = tl_segment_tombstones_imm(ctx.residual_tomb);
    TEST_ASSERT_EQ(1, res.len);
    TEST_ASSERT_EQ(want.start, res.data[0].start);
    TEST_ASSERT_EQ(want.end_unbounded, res.data[0].end_unbounded);
    if (!want.end_unbounded) {
        TEST_ASSERT_EQ(want.end, res.data[0].end);
    }

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/* The part of a tombstone past the capped output survives as residual. */
TEST_DECLARE(cint_residual_tombstones_preserved_under_window_cap) {
    residual_case((tl_interval_t){0, 300, false, 1}, (tl_interval_t){100, 300, false, 1});
}

TEST_DECLARE(cint_residual_tombstones_unbounded) {
    residual_case((tl_interval_t){50, 0, true, 1}, (tl_interval_t){100, 0, true, 1});
}

/* F-118 (rows S4a, S4b): a tombstone that starts past the output window keeps
 * its own start in the residual (max(start, window end)), bounded or not.
 * Widened to the window end, it deleted records it never covered; the tests
 * above start at or before the window end, where both agree. */
TEST_DECLARE(f118_residual_keeps_a_start_past_the_window) {
    residual_case((tl_interval_t){150, 300, false, 1}, (tl_interval_t){150, 300, false, 1});
    residual_case((tl_interval_t){150, 0, true, 1}, (tl_interval_t){150, 0, true, 1});
}

/**
 * Test compaction filtering respects per-input watermarks.
 *
 * Tombstone seq=2 should delete records from sources with applied_seq < 2
 * while preserving records from sources with applied_seq > 2.
 */
TEST_DECLARE(cint_compaction_respects_input_watermarks) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Bump op_seq and create tombstone seq=2 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 0, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 90, 120));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire_internal(tl, &tl->alloc, &ctx.snapshot));
    ctx.applied_seq = tl_snapshot_seq(ctx.snapshot);

    tl_record_t old_rec = {.ts = 100, .handle = 1};
    tl_record_t new_rec = {.ts = 110, .handle = 2};

    tl_segment_t* seg_old = NULL;
    tl_segment_t* seg_new = NULL;

    TEST_ASSERT_STATUS(TL_OK, test_segment_build_l0_with_seq(&tl->alloc,
                                                              &old_rec, 1,
                                                              NULL, 0,
                                                              cfg.target_page_bytes,
                                                              1,
                                                              1,
                                                              &seg_old));
    TEST_ASSERT_STATUS(TL_OK, test_segment_build_l0_with_seq(&tl->alloc,
                                                              &new_rec, 1,
                                                              NULL, 0,
                                                              cfg.target_page_bytes,
                                                              2,
                                                              3,
                                                              &seg_new));

    ctx.input_l0 = tl__malloc(ctx.alloc, 2 * sizeof(tl_segment_t*));
    TEST_ASSERT_NOT_NULL(ctx.input_l0);
    ctx.input_l0[0] = seg_old;
    ctx.input_l0[1] = seg_new;
    ctx.input_l0_len = 2;
    ctx.input_l1_len = 0;

    ctx.output_min_wid = 0;
    ctx.output_max_wid = 0;
    ctx.output_min_ts = 0;
    ctx.output_max_ts = 999;
    ctx.generation = 1;

    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));
    TEST_ASSERT_EQ(1, ctx.output_l1_len);

    tl_segment_t* out = ctx.output_l1[0];
    TEST_ASSERT_NOT_NULL(out);
    TEST_ASSERT_EQ(1, out->record_count);

    tl_segment_iter_t it;
    tl_segment_iter_init(&it, out, TL_TS_MIN, 0, true);
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_iter_next(&it, &rec));
    TEST_ASSERT_EQ(110, rec.ts);
    TEST_ASSERT_STATUS(TL_EOF, tl_segment_iter_next(&it, &rec));

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/*===========================================================================
 * Compaction Publication Tests (Internal API)
 *
 * These test the internal tl_compact_publish() function which atomically
 * updates the manifest with compaction results.
 *===========================================================================*/

TEST_DECLARE(cint_publish_basic) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments */
    compact_flush_n_times(tl, 2, 1000, 5);

    /* Get initial L0/L1 counts */
    tl_snapshot_t* snap_before = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap_before));
    tl_stats_t stats_before;
    tl_stats(snap_before, &stats_before);
    tl_snapshot_release(snap_before);

    TEST_ASSERT_EQ(2, stats_before.segments_l0);
    TEST_ASSERT_EQ(0, stats_before.segments_l1);

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_publish(&ctx));

    /* Get counts after compaction */
    tl_snapshot_t* snap_after = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap_after));
    tl_stats_t stats_after;
    tl_stats(snap_after, &stats_after);
    tl_snapshot_release(snap_after);

    /* L0 should be reduced, L1 should have segments */
    TEST_ASSERT_EQ(0, stats_after.segments_l0);
    TEST_ASSERT(stats_after.segments_l1 > 0);

    tl_compact_ctx_destroy(&ctx);
    tl_close(tl);
}

/*===========================================================================
 * Publish Against a Moved Manifest (F-044)
 *
 * A flush is the only other publisher, and it only adds newer L0 segments:
 * publish rebases the merge onto the live manifest. These tests drive the
 * select / merge / publish steps by hand to put a flush between them.
 *===========================================================================*/

/* The newest L0 segment of the live manifest (the tests run single-threaded). */
static tl_segment_t* f044_newest_l0(const tl_timelog_t* tl) {
    return tl_manifest_l0_get(tl->manifest, tl_manifest_l0_count(tl->manifest) - 1);
}

/* True if a snapshot of tl reads exactly the model and passes tl_validate. */
static bool f044_reads_model(tl_timelog_t* tl, test_model_t* model) {
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return false;
    }
    bool ok = test_model_matches(model, snap) && tl_validate(snap) == TL_OK;
    tl_snapshot_release(snap);
    return ok;
}

static void f044_append(tl_timelog_t* tl, test_model_t* model, tl_ts_t ts, tl_handle_t h) {
    if (tl_append(tl, ts, h) == TL_OK) {
        model->recs[model->len++] = (tl_record_t){ts, h};
    }
}

/* F-044: a flush that publishes between merge and publish adds a newer L0
 * segment and nothing else. The publish finds the manifest moved, rebases
 * onto the live manifest and publishes the same merge in the same call, after
 * one lost compare (counted once in compaction_publish_ebusy and once in
 * compaction_retries). v1.4.0 returned TL_EBUSY for good (a strict pointer
 * compare), so with periodic application flushes no compaction landed. */
TEST_DECLARE(f044_publish_rebases_over_a_flush) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[32];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 1000; ts < 3000; ts += 100) {   /* two L0 segments */
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
        if (ts == 1900) {
            TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        }
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);
    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));
    TEST_ASSERT_EQ(2, (long long)ctx.input_l0_len);

    for (tl_ts_t ts = 9000; ts < 9005; ts++) {   /* the application flushes meanwhile */
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_MSG(tl->manifest != ctx.base_manifest, "trigger not reached: the flush published nothing");
    tl_segment_t* flushed = f044_newest_l0(tl);

    uint64_t lost0 = tl_atomic_load_relaxed_u64(&tl->compaction_publish_ebusy);
    uint64_t retries0 = tl_atomic_load_relaxed_u64(&tl->compaction_retries);
    TEST_ASSERT_STATUS(TL_OK, tl_compact_publish(&ctx));
    tl_compact_ctx_destroy(&ctx);
    TEST_ASSERT_EQ_U64(lost0 + 1, tl_atomic_load_relaxed_u64(&tl->compaction_publish_ebusy));
    TEST_ASSERT_EQ_U64(retries0 + 1, tl_atomic_load_relaxed_u64(&tl->compaction_retries));

    TEST_ASSERT_EQ(1, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_PTR_EQ(flushed, tl_manifest_l0_get(tl->manifest, 0));
    TEST_ASSERT_EQ(2, (long long)tl_manifest_l1_count(tl->manifest));   /* windows 1 and 2 */
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* F-044, H-19: after a rebase, the compaction's residual tombstone segment and
 * the L0 segment a flush added during the merge stay in generation order. The
 * residual is attached by hand, as tl_compact_merge builds one for a tombstone
 * past the merged windows: selection never leaves one (F-041). Records
 * appended after the delete, inside the deleted range and inside the
 * residual's range, stay visible; the deleted ones stay deleted. */
TEST_DECLARE(f044_rebase_keeps_generation_order) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[128];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 20, 40));
    test_model_delete(&model, 20, 40);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);
    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&ctx));
    TEST_ASSERT_NULL(ctx.residual_tomb);
    tl_interval_t past = {5000, 6000, false, ctx.applied_seq};
    TEST_ASSERT_STATUS(TL_OK, test_segment_build_l0_with_seq(&tl->alloc, NULL, 0, &past, 1, cfg.target_page_bytes,
                                                              ctx.generation, ctx.applied_seq, &ctx.residual_tomb));
    tl_segment_t* residual = ctx.residual_tomb;

    f044_append(tl, &model, 25, 1025);
    f044_append(tl, &model, 30, 1030);
    f044_append(tl, &model, 5500, 6500);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    tl_segment_t* flushed = f044_newest_l0(tl);
    uint32_t step = flushed->generation - ctx.generation;
    TEST_ASSERT_MSG(step != 0 && step <= UINT32_MAX / 2,
                    "trigger not reached: the flushed segment is not newer than the compaction");

    TEST_ASSERT_STATUS(TL_OK, tl_compact_publish(&ctx));   /* rebased in the call */
    tl_compact_ctx_destroy(&ctx);

    TEST_ASSERT_EQ(2, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_PTR_EQ(residual, tl_manifest_l0_get(tl->manifest, 0));
    TEST_ASSERT_PTR_EQ(flushed, tl_manifest_l0_get(tl->manifest, 1));
    TEST_ASSERT(tl_manifest_validate(tl->manifest));
    TEST_ASSERT_EQ(83, (long long)model.len);
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* Two contexts select the same inputs and merge; A publishes, then B. B's
 * publish rebases onto A's manifest, finds its inputs gone in the rebuild and
 * fails with TL_EINVAL (validate_removals), leaving A's manifest. Within
 * the contract one compactor runs at a time (timelog.h: tl_maint_step is not
 * thread-safe), so this is the white-box form of two tl_maint_step callers.
 * all_deleted: no record survives, so B has no L1 output for the L1 overlap
 * check to refuse; only the presence check stands. */
static void f044_conflict_case(bool all_deleted) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[64];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 0; ts < 50; ts++) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    tl_ts_t del_from = all_deleted ? 0 : 10;
    tl_ts_t del_to = all_deleted ? 50 : 20;
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, del_from, del_to));
    test_model_delete(&model, del_from, del_to);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_compact_ctx_t a, b;
    tl_compact_ctx_init(&a, tl, &tl->alloc, tl->effective_window_size);
    tl_compact_ctx_init(&b, tl, &tl->alloc, tl->effective_window_size);
    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&a));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_select(&b));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&a));
    TEST_ASSERT_STATUS(TL_OK, tl_compact_merge(&b));
    TEST_ASSERT_EQ(2, (long long)b.input_l0_len);
    TEST_ASSERT_EQ(all_deleted ? 0 : 1, (long long)b.output_l1_len);

    TEST_ASSERT_STATUS(TL_OK, tl_compact_publish(&a));
    const tl_manifest_t* after_a = tl->manifest;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_compact_publish(&b));
    TEST_ASSERT_PTR_EQ(after_a, tl->manifest);
    tl_compact_ctx_destroy(&a);
    tl_compact_ctx_destroy(&b);

    TEST_ASSERT_EQ(0, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* F-044: a rebased publish whose inputs another compaction took is refused
 * (the planner's TL_EBUSY was rejected by plan-b-9: it would hide the bug that
 * made two compactors run), and no record is duplicated. */
TEST_DECLARE(f044_conflicting_publish_is_refused) {
    f044_conflict_case(false);
    f044_conflict_case(true);
}

#ifdef TL_TEST_HOOKS
extern void (*tl_test_publish_hook)(tl_timelog_t* tl);   /* tl_compaction.c */

/* A flush on another thread, started inside a publish window: one record, then
 * tl_flush(). state: 0 starting, 1 published, 2 found flush_mu held (it then
 * waits for it). */
typedef struct {
    tl_timelog_t* tl;
    tl_thread_t thread;
    tl_status_t appended;
    tl_atomic_u32 state;
} f044_flusher_t;

static f044_flusher_t g_f044_flushers[3];
static int g_f044_started;

static void* f044_flusher(void* arg) {
    f044_flusher_t* f = (f044_flusher_t*)arg;
    tl_ts_t ts = 9000 + (tl_ts_t)(f - g_f044_flushers);
    f->appended = tl_append(f->tl, ts, (tl_handle_t)(ts + 1));
    bool free_mu = tl_mutex_trylock(&f->tl->flush_mu);
    if (free_mu) {
        tl_mutex_unlock(&f->tl->flush_mu);
    } else {
        tl_atomic_store_release_u32(&f->state, 2);
    }
    (void)tl_flush(f->tl);
    if (free_mu) {
        tl_atomic_store_release_u32(&f->state, 1);
    }
    return NULL;
}

/* tl_test_publish_hook: each of the first 3 windows starts a flush and returns
 * once it published, or once it found flush_mu held and queued behind the
 * publish. */
static void f044_flush_in_window(tl_timelog_t* tl) {
    if (g_f044_started == 3) {
        return;
    }
    f044_flusher_t* f = &g_f044_flushers[g_f044_started];
    f->tl = tl;
    tl_atomic_init_u32(&f->state, 0);
    if (tl_thread_create(&f->thread, f044_flusher, f) != TL_OK) {
        return;
    }
    g_f044_started++;
    while (tl_atomic_load_acquire_u32(&f->state) == 0) {
        tl_sleep_ms(1);
    }
}

/* CP5-A-1 (F-044): a flush that would publish inside the publish window,
 * between the compaction's manifest build and its compare, waits for the swap
 * instead: the publish holds flush_mu from its build on. 3b91e01 lost every
 * attempt to such a flush and discarded the merge after 3 (TL_EBUSY), as 1.4.0
 * did, so an application that flushed faster than a manifest build starved
 * compaction. The flushes run on other threads, started from the window by the
 * test seam, never from a slow path (F-201). */
TEST_DECLARE(f044_flush_in_the_publish_window_waits) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;
    cfg.max_delta_segments = 100;   /* only the explicit request compacts */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[32];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 1000; ts < 3000; ts += 100) {   /* two L0 segments */
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
        if (ts == 1900) {
            TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        }
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));

    uint64_t lost0 = tl_atomic_load_relaxed_u64(&tl->compaction_publish_ebusy);
    uint64_t done0 = tl_atomic_load_relaxed_u64(&tl->compactions_total);
    g_f044_started = 0;
    tl_test_publish_hook = f044_flush_in_window;
    tl_status_t st = tl_maint_step(tl);
    tl_test_publish_hook = NULL;
    for (int i = 0; i < g_f044_started; i++) {
        tl_thread_join(&g_f044_flushers[i].thread, NULL);
        if (g_f044_flushers[i].appended == TL_OK) {
            model.recs[model.len++] = (tl_record_t){9000 + i, (tl_handle_t)(9001 + i)};
        }
    }
    uint64_t lost = tl_atomic_load_relaxed_u64(&tl->compaction_publish_ebusy) - lost0;
    uint64_t done = tl_atomic_load_relaxed_u64(&tl->compactions_total) - done0;
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);

    TEST_ASSERT_MSG(g_f044_started > 0, "trigger not reached: no flush started in the publish window");
    char msg[160];
    snprintf(msg, sizeof msg, "the publish lost %llu compares to flushes in its window: %s, %llu compactions",
             (unsigned long long)lost, tl_strerror(st), (unsigned long long)done);
    TEST_ASSERT_MSG(st == TL_OK && lost == 0 && done == 1, msg);
    TEST_ASSERT_EQ(1, g_f044_started);   /* one build, one window */
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}
#endif /* TL_TEST_HOOKS */

/*===========================================================================
 * L1 Selection by What the Merge Changes (F-045)
 *
 * A compaction takes the L1 segment of each window that holds an input
 * record, and each L1 segment whose records an input tombstone newer than
 * the segment covers. v1.4.0 took every L1 segment inside the hull of the
 * L0 bounds, which tombstones widen: a cutoff from TL_TS_MIN next to fresh
 * appends rewrote the whole retained history on every compaction.
 *===========================================================================*/

/* n windows of 10 records each (window 1000), compacted into n L1 segments. */
static bool f045_l1_windows(tl_timelog_t* tl, test_model_t* model, int n) {
    for (tl_ts_t w = 0; w < n; w++) {
        for (tl_ts_t j = 0; j < 10; j++) {
            f044_append(tl, model, w * 1000 + j * 100, (tl_handle_t)(w * 1000 + j * 100 + 1));
        }
    }
    tl_status_t st = tl_flush(tl);
    if (st == TL_OK) {
        st = tl_compact(tl);
    }
    while (st == TL_OK) {
        st = tl_maint_step(tl);
    }
    return st == TL_EOF && tl_manifest_l1_count(tl->manifest) == (uint32_t)n &&
           tl_manifest_l0_count(tl->manifest) == 0;
}

/* Select, merge and publish one compaction by hand; returns its L1 input
 * count, or -1 if a step failed. */
static long long f045_compact_once(tl_timelog_t* tl) {
    tl_compact_ctx_t ctx;
    tl_compact_ctx_init(&ctx, tl, &tl->alloc, tl->effective_window_size);
    long long n_l1 = -1;
    if (tl_compact_select(&ctx) == TL_OK) {
        n_l1 = (long long)ctx.input_l1_len;
        if (tl_compact_merge(&ctx) != TL_OK || tl_compact_publish(&ctx) != TL_OK) {
            n_l1 = -1;
        }
    }
    tl_compact_ctx_destroy(&ctx);
    return n_l1;
}

static void f045_cutoff_case(bool fresh_window_has_l1) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[600];
    test_model_t model = {recs, 0};
    int n = fresh_window_has_l1 ? 51 : 50;
    TEST_ASSERT_MSG(f045_l1_windows(tl, &model, n), "trigger not reached: the L1 windows were not built");

    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 10000));   /* windows 0..9 */
    test_model_delete(&model, TL_TS_MIN, 10000);
    for (tl_ts_t ts = 50005; ts < 50010; ts++) {                /* fresh appends in window 50 */
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    long long n_l1 = f045_compact_once(tl);
    TEST_ASSERT_EQ(fresh_window_has_l1 ? 11 : 10, n_l1);
    TEST_ASSERT_EQ(0, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_EQ(41, (long long)tl_manifest_l1_count(tl->manifest));   /* windows 10..50 */
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* F-045: a cutoff over windows 0..9 plus fresh appends in window 50 rewrites
 * the 10 windows the cutoff deletes from (11 when window 50 already has an L1
 * segment). v1.4.0 rewrote all 50 (51). */
TEST_DECLARE(f045_cutoff_selects_only_covered_windows) {
    f045_cutoff_case(false);
    f045_cutoff_case(true);
}

/* F-045: one late record in window 0 next to fresh appends in a new window 50
 * rewrites window 0 only. v1.4.0 rewrote all 50 windows in between. */
TEST_DECLARE(f045_straggler_selects_one_window) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[600];
    test_model_t model = {recs, 0};
    TEST_ASSERT_MSG(f045_l1_windows(tl, &model, 50), "trigger not reached: the L1 windows were not built");

    f044_append(tl, &model, 5, 6);                              /* late, window 0 */
    for (tl_ts_t ts = 50000; ts < 50005; ts++) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    long long n_l1 = f045_compact_once(tl);
    TEST_ASSERT_EQ(1, n_l1);
    TEST_ASSERT_EQ(51, (long long)tl_manifest_l1_count(tl->manifest));
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* F-045: a tombstone that an L1 segment already applied does not select it.
 * The delete is still in the memtable when window 0 compacts, so the merge
 * applies it and stamps the segment past it; once the delete flushes, the
 * next compaction (fresh records in window 5) leaves window 0 alone. v1.4.0
 * rewrote it: the tombstone put it inside the hull. */
TEST_DECLARE(f045_applied_tombstone_selects_nothing) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[32];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 0; ts < 1000; ts += 100) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 300));  /* stays in the memtable */
    test_model_delete(&model, 100, 300);
    long long n_l1 = f045_compact_once(tl);
    TEST_ASSERT_EQ(0, n_l1);
    TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 &&
                    tl_manifest_l1_get(tl->manifest, 0)->record_count == 8,
                    "trigger not reached: window 0 did not compact with the delete applied");

    for (tl_ts_t ts = 5000; ts < 5005; ts++) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));   /* the delete and window 5's records reach L0 */
    n_l1 = f045_compact_once(tl);
    TEST_ASSERT_EQ(0, n_l1);
    TEST_ASSERT_EQ(0, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_EQ(2, (long long)tl_manifest_l1_count(tl->manifest));
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* F-045 (CP5-C-9): the walk seeks to the next window's start, so an input
 * record exactly there selects that window's L1 segment. L1 segments in
 * windows 0 and 1, then records at 999 and 1000 only: both are selected and
 * the merge replaces both. A seek one past the start skips 1000, leaves
 * window 1 unselected, and its second L1 segment fails the publish. */
TEST_DECLARE(f045_record_on_a_window_start_selects_its_window) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[32];
    test_model_t model = {recs, 0};
    TEST_ASSERT_MSG(f045_l1_windows(tl, &model, 2), "trigger not reached: the L1 windows were not built");
    f044_append(tl, &model, 999, 5000);
    f044_append(tl, &model, 1000, 5001);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    long long n_l1 = f045_compact_once(tl);
    TEST_ASSERT_EQ(2, n_l1);
    TEST_ASSERT_EQ(0, (long long)tl_manifest_l0_count(tl->manifest));
    TEST_ASSERT_EQ(2, (long long)tl_manifest_l1_count(tl->manifest));
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/*===========================================================================
 * The Default Window Widened Once for Sparse Data (F-104, D6)
 *
 * The first compaction of a log with the default window (no window_size, no
 * adaptive sizing) doubles the window until its L0 records average one page
 * per window, up to 24 hours (24x the default); the grid then freezes with
 * it. v1.4.0 kept one hour: sparse data made one L1 segment per record.
 *===========================================================================*/

#define F104_HOUR ((tl_ts_t)3600 * 1000)   /* the default window, ms */

/* n records `step` apart from `from`, then delete_before(cutoff) unless it is
 * TL_TS_MIN; flushed and compacted to the end. */
static bool f104_load(tl_timelog_t* tl, test_model_t* model, tl_ts_t from, tl_ts_t step, size_t n,
                      tl_ts_t cutoff) {
    for (size_t i = 0; i < n; i++) {
        tl_ts_t ts = from + (tl_ts_t)i * step;
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(i + 1));
        if (st != TL_OK && st != TL_EBUSY) {
            return false;
        }
        model->recs[model->len++] = (tl_record_t){ts, (tl_handle_t)(i + 1)};
    }
    if (cutoff > TL_TS_MIN) {
        if (tl_delete_before(tl, cutoff) != TL_OK) {
            return false;
        }
        test_model_delete(model, TL_TS_MIN, cutoff);
    }
    tl_status_t st = tl_flush(tl);
    if (st == TL_OK) {
        st = tl_compact(tl);
    }
    while (st == TL_OK) {
        st = tl_maint_step(tl);
    }
    return st == TL_EOF && tl_manifest_l0_count(tl->manifest) == 0;
}

static tl_ts_t f104_window(tl_timelog_t* tl) {
    tl_mutex_lock(&tl->maint_mu);
    tl_ts_t w = tl->effective_window_size;
    tl_mutex_unlock(&tl->maint_mu);
    return w;
}

/* Opens a manual log with the default window, or `window`, or adaptive sizing
 * capped at 2 hours, and loads n records `step` apart from 0. */
static tl_timelog_t* f104_open_and_load(test_model_t* model, tl_ts_t window, bool adaptive,
                                        tl_ts_t step, size_t n, tl_ts_t cutoff) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window;
    if (adaptive) {
        cfg.adaptive.target_records = 4096;
        cfg.adaptive.max_window = 2 * F104_HOUR;
        cfg.adaptive.alpha = 1.0;
    }
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return NULL;
    }
    if (!f104_load(tl, model, 0, step, n, cutoff)) {
        tl_close(tl);
        return NULL;
    }
    return tl;
}

/* F-104: 20,000 hourly records under the default window: 834 L1 segments of
 * 24 hours, the cap (doubling alone went on to 8,192 hours). v1.4.0 built
 * 20,000 one-record segments. A later compaction keeps the frozen window. */
TEST_DECLARE(f104_sparse_default_window_widens_once) {
    test_model_t model = {malloc(20100 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, 0, false, F104_HOUR, 20000, TL_TS_MIN);
    if (tl == NULL) {
        free(model.recs);
        TEST_ASSERT_MSG(0, "trigger not reached: the sparse records did not load and compact");
    }
    tl_ts_t w = f104_window(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);

    bool late = f104_load(tl, &model, 20000 * F104_HOUR, F104_HOUR, 100, TL_TS_MIN);
    tl_ts_t w_after = f104_window(tl);
    bool reads_after = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_EQ(834, (long long)n_l1);
    TEST_ASSERT_EQ(24 * F104_HOUR, w);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
    TEST_ASSERT_MSG(late, "trigger not reached: the second load did not compact");
    TEST_ASSERT_EQ(24 * F104_HOUR, w_after);
    TEST_ASSERT_MSG(reads_after, "the log does not read what was written after the second load");
}

/* F-104: the doubling stops once the records average one page per window: 4
 * pages of records over just under 8 hours take 2 hours. The grid then
 * freezes there: 5,000 hourly records compacted next keep 2 hours. */
TEST_DECLARE(f104_widening_stops_at_one_page_per_window) {
    size_t n = 4 * tl_page_builder_compute_capacity(TL_DEFAULT_TARGET_PAGE_BYTES);
    test_model_t model = {malloc((n + 5000) * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, 0, false, 8 * F104_HOUR / (tl_ts_t)n, n, TL_TS_MIN);
    if (tl == NULL) {
        free(model.recs);
        TEST_ASSERT_MSG(0, "trigger not reached: the records did not load and compact");
    }
    tl_ts_t w = f104_window(tl);
    bool late = f104_load(tl, &model, 8 * F104_HOUR, F104_HOUR, 5000, TL_TS_MIN);
    tl_ts_t w_after = f104_window(tl);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_EQ(2 * F104_HOUR, w);
    TEST_ASSERT_MSG(late, "the sparse load after the freeze did not compact (a window change under L1?)");
    TEST_ASSERT_EQ(2 * F104_HOUR, w_after);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* F-104 controls, each keeping its window: dense data (1 kHz) with a cutoff
 * (the evidence is the records, never a tombstone); under a page, 100
 * records within one second and a single record (D31 widens only when every
 * record, two at least, sits alone in its window); an explicit window_size
 * (the default's value: 5,000 hourly records stay 5,000 segments); adaptive
 * sizing (capped here at 2 hours). */
TEST_DECLARE(f104_dense_explicit_and_adaptive_keep_their_window) {
    test_model_t model = {malloc(20100 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);

    tl_timelog_t* tl = f104_open_and_load(&model, 0, false, 1, 20000, 5000);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the dense records did not load and compact");
    tl_ts_t w_dense = f104_window(tl);
    bool reads_dense = f044_reads_model(tl, &model);
    tl_close(tl);

    model.len = 0;
    tl = f104_open_and_load(&model, 0, false, 10, 100, TL_TS_MIN);
    TEST_ASSERT_MSG(tl != NULL && tl_manifest_l1_count(tl->manifest) == 1,
                    "trigger not reached: the 100 records did not compact into L1");
    tl_ts_t w_small = f104_window(tl);
    tl_close(tl);

    model.len = 0;
    tl = f104_open_and_load(&model, 0, false, F104_HOUR, 1, TL_TS_MIN);
    TEST_ASSERT_MSG(tl != NULL && tl_manifest_l1_count(tl->manifest) == 1,
                    "trigger not reached: the single record did not compact into L1");
    tl_ts_t w_single = f104_window(tl);
    tl_close(tl);

    model.len = 0;
    tl = f104_open_and_load(&model, F104_HOUR, false, F104_HOUR, 5000, TL_TS_MIN);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the explicit-window log did not load and compact");
    tl_ts_t w_explicit = f104_window(tl);
    uint32_t l1_explicit = tl_manifest_l1_count(tl->manifest);
    tl_close(tl);

    model.len = 0;
    tl = f104_open_and_load(&model, 0, true, F104_HOUR, 5000, TL_TS_MIN);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the adaptive log did not load and compact");
    tl_ts_t w_adaptive = f104_window(tl);
    bool reads_adaptive = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_EQ(F104_HOUR, w_dense);
    TEST_ASSERT_MSG(reads_dense, "the dense log does not read what was written");
    TEST_ASSERT_EQ(F104_HOUR, w_small);
    TEST_ASSERT_EQ(F104_HOUR, w_single);
    TEST_ASSERT_EQ(F104_HOUR, w_explicit);
    TEST_ASSERT_EQ(5000, (long long)l1_explicit);
    TEST_ASSERT_MSG(w_adaptive <= 2 * F104_HOUR, "adaptive sizing took the sparse widening");
    TEST_ASSERT_MSG(reads_adaptive, "the adaptive log does not read what was written");
}

/* The record count of the L1 segment whose window holds ts, 0 if none. */
static uint64_t f104_window_records(const tl_timelog_t* tl, tl_ts_t ts) {
    for (uint32_t i = 0; i < tl_manifest_l1_count(tl->manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(tl->manifest, i);
        if (seg->window_start <= ts && (seg->window_end_unbounded || ts < seg->window_end)) {
            return seg->record_count;
        }
    }
    return 0;
}

/* F-104 (D6, plan-b-8): backfill, then dense data. 5,000 hourly records widen
 * the window to the cap, 24 hours, and freeze the grid; 20,000 records at
 * 1 kHz written next share one 24-hour window with that day's 8 hourly
 * records, and a 100 ms delete inside it rewrites the whole window. That
 * rewrite, up to 24 times the records of a one-hour window, is the cost the
 * cap bounds. */
TEST_DECLARE(f104_backfill_then_dense_keeps_the_capped_window) {
    test_model_t model = {malloc(25100 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, 0, false, F104_HOUR, 5000, TL_TS_MIN);
    if (tl == NULL) {
        free(model.recs);
        TEST_ASSERT_MSG(0, "trigger not reached: the backfill did not load and compact");
    }
    tl_ts_t w_backfill = f104_window(tl);
    tl_ts_t dense_from = 5000 * F104_HOUR;   /* day 208, which holds hourly records 4992..4999 */
    bool dense = f104_load(tl, &model, dense_from, 1, 20000, TL_TS_MIN);
    tl_ts_t w_dense = f104_window(tl);

    bool deleted = tl_delete_range(tl, dense_from + 100, dense_from + 200) == TL_OK &&
                   tl_flush(tl) == TL_OK;
    test_model_delete(&model, dense_from + 100, dense_from + 200);
    uint64_t window_records = f104_window_records(tl, dense_from);
    long long n_l1 = f045_compact_once(tl);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_EQ(24 * F104_HOUR, w_backfill);
    TEST_ASSERT_MSG(dense && deleted, "trigger not reached: the dense data or the delete did not land");
    TEST_ASSERT_EQ(24 * F104_HOUR, w_dense);
    TEST_ASSERT_EQ(1, n_l1);
    TEST_ASSERT_EQ_U64(20008, window_records);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* F-205: one record far from the rest does not widen a dense log's window.
 * One record at ts 0, or 30 days early, then 350,000 records at 100 per
 * second (85 pages in under an hour): the records touch 3 one-hour windows,
 * fewer than their pages, so the window stays one hour and the far record
 * gets a segment of its own. The span from the oldest to the newest record
 * widened the window to 24 and 16 hours. */
TEST_DECLARE(f205_one_far_record_keeps_the_default_window) {
    const tl_ts_t t0 = (tl_ts_t)1700000000000;   /* 14 Nov 2023, ms */
    const tl_ts_t far[2] = {0, t0 - 30 * 24 * F104_HOUR};
    tl_ts_t w[2] = {0, 0};
    uint64_t far_records[2] = {0, 0};
    bool reads[2] = {false, false};
    test_model_t model = {malloc(350001 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    for (int k = 0; k < 2; k++) {
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        tl_timelog_t* tl = NULL;
        if (tl_open(&cfg, &tl) != TL_OK) {
            break;
        }
        model.recs[0] = (tl_record_t){far[k], 999999};
        model.len = 1;
        if (tl_append(tl, far[k], 999999) == TL_OK && f104_load(tl, &model, t0, 10, 350000, TL_TS_MIN)) {
            w[k] = f104_window(tl);
            far_records[k] = f104_window_records(tl, far[k]);
            reads[k] = f044_reads_model(tl, &model);
        }
        tl_close(tl);
    }
    free(model.recs);
    for (int k = 0; k < 2; k++) {
        TEST_ASSERT_MSG(w[k] > 0, "trigger not reached: the records did not load and compact");
        TEST_ASSERT_EQ(F104_HOUR, w[k]);
        TEST_ASSERT_EQ_U64(1, far_records[k]);
        TEST_ASSERT_MSG(reads[k], "the log does not read what was written");
    }
}

static tl_stats_t f102_stats(tl_timelog_t* tl);

/* D31 (CP5-B-2): a first compaction with less than a page of records widens,
 * straight to the cap, when every record sits alone in its default window.
 * 10 hourly records compacted first, then 20,000 more: 834 L1 segments of 24
 * hours. A background log flushed 8 times with 50 hourly records: the
 * worker's first compaction (8 L0 segments, 400 records) takes 24 hours, and
 * 20,000 more records make 850 segments. Both kept one hour for good before:
 * 20,010 and 20,400 segments. Liveness polls, up to 10 s each. */
TEST_DECLARE(f104_small_first_compaction_widens_when_every_record_is_alone) {
    test_model_t model = {malloc(20010 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, 0, false, F104_HOUR, 10, TL_TS_MIN);
    if (tl == NULL) {
        free(model.recs);
        TEST_ASSERT_MSG(0, "trigger not reached: the 10 records did not load and compact");
    }
    tl_ts_t w_first = f104_window(tl);
    bool loaded = f104_load(tl, &model, 10 * F104_HOUR, F104_HOUR, 20000, TL_TS_MIN);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);   /* background maintenance */
    tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    bool written = true;
    tl_ts_t ts = 0;
    for (int f = 0; f < 8 && written; f++) {
        for (int i = 0; i < 50 && written; i++, ts += F104_HOUR) {
            written = tl_append(tl, ts, (tl_handle_t)(ts + 1)) == TL_OK;
        }
        written = written && tl_flush(tl) == TL_OK;
    }
    tl_stats_t s = f102_stats(tl);
    for (int i = 0; i < 1000 && s.compactions_total == 0; i++) {
        tl_sleep_ms(10);
        s = f102_stats(tl);
    }
    bool first = written && s.compactions_total > 0;
    tl_ts_t w_bg = f104_window(tl);
    for (int i = 0; i < 20000 && written; i++, ts += F104_HOUR) {
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        written = st == TL_OK || st == TL_EBUSY;   /* EBUSY: stored */
    }
    written = written && tl_flush(tl) == TL_OK && tl_compact(tl) == TL_OK;
    s = f102_stats(tl);
    for (int i = 0; i < 1000 && (s.segments_l0 > 0 || s.memtable_sealed_runs > 0); i++) {
        tl_sleep_ms(10);
        s = f102_stats(tl);
    }
    tl_close(tl);

    TEST_ASSERT_EQ(24 * F104_HOUR, w_first);
    TEST_ASSERT_MSG(loaded, "trigger not reached: the 20,000 records did not load and compact");
    TEST_ASSERT_EQ(834, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
    TEST_ASSERT_MSG(first, "trigger not reached: the worker did not compact the 8 flushed segments");
    TEST_ASSERT_EQ(24 * F104_HOUR, w_bg);
    TEST_ASSERT_MSG(written && s.segments_l0 == 0, "the background log did not compact the 20,000 records");
    TEST_ASSERT_EQ_U64(850, s.segments_l1);
}

/* CP5-B-3: tl_stats() reports the effective window in every mode, so the
 * widened default can be read back: one hour at open, 24 hours once 20,000
 * hourly records compacted. The other adaptive fields stay zero with
 * adaptive sizing off. The widening's first version reported 0. */
TEST_DECLARE(f104_stats_report_the_effective_window) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_stats_t s_open = f102_stats(tl);
    tl_close(tl);

    test_model_t model = {malloc(20000 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl = f104_open_and_load(&model, 0, false, F104_HOUR, 20000, TL_TS_MIN);
    free(model.recs);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the sparse records did not load and compact");
    tl_stats_t s = f102_stats(tl);
    tl_ts_t w = f104_window(tl);
    tl_close(tl);

    TEST_ASSERT_EQ(F104_HOUR, s_open.adaptive_window);
    TEST_ASSERT_EQ(24 * F104_HOUR, w);
    TEST_ASSERT_EQ(w, s.adaptive_window);
    TEST_ASSERT_EQ_U64(0, s.adaptive_flush_count);
    TEST_ASSERT_EQ(0, (long long)s.adaptive_failures);
}

/*===========================================================================
 * Compaction Due on Pending Tombstones (F-102 item 5, D19)
 *
 * tl_compact_needed() also fires once the L0 segments hold
 * TL_COMPACT_TOMBSTONE_TRIGGER (4,096) tombstone intervals, below
 * max_delta_segments. v1.4.0 waited for 8 L0 segments, for good on an idle
 * log, while every read paid for each pending tombstone.
 *===========================================================================*/

/* Tombstone intervals in the live manifest's L0 segments. */
static uint64_t f102_l0_tombstones(tl_timelog_t* tl) {
    tl_mutex_lock(&tl->writer_mu);
    tl_manifest_t* m = tl_manifest_acquire(tl->manifest);
    tl_mutex_unlock(&tl->writer_mu);
    uint64_t n = 0;
    for (uint32_t i = 0; i < tl_manifest_l0_count(m); i++) {
        n += tl_segment_tombstones_imm(tl_manifest_l0_get(m, i)).len;
    }
    tl_manifest_release(m);
    return n;
}

static tl_stats_t f102_stats(tl_timelog_t* tl) {
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) == TL_OK) {
        (void)tl_stats(snap, &s);
        tl_snapshot_release(snap);
    }
    return s;
}

/* F-102: 5,000 point deletes over L1 data, flushed: one L0 segment of 5,000
 * tombstone intervals makes compaction due, and one step folds them. v1.4.0
 * waited for max_delta_segments (8) L0 segments. */
TEST_DECLARE(f102_tombstones_make_compaction_due) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    test_model_t model = {malloc(10000 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    bool loaded = f104_load(tl, &model, 0, 1, 10000, TL_TS_MIN);
    bool deleted = loaded;
    for (tl_ts_t ts = 0; ts < 10000 && deleted; ts += 2) {
        deleted = tl_delete_range(tl, ts, ts + 1) == TL_OK;
    }
    model.len = 0;
    for (tl_ts_t ts = 1; ts < 10000; ts += 2) {
        model.recs[model.len++] = (tl_record_t){ts, (tl_handle_t)(ts + 1)};
    }
    deleted = deleted && tl_flush(tl) == TL_OK;
    bool reached = deleted && tl_manifest_l0_count(tl->manifest) == 1 && f102_l0_tombstones(tl) == 5000;
    bool due = tl_compact_needed(tl);
    tl_status_t st = tl_maint_step(tl);
    uint32_t l0_after = tl_manifest_l0_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_MSG(reached, "trigger not reached: no single L0 segment of 5,000 tombstone intervals");
    TEST_ASSERT_MSG(due, "1 L0 segment of 5,000 tombstone intervals does not make compaction due");
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_EQ(0, (long long)l0_after);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* F-102: an idle background log folds pending point deletes. 100,000 of them
 * over L1 data seal about three memtables; the worker flushes each (some
 * 32,000 intervals) and compacts it at once, although L0 stays below 8
 * segments. What stays is the unsealed memtable's share. Liveness poll, up
 * to 10 s; it takes milliseconds. v1.4.0 kept every flushed tombstone. */
TEST_DECLARE(f102_idle_background_log_folds_deletes) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    bool written = true;
    for (tl_ts_t ts = 0; ts < 200000; ts++) {
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        written = written && (st == TL_OK || st == TL_EBUSY);   /* EBUSY: stored */
    }
    written = written && tl_flush(tl) == TL_OK && tl_compact(tl) == TL_OK;
    tl_stats_t s = f102_stats(tl);
    for (int i = 0; i < 1000 && (s.segments_l0 > 0 || s.memtable_sealed_runs > 0); i++) {
        tl_sleep_ms(10);
        s = f102_stats(tl);
    }
    bool compacted = written && s.segments_l0 == 0 && s.segments_l1 > 0;
    uint64_t before = s.compactions_total;

    for (tl_ts_t ts = 0; ts < 200000 && written; ts += 2) {
        tl_status_t st = tl_delete_range(tl, ts, ts + 1);
        written = st == TL_OK || st == TL_EBUSY;
    }
    uint64_t pending = f102_l0_tombstones(tl);
    for (int i = 0; i < 1000; i++) {
        s = f102_stats(tl);
        pending = f102_l0_tombstones(tl);
        if (s.memtable_sealed_runs == 0 && pending < TL_COMPACT_TOMBSTONE_TRIGGER) {
            break;
        }
        tl_sleep_ms(10);
    }
    uint64_t count = 0;
    tl_status_t count_st = tl_count(tl, &count);
    tl_close(tl);

    TEST_ASSERT_MSG(compacted, "trigger not reached: the records did not compact into L1");
    TEST_ASSERT_MSG(written, "a delete failed");
    TEST_ASSERT_MSG(s.flushes_total > 0 && s.memtable_sealed_runs == 0,
                    "trigger not reached: the worker flushed no sealed delete");
    TEST_ASSERT_MSG(pending < TL_COMPACT_TOMBSTONE_TRIGGER,
                    "the worker left 4,096 or more flushed tombstone intervals in L0");
    TEST_ASSERT(s.compactions_total > before);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(100000, count);
}

/* L1 records a compaction wrote: those of the L1 segments in `after` that
 * `before` lacks (segments are immutable, so a new one is a rewrite). */
static uint64_t f102_l1_written(const tl_manifest_t* before, const tl_manifest_t* after) {
    uint64_t n = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(after); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(after, i);
        bool old = false;
        for (uint32_t j = 0; j < tl_manifest_l1_count(before) && !old; j++) {
            old = tl_manifest_l1_get(before, j) == seg;
        }
        n += old ? 0 : seg->record_count;
    }
    return n;
}

#define F102_WINDOWS 10
#define F102_PER_WINDOW 10000

typedef struct {
    bool     live[F102_WINDOWS * F102_PER_WINDOW];
    bool     touched[F102_WINDOWS];
    uint64_t seed;
    int      compactions;
    uint64_t written;       /* L1 records the compactions wrote */
    uint64_t expected;      /* live records of the windows each compaction's deletes touched */
} f102_wa_t;

/* One compaction step, counted: the L1 records it wrote and the live records
 * of the windows touched since the last one, which it must rewrite exactly
 * (F-045's selection; no other window changes). */
static tl_status_t f102_wa_step(tl_timelog_t* tl, f102_wa_t* w) {
    tl_manifest_t* before = tl_manifest_acquire(tl->manifest);
    tl_status_t st = tl_maint_step(tl);
    if (st == TL_OK) {
        w->compactions++;
        w->written += f102_l1_written(before, tl->manifest);
        for (int k = 0; k < F102_WINDOWS; k++) {
            for (int i = 0; w->touched[k] && i < F102_PER_WINDOW; i++) {
                w->expected += w->live[k * F102_PER_WINDOW + i];
            }
            w->touched[k] = false;
        }
    }
    tl_manifest_release(before);
    return st;
}

/* 100,000 records in 10 windows, then `rounds` x 5,000 point deletes of live
 * records drawn from the last `windows` windows, each round flushed; the
 * first round draws none from window `skip` (-1: none). With `each_round` the
 * trigger compacts after every flush (one L0 segment of 5,000 intervals);
 * otherwise one compaction at the end stands for 1.4.0's schedule (at
 * max_delta_segments L0 segments). Returns NULL, or what failed. */
static const char* f102_wa_run(f102_wa_t* w, int windows, int rounds, bool each_round, int skip) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = F102_PER_WINDOW;

    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return "trigger not reached: tl_open failed";
    }
    const char* failed = NULL;
    for (tl_ts_t ts = 0; ts < F102_WINDOWS * F102_PER_WINDOW && failed == NULL; ts++) {
        failed = tl_append(tl, ts, (tl_handle_t)(ts + 1)) == TL_OK ? NULL : "trigger not reached: an append failed";
        w->live[ts] = true;
    }
    if (failed == NULL && (tl_flush(tl) != TL_OK || tl_compact(tl) != TL_OK)) {
        failed = "trigger not reached: the records did not flush";
    }
    while (failed == NULL && tl_maint_step(tl) == TL_OK) {}
    if (failed == NULL && tl_manifest_l1_count(tl->manifest) != F102_WINDOWS) {
        failed = "trigger not reached: the records did not compact into 10 windows";
    }

    tl_ts_t lo = (tl_ts_t)(F102_WINDOWS - windows) * F102_PER_WINDOW;
    tl_ts_t span = (tl_ts_t)windows * F102_PER_WINDOW;
    for (int r = 0; r < rounds && failed == NULL; r++) {
        for (int d = 0; d < 5000 && failed == NULL; ) {
            w->seed ^= w->seed << 13;
            w->seed ^= w->seed >> 7;
            w->seed ^= w->seed << 17;
            tl_ts_t ts = lo + (tl_ts_t)(w->seed % (uint64_t)span);
            if (w->live[ts] && !(r == 0 && ts / F102_PER_WINDOW == skip)) {
                failed = tl_delete_range(tl, ts, ts + 1) == TL_OK ? NULL : "trigger not reached: a delete failed";
                w->live[ts] = false;
                w->touched[ts / F102_PER_WINDOW] = true;
                d++;
            }
        }
        if (failed == NULL && (tl_flush(tl) != TL_OK || tl_manifest_l0_count(tl->manifest) != (each_round ? 1u : (uint32_t)r + 1))) {
            failed = "trigger not reached: a round did not flush into one L0 segment";
        }
        if (failed == NULL && each_round &&
            (f102_wa_step(tl, w) != TL_OK || f102_wa_step(tl, w) != TL_EOF)) {
            failed = "a flushed round of 5,000 point deletes did not compact on its own";
        }
    }
    if (failed == NULL && !each_round &&
        (tl_compact(tl) != TL_OK || f102_wa_step(tl, w) != TL_OK || f102_wa_step(tl, w) != TL_EOF)) {
        failed = "the compaction at the end failed";
    }
    tl_close(tl);
    return failed;
}

/* F-102, D19: the write amplification of the trigger, counted (not timed).
 * Each compaction it causes rewrites the windows its deletes touched, all of
 * their live records, and nothing else. 100,000 records in 10 windows, 4
 * rounds of 5,000 point deletes, each round flushed:
 * - deletes spread over the log: the trigger rewrites 350,000 records (17.5
 *   per deleted record, 5.6 MB of records), one compaction at the end 80,000
 *   (4 per deleted record);
 * - deletes in the newest 3 windows: 70,000 against 10,000 (3.5 and 0.5 per
 *   deleted record); the other 7 windows are never rewritten.
 * docs/configuration.md quotes these counts. A fifth run's first round
 * deletes in windows 7 and 9 only: its compaction must leave window 8 alone,
 * which the hull of 1.4.0's selection rewrote (CP5-C-3). */
TEST_DECLARE(f102_trigger_write_amplification) {
    static f102_wa_t w[5];
    memset(w, 0, sizeof(w));
    for (int i = 0; i < 5; i++) {
        w[i].seed = 88172645463325252ull;
    }
    const int windows[5] = {F102_WINDOWS, F102_WINDOWS, 3, 3, 3};
    for (int i = 0; i < 5; i++) {
        const char* failed = f102_wa_run(&w[i], windows[i], 4, i % 2 == 0, i == 4 ? 8 : -1);
        TEST_ASSERT_MSG(failed == NULL, failed);
    }
    for (int i = 0; i < 5; i++) {
        TEST_ASSERT_EQ(i % 2 == 0 ? 4 : 1, w[i].compactions);
        TEST_ASSERT_EQ_U64(w[i].expected, w[i].written);
    }
    TEST_ASSERT_EQ_U64(350000, w[0].written);
    TEST_ASSERT_EQ_U64(80000, w[1].written);
    TEST_ASSERT_EQ_U64(70000, w[2].written);
    TEST_ASSERT_EQ_U64(10000, w[3].written);
}

#ifdef TL_TEST_HOOKS
TEST_DECLARE(cint_delete_debt_matches_reference) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 100;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    tl_interval_t tombs_a[1] = {{10, 30, false, 1}};
    tl_interval_t tombs_b[1] = {{50, 120, false, 1}};

    tl_segment_t* s1 = NULL;
    tl_segment_t* s2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc,
                                                   NULL, 0,
                                                   tombs_a, 1,
                                                   cfg.target_page_bytes,
                                                   1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc,
                                                   NULL, 0,
                                                   tombs_b, 1,
                                                   cfg.target_page_bytes,
                                                   2, &s2));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &tl->alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s2));

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    tl_interval_t union_tombs[2] = {
        {10, 30, false, 1},
        {50, 120, false, 1}
    };
    double expected = delete_debt_reference(cfg.window_size, cfg.window_origin,
                                            union_tombs, 2);
    double actual = tl_test_compute_delete_debt(tl, m);
    TEST_ASSERT(fabs(actual - expected) < 1e-9);

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl_close(tl);
}

TEST_DECLARE(cint_delete_debt_unbounded_returns_max) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 100;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    tl_interval_t tombs[1] = {{50, 0, true, 1}};

    tl_segment_t* s1 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc,
                                                   NULL, 0,
                                                   tombs, 1,
                                                   cfg.target_page_bytes,
                                                   1, &s1));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &tl->alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s1));

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    double actual = tl_test_compute_delete_debt(tl, m);
    TEST_ASSERT(fabs(actual - 1.0) < 1e-12);

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_close(tl);
}
/**
 * Delete Debt Extreme Range
 *
 * Tombstone covering extreme timestamp range [TL_TS_MIN, TL_TS_MAX).
 * Verify delete debt calculation doesn't overflow or crash.
 */
TEST_DECLARE(cint_delete_debt_extreme_range) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create an L0 segment with a massive tombstone range */
    tl_interval_t tombs[1] = {{TL_TS_MIN, TL_TS_MAX, false, 1}};

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc,
                                                   NULL, 0,
                                                   tombs, 1,
                                                   cfg.target_page_bytes,
                                                   1, &seg));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &tl->alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    /* Should return 1.0 (fully deleted) without overflow/crash */
    double debt = tl_test_compute_delete_debt(tl, m);
    TEST_ASSERT(debt >= 0.0);
    TEST_ASSERT(debt <= 1.0);
    /* With such a massive range, expect max debt */
    TEST_ASSERT(fabs(debt - 1.0) < 1e-6);

    tl_manifest_release(m);
    tl_segment_release(seg);
    tl_close(tl);
}
#endif /* TL_TEST_HOOKS */

/*===========================================================================
 * Compaction Manual Mode Tests (Internal API)
 *
 * These test the internal compaction behavior in manual mode, including
 * how explicit compaction requests interact with the maintenance scheduler.
 *===========================================================================*/

/**
 * Test: tl_compact() + tl_maint_step() in manual mode.
 *
 * Verifies that explicit compaction request via tl_compact() is honored
 * by tl_maint_step() in manual mode (TL_MAINT_DISABLED).
 *
 * NOTE: This test uses tl_snapshot_manifest() which is an internal API.
 */
TEST_DECLARE(cint_manual_mode_explicit_request) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode */
    cfg.max_delta_segments = 100;  /* High threshold - won't trigger automatically */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments */
    for (int i = 0; i < 10; i++) {
        tl_append(tl, 1000 + i, (tl_handle_t)(i + 1));
    }
    tl_flush(tl);

    for (int i = 0; i < 10; i++) {
        tl_append(tl, 2000 + i, (tl_handle_t)(100 + i));
    }
    tl_flush(tl);

    /* Drain the flush queue */
    while (tl_maint_step(tl) == TL_OK) {}

    /* Snapshot should show 2 L0 segments */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);
    size_t l0_before = manifest->n_l0;
    tl_snapshot_release(snap);

    TEST_ASSERT_EQ(2, (long long)l0_before);

    /* maint_step should return EOF - no automatic work needed (high threshold) */
    TEST_ASSERT_STATUS(TL_EOF, tl_maint_step(tl));

    /* Explicitly request compaction */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));

    /* maint_step should now perform compaction (honoring the explicit request) */
    tl_status_t st = tl_maint_step(tl);
    TEST_ASSERT(st == TL_OK || st == TL_EOF);  /* OK = did work, EOF = nothing selected */

    /* After compaction, L0 should be empty (all merged to L1) */
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    manifest = tl_snapshot_manifest(snap);
    size_t l0_after = manifest->n_l0;
    tl_snapshot_release(snap);

    /* L0 should be reduced (ideally 0 if compaction completed) */
    TEST_ASSERT(l0_after < l0_before || l0_before == 0);

    /* Verify data is still readable */
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    TEST_ASSERT_EQ(20, count);  /* 10 + 10 records */

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * A Failed Compaction Publish (Internal API)
 *
 * The failpoint fails a publish, which a flush can no longer do (F-044).
 * Requires TL_TEST_HOOKS to be defined for fault injection.
 *===========================================================================*/

#ifdef TL_TEST_HOOKS
extern volatile int tl_test_force_ebusy_count;

static tl_stats_t cint_stats(tl_timelog_t* tl) {
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) == TL_OK) {
        (void)tl_stats(snap, &s);
        tl_snapshot_release(snap);
    }
    return s;
}

/**
 * Test: a failed publish keeps the step's inputs and an explicit request.
 *
 * The step's one publish fails (failpoint): tl_maint_step() returns TL_EBUSY,
 * publishes nothing, counts no rebase and leaves the L0 inputs in place. An
 * explicit tl_compact() request survives it (tl_maint_step consumes it on
 * TL_OK, TL_EOF and other failures, not on TL_EBUSY or TL_ENOMEM), so the
 * NEXT step compacts and consumes it.
 */
TEST_DECLARE(cint_failed_publish_keeps_inputs_and_request) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;   /* Manual mode */
    cfg.max_delta_segments = 100;  /* Heuristic never fires on its own */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    compact_flush_n_times(tl, 2, 1000, 10);

    /* Drain any residual flush work so the steps below hit compaction. */
    while (tl_maint_step(tl) == TL_OK) {}
    tl_stats_t before = cint_stats(tl);
    TEST_ASSERT(before.segments_l0 >= 2);

    /* Explicit request arms compact_pending; the step's publish fails. */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_test_force_ebusy_count = 1;
    TEST_ASSERT_STATUS(TL_EBUSY, tl_maint_step(tl));
    tl_test_force_ebusy_count = 0;

    tl_mutex_lock(&tl->maint_mu);
    bool pending_after_ebusy = tl->compact_pending;
    tl_mutex_unlock(&tl->maint_mu);
    TEST_ASSERT(pending_after_ebusy);
    tl_stats_t failed = cint_stats(tl);
    TEST_ASSERT_EQ_U64(before.segments_l0, failed.segments_l0);
    TEST_ASSERT_EQ_U64(before.records_estimate, failed.records_estimate);
    TEST_ASSERT_EQ_U64(before.compaction_publish_ebusy, failed.compaction_publish_ebusy);
    TEST_ASSERT_EQ_U64(before.compaction_retries, failed.compaction_retries);

    /* The next step retries the armed request, succeeds, and consumes the
     * flag. (The heuristic cannot fire at threshold 100, so TL_OK here
     * proves the flag drove the retry.) */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));

    tl_mutex_lock(&tl->maint_mu);
    bool pending_after_ok = tl->compact_pending;
    tl_mutex_unlock(&tl->maint_mu);
    TEST_ASSERT(!pending_after_ok);
    TEST_ASSERT(cint_stats(tl).segments_l1 > 0);   /* the retry really compacted */

    tl_close(tl);
}

static size_t g_f118_drops = 0;

static void f118_count_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    (void)ts;
    (void)h;
    g_f118_drops++;
}

/* F-118 (ratchet row M10d): on_drop_handle fires only after a successful
 * compaction publish. A compaction whose publish fails reports no drop; the
 * one that publishes reports each dropped record exactly once. */
TEST_DECLARE(f118_compaction_drops_only_after_publish) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 100;  /* only the explicit request compacts */
    cfg.on_drop_handle = f118_count_drop;
    g_f118_drops = 0;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 40));  /* drops 40 at compaction */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    size_t drops_before = g_f118_drops;

    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_test_force_ebusy_count = 1;  /* the step's publish fails */
    tl_status_t st_failed = tl_maint_step(tl);
    size_t drops_failed = g_f118_drops;
    tl_test_force_ebusy_count = 0;
    tl_status_t st_ok = tl_maint_step(tl);
    size_t drops_total = g_f118_drops;
    tl_close(tl);

    TEST_ASSERT_MSG(drops_before == 0, "trigger not reached: records dropped before compaction");
    TEST_ASSERT_STATUS(TL_EBUSY, st_failed);
    TEST_ASSERT_EQ(0, (long long)drops_failed);  /* nothing was published */
    TEST_ASSERT_STATUS(TL_OK, st_ok);
    TEST_ASSERT_EQ(40, (long long)drops_total);  /* each drop exactly once */
}
#endif /* TL_TEST_HOOKS */

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_compaction_internal_tests(void) {
    /* Compaction trigger tests (3 tests) */
    RUN_TEST(cint_needed_empty);
    RUN_TEST(cint_needed_below_threshold);
    RUN_TEST(cint_needed_at_threshold);

    /* Compaction selection tests (2 tests) */
    RUN_TEST(cint_select_no_l0);
    RUN_TEST(cint_select_selects_all_l0);

    /* Compaction merge tests (6 tests) */
    RUN_TEST(cint_merge_basic);
    RUN_TEST(cint_merge_with_tombstones);
    RUN_TEST(cint_merge_multi_window);
    RUN_TEST(cint_residual_tombstones_preserved_under_window_cap);
    RUN_TEST(cint_residual_tombstones_unbounded);
    RUN_TEST(f118_residual_keeps_a_start_past_the_window);
    RUN_TEST(cint_compaction_respects_input_watermarks);

    /* Compaction publication tests (1 test) */
    RUN_TEST(cint_publish_basic);

    /* Publish against a moved manifest (F-044) */
    RUN_TEST(f044_publish_rebases_over_a_flush);
    RUN_TEST(f044_rebase_keeps_generation_order);
    RUN_TEST(f044_conflicting_publish_is_refused);
#ifdef TL_TEST_HOOKS
    RUN_TEST(f044_flush_in_the_publish_window_waits);
#endif

    /* L1 selection by what the merge changes (F-045) */
    RUN_TEST(f045_cutoff_selects_only_covered_windows);
    RUN_TEST(f045_straggler_selects_one_window);
    RUN_TEST(f045_applied_tombstone_selects_nothing);
    RUN_TEST(f045_record_on_a_window_start_selects_its_window);

    /* The default window widened once for sparse data (F-104) */
    RUN_TEST(f104_sparse_default_window_widens_once);
    RUN_TEST(f104_widening_stops_at_one_page_per_window);
    RUN_TEST(f104_dense_explicit_and_adaptive_keep_their_window);
    RUN_TEST(f104_backfill_then_dense_keeps_the_capped_window);
    RUN_TEST(f205_one_far_record_keeps_the_default_window);
    RUN_TEST(f104_small_first_compaction_widens_when_every_record_is_alone);
    RUN_TEST(f104_stats_report_the_effective_window);

    /* Compaction due on pending tombstones (F-102 item 5) */
    RUN_TEST(f102_tombstones_make_compaction_due);
    RUN_TEST(f102_idle_background_log_folds_deletes);
    RUN_TEST(f102_trigger_write_amplification);

    /* Compaction manual mode tests (1 test) */
    RUN_TEST(cint_manual_mode_explicit_request);

#ifdef TL_TEST_HOOKS
    RUN_TEST(cint_delete_debt_matches_reference);
    RUN_TEST(cint_delete_debt_unbounded_returns_max);
    /* Delete debt extreme range (1 test) */
    RUN_TEST(cint_delete_debt_extreme_range);
    /* A failed publish */
    RUN_TEST(cint_failed_publish_keeps_inputs_and_request);
    RUN_TEST(f118_compaction_drops_only_after_publish);
#endif
}
