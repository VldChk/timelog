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
#include "query/tl_pagespan_iter.h"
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
    ctx.output_min_ts = 0;   /* the output: window [0, 100) */
    ctx.output_max_ts = 0;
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
 * The Default Window From the Data (F-104, F-216, F-205; CP6d)
 *
 * A log without an explicit window_size picks its window from its own
 * timestamps, in ticks, as a log with target_records does: about 65,536
 * records per window (the default target), through the warm-up of epochs
 * (section "The Window From the Data" below). v1.4.0 kept one hour in the
 * unit: sparse data made one L1 segment per record, and ns data written to a
 * ms log one per 3.6 ms. D6 widened it once, at most 24x.
 *===========================================================================*/

#define F104_HOUR ((tl_ts_t)3600 * 1000)   /* one hour, ms: the window at open */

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

/* Flush, then compact to the end: TL_EOF when every step succeeded. */
static tl_status_t f104_fold(tl_timelog_t* tl) {
    tl_status_t st = tl_flush(tl);
    if (st == TL_OK) {
        st = tl_compact(tl);
    }
    while (st == TL_OK) {
        st = tl_maint_step(tl);
    }
    return st;
}

static tl_ts_t f104_window(tl_timelog_t* tl) {
    tl_mutex_lock(&tl->maint_mu);
    tl_ts_t w = tl->effective_window_size;
    tl_mutex_unlock(&tl->maint_mu);
    return w;
}

/* Opens a manual log with the default window, or `window`, and loads n
 * records `step` apart from 0. */
static tl_timelog_t* f104_open_and_load(test_model_t* model, tl_ts_t window, tl_ts_t step, size_t n,
                                        tl_ts_t cutoff) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window;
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

/* An explicit window_size without target_records never changes: 5,000
 * hourly records at an explicit hour stay 5,000 segments of one hour, as in
 * 1.4.0. */
TEST_DECLARE(f104_an_explicit_window_keeps_its_window) {
    test_model_t model = {malloc(5000 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, F104_HOUR, F104_HOUR, 5000, TL_TS_MIN);
    free(model.recs);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the explicit-window log did not load and compact");
    tl_ts_t w = f104_window(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    tl_close(tl);
    TEST_ASSERT_EQ(F104_HOUR, w);
    TEST_ASSERT_EQ(5000, (long long)n_l1);
}

static tl_stats_t f102_stats(tl_timelog_t* tl);

/* CP5-B-3: tl_stats() reports the effective window in every mode, so the
 * picked default can be read back: one hour at open, 65,536 hours once 20,000
 * hourly records compacted (D6's first version reported 0). The EWMA fields
 * read 0 in every mode since 1.5 (F-213). */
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
    tl = f104_open_and_load(&model, 0, F104_HOUR, 20000, TL_TS_MIN);
    free(model.recs);
    TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the sparse records did not load and compact");
    tl_stats_t s = f102_stats(tl);
    tl_ts_t w = f104_window(tl);
    tl_close(tl);

    /* F-213: the EWMA fields read 0 since 1.5, with target_records too */
    cfg.adaptive.target_records = 5000;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t t = 0; t < 1000; t++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, t, (tl_handle_t)(t + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    tl_stats_t s_target = f102_stats(tl);
    tl_close(tl);

    TEST_ASSERT_EQ(F104_HOUR, s_open.adaptive_window);
    TEST_ASSERT_EQ(65536 * F104_HOUR, w);
    TEST_ASSERT_EQ(w, s.adaptive_window);
    TEST_ASSERT_EQ_U64(0, s.adaptive_flush_count);
    TEST_ASSERT_EQ(0, (long long)s.adaptive_failures);
    TEST_ASSERT_EQ_U64(0, s_target.adaptive_flush_count);
    TEST_ASSERT(s_target.adaptive_ewma_density == 0.0);
}

#define F216_H ((tl_ts_t)3600000)
#define F216_T0 ((tl_ts_t)1767225600000)   /* 2026-01-01, ms */

/* Append ts to a manual default log, draining every 16,384 appends. */
static tl_status_t f216_add(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t* h) {
    tl_status_t st = tl_append(tl, ts, ++*h);
    st = (st == TL_EBUSY) ? TL_OK : st;   /* EBUSY: stored */
    if (st == TL_OK && *h % 16384 == 0) {
        while (st == TL_OK) {
            st = tl_maint_step(tl);
        }
        st = (st == TL_EOF) ? TL_OK : st;
    }
    return st;
}

/* The L1 segments of a shape (0 hourly, 1 one per second, 2 a stream after a
 * record at ts 0) written as ms data times mul in a manual default log; 0 on
 * a failure. */
static uint64_t f216_shape(int shape, tl_ts_t mul) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return 0;
    }
    tl_handle_t h = 0;
    tl_status_t st = TL_OK;
    if (shape == 0) {
        for (tl_ts_t i = 0; i < 20000 && st == TL_OK; i++) {
            st = f216_add(tl, (F216_T0 + i * F216_H) * mul, &h);
        }
    } else if (shape == 1) {
        for (tl_ts_t i = 0; i < 50000 && st == TL_OK; i++) {
            st = f216_add(tl, (F216_T0 + i * 1000) * mul, &h);
        }
    } else {
        st = f216_add(tl, 0, &h);
        tl_ts_t t = F216_T0;
        for (int f = 0; f < 8 && st == TL_OK; f++) {
            for (int i = 0; i < 1000 && st == TL_OK; i++, t += 10) {
                st = f216_add(tl, t * mul, &h);
            }
            st = (st == TL_OK) ? tl_flush(tl) : st;
            while (st == TL_OK) {
                st = tl_maint_step(tl);
            }
            st = (st == TL_EOF) ? TL_OK : st;
        }
        for (int i = 0; i < 30000 && st == TL_OK; i++, t += 10) {
            st = f216_add(tl, t * mul, &h);
        }
    }
    uint64_t n_l1 = (st == TL_OK && f104_fold(tl) == TL_EOF) ? tl_manifest_l1_count(tl->manifest) : 0;
    tl_close(tl);
    return n_l1;
}

/* F-216: the same workload as ms, us and ns integers in a default log (the
 * unit left at ms) ends with L1 counts within 2x of each other: the window
 * comes from the data, in ticks. Hourly data takes at most 2 segments. The
 * one-hour default in the unit gave 834 / 20,000 / 20,000 segments for the
 * hourly series, 7 / 579 / 50,000 one per second. */
TEST_DECLARE(f216_the_unit_does_not_change_the_segments) {
    static const tl_ts_t MUL[3] = {1, 1000, 1000000};
    static const char* NAME[3] = {"hourly", "one per second", "a stream after a record at ts 0"};
    char msg[200];
    for (int shape = 0; shape < 3; shape++) {
        uint64_t n[3];
        for (int u = 0; u < 3; u++) {
            n[u] = f216_shape(shape, MUL[u]);
            TEST_ASSERT_MSG(n[u] > 0, "trigger not reached: a shape did not load and compact");
        }
        uint64_t lo = TL_MIN(n[0], TL_MIN(n[1], n[2])), hi = TL_MAX(n[0], TL_MAX(n[1], n[2]));
        snprintf(msg, sizeof msg, "F-216: %s as ms, us and ns: %llu / %llu / %llu L1 segments (want within 2x)",
                 NAME[shape], (unsigned long long)n[0], (unsigned long long)n[1], (unsigned long long)n[2]);
        TEST_ASSERT_MSG(hi <= 2 * lo, msg);
        TEST_ASSERT_MSG(shape != 0 || hi <= 2, msg);
    }
}

/* F-104 (D6's aim, now the picker's): sparse data gets wide windows. 10,000
 * daily records and 20,000 hourly records each fit one L1 segment (65,536
 * days, 65,536 hours). The one-hour default made one segment per record; D6's
 * 24x cap left daily data at 10,000 segments and hourly at 834. */
TEST_DECLARE(f104_sparse_data_gets_wide_windows) {
    static const tl_ts_t STEP[2] = {24 * F104_HOUR, F104_HOUR};
    static const size_t N[2] = {10000, 20000};
    test_model_t model = {malloc(20000 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    uint32_t n_l1[2] = {0, 0};
    bool reads[2] = {false, false};
    for (int k = 0; k < 2; k++) {
        model.len = 0;
        tl_timelog_t* tl = f104_open_and_load(&model, 0, STEP[k], N[k], TL_TS_MIN);
        if (tl != NULL) {
            n_l1[k] = tl_manifest_l1_count(tl->manifest);
            reads[k] = f044_reads_model(tl, &model);
            tl_close(tl);
        }
    }
    free(model.recs);
    for (int k = 0; k < 2; k++) {
        TEST_ASSERT_MSG(n_l1[k] > 0, "trigger not reached: the sparse records did not load and compact");
        TEST_ASSERT_EQ(1, (long long)n_l1[k]);
        TEST_ASSERT_MSG(reads[k], "the log does not read what was written");
    }
}

/* F-104 (D31's aim, now the warm-up's): a small first compaction does not set
 * the grid. 10 records 1 ms apart compact first (a window of 65,536 ms), then
 * 20,000 hourly records double the stored records: their estimate starts an
 * epoch of 65,536 hours past the 10 records, which keep their own. At most 2
 * L1 segments. One hour kept for good made 20,001. */
TEST_DECLARE(f104_small_first_compaction_does_not_set_the_grid) {
    test_model_t model = {malloc(20010 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    tl_timelog_t* tl = f104_open_and_load(&model, 0, 1, 10, TL_TS_MIN);
    if (tl == NULL) {
        free(model.recs);
        TEST_ASSERT_MSG(0, "trigger not reached: the 10 records did not load and compact");
    }
    bool loaded = f104_load(tl, &model, 10 * F104_HOUR, F104_HOUR, 20000, TL_TS_MIN);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);
    free(model.recs);

    TEST_ASSERT_MSG(loaded, "trigger not reached: the 20,000 records did not load and compact");
    char msg[160];
    snprintf(msg, sizeof msg, "F-104: the small first compaction set the grid for the hourly records: %u L1 segments "
             "(want at most 2)", n_l1);
    TEST_ASSERT_MSG(n_l1 <= 2, msg);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* The window and the L1 count of n records over one minute plus `far_rows` records
 * at ts 0 (CP5-V-6's shape: sorted, in 8 contiguous L0 segments, then
 * compacted), in a manual default log. */
static bool f205_run(size_t n, int far_rows, tl_ts_t* w, uint64_t* n_l1) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 1000;
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return false;
    }
    size_t len = n + (size_t)far_rows;
    tl_status_t st = TL_OK;
    for (int s = 0; s < 8 && st == TL_OK; s++) {
        for (size_t i = (size_t)s * len / 8; i < (size_t)(s + 1) * len / 8 && st == TL_OK; i++) {
            tl_ts_t ts = (i < (size_t)far_rows) ? 0 : 100 * F104_HOUR + (tl_ts_t)((i - (size_t)far_rows) * 60000 / n);
            st = tl_append(tl, ts, (tl_handle_t)(i + 1));
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
    }
    st = (st == TL_OK) ? tl_compact(tl) : st;
    while (st == TL_OK) {
        st = tl_maint_step(tl);
    }
    *w = f104_window(tl);
    *n_l1 = tl_manifest_l1_count(tl->manifest);
    tl_close(tl);
    return st == TL_EOF;
}

/* F-205 (CP5-V-6): one far record never sets the grid of a dense log. n dense
 * records over 60 s, plus one at ts 0: the window stays within 2x of the run
 * without it, and L1 holds at most one more segment, at every n of the CP5
 * verifier's sweep. D6 widened to 24 hours when the far records numbered at
 * least the pages (n = 4,100: 1 hour to 24), and the count was not even
 * monotone in n. */
TEST_DECLARE(f205_one_far_record_never_sets_the_grid) {
    static const size_t N[] = {3, 5, 100, 4100, 4616, 7500, 8000, 8200, 20000};
    char msg[200];
    for (size_t k = 0; k < sizeof(N) / sizeof(N[0]); k++) {
        tl_ts_t w0 = 0, w1 = 0;
        uint64_t l0 = 0, l1 = 0;
        TEST_ASSERT_MSG(f205_run(N[k], 0, &w0, &l0) && f205_run(N[k], 1, &w1, &l1),
                        "trigger not reached: a run did not load and compact");
        snprintf(msg, sizeof msg, "F-205: n = %zu: the window %lld and %llu L1 segments without the far record, "
                 "%lld and %llu with it", N[k], (long long)w0, (unsigned long long)l0, (long long)w1,
                 (unsigned long long)l1);
        TEST_ASSERT_MSG(w1 <= 2 * w0 && w0 <= 2 * w1 && l1 <= l0 + 1, msg);
    }
}

/* The L1 segments after cp6d-b-5's shape in a manual default log: 3 loads of
 * 100,000 records, each at one timestamp a day apart and folded, then n
 * records spread over the 3 days, folded; 0 on a failure. */
static uint64_t f235_run(size_t n) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return 0;
    }
    tl_handle_t h = 0;
    tl_status_t st = TL_OK;
    for (tl_ts_t d = 0; d < 3 && st == TL_OK; d++) {
        for (int i = 0; i < 100000 && st == TL_OK; i++) {
            st = f216_add(tl, d * 24 * F104_HOUR, &h);
        }
        st = (st == TL_OK && f104_fold(tl) == TL_EOF) ? TL_OK : TL_EINTERNAL;
    }
    for (size_t i = 0; i < n && st == TL_OK; i++) {
        st = f216_add(tl, 1 + (tl_ts_t)(i * (size_t)(72 * F104_HOUR - 1) / n), &h);
    }
    uint64_t n_l1 = (st == TL_OK && f104_fold(tl) == TL_EOF) ? tl_manifest_l1_count(tl->manifest) : 0;
    tl_close(tl);
    return n_l1;
}

/* F-235: loads stamped at one timestamp size no window. Their fill times are
 * 0, so the log keeps its open-time hour, and the records spread over the 3
 * days later take at most one L1 segment per hour, 72, at n and at 10n. A zero
 * median gave a one-tick window: one segment per later record. */
TEST_DECLARE(f235_one_timestamp_loads_keep_the_open_window) {
    static const size_t N[2] = {1000, 10000};
    uint64_t n_l1[2];
    for (int k = 0; k < 2; k++) {
        n_l1[k] = f235_run(N[k]);
        TEST_ASSERT_MSG(n_l1[k] > 0, "trigger not reached: the loads did not load and compact");
    }
    char msg[160];
    snprintf(msg, sizeof msg, "F-235: %llu L1 segments at 1,000 later records, %llu at 10,000 (want at most 72)",
             (unsigned long long)n_l1[0], (unsigned long long)n_l1[1]);
    TEST_ASSERT_MSG(n_l1[0] <= 72 && n_l1[1] <= 72, msg);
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

/* CP6D-1B-1: delete debt divides a window's deleted ticks by the window's own
 * length. In a grid of two epochs, epoch 0's window [1,000, 2,000) ends at
 * epoch 1's start, 1,500; a delete of [1,000, 1,500) covers it whole: debt
 * 1.0. Divided by the epoch's window size it would read 0.5, as a minute's
 * window read as a share of a day would undercount its deletes 1,440 times. */
TEST_DECLARE(f104_delete_debt_reads_each_window_by_its_own_length) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;   /* no worker reads the grid set below */
    cfg.window_size = 1000;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_grid_t two;
    TEST_ASSERT(tl_grid_split(&tl->grid, 1500, TL_TS_MAX, false, 10, &two));
    tl->grid = two;

    tl_interval_t tombs[1] = {{1000, 1500, false, 1}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&tl->alloc, NULL, 0, tombs, 1, cfg.target_page_bytes, 1, &seg));
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &tl->alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));
    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    double debt = tl_test_compute_delete_debt(tl, m);
    tl_manifest_release(m);
    tl_segment_release(seg);
    tl_close(tl);
    TEST_ASSERT_MSG(fabs(debt - 1.0) < 1e-12,
                    "CP6D-1B-1: a delete over a whole epoch-trimmed window reads a debt below 1.0");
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
 * Shared Pages (F-103, F-108, F-206)
 *
 * A compaction keeps the pages of an L1 segment that its window's new records
 * cannot reach, and builds the window's other pages one at a time as the merge
 * emits them. Counted by page, never timed: pages are immutable, so an L1 page
 * the manifest before a compaction lacks was built by it.
 *===========================================================================*/

static int f103_cmp_ptr(const void* a, const void* b) {
    uintptr_t x = (uintptr_t)*(const tl_page_t* const*)a;
    uintptr_t y = (uintptr_t)*(const tl_page_t* const*)b;
    return (x > y) - (x < y);
}

/* The records of the L1 pages of `a` that no L1 segment of `b` holds. Across a
 * compaction, (before, after) counts the L1 records it rewrote or deleted, and
 * (after, before) the records it wrote. */
static uint64_t f103_records_not_in(const tl_manifest_t* a, const tl_manifest_t* b) {
    size_t n = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(b); i++) {
        n += tl_manifest_l1_get(b, i)->page_count;
    }
    const tl_page_t** pages = (const tl_page_t**)malloc((n + 1) * sizeof(*pages));
    if (pages == NULL) {
        abort();
    }
    n = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(b); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(b, i);
        for (uint32_t p = 0; p < seg->page_count; p++) {
            pages[n++] = seg->catalog.pages[p].page;
        }
    }
    qsort((void*)pages, n, sizeof(*pages), f103_cmp_ptr);
    uint64_t records = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(a); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(a, i);
        for (uint32_t p = 0; p < seg->page_count; p++) {
            const tl_page_t* page = seg->catalog.pages[p].page;
            if (bsearch(&page, (const void*)pages, n, sizeof(*pages), f103_cmp_ptr) == NULL) {
                records += page->count;
            }
        }
    }
    free((void*)pages);
    return records;
}

/* The L1 segments of `before` that `after` still holds although the L0
 * segments of `before` have records in their window: across a compaction of
 * all of L0, the segments it kept as they are (every page kept, every new
 * record of the window deleted). */
static uint64_t f103_stays(const tl_manifest_t* before, const tl_manifest_t* after) {
    uint64_t n = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(before); i++) {
        const tl_segment_t* s = tl_manifest_l1_get(before, i);
        bool still = false;
        bool got = false;
        for (uint32_t j = 0; j < tl_manifest_l1_count(after) && !still; j++) {
            still = tl_manifest_l1_get(after, j) == s;
        }
        for (uint32_t k = 0; k < tl_manifest_l0_count(before) && still && !got; k++) {
            tl_segment_iter_t it;
            tl_record_t rec;
            tl_segment_iter_init(&it, tl_manifest_l0_get(before, k), s->window_start, s->window_end,
                                 s->window_end_unbounded);
            got = tl_segment_iter_next(&it, &rec) == TL_OK;
        }
        n += got;
    }
    return n;
}

/* Flush, then compact all of L0, counted: the L1 records the compaction
 * rewrote, the records it wrote, and the segments it kept as they are. */
typedef struct {
    tl_status_t st;
    uint64_t    rewritten;
    uint64_t    written;
    uint64_t    stays;
} f103_step_t;

static f103_step_t f103_compact(tl_timelog_t* tl) {
    f103_step_t s = {tl_flush(tl), 0, 0, 0};
    tl_manifest_t* before = tl_manifest_acquire(tl->manifest);
    if (s.st == TL_OK) {
        s.st = tl_compact(tl);
    }
    while (s.st == TL_OK) {
        s.st = tl_maint_step(tl);
    }
    s.st = (s.st == TL_EOF) ? TL_OK : s.st;
    s.rewritten = f103_records_not_in(before, tl->manifest);
    s.written = f103_records_not_in(tl->manifest, before);
    s.stays = f103_stays(before, tl->manifest);
    tl_manifest_release(before);
    return s;
}

/* A log in manual mode with 16 records per page (the smallest page). */
static tl_timelog_t* f103_open(tl_ts_t window, size_t page_bytes) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window;
    cfg.target_page_bytes = page_bytes;
    tl_timelog_t* tl = NULL;
    return tl_open(&cfg, &tl) == TL_OK ? tl : NULL;
}

/* True if a snapshot of tl reads ts = from .. to - 1 in order, each with handle
 * ts + 1, and passes tl_validate. */
static bool f103_reads_run(const tl_snapshot_t* snap, tl_ts_t from, tl_ts_t to) {
    tl_iter_t* it = NULL;
    tl_record_t rec;
    tl_ts_t want = from;
    bool ok = tl_validate(snap) == TL_OK && tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
    while (ok && tl_iter_next(it, &rec) == TL_OK) {
        ok = rec.ts == want && rec.handle == (tl_handle_t)(want + 1);
        want++;
    }
    tl_iter_destroy(it);
    return ok && want == to;
}

/* F-103: in-order data compacted into one window. After the first compaction,
 * each one writes its new records and rewrites at most the window's last page,
 * which is short and so never kept (plan-b-7); the window keeps the
 * ceil(records / capacity) pages of a full rewrite. 2M records in 6
 * compactions; 1.4.0 rewrote the whole window every time, 4,999,998 L1
 * records in all. */
TEST_DECLARE(f103_in_order_compactions_keep_the_window_pages) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = (tl_ts_t)1 << 40;          /* one window */
    cfg.memtable_max_bytes = (size_t)64 << 20;   /* a round flushes into one L0 segment */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    const uint64_t cap = tl_page_builder_compute_capacity(tl->config.target_page_bytes);
    enum { N = 2000000, ROUNDS = 6 };
    uint64_t total = 0;
    char msg[240];
    for (int r = 0; r < ROUNDS; r++) {
        uint64_t n = (N - total) / (uint64_t)(ROUNDS - r);
        for (uint64_t i = 0; i < n; i++, total++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)total, (tl_handle_t)(total + 1)));
        }
        f103_step_t s = f103_compact(tl);
        TEST_ASSERT_STATUS(TL_OK, s.st);
        TEST_ASSERT_MSG(tl_manifest_l0_count(tl->manifest) == 0 && tl_manifest_l1_count(tl->manifest) == 1,
                        "trigger not reached: a round did not compact into one L1 segment");
        const tl_segment_t* seg = tl_manifest_l1_get(tl->manifest, 0);
        TEST_ASSERT_EQ_U64(total, seg->record_count);
        TEST_ASSERT_EQ_U64((total + cap - 1) / cap, seg->page_count);
        snprintf(msg, sizeof msg, "F-103: compaction %d rewrote %llu L1 records (want < %llu, the last page) "
                 "and wrote %llu (want %llu new + the rewritten)", r + 1, (unsigned long long)s.rewritten,
                 (unsigned long long)cap, (unsigned long long)s.written, (unsigned long long)n);
        TEST_ASSERT_MSG(s.rewritten < cap && s.written == n + s.rewritten, msg);
    }
    tl_close(tl);
}

/* F-103, plan-b-7: a kept page is never short, so a window keeps the page count
 * of a full rewrite. 1,000 compactions of 100 in-order records into one window:
 * after each the window has ceil(records / capacity) pages (the plan's bound
 * is twice that) and the compaction rewrote less than a page. Keeping the
 * short last page too would add a page per compaction. */
TEST_DECLARE(f103_kept_pages_stay_full) {
    tl_timelog_t* tl = f103_open((tl_ts_t)1 << 40, 0);
    TEST_ASSERT_NOT_NULL(tl);
    const uint64_t cap = tl_page_builder_compute_capacity(tl->config.target_page_bytes);
    uint64_t total = 0;
    char msg[200];
    for (int r = 0; r < 1000; r++) {
        for (int i = 0; i < 100; i++, total++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)total, (tl_handle_t)(total + 1)));
        }
        f103_step_t s = f103_compact(tl);
        TEST_ASSERT_STATUS(TL_OK, s.st);
        TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1, "trigger not reached: no single L1 segment");
        const tl_segment_t* seg = tl_manifest_l1_get(tl->manifest, 0);
        snprintf(msg, sizeof msg, "F-103: compaction %d: %u pages for %llu records (want %llu), rewrote %llu "
                 "(want < %llu)", r + 1, seg->page_count, (unsigned long long)total,
                 (unsigned long long)((total + cap - 1) / cap), (unsigned long long)s.rewritten,
                 (unsigned long long)cap);
        TEST_ASSERT_MSG(seg->page_count == (total + cap - 1) / cap && s.rewritten < cap, msg);
    }
    tl_close(tl);
}

/* F-103, D7: sharing is prefix-only, so a late record keeps the pages before
 * the one it lands in and rewrites the rest of its window. 160 records in 10
 * full pages of 16: a late twin of the 86th record rewrites the 80 records from
 * page 5 on; a record before the window's first one rewrites all of them.
 * 1.4.0 rewrote the whole window both times. */
TEST_DECLARE(f103_late_record_keeps_the_pages_before_it) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 100; ts < 260; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
    TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 &&
                    tl_manifest_l1_get(tl->manifest, 0)->page_count == 10,
                    "trigger not reached: 160 records did not make one segment of 10 pages");

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 185, 9185));
    f103_step_t late = f103_compact(tl);
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 9050));
    f103_step_t early = f103_compact(tl);

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, TL_TS_MIN, 0, true, &count));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, late.st);
    TEST_ASSERT_STATUS(TL_OK, early.st);
    char msg[200];
    snprintf(msg, sizeof msg, "F-103: a late record in page 5 rewrote %llu L1 records (want 80) and wrote %llu "
             "(want 81)", (unsigned long long)late.rewritten, (unsigned long long)late.written);
    TEST_ASSERT_MSG(late.rewritten == 80 && late.written == 81, msg);
    TEST_ASSERT_EQ_U64(161, early.rewritten);
    TEST_ASSERT_EQ_U64(162, early.written);
    TEST_ASSERT_EQ_U64(162, count);
}

/* F-103: a window whose new records were all deleted before the compaction
 * keeps its segment. Its pages are all full, so all of them are kept, and the
 * merge emits nothing for the window: the compaction must keep the segment
 * itself, not drop it and its records. 1.4.0 rewrote it. */
TEST_DECLARE(f103_window_without_new_records_keeps_its_segment) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 100; ts < 132; ts++) {   /* two full pages */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
    TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 &&
                    tl_manifest_l1_get(tl->manifest, 0)->page_count == 2,
                    "trigger not reached: 32 records did not make one segment of 2 pages");
    const tl_segment_t* seg = tl_manifest_l1_get(tl->manifest, 0);

    for (tl_ts_t ts = 200; ts < 210; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 200, 210));
    f103_step_t s = f103_compact(tl);

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    bool reads = f103_reads_run(snap, 100, 132);
    tl_snapshot_release(snap);
    bool kept = tl_manifest_l1_count(tl->manifest) == 1 && tl_manifest_l1_get(tl->manifest, 0) == seg;
    uint32_t l0 = tl_manifest_l0_count(tl->manifest);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, s.st);
    TEST_ASSERT_MSG(reads, "F-103: the window's records are lost or changed");
    TEST_ASSERT_MSG(kept && s.rewritten == 0 && s.written == 0,
                    "F-103: the compaction rewrote a segment it only had to keep");
    TEST_ASSERT_EQ(0, (long long)l0);
}

/* F-103, D19 at a segment's first record (cp6b-a-3, cp6b-c-3): a delete newer
 * than the segment that covers exactly its first record overlaps its records,
 * so the next compaction keeps none of its pages and the record stays deleted.
 * 32 records in 2 full pages, a delete of [100, 101), a record past them. */
TEST_DECLARE(f103_delete_of_the_first_record_keeps_no_page) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 100; ts < 132; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
    TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 &&
                    tl_manifest_l1_get(tl->manifest, 0)->page_count == 2,
                    "trigger not reached: 32 records did not make one segment of 2 pages");
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 101));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 201));
    f103_step_t s = f103_compact(tl);

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    uint64_t count = 0;
    tl_ts_t first = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, TL_TS_MIN, 0, true, &count));
    TEST_ASSERT_STATUS(TL_OK, tl_min_ts(snap, &first));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, s.st);
    char msg[220];
    snprintf(msg, sizeof msg, "F-103: after a delete of the segment's first record the log reads %llu records "
             "from %lld (want 32 from 101) and the compaction rewrote %llu L1 records (want 32: no page kept)",
             (unsigned long long)count, (long long)first, (unsigned long long)s.rewritten);
    TEST_ASSERT_MSG(count == 32 && first == 101 && s.rewritten == 32, msg);
}

/* F-103 (cp6b-c-4): tl_validate checks the layout page sharing rests on: every
 * page of an L1 segment but its last holds the log's page capacity, so the
 * pages a compaction keeps are full. A segment whose first page is short fails
 * it, swapped into a snapshot of a log with 16 records per page. */
TEST_DECLARE(f103_validate_checks_that_l1_pages_are_full) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t r[32];
    for (int i = 0; i < 32; i++) {
        r[i].ts = 100 + i;
        r[i].handle = (tl_handle_t)(i + 1);
    }
    tl_page_t* pages[2] = {NULL, NULL};
    tl_segment_t* seg = NULL;
    tl_manifest_t* bad = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&tl->alloc, r, 15, &pages[0]));   /* short, then 17 */
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&tl->alloc, r + 15, 17, &pages[1]));
    tl_status_t st = tl_segment_build_l1_pages(&tl->alloc, pages, 2, 0, 1000, false, 1, 1, &seg);
    tl_page_release(pages[0], &tl->alloc);
    tl_page_release(pages[1], &tl->alloc);
    TEST_ASSERT_STATUS(TL_OK, st);
    tl_manifest_builder_t b;
    tl_manifest_builder_init(&b, &tl->alloc, NULL);
    st = tl_manifest_builder_add_l1(&b, seg);
    st = (st == TL_OK) ? tl_manifest_builder_build(&b, &bad) : st;
    tl_manifest_builder_destroy(&b);
    tl_segment_release(seg);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_status_t good = tl_validate(snap);
    tl_manifest_t* real = snap->manifest;
    snap->manifest = bad;
    tl_status_t got = tl_validate(snap);
    snap->manifest = real;
    tl_snapshot_release(snap);
    tl_manifest_release(bad);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, good);
    TEST_ASSERT_MSG(got == TL_EINTERNAL, "F-103: tl_validate passed an L1 segment whose first page is short");
}

/* F-103: pages an old segment shares with its successor live as long as either
 * does. A snapshot taken before two shared publishes still reads its old
 * segment whole; once it is released, the newest segment still reads the
 * pages it shares (ASan: no use after free; LSan: no leaked page). */
TEST_DECLARE(f103_old_snapshot_reads_its_shared_pages) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 0; ts < 100; ts++) {   /* 6 full pages and a short one */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
    tl_snapshot_t* old = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &old));
    for (tl_ts_t ts = 100; ts < 300; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        if (ts == 199) {
            TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
        }
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);

    const tl_segment_t* was = tl_manifest_l1_get(tl_snapshot_manifest(old), 0);
    const tl_segment_t* now = tl_manifest_l1_get(tl->manifest, 0);
    bool shared = was != now && was->catalog.pages[0].page == now->catalog.pages[0].page;
    bool old_reads = f103_reads_run(old, 0, 100);
    tl_snapshot_release(old);
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    bool reads = f103_reads_run(snap, 0, 300);
    tl_snapshot_release(snap);
    tl_close(tl);

    TEST_ASSERT_MSG(shared, "F-103: the new segment does not share the old segment's first page");
    TEST_ASSERT_MSG(old_reads, "the old snapshot no longer reads its segment");
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* A reader of f103_readers_share_pages_with_compactions: each snapshot must
 * read ts = 0, 1, 2, ... with handle ts + 1, never fewer than the one before.
 * overlaps counts the reads during which a compaction published (cp6b-c-2). */
typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32* stop;
    uint64_t reads;
    uint64_t overlaps;
    uint64_t bad;
} f103_reader_t;

static void* f103_reader(void* arg) {
    f103_reader_t* r = (f103_reader_t*)arg;
    tl_ts_t last = 0;
    while (tl_atomic_load_acquire_u32(r->stop) == 0) {
        tl_snapshot_t* snap = NULL;
        if (tl_snapshot_acquire(r->tl, &snap) != TL_OK) {
            r->bad++;
            continue;
        }
        uint64_t done = tl_atomic_load_relaxed_u64(&r->tl->compactions_total);
        tl_iter_t* it = NULL;
        tl_record_t rec;
        tl_ts_t n = 0;
        if (tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK) {
            while (tl_iter_next(it, &rec) == TL_OK) {
                r->bad += rec.ts != n || rec.handle != (tl_handle_t)(n + 1);
                n++;
            }
            tl_iter_destroy(it);
        } else {
            r->bad++;
        }
        r->overlaps += tl_atomic_load_relaxed_u64(&r->tl->compactions_total) != done;
        tl_snapshot_release(snap);
        r->bad += n < last;
        last = n;
        r->reads++;
    }
    return NULL;
}

/* F-103 (TSan, ASan): readers iterate their snapshots while compactions
 * publish segments that share pages with the segments those snapshots hold,
 * and release them in any order. At least one read must span a publish. */
TEST_DECLARE(f103_readers_share_pages_with_compactions) {
    tl_timelog_t* tl = f103_open(1 << 20, 256);
    TEST_ASSERT_NOT_NULL(tl);
    tl_atomic_u32 stop;
    tl_atomic_init_u32(&stop, 0);
    f103_reader_t readers[2] = {{tl, &stop, 0, 0, 0}, {tl, &stop, 0, 0, 0}};
    tl_thread_t threads[2];
    int started = 0;
    while (started < 2 && tl_thread_create(&threads[started], f103_reader, &readers[started]) == TL_OK) {
        started++;
    }
    uint64_t shared = 0;   /* compactions that kept pages of the window */
    tl_status_t st = TL_OK;
    for (tl_ts_t ts = 0; ts < 60000 && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        if (st == TL_OK && ts % 300 == 299) {
            f103_step_t s = f103_compact(tl);
            st = s.st;
            shared += s.rewritten < (uint64_t)(ts + 1 - 300);
        }
    }
    tl_atomic_store_release_u32(&stop, 1);
    for (int i = 0; i < started; i++) {
        tl_thread_join(&threads[i], NULL);
    }
    tl_close(tl);

    TEST_ASSERT_EQ(2, started);
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(readers[0].reads > 0 && readers[1].reads > 0, "trigger not reached: a reader read nothing");
    TEST_ASSERT_MSG(shared > 100, "trigger not reached: the compactions shared no pages");
    TEST_ASSERT_MSG(readers[0].overlaps + readers[1].overlaps > 0,
                    "trigger not reached: no read spanned a compaction's publish");
    TEST_ASSERT_EQ_U64(0, readers[0].bad + readers[1].bad);
}

/* The reader of f103_page_release_orders_reads_before_the_free. It signals
 * through relaxed flags only: no order between the threads but the page
 * refcounts'. */
typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32 pinned;
    tl_atomic_u32 shared;
    tl_atomic_u32 released;
    tl_ts_t sum;
    bool ok;
} f103_order_t;

static void f103_wait(tl_atomic_u32* flag) {
    while (tl_atomic_load_relaxed_u32(flag) == 0) {
        tl_thread_yield();
    }
}

static void* f103_order_reader(void* arg) {
    f103_order_t* o = (f103_order_t*)arg;
    tl_snapshot_t* snap = NULL;
    o->ok = tl_snapshot_acquire(o->tl, &snap) == TL_OK;   /* pins S1 */
    tl_atomic_store_relaxed_u32(&o->pinned, 1);
    if (o->ok) {
        f103_wait(&o->shared);                               /* S2 holds S1's pages too */
        tl_iter_t* it = NULL;
        tl_record_t rec;
        o->ok = tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
        while (o->ok && tl_iter_next(it, &rec) == TL_OK) {
            o->sum += rec.ts;                                /* reads page P0 through S1 */
        }
        tl_iter_destroy(it);
        tl_snapshot_release(snap);                           /* S1's last holder: P0 2 -> 1 */
    }
    tl_atomic_store_relaxed_u32(&o->released, 1);
    return NULL;
}

/* F-103 (TSan, cp6b-c-2): the release that frees a shared page orders every
 * other holder's reads of it before the free. A reader pins segment S1 (pages
 * P0-P2, full), the next compaction builds S2 on the same pages, and the reader
 * reads S1 and drops it. Then a delete over P0 makes the main thread's next
 * compaction rewrite the window (D19), and its release of S2 frees P0. The
 * threads hand off through relaxed flags, so the acq_rel decrements of P0's
 * refcount are the only order from the reader's reads to the free: with a
 * relaxed page release TSan reports the race. Elsewhere the test checks that
 * both steps happened. */
TEST_DECLARE(f103_page_release_orders_reads_before_the_free) {
    tl_timelog_t* tl = f103_open(1000, 256);   /* 16 records per page */
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 0; ts < 48; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, f103_compact(tl).st);
    TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 &&
                    tl_manifest_l1_get(tl->manifest, 0)->page_count == 3,
                    "trigger not reached: 48 records did not make one segment of 3 pages");
    uintptr_t p0 = (uintptr_t)tl_manifest_l1_get(tl->manifest, 0)->catalog.pages[0].page;

    f103_order_t o = {.tl = tl};
    tl_atomic_init_u32(&o.pinned, 0);
    tl_atomic_init_u32(&o.shared, 0);
    tl_atomic_init_u32(&o.released, 0);
    tl_thread_t th;
    bool started = tl_thread_create(&th, f103_order_reader, &o) == TL_OK;
    if (started) {
        f103_wait(&o.pinned);
    }
    tl_status_t st = TL_OK;
    for (tl_ts_t ts = 48; ts < 64 && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    st = (st == TL_OK) ? f103_compact(tl).st : st;           /* S2 keeps P0-P2 */
    bool kept = (uintptr_t)tl_manifest_l1_get(tl->manifest, 0)->catalog.pages[0].page == p0;
    tl_atomic_store_relaxed_u32(&o.shared, 1);
    if (started) {
        f103_wait(&o.released);
    }
    st = (st == TL_OK) ? tl_delete_range(tl, 0, 16) : st;   /* newer than S2, over P0 */
    st = (st == TL_OK) ? tl_append(tl, 64, 65) : st;
    st = (st == TL_OK) ? f103_compact(tl).st : st;           /* rewrites the window; S2's release frees P0 */
    bool dropped = (uintptr_t)tl_manifest_l1_get(tl->manifest, 0)->catalog.pages[0].page != p0;
    if (started) {
        tl_thread_join(&th, NULL);
    }
    tl_close(tl);

    TEST_ASSERT(started);
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(o.ok && o.sum == 47 * 48 / 2, "the reader did not read its snapshot whole");
    TEST_ASSERT_MSG(kept, "trigger not reached: the second compaction did not keep S1's pages");
    TEST_ASSERT_MSG(dropped, "trigger not reached: the delete did not make the compaction drop P0");
}

/* A size-tagged counting allocator: live and peak bytes through the log's
 * allocator, independent of the C library. One thread only. */
#define CINT_HDR ((size_t)16)
static size_t g_cint_live, g_cint_peak;
static size_t g_cint_allocs, g_cint_fail_at;   /* the g_cint_fail_at-th allocation fails; 0: none */

static void* cint_malloc(void* ctx, size_t n) {
    (void)ctx;
    if (g_cint_fail_at != 0 && ++g_cint_allocs == g_cint_fail_at) {
        return NULL;
    }
    char* b = (char*)malloc(CINT_HDR + n);
    if (b == NULL) {
        return NULL;
    }
    memcpy(b, &n, sizeof(n));
    g_cint_live += n;
    g_cint_peak = (g_cint_live > g_cint_peak) ? g_cint_live : g_cint_peak;
    return b + CINT_HDR;
}

static void* cint_calloc(void* ctx, size_t k, size_t n) {
    if (n != 0 && k > SIZE_MAX / n) {
        return NULL;
    }
    void* p = cint_malloc(ctx, k * n);
    if (p != NULL) {
        memset(p, 0, k * n);
    }
    return p;
}

static void cint_free(void* ctx, void* p) {
    (void)ctx;
    if (p != NULL) {
        size_t n;
        memcpy(&n, (char*)p - CINT_HDR, sizeof(n));
        g_cint_live -= n;
        free((char*)p - CINT_HDR);
    }
}

static void* cint_realloc(void* ctx, void* p, size_t n) {
    if (p == NULL) {
        return cint_malloc(ctx, n);
    }
    if (g_cint_fail_at != 0 && ++g_cint_allocs == g_cint_fail_at) {
        return NULL;
    }
    size_t old;
    memcpy(&old, (char*)p - CINT_HDR, sizeof(old));
    char* b = (char*)realloc((char*)p - CINT_HDR, CINT_HDR + n);
    if (b == NULL) {
        return NULL;
    }
    memcpy(b, &n, sizeof(n));
    g_cint_live = g_cint_live - old + n;
    g_cint_peak = (g_cint_live > g_cint_peak) ? g_cint_live : g_cint_peak;
    return b + CINT_HDR;
}

static void cint_counting(tl_config_t* cfg) {
    cfg->allocator.malloc_fn = cint_malloc;
    cfg->allocator.calloc_fn = cint_calloc;
    cfg->allocator.realloc_fn = cint_realloc;
    cfg->allocator.free_fn = cint_free;
    g_cint_live = 0;
    g_cint_peak = 0;
}

/* F-108 (b): the merge builds each output page as soon as it holds a page of
 * records, so a window is never collected whole first. Compacting one dense
 * window of 1M random-order records peaks at the inputs, the outputs and one
 * page: about 32 bytes per record (16 per copy). 1.4.0 also held the window in
 * a record vector that doubles: 48.8. */
TEST_DECLARE(f108_compaction_holds_one_page_of_its_window) {
    enum { N = 1000000 };
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = (tl_ts_t)1 << 40;
    cfg.memtable_max_bytes = (size_t)64 << 20;
    cint_counting(&cfg);

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    size_t base = g_cint_live;
    tl_record_t* r = (tl_record_t*)malloc(N * sizeof(*r));   /* the caller's: not counted */
    TEST_ASSERT_NOT_NULL(r);
    uint64_t x = 88172645463325252ull;
    for (size_t i = 0; i < N; i++) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        r[i].ts = (tl_ts_t)(x % N);
        r[i].handle = i + 1;
    }
    tl_status_t st = tl_append_batch(tl, r, N, 0);
    free(r);
    TEST_ASSERT(st == TL_OK || st == TL_EBUSY);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    g_cint_peak = g_cint_live;
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    while ((st = tl_maint_step(tl)) == TL_OK) {
    }
    double peak = (double)(g_cint_peak - base) / N;
    bool one_window = tl_manifest_l1_count(tl->manifest) == 1 && tl_manifest_l0_count(tl->manifest) == 0;
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, st);
    TEST_ASSERT_MSG(one_window, "trigger not reached: the records did not compact into one window");
    char msg[200];
    snprintf(msg, sizeof msg, "F-108: compacting one window of 1M records peaks at %.1f bytes per record "
             "(want <= 36)", peak);
    TEST_ASSERT_MSG(peak <= 36.0, msg);
}

/* One F-206 run: 2^20 records a minute apart flushed and compacted, then 26
 * hours at 10 per second in order, maintenance every 2,000 appends; the window
 * after the backfill, whether it froze, the records each compaction of the
 * stream rewrote and the largest rise above the live bytes in one maintenance
 * step. */
typedef struct {
    tl_status_t st;
    tl_ts_t     window;
    bool        frozen;
    uint64_t    compactions;
    uint64_t    rewritten;
    size_t      rise;
} f206_run_t;

#define F206_HOUR ((tl_ts_t)3600 * 1000)
#define F206_MINUTE ((tl_ts_t)60 * 1000)

static void f206_maint(tl_timelog_t* tl, f206_run_t* run) {
    for (;;) {
        tl_manifest_t* before = tl_manifest_acquire(tl->manifest);
        uint64_t done = tl_atomic_load_relaxed_u64(&tl->compactions_total);
        size_t live = g_cint_live;
        g_cint_peak = live;
        tl_status_t st = tl_maint_step(tl);
        run->rise = TL_MAX(run->rise, g_cint_peak - live);
        if (tl_atomic_load_relaxed_u64(&tl->compactions_total) != done) {
            run->compactions++;
            run->rewritten += f103_records_not_in(before, tl->manifest);
        }
        tl_manifest_release(before);
        if (st != TL_OK) {
            run->st = (st == TL_EOF) ? run->st : st;
            return;
        }
    }
}

static f206_run_t f206_run(tl_ts_t window) {
    f206_run_t run = {TL_OK, 0, false, 0, 0, 0};
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window;
    cfg.memtable_max_bytes = (size_t)64 << 10;   /* a compaction every 21,845 records */
    cint_counting(&cfg);
    tl_timelog_t* tl = NULL;
    run.st = tl_open(&cfg, &tl);
    if (run.st != TL_OK) {
        return run;
    }
    tl_handle_t h = 1;
    for (tl_ts_t i = 0; i < ((tl_ts_t)1 << 20) && run.st == TL_OK; i++) {
        tl_status_t st = tl_append(tl, i * F206_MINUTE, h++);
        run.st = (st == TL_EBUSY) ? tl_flush(tl) : st;
    }
    if (run.st == TL_OK && (run.st = tl_flush(tl)) == TL_OK && (run.st = tl_compact(tl)) == TL_OK) {
        f206_maint(tl, &run);
    }
    run.window = tl->effective_window_size;
    run.frozen = tl->window_grid_frozen;
    run.compactions = 0;
    run.rewritten = 0;
    run.rise = 0;
    tl_ts_t t = ((tl_ts_t)1 << 20) * F206_MINUTE;
    for (int i = 0; i < 26 * 3600 * 10 && run.st == TL_OK; i++, t += 100) {
        tl_status_t st = tl_append(tl, t, h++);
        run.st = (st == TL_EBUSY) ? TL_OK : st;
        if (i % 2000 == 1999) {
            f206_maint(tl, &run);
        }
    }
    if (run.st == TL_OK && (run.st = tl_flush(tl)) == TL_OK) {
        f206_maint(tl, &run);
    }
    tl_close(tl);
    return run;
}

/* F-206 (CP5-B-1), F-103: after a backfill freezes the default window at
 * 65,536 minutes, an in-order stream into it rewrites O(new records) per
 * compaction, like an explicit one-hour window: its records rewritten and its
 * largest rise above the live bytes in one maintenance step stay within 2x of
 * the one-hour run. The CP5 reviewer's shape, scaled (counts, no timer): 2^20
 * records a minute apart, the default warm-up, so the grid freezes (CP6d: with
 * fewer, the stream gets its own epoch and never reaches the wide window), then
 * 26 hours at 10 per second through a 64 KiB memtable. Without shared pages each
 * compaction rewrites the stream's window: 26 times the one-hour run's records
 * and 14 times its rise. */
TEST_DECLARE(f206_backfill_then_dense_rewrites_new_records_only) {
    f206_run_t wide = f206_run(0);
    f206_run_t hour = f206_run(F206_HOUR);
    TEST_ASSERT_STATUS(TL_OK, wide.st);
    TEST_ASSERT_STATUS(TL_OK, hour.st);
    TEST_ASSERT_MSG(wide.window > 24 * F206_HOUR && wide.frozen && hour.window == F206_HOUR,
                    "trigger not reached: the backfill did not freeze the default window above 24 hours");
    TEST_ASSERT_MSG(wide.compactions >= 40 && hour.compactions >= 40,
                    "trigger not reached: fewer than 40 compactions of the dense stream");
    char msg[240];
    snprintf(msg, sizeof msg, "F-206: the default window rewrote %llu records with a largest rise of %zu bytes; "
             "the one-hour window %llu and %zu (want within 2x)", (unsigned long long)wide.rewritten, wide.rise,
             (unsigned long long)hour.rewritten, hour.rise);
    TEST_ASSERT_MSG(wide.rewritten <= 2 * hour.rewritten && wide.rise <= 2 * hour.rise, msg);
}

#ifdef TL_TEST_HOOKS
extern volatile int tl_test_no_page_sharing;   /* tl_compaction.c */

/* Both logs of f103_shared_pages_match_a_full_rewrite read the same records in
 * the same order (ties included) and hold the same L1 page layout. */
static bool f103_same(tl_timelog_t* a, tl_timelog_t* b) {
    const tl_manifest_t* ma = a->manifest;
    const tl_manifest_t* mb = b->manifest;
    bool same = tl_manifest_l1_count(ma) == tl_manifest_l1_count(mb);
    for (uint32_t i = 0; same && i < tl_manifest_l1_count(ma); i++) {
        const tl_segment_t* x = tl_manifest_l1_get(ma, i);
        const tl_segment_t* y = tl_manifest_l1_get(mb, i);
        same = x->window_start == y->window_start && x->record_count == y->record_count &&
               x->page_count == y->page_count;
        for (uint32_t p = 0; same && p < x->page_count; p++) {
            same = x->catalog.pages[p].count == y->catalog.pages[p].count;
        }
    }
    tl_snapshot_t* sa = NULL;
    tl_snapshot_t* sb = NULL;
    tl_iter_t* ia = NULL;
    tl_iter_t* ib = NULL;
    same = same && tl_snapshot_acquire(a, &sa) == TL_OK && tl_snapshot_acquire(b, &sb) == TL_OK &&
           tl_validate(sa) == TL_OK && tl_iter_since(sa, TL_TS_MIN, &ia) == TL_OK &&
           tl_iter_since(sb, TL_TS_MIN, &ib) == TL_OK;
    for (;;) {
        tl_record_t ra, rb;
        tl_status_t st_a = same ? tl_iter_next(ia, &ra) : TL_EOF;
        tl_status_t st_b = same ? tl_iter_next(ib, &rb) : TL_EOF;
        if (st_a != TL_OK || st_b != TL_OK) {
            same = same && st_a == st_b;
            break;
        }
        same = ra.ts == rb.ts && ra.handle == rb.handle;
    }
    tl_iter_destroy(ia);
    tl_iter_destroy(ib);
    tl_snapshot_release(sa);
    tl_snapshot_release(sb);
    return same;
}

/* Append to both logs; a full sealed queue is relieved by a flush. */
static tl_status_t f103_twin_append(tl_timelog_t* tl[2], tl_ts_t ts, tl_handle_t h) {
    for (int i = 0; i < 2; i++) {
        tl_status_t st = tl_append(tl[i], ts, h);
        if (st == TL_EBUSY) {
            st = tl_flush(tl[i]);
        }
        if (st != TL_OK) {
            return st;
        }
    }
    return TL_OK;
}

/* F-103: page sharing changes no result. Two logs get the same operations, one
 * with sharing and one without (the test switch): in-order appends with
 * duplicate timestamps (ties at page edges), late records into the current and
 * older windows, in-order appends below TL_TS_MAX and records at TL_TS_MAX - 1,
 * the largest stamp a record may have (D5; the unbounded window), deletes of old records (no sharing in their window) and of
 * the newest ones. Before a compaction, when the newest window's segment ends
 * on a full page, a delete of the records past it, all of them since the last
 * compaction, makes the compaction keep that segment as it is (every page
 * kept, nothing emitted: cp6b-c-1). After every compaction both read the same
 * records in the same order and hold the same pages per window; the log with
 * sharing never writes more, and writes less in most compactions. */
TEST_DECLARE(f103_shared_pages_match_a_full_rewrite) {
    tl_timelog_t* tl[2] = {f103_open(1000, 256), f103_open(1000, 256)};
    TEST_ASSERT_NOT_NULL(tl[0]);
    TEST_ASSERT_NOT_NULL(tl[1]);
    const uint32_t cap = (uint32_t)tl_page_builder_compute_capacity(tl[0]->config.target_page_bytes);
    uint64_t r = 88172645463325252ull;
    tl_ts_t cur = 0;
    tl_ts_t top = TL_TS_MAX - 1000;   /* a bounded window, then the unbounded one */
    int compactions = 0;
    int fewer = 0;
    uint64_t stays = 0;
    bool same = true;
    bool more = false;
    tl_status_t st = TL_OK;
    for (int op = 0; op < 20000 && st == TL_OK && same && !more; op++) {
        r ^= r << 13; r ^= r >> 7; r ^= r << 17;
        unsigned k = (unsigned)(r % 100);
        tl_ts_t v = (tl_ts_t)((r >> 8) % 5000);
        tl_handle_t h = (tl_handle_t)op + 1;
        if (k < 66) {
            cur += v % 3;                                         /* in order, a third duplicates */
            st = f103_twin_append(tl, cur, h);
        } else if (k < 76) {
            st = f103_twin_append(tl, cur - v % 3000, h);        /* late */
        } else if (k < 80) {
            top = (top > TL_TS_MAX - 5) ? TL_TS_MAX - 1 : top + v % 4;  /* up to TL_TS_MAX - 1, then at it */
            st = f103_twin_append(tl, top, h);
        } else if (k < 87) {
            bool old = k < 84;                                    /* old records, or the newest */
            tl_ts_t a = old ? cur - v : cur - v % 8;
            tl_ts_t b = old ? a + 1 + (tl_ts_t)((r >> 40) % 20) : cur + 1;
            for (int i = 0; i < 2 && st == TL_OK; i++) {
                st = tl_delete_range(tl[i], a, b);
            }
        } else if (k < 94) {
            for (int i = 0; i < 2 && st == TL_OK; i++) {
                st = tl_flush(tl[i]);
            }
        } else {
            const tl_manifest_t* m = tl[0]->manifest;
            size_t w = tl_manifest_l1_find_window(m, cur);
            const tl_segment_t* s = (w < tl_manifest_l1_count(m)) ? tl_manifest_l1_get(m, w) : NULL;
            if (s != NULL && s->catalog.pages[s->page_count - 1].count == cap && s->max_ts < cur) {
                for (int i = 0; i < 2 && st == TL_OK; i++) {
                    st = tl_delete_range(tl[i], s->max_ts + 1, cur + 1);
                }
            }
            f103_step_t with = f103_compact(tl[0]);
            tl_test_no_page_sharing = 1;
            f103_step_t without = f103_compact(tl[1]);
            tl_test_no_page_sharing = 0;
            st = (st != TL_OK) ? st : (with.st != TL_OK) ? with.st : without.st;
            compactions++;
            fewer += with.written < without.written;
            stays += with.stays;
            more = with.written > without.written;
            same = f103_same(tl[0], tl[1]);
        }
    }
    tl_close(tl[0]);
    tl_close(tl[1]);

    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(same, "F-103: the log with shared pages reads or stores differently from a full rewrite");
    TEST_ASSERT_MSG(!more, "F-103: a compaction with shared pages wrote more records than a full rewrite");
    TEST_ASSERT_MSG(compactions > 1000 && fewer > compactions / 2,
                    "trigger not reached: most compactions shared no page");
    TEST_ASSERT_MSG(stays > 0, "trigger not reached: no compaction kept a segment as it is");
}
#endif /* TL_TEST_HOOKS */

/*===========================================================================
 * The Window From the Data (CP6d: F-104, F-221, F-222)
 *
 * A log with target_records sizes its windows from its own timestamps, in
 * ticks: the lower median, over a sample of the stored records, of the time a
 * window's worth of them takes to arrive. During the warm-up (16 windows'
 * worth of records below a target of 65,536) an estimate runs at the first
 * compaction, at each doubling of the stored records and once at the
 * warm-up's end. Once L1 exists it reads L0 alone; a window more than 2x off
 * the one of the epoch that holds the median L0 record starts an epoch in the
 * L1 gap past the last L1 segment that starts at or below that record, and
 * cuts that segment's window to end where the gap starts: the segment is
 * re-declared over the same pages, so no record moves. Then the grid freezes.
 *===========================================================================*/

/* A manual log sized from the data, at most max_inputs L0 segments per
 * compaction (0: no cap). */
static tl_timelog_t* f104_open_target(uint64_t target, uint32_t max_inputs) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.adaptive.target_records = target;
    cfg.max_compaction_inputs = max_inputs;
    tl_timelog_t* tl = NULL;
    return tl_open(&cfg, &tl) == TL_OK ? tl : NULL;
}

/* The L1 segment whose window holds ts, NULL if none (single-threaded logs). */
static const tl_segment_t* f104_l1_at(const tl_timelog_t* tl, tl_ts_t ts) {
    size_t k = tl_manifest_l1_find_window(tl->manifest, ts);
    return k < tl_manifest_l1_count(tl->manifest) ? tl_manifest_l1_get(tl->manifest, k) : NULL;
}

/* The width of the L1 window that holds ts, 0 if none. */
static tl_ts_t f104_l1_width(const tl_timelog_t* tl, tl_ts_t ts) {
    const tl_segment_t* seg = f104_l1_at(tl, ts);
    return seg == NULL ? 0 : seg->window_end - seg->window_start;
}

/* A hand-built manifest: an L1 segment of 32 records from ts 100 at watermark
 * 5, and an L0 delete of its first record at seq tomb_seq. */
static tl_manifest_t* f104_watermark_manifest(tl_timelog_t* tl, tl_seq_t tomb_seq) {
    tl_record_t r[32];
    for (int i = 0; i < 32; i++) {
        r[i] = (tl_record_t){100 + i, (tl_handle_t)(i + 1)};
    }
    tl_interval_t tomb = {100, 101, false, tomb_seq};
    tl_segment_t* l1 = NULL;
    tl_segment_t* l0 = NULL;
    tl_manifest_t* m = NULL;
    tl_status_t st = tl_segment_build_l1(&tl->alloc, r, 32, tl->config.target_page_bytes, 0, 1000, false, 1, 5,
                                         &l1);
    if (st == TL_OK) {
        st = test_segment_build_l0_with_seq(&tl->alloc, NULL, 0, &tomb, 1, tl->config.target_page_bytes, 2,
                                            tomb_seq, &l0);
    }
    if (st == TL_OK) {
        tl_manifest_builder_t b;
        tl_manifest_builder_init(&b, &tl->alloc, NULL);
        st = tl_manifest_builder_add_l1(&b, l1);
        st = (st == TL_OK) ? tl_manifest_builder_add_l0(&b, l0) : st;
        st = (st == TL_OK) ? tl_manifest_builder_build(&b, &m) : st;
        tl_manifest_builder_destroy(&b);
    }
    tl_segment_release(l1);
    tl_segment_release(l0);
    return st == TL_OK ? m : NULL;
}

/* F-104 (CP6d, the cut's rule): tl_validate checks every L0 delete against
 * the L1 segments it overlaps. A delete at or below a segment's watermark was
 * applied when the segment was built, so it covers none of its records; one
 * above it is pending, and may. A cut that took a newer watermark would hide
 * such a delete from the segment's records. */
TEST_DECLARE(f104_validate_checks_the_watermark_across_levels) {
    tl_timelog_t* tl = f103_open(1000, 256);
    TEST_ASSERT_NOT_NULL(tl);
    tl_manifest_t* pending = f104_watermark_manifest(tl, 6);
    tl_manifest_t* applied = f104_watermark_manifest(tl, 5);
    tl_status_t got[2] = {TL_EINTERNAL, TL_OK};
    tl_snapshot_t* snap = NULL;
    if (pending != NULL && applied != NULL && tl_snapshot_acquire(tl, &snap) == TL_OK) {
        tl_manifest_t* real = snap->manifest;
        snap->manifest = pending;
        got[0] = tl_validate(snap);
        snap->manifest = applied;
        got[1] = tl_validate(snap);
        snap->manifest = real;
        tl_snapshot_release(snap);
    }
    tl_manifest_release(pending);
    tl_manifest_release(applied);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, got[0]);
    TEST_ASSERT_MSG(got[1] == TL_EINTERNAL,
                    "F-104: tl_validate passed an L0 delete at an L1 segment's watermark over one of its records");
}

/* The handles of the records at ts in read order, through a range read (the
 * merge path: a point read takes L1 first whatever the generation); -1 if the
 * read failed. */
static int f104_ties(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t* h, int cap) {
    tl_snapshot_t* snap = NULL;
    tl_iter_t* it = NULL;
    tl_record_t rec;
    int n = -1;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return -1;
    }
    if (tl_iter_range(snap, ts - 500, ts + 500, &it) == TL_OK) {
        n = 0;
        while (tl_iter_next(it, &rec) == TL_OK) {
            if (rec.ts == ts && n < cap) {
                h[n++] = rec.handle;
            }
        }
        tl_iter_destroy(it);
    }
    tl_snapshot_release(snap);
    return n;
}

/* True if snap reads exactly n records in order and passes tl_validate. */
static bool f104_reads_n(tl_snapshot_t* snap, uint64_t n) {
    tl_iter_t* it = NULL;
    tl_record_t rec;
    uint64_t got = 0;
    tl_ts_t prev = TL_TS_MIN;
    bool ok = tl_validate(snap) == TL_OK && tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
    while (ok && tl_iter_next(it, &rec) == TL_OK) {
        ok = rec.ts >= prev;
        prev = rec.ts;
        got++;
    }
    tl_iter_destroy(it);
    return ok && got == n;
}

/* F-104 (CP6d): a window change in the warm-up moves no record and changes no
 * read. Target 16, one L0 segment per compaction. 40 records 1,000 apart
 * compact into 3 windows of 16,000; a snapshot is held. Then, each flushed
 * alone: 60 records 1 tick apart from 40,000; a twin at 39,000 of the newest
 * L1 segment's last record (a tie, read L1 first since L1 is older); a delete
 * of [35,000, 38,000), newer than that segment. One step estimates 16 ticks,
 * starts an epoch at 39,001, re-declares [32,000, 48,000) as [32,000, 39,001)
 * over the same pages with the same generation and watermark, and compacts
 * the dense block into 5 windows. A cut with the newest watermark hides the
 * pending delete (101 records); one with a new generation flips the tie. */
TEST_DECLARE(f104_a_cut_changes_no_read) {
    tl_timelog_t* tl = f104_open_target(16, 1);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[128];
    test_model_t model = {recs, 0};
    for (tl_ts_t i = 0; i < 40; i++) {
        f044_append(tl, &model, i * 1000, (tl_handle_t)(i + 1));
    }
    bool history = f104_fold(tl) == TL_EOF && tl_manifest_l1_count(tl->manifest) == 3;
    tl_snapshot_t* held = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &held));
    const tl_segment_t* old = tl_manifest_l1_get(tl->manifest, tl_manifest_l1_count(tl->manifest) - 1);

    for (tl_ts_t i = 0; i < 60; i++) {
        f044_append(tl, &model, 40000 + i, (tl_handle_t)(100 + i));
    }
    tl_status_t st = tl_flush(tl);
    f044_append(tl, &model, 39000, 999);
    st = (st == TL_OK) ? tl_flush(tl) : st;
    st = (st == TL_OK) ? tl_delete_range(tl, 35000, 38000) : st;
    test_model_delete(&model, 35000, 38000);
    st = (st == TL_OK) ? tl_flush(tl) : st;
    tl_handle_t tie0[4] = {0, 0, 0, 0};
    tl_handle_t tie1[4] = {0, 0, 0, 0};
    int n_tie0 = f104_ties(tl, 39000, tie0, 4);

    st = (st == TL_OK) ? tl_compact(tl) : st;
    st = (st == TL_OK) ? tl_maint_step(tl) : st;
    const tl_segment_t* cut = f104_l1_at(tl, 32000);
    bool switched = cut != NULL && cut->window_start == 32000 && cut->window_end == 39001 &&
                    f104_l1_width(tl, 40030) == 16;
    bool same_pages = switched && cut != old && cut->page_count == old->page_count &&
                      cut->generation == old->generation && cut->applied_seq == old->applied_seq;
    for (uint32_t p = 0; same_pages && p < cut->page_count; p++) {
        same_pages = cut->catalog.pages[p].page == old->catalog.pages[p].page;
    }
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    int n_tie1 = f104_ties(tl, 39000, tie1, 4);
    bool held_reads = f104_reads_n(held, 40);
    tl_snapshot_release(held);
    tl_status_t rest = f104_fold(tl);
    bool reads_rest = f044_reads_model(tl, &model);
    tl_close(tl);

    TEST_ASSERT_MSG(history, "trigger not reached: the 40 records did not compact into 3 L1 windows");
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(switched, "trigger not reached: the step did not cut [32,000, 48,000) to [32,000, 39,001) "
                              "and start an epoch of 16-tick windows");
    TEST_ASSERT_MSG(same_pages, "F-104: the cut segment does not hold the old pages with the old generation and "
                                "watermark");
    TEST_ASSERT_EQ(8, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "F-104: the log does not read what was written after the switch (98 records)");
    TEST_ASSERT_MSG(n_tie0 == 2 && n_tie1 == 2 && tie0[0] == tie1[0] && tie0[1] == tie1[1],
                    "F-104: the cut changed the read order of the tie at 39,000");
    TEST_ASSERT_MSG(held_reads, "F-104: the snapshot held across the switch no longer reads its 40 records");
    TEST_ASSERT_STATUS(TL_EOF, rest);
    TEST_ASSERT_MSG(reads_rest, "F-104: the log does not read what was written after the rest");
}

/* The model's first record at or after ts (the model is sorted). */
static size_t f104_lb(const test_model_t* m, tl_ts_t ts) {
    size_t i = 0;
    while (i < m->len && m->recs[i].ts < ts) {
        i++;
    }
    return i;
}

/* Rows of every L1 page in [a, b), or [a, +inf) when unb. */
static size_t f104_l1_rows(const tl_timelog_t* tl, tl_ts_t a, tl_ts_t b, bool unb) {
    size_t n = 0;
    for (uint32_t s = 0; s < tl_manifest_l1_count(tl->manifest); s++) {
        const tl_segment_t* seg = tl_manifest_l1_get(tl->manifest, s);
        for (uint32_t p = 0; p < seg->page_count; p++) {
            const tl_page_t* pg = seg->catalog.pages[p].page;
            for (uint32_t q = 0; q < pg->count; q++) {
                n += pg->ts[q] >= a && (unb || pg->ts[q] < b);
            }
        }
    }
    return n;
}

/* Every read against the model, over every range between two of E's edge
 * timestamps and from each to +inf: iteration in order, both count APIs,
 * page spans of L1 and L0 and of L1 alone (in order), then next_ts, prev_ts
 * and a point lookup at each edge, and min, max and the stats bounds. All
 * records are in segments and no delete is pending. NULL if every read
 * matches, else what the first mismatch read. */
static const char* f104_cut_reads(tl_timelog_t* tl, test_model_t* m, const tl_ts_t* E, size_t ne) {
    static char msg[200];
    qsort(m->recs, m->len, sizeof(tl_record_t), test_record_cmp);
    tl_snapshot_t* sn = NULL;
    if (tl_snapshot_acquire(tl, &sn) != TL_OK || tl_validate(sn) != TL_OK) {
        tl_snapshot_release(sn);
        return "the snapshot or tl_validate failed";
    }
    const char* bad = NULL;
    for (size_t i = 0; i < ne && bad == NULL; i++) {
        for (size_t j = i; j <= ne && bad == NULL; j++) {
            bool unb = j == ne;
            tl_ts_t a = E[i], b = unb ? TL_TS_MAX : E[j];
            size_t lo = f104_lb(m, a), want = (unb ? m->len : f104_lb(m, b)) - lo;
            tl_iter_t* it = NULL;
            tl_record_t got[256];
            size_t n = 0;
            bool ok = (unb ? tl_iter_since(sn, a, &it) : tl_iter_range(sn, a, b, &it)) == TL_OK;
            while (ok && n < 256 && tl_iter_next(it, &got[n]) == TL_OK) {
                ok = n == 0 || got[n].ts >= got[n - 1].ts;
                n++;
            }
            tl_iter_destroy(it);
            qsort(got, n, sizeof got[0], test_record_cmp);
            ok = ok && n == want && (n == 0 || memcmp(got, &m->recs[lo], n * sizeof got[0]) == 0);
            uint64_t c = 0;
            ok = ok && tl_snapshot_count_range(sn, a, unb ? 0 : b, unb, &c) == TL_OK && c == want;
            ok = ok && (unb || a >= b || (tl_count_range(tl, a, b, &c) == TL_OK && c == want));
            for (int l1 = 0; l1 < 2 && ok; l1++) {
                uint32_t fl = (l1 ? (TL_PAGESPAN_SEGMENTS_ONLY | TL_PAGESPAN_INCLUDE_L1) : TL_PAGESPAN_DEFAULT) |
                              (unb ? TL_PAGESPAN_T2_UNBOUNDED : 0);
                tl_pagespan_iter_t* pit = NULL;
                tl_pagespan_view_t v;
                size_t rows = 0;
                tl_ts_t last = TL_TS_MIN;
                tl_status_t st = tl_pagespan_iter_open(tl, a, b, fl, NULL, &pit);
                while (st == TL_OK && (st = tl_pagespan_iter_next(pit, &v)) == TL_OK) {
                    for (uint32_t k = 0; k < v.len; k++, rows++) {
                        ok = ok && v.ts[k] >= a && (unb || v.ts[k] < b) && (!l1 || v.ts[k] >= last);
                        last = v.ts[k];
                    }
                    tl_pagespan_owner_decref(v.owner);
                }
                tl_pagespan_iter_close(pit);
                ok = ok && st == TL_EOF && rows == (l1 ? f104_l1_rows(tl, a, b, unb) : want);
            }
            if (!ok) {
                snprintf(msg, sizeof msg, "a read of [%lld, %lld%s) does not match the model's %zu records",
                         (long long)a, (long long)b, unb ? " +inf" : "", want);
                bad = msg;
            }
        }
        tl_ts_t a = E[i], t = 0;
        size_t lo = f104_lb(m, a), hi = lo;
        while (hi < m->len && m->recs[hi].ts == a) {
            hi++;
        }
        tl_status_t st = tl_next_ts(sn, a, &t);
        bool ok = (hi < m->len) ? (st == TL_OK && t == m->recs[hi].ts) : st == TL_EOF;
        st = tl_prev_ts(sn, a, &t);
        ok = ok && ((lo > 0) ? (st == TL_OK && t == m->recs[lo - 1].ts) : st == TL_EOF);
        tl_iter_t* it = NULL;
        tl_record_t r;
        size_t n = 0;
        ok = ok && tl_iter_point(sn, a, &it) == TL_OK;
        while (ok && tl_iter_next(it, &r) == TL_OK) {
            n++;
        }
        tl_iter_destroy(it);
        if (bad == NULL && !(ok && n == hi - lo)) {
            snprintf(msg, sizeof msg, "next_ts, prev_ts or the point lookup at %lld does not match the model",
                     (long long)a);
            bad = msg;
        }
    }
    tl_ts_t lo = 0, hi = 0;
    tl_stats_t s;
    bool ok = tl_min_ts(sn, &lo) == TL_OK && tl_max_ts(sn, &hi) == TL_OK && tl_stats(sn, &s) == TL_OK &&
              lo == m->recs[0].ts && hi == m->recs[m->len - 1].ts && s.min_ts == lo && s.max_ts == hi &&
              s.records_estimate == m->len;
    tl_snapshot_release(sn);
    return (bad == NULL && !ok) ? "min_ts, max_ts or the stats bounds do not match the model" : bad;
}

/* F-104 (CP6d, cp6d-a-2, b-6, c-3): reads across both edges of a cut window,
 * on CP7's chained L1 source. Target 16, one L0 segment per compaction: 40
 * records 1,000 apart and 16 from 100,000 make 5 L1 windows of 16,000. Then 64
 * records 1 tick apart from 40,000 and a tie at 39,000, each flushed alone:
 * one step cuts [32,000, 48,000) to [32,000, 39,001) and starts an epoch of
 * 16-tick windows up to 96,000, where the old grid resumes. After that step,
 * after records at each edge (31,999 to 96,000) and after a delete across the
 * cut's end, every read over 31 edge timestamps matches the model. A cut one
 * tick early fails its build, one tick late reads right but misses the
 * asserted window, so the test checks the cut, its epoch and every
 * maintenance status. */
TEST_DECLARE(f104_reads_across_a_cut_window) {
    static const tl_ts_t E[] = {TL_TS_MIN, -1, 0, 1, 15999, 16000, 31999, 32000, 32001, 38999, 39000, 39001,
                                39002, 39016, 39017, 39018, 39999, 40000, 40031, 40063, 40064, 40065, 95999, 96000,
                                96001, 111999, 112000, 112001, 127999, 128000, TL_TS_MAX};
    static const tl_ts_t EDGE[] = {39000, 39001, 39016, 39017, 95999, 96000, 31999, 32000};
    const size_t ne = sizeof E / sizeof E[0];
    tl_timelog_t* tl = f104_open_target(16, 1);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[256];
    test_model_t model = {recs, 0};
    tl_handle_t h = 1;
    for (tl_ts_t i = 0; i < 40; i++) {
        f044_append(tl, &model, i * 1000, h++);
    }
    for (tl_ts_t i = 0; i < 16; i++) {
        f044_append(tl, &model, 100000 + i * 1000, h++);
    }
    tl_status_t st = f104_fold(tl);
    bool history = st == TL_EOF && tl_manifest_l1_count(tl->manifest) == 5;
    for (tl_ts_t i = 0; i < 64; i++) {
        f044_append(tl, &model, 40000 + i, h++);
    }
    st = tl_flush(tl);
    f044_append(tl, &model, 39000, h++);
    st = (st == TL_OK) ? tl_flush(tl) : st;
    st = (st == TL_OK) ? tl_compact(tl) : st;
    st = (st == TL_OK) ? tl_maint_step(tl) : st;   /* the estimate, the switch, its cut, one L0 segment */
    const tl_segment_t* cut = f104_l1_at(tl, 32000);
    tl_ts_t origin = 0, start[4] = {0}, size[4] = {0};
    uint32_t n_epochs = tl_test_grid(tl, &origin, start, size, 4);
    bool switched = st == TL_OK && cut != NULL && cut->window_start == 32000 && cut->window_end == 39001 &&
                    !cut->window_end_unbounded && n_epochs >= 2 && start[1] == 39001 && size[1] == 16 &&
                    tl_manifest_l0_count(tl->manifest) > 0;
    const char* step = switched ? f104_cut_reads(tl, &model, E, ne) : NULL;
    st = switched ? f104_fold(tl) : st;
    for (size_t i = 0; i < sizeof EDGE / sizeof EDGE[0]; i++) {
        f044_append(tl, &model, EDGE[i], h++);
    }
    st = (st == TL_EOF) ? f104_fold(tl) : st;
    const char* edges = (st == TL_EOF) ? f104_cut_reads(tl, &model, E, ne) : NULL;
    st = (st == TL_EOF) ? tl_delete_range(tl, 38999, 39002) : st;
    test_model_delete(&model, 38999, 39002);
    st = (st == TL_OK) ? f104_fold(tl) : st;
    const char* del = (st == TL_EOF) ? f104_cut_reads(tl, &model, E, ne) : NULL;
    tl_close(tl);

    TEST_ASSERT_MSG(history, "trigger not reached: the 56 records did not compact into 5 L1 windows");
    TEST_ASSERT_MSG(switched, "trigger not reached: the step did not cut [32,000, 48,000) to [32,000, 39,001) "
                              "with an epoch of 16-tick windows at 39,001");
    TEST_ASSERT_STATUS(TL_EOF, st);
    TEST_ASSERT_MSG(step == NULL, step);
    TEST_ASSERT_MSG(edges == NULL, edges);
    TEST_ASSERT_MSG(del == NULL, del);
}

/* F-104 (CP6d 2.6), the white-box twin of f044_publish_rebases_over_a_flush:
 * a cut publishes through tl_compact_publish, so it rebases over a flush that
 * lands between its build and its publish, after one lost compare. The
 * flushed L0 segment stays, and the newest L1 segment is re-declared as
 * [2,000, 2,901) over its own pages. No thread: a flush started from
 * tl_test_publish_hook would wait for the publish (CP5-A-1). */
TEST_DECLARE(f104_cut_rebases_over_a_flush) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t recs[32];
    test_model_t model = {recs, 0};
    for (tl_ts_t ts = 1000; ts < 3000; ts += 100) {
        f044_append(tl, &model, ts, (tl_handle_t)(ts + 1));
    }
    TEST_ASSERT_EQ(TL_EOF, f104_fold(tl));
    TEST_ASSERT_EQ(2, (long long)tl_manifest_l1_count(tl->manifest));   /* windows 1 and 2 */
    tl_segment_t* old = tl_manifest_l1_get(tl->manifest, 1);
    uintptr_t old_id = (uintptr_t)old;   /* old is freed with the context once the cut is live */
    const tl_page_t* page0 = old->catalog.pages[0].page;

    tl_compact_ctx_t ctx;
    TEST_ASSERT_STATUS(TL_OK, tl_compact_cut_init(&ctx, tl, old, old->max_ts + 1));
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
    TEST_ASSERT_EQ(2, (long long)tl_manifest_l1_count(tl->manifest));
    const tl_segment_t* cut = tl_manifest_l1_get(tl->manifest, 1);
    TEST_ASSERT((uintptr_t)cut != old_id);
    TEST_ASSERT_EQ(2000, cut->window_start);
    TEST_ASSERT_EQ(2901, cut->window_end);
    TEST_ASSERT_PTR_EQ(page0, cut->catalog.pages[0].page);
    TEST_ASSERT_MSG(f044_reads_model(tl, &model), "the log does not read what was written");
    tl_close(tl);
}

/* The epoch count of tl's grid. */
static uint32_t f104_epochs(tl_timelog_t* tl) {
    tl_ts_t origin, start[TL_GRID_MAX], size[TL_GRID_MAX];
    return tl_test_grid(tl, &origin, start, size, TL_GRID_MAX);
}

/* F-104 (CP6d): the warm-up's cadence. Target 64, so the warm-up ends at 16
 * windows' worth, 1,024 records. 128 records 1,000 apart estimate 64,000 (one
 * epoch). 100 records 10 apart below a doubling (228 stored) keep the grid;
 * 100 more past it (328) estimate 640 and switch (two epochs). 700 more at
 * that density reach the warm-up's end (1,028): within 2x, so the grid stays,
 * and freezes. Then 1,100 records 1,000 apart double the stored records and
 * keep it. tl_validate and a model scan follow each step. */
TEST_DECLARE(f104_warmup_switches_once_per_doubling) {
    static const struct { tl_ts_t from, step; int n; uint32_t epochs; } STEP[5] = {
        {0, 1000, 128, 1}, {200000, 10, 100, 1}, {300000, 10, 100, 2}, {400000, 10, 700, 2},
        {1000000, 1000, 1100, 2}};
    tl_timelog_t* tl = f104_open_target(64, 0);
    TEST_ASSERT_NOT_NULL(tl);
    test_model_t model = {malloc(2200 * sizeof(tl_record_t)), 0};
    TEST_ASSERT_NOT_NULL(model.recs);
    uint32_t epochs[5] = {0, 0, 0, 0, 0};
    bool ok[5] = {false, false, false, false, false};
    tl_handle_t h = 1;
    for (int k = 0; k < 5; k++) {
        for (int i = 0; i < STEP[k].n; i++) {
            f044_append(tl, &model, STEP[k].from + i * STEP[k].step, h++);
        }
        ok[k] = f104_fold(tl) == TL_EOF && f044_reads_model(tl, &model);
        epochs[k] = f104_epochs(tl);
    }
    tl_close(tl);
    free(model.recs);
    char msg[160];
    for (int k = 0; k < 5; k++) {
        snprintf(msg, sizeof msg, "F-104: after step %d the grid holds %u epochs, want %u", k + 1, epochs[k],
                 STEP[k].epochs);
        TEST_ASSERT_MSG(ok[k], "the log does not compact or read what was written");
        TEST_ASSERT_MSG(epochs[k] == STEP[k].epochs, msg);
    }
}

/* A reader of f104_switch_beside_readers: each snapshot must pass tl_validate
 * and read its records in order, never fewer than the one before. */
static void* f104_reader(void* arg) {
    f103_reader_t* r = (f103_reader_t*)arg;
    uint64_t last = 0;
    while (tl_atomic_load_acquire_u32(r->stop) == 0) {
        tl_snapshot_t* snap = NULL;
        if (tl_snapshot_acquire(r->tl, &snap) != TL_OK) {
            r->bad++;
            continue;
        }
        tl_iter_t* it = NULL;
        tl_record_t rec;
        uint64_t n = 0;
        tl_ts_t prev = TL_TS_MIN;
        if (tl_validate(snap) == TL_OK && tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK) {
            while (tl_iter_next(it, &rec) == TL_OK) {
                r->bad += rec.ts < prev;
                prev = rec.ts;
                n++;
            }
            tl_iter_destroy(it);
        } else {
            r->bad++;
        }
        tl_snapshot_release(snap);
        r->bad += n < last;
        last = n;
        r->reads++;
    }
    return NULL;
}

/* F-104 (CP6d, TSan, ASan): a switch and its cut beside readers, on the
 * background worker. Target 4,096: 3,000 records 10^6 apart compact into one
 * window; then 100,000 records 1 tick apart past them, flushed every 2,000,
 * while two readers validate and scan. An estimate past the first doubling
 * starts an epoch of about 4,096 ticks and cuts the history's window; the
 * cut may rebase over a flush (f104_cut_rebases_over_a_flush). Then a final
 * request, and a liveness poll until L0 is empty or a step fails: a switch
 * that cut nothing fails every later compaction (H-14), and L0 keeps
 * growing. */
TEST_DECLARE(f104_switch_beside_readers) {
    enum { HISTORY = 3000, DENSE = 100000 };
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.adaptive.target_records = 4096;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t st = TL_OK;
    tl_handle_t h = 0;
    for (tl_ts_t i = 0; i < HISTORY && st == TL_OK; i++) {
        st = tl_append(tl, i * 1000000, ++h);
    }
    st = (st == TL_OK) ? tl_flush(tl) : st;
    tl_stats_t s = f102_stats(tl);
    for (int i = 0; i < 10000 && st == TL_OK && s.segments_l1 == 0; i++) {   /* liveness poll */
        st = tl_compact(tl);
        tl_sleep_ms(1);
        s = f102_stats(tl);
    }
    bool history = st == TL_OK && s.segments_l1 > 0;

    tl_atomic_u32 stop;
    tl_atomic_init_u32(&stop, 0);
    f103_reader_t readers[2] = {{tl, &stop, 0, 0, 0}, {tl, &stop, 0, 0, 0}};
    tl_thread_t threads[2];
    int started = 0;
    while (history && started < 2 &&
           tl_thread_create(&threads[started], f104_reader, &readers[started]) == TL_OK) {
        started++;
    }
    tl_ts_t t0 = (tl_ts_t)HISTORY * 1000000;
    for (tl_ts_t i = 0; history && i < DENSE && st == TL_OK; i++) {
        st = tl_append(tl, t0 + i, ++h);
        st = (st == TL_EBUSY) ? TL_OK : st;   /* EBUSY: stored */
        if (st == TL_OK && i % 2000 == 1999) {
            st = tl_flush(tl);
        }
    }
    st = (st == TL_OK) ? tl_flush(tl) : st;
    tl_atomic_store_release_u32(&stop, 1);
    for (int i = 0; i < started; i++) {
        tl_thread_join(&threads[i], NULL);
    }
    s = f102_stats(tl);
    for (int i = 0; i < 10000 && st == TL_OK && s.segments_l0 > 0 && s.maint_failures == 0; i++) {
        st = tl_compact(tl);   /* liveness poll: the worker drains L0 or fails a step */
        tl_sleep_ms(1);
        s = f102_stats(tl);
    }
    st = (st == TL_OK) ? tl_maint_stop(tl) : st;
    s = f102_stats(tl);
    tl_ts_t dense_width = f104_l1_width(tl, t0 + DENSE / 2);
    tl_snapshot_t* snap = NULL;
    bool reads = tl_snapshot_acquire(tl, &snap) == TL_OK && f104_reads_n(snap, HISTORY + DENSE);
    tl_snapshot_release(snap);
    tl_close(tl);

    TEST_ASSERT_MSG(history, "trigger not reached: the history did not compact into L1");
    TEST_ASSERT_EQ(2, started);
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(readers[0].reads > 0 && readers[1].reads > 0, "trigger not reached: a reader read nothing");
    TEST_ASSERT_EQ_U64(0, readers[0].bad + readers[1].bad);
    TEST_ASSERT_EQ_U64(0, s.maint_failures);
    TEST_ASSERT_EQ_U64(0, s.segments_l0);
    TEST_ASSERT_MSG(dense_width > 0 && dense_width < 1000000,
                    "trigger not reached: no switch, the dense records share the history's window");
    TEST_ASSERT_MSG(reads, "F-104: the log does not read every record after the switch");
}

/* F-104 (CP6d): a history loaded below live data keeps both grids. Target 16:
 * 64 records 1 tick apart at 10^9 compact into 4 windows of 16; then 128
 * records 10^6 apart from 0, below every L1 segment, double the stored
 * records: their estimate, 16,000,000, starts epoch 0 below the live data,
 * aligned at its first window, where the old grid resumes. A late record at
 * 10^9 + 5 compacts into its own window. Without the resume, its window spans
 * the live data's segments and the publish fails (H-14). */
TEST_DECLARE(f104_history_below_live_data_keeps_both_grids) {
    tl_timelog_t* tl = f104_open_target(16, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[200];
    test_model_t model = {recs, 0};
    const tl_ts_t t0 = 1000000000;
    for (tl_ts_t i = 0; i < 64; i++) {
        f044_append(tl, &model, t0 + i, (tl_handle_t)(i + 1));
    }
    tl_status_t live = f104_fold(tl);
    for (tl_ts_t i = 0; i < 128; i++) {
        f044_append(tl, &model, i * 1000000, (tl_handle_t)(100 + i));
    }
    tl_status_t below = f104_fold(tl);
    tl_ts_t below_width = f104_l1_width(tl, 0);
    f044_append(tl, &model, t0 + 5, 999);
    tl_status_t late = f104_fold(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, live);
    TEST_ASSERT_STATUS(TL_EOF, below);
    TEST_ASSERT_MSG(below_width == 16000000,
                    "trigger not reached: the history below the live data did not get its own epoch");
    TEST_ASSERT_STATUS(TL_EOF, late);
    TEST_ASSERT_EQ(13, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "F-104: the log does not read what was written (193 records)");
}

/* F-104 (CP6d): once L1 exists, an estimate reads L0 alone, so new data gets a
 * window of its own. Target 16: 64 records 10^6 apart compact into 4 windows
 * of 16,000,000; 64 records 1 tick apart past them double the stored records
 * and land in 5 windows of 16 ticks. Sampling L1 too, the history's fill
 * times win the median and the dense block shares the history's window. */
TEST_DECLARE(f104_an_epoch_is_sized_from_l0) {
    tl_timelog_t* tl = f104_open_target(16, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[160];
    test_model_t model = {recs, 0};
    for (tl_ts_t i = 0; i < 64; i++) {
        f044_append(tl, &model, i * 1000000, (tl_handle_t)(i + 1));
    }
    tl_status_t history = f104_fold(tl);
    tl_ts_t history_width = f104_l1_width(tl, 0);
    for (tl_ts_t i = 0; i < 64; i++) {
        f044_append(tl, &model, 64000000 + i, (tl_handle_t)(100 + i));
    }
    tl_status_t dense = f104_fold(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    tl_ts_t dense_width = f104_l1_width(tl, 64000030);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, history);
    TEST_ASSERT_STATUS(TL_EOF, dense);
    TEST_ASSERT_MSG(dense_width == 16, "trigger not reached: the dense block shares the history's window");
    TEST_ASSERT_EQ(16000000, history_width);
    TEST_ASSERT_EQ(9, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* F-104 (CP6d): the epoch starts where the median L0 record lands, so far
 * records cannot place it. Target 16: 40 records 1,000 apart and one at 10^15
 * compact into 3 windows of 16,000 and the far record's; then 60 records 1
 * tick apart from 40,000 and a second far record at 10^15 + 1,000. The
 * estimate, 16, starts an epoch past the history: 9 L1 segments, the dense
 * block's in windows of 16. With the newest L0 record as the head, the epoch
 * starts past the far record and the dense block keeps 16,000 (5 segments).
 * The EWMA took the first flush's span: a window of 3.9 x 10^14 for all. */
TEST_DECLARE(f104_far_records_do_not_place_the_epoch) {
    tl_timelog_t* tl = f104_open_target(16, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[128];
    test_model_t model = {recs, 0};
    const tl_ts_t far_ts = 1000000000000000;
    for (tl_ts_t i = 0; i < 40; i++) {
        f044_append(tl, &model, i * 1000, (tl_handle_t)(i + 1));
    }
    f044_append(tl, &model, far_ts, 100);
    tl_status_t history = f104_fold(tl);
    for (tl_ts_t i = 0; i < 60; i++) {
        f044_append(tl, &model, 40000 + i, (tl_handle_t)(1000 + i));
    }
    f044_append(tl, &model, far_ts + 1000, 101);
    tl_status_t dense = f104_fold(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    tl_ts_t dense_width = f104_l1_width(tl, 40030);
    bool reads = f044_reads_model(tl, &model);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, history);
    TEST_ASSERT_STATUS(TL_EOF, dense);
    TEST_ASSERT_EQ(16, dense_width);
    TEST_ASSERT_EQ(9, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "the log does not read what was written (102 records)");
}

/* The L1 windows of tl, as (start, end) pairs; their count. */
static int f104_windows(const tl_timelog_t* tl, tl_ts_t* w, int cap) {
    int n = 0;
    for (uint32_t i = 0; i < tl_manifest_l1_count(tl->manifest) && n + 1 < cap; i++) {
        w[n++] = tl_manifest_l1_get(tl->manifest, i)->window_start;
        w[n++] = tl_manifest_l1_get(tl->manifest, i)->window_end;
    }
    return n;
}

/* The setup of an estimating step on a fresh log with the failing allocator:
 * shape 0, 20,000 hourly records as ns integers, target 65,536 (the default
 * from commit 2), whose first compaction estimates; shape 1, the switching
 * step of f104_a_cut_changes_no_read. */
static tl_timelog_t* f104_enomem_setup(int shape) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.adaptive.target_records = shape == 0 ? 65536 : 16;
    cfg.max_compaction_inputs = shape == 0 ? 0 : 1;
    cint_counting(&cfg);
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return NULL;
    }
    tl_status_t st = TL_OK;
    if (shape == 0) {
        const tl_ts_t hour = (tl_ts_t)3600 * 1000000000;
        for (tl_ts_t i = 0; i < 20000 && st == TL_OK; i++) {
            st = tl_append(tl, (tl_ts_t)1700000000 * 1000000000 + i * hour, (tl_handle_t)(i + 1));
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
    } else {
        for (tl_ts_t i = 0; i < 40 && st == TL_OK; i++) {
            st = tl_append(tl, i * 1000, (tl_handle_t)(i + 1));
        }
        st = (st == TL_OK && f104_fold(tl) == TL_EOF) ? TL_OK : TL_EINTERNAL;
        for (tl_ts_t i = 0; i < 60 && st == TL_OK; i++) {
            st = tl_append(tl, 40000 + i, (tl_handle_t)(100 + i));
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
        st = (st == TL_OK) ? tl_append(tl, 39000, 999) : st;
        st = (st == TL_OK) ? tl_flush(tl) : st;
        st = (st == TL_OK) ? tl_delete_range(tl, 35000, 38000) : st;
        st = (st == TL_OK) ? tl_flush(tl) : st;
    }
    st = (st == TL_OK) ? tl_compact(tl) : st;
    if (st != TL_OK) {
        tl_close(tl);
        return NULL;
    }
    return tl;
}

/* True if tl reads n records in order and passes tl_validate. */
static bool f104_live(tl_timelog_t* tl, uint64_t n) {
    tl_snapshot_t* snap = NULL;
    bool ok = tl_snapshot_acquire(tl, &snap) == TL_OK && f104_reads_n(snap, n);
    tl_snapshot_release(snap);
    return ok;
}

/* F-104 (CP6d, F-069): every allocation of an estimating step fails in turn,
 * on a fresh log each time. The step returns TL_ENOMEM before any commit, cut
 * or merge, the log reads what it held, and the retry reaches the L1 windows
 * of the run without a failure: 1 segment for the hourly ns series, 8 for the
 * switching step. A picker that took a failed sample buffer for "no estimate"
 * built L1 on the open-time window, 3.6 ms here: 20,000 segments for good. */
TEST_DECLARE(f104_enomem_in_an_estimating_step_changes_nothing) {
    static const uint64_t want[2] = {20000, 98};
    char msg[200];
    for (int shape = 0; shape < 2; shape++) {
        tl_ts_t ref[64];
        tl_timelog_t* tl = f104_enomem_setup(shape);
        TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the estimating step's setup failed");
        tl_status_t st = TL_OK;
        while (st == TL_OK) {
            st = tl_maint_step(tl);
        }
        int n_ref = f104_windows(tl, ref, 64);
        bool ref_ok = st == TL_EOF && f104_live(tl, want[shape]);
        tl_close(tl);
        TEST_ASSERT_MSG(ref_ok, "the run without a failure did not compact or read");
        TEST_ASSERT_MSG(n_ref == (shape == 0 ? 2 : 16),
                        shape == 0 ? "the hourly ns series did not compact into one window"
                                   : "trigger not reached: the step did not switch (8 L1 windows)");
        size_t k = 1;
        for (; k < 1000; k++) {
            tl = f104_enomem_setup(shape);
            TEST_ASSERT_MSG(tl != NULL, "trigger not reached: the estimating step's setup failed");
            g_cint_allocs = 0;
            g_cint_fail_at = k;
            st = tl_maint_step(tl);
            g_cint_fail_at = 0;
            bool failed = g_cint_allocs >= k;
            tl_status_t later_flush = tl_flush(tl);   /* a failed publish leaves no request up (F-214) */
            bool held = f104_live(tl, want[shape]);
            tl_status_t end = TL_OK;
            while (end == TL_OK) {
                end = tl_maint_step(tl);
            }
            tl_ts_t w[64];
            int n_w = f104_windows(tl, w, 64);
            bool converged = end == TL_EOF && f104_live(tl, want[shape]) && n_w == n_ref &&
                             memcmp(w, ref, (size_t)n_w * sizeof(*w)) == 0;
            tl_close(tl);
            if (!failed) {
                break;   /* k is past the step's last allocation */
            }
            snprintf(msg, sizeof msg, "shape %d, allocation %zu failed: the step returned %s (want ENOMEM), "
                     "the log read %s, the retry %s", shape, k, tl_strerror(st), held ? "right" : "wrong",
                     converged ? "converged" : "did not converge to the run without a failure");
            TEST_ASSERT_MSG(st == TL_ENOMEM && held && converged && later_flush == TL_OK, msg);
        }
        TEST_ASSERT_MSG(k > 1 && k < 1000, "trigger not reached: the step made no allocation, or too many");
    }
}

/* F-221: with adaptive sizing the window came from the first flush alone: one
 * record at ts 0 before a stream made a 229-year window, one L1 segment that
 * every compaction rewrites. Target 4,096: the record at 0, 8 flushes of 1,000
 * records 10 ms apart (each flush compacted), then 20,000 more. The median
 * fill time ignores the far record: 40,960 ms, 9 segments. The history's own
 * window is asserted too: with the longest fill time a later estimate still
 * switches the stream to 40,960, while the history keeps 229 years. */
TEST_DECLARE(f221_one_record_at_ts0_does_not_set_the_adaptive_window) {
    tl_timelog_t* tl = f104_open_target(4096, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_status_t st = tl_append(tl, 0, 1);
    tl_ts_t t = (tl_ts_t)1767225600000;   /* 2026-01-01, ms */
    tl_handle_t h = 2;
    for (int f = 0; f < 8 && st == TL_OK; f++) {
        for (int i = 0; i < 1000 && st == TL_OK; i++, t += 10) {
            st = tl_append(tl, t, h++);
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
        while (st == TL_OK) {
            st = tl_maint_step(tl);
        }
        st = (st == TL_EOF) ? TL_OK : st;
    }
    for (int i = 0; i < 20000 && st == TL_OK; i++, t += 10) {
        st = tl_append(tl, t, h++);
    }
    tl_status_t end = (st == TL_OK) ? f104_fold(tl) : st;
    tl_ts_t w = f104_window(tl);
    tl_ts_t w_history = f104_l1_width(tl, (tl_ts_t)1767225600000);   /* the first flush's first record */
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f104_live(tl, 28001);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, end);
    TEST_ASSERT_EQ(40960, w);
    TEST_ASSERT_EQ(40960, w_history);
    TEST_ASSERT_EQ(9, (long long)n_l1);
    TEST_ASSERT_MSG(reads, "the log does not read what was written");
}

/* F-222: a window past int64 fell back to one hour in the unit. Ns data in an
 * ms log at target 65,536, the F-221 shape: the EWMA overflowed to 3,600,000
 * ticks (3.6 ms): 28,001 one-record segments; the picker gives 655.36 s and 2.
 * Three records spanning int64 saturate the window at TL_TS_MAX. */
TEST_DECLARE(f222_an_estimate_past_int64_saturates) {
    tl_timelog_t* tl = f104_open_target(65536, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_status_t st = tl_append(tl, 0, 1);
    tl_ts_t t = (tl_ts_t)1767225600000;   /* 2026-01-01, ms; written as ns */
    tl_handle_t h = 2;
    for (int f = 0; f < 8 && st == TL_OK; f++) {
        for (int i = 0; i < 1000 && st == TL_OK; i++, t += 10) {
            st = tl_append(tl, t * 1000000, h++);
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
        while (st == TL_OK) {
            st = tl_maint_step(tl);
        }
        st = (st == TL_EOF) ? TL_OK : st;
    }
    for (int i = 0; i < 20000 && st == TL_OK; i++, t += 10) {
        st = tl_append(tl, t * 1000000, h++);
    }
    tl_status_t end = (st == TL_OK) ? f104_fold(tl) : st;
    tl_ts_t w_ns = f104_window(tl);
    uint32_t l1_ns = tl_manifest_l1_count(tl->manifest);
    tl_close(tl);

    tl = f104_open_target(65536, 0);
    TEST_ASSERT_NOT_NULL(tl);
    st = tl_append(tl, TL_TS_MIN, 1);
    st = (st == TL_OK) ? tl_append(tl, 0, 2) : st;
    st = (st == TL_OK) ? tl_append(tl, TL_TS_MAX - 1, 3) : st;   /* the largest stamp (D5) */
    tl_status_t end3 = (st == TL_OK) ? f104_fold(tl) : st;
    tl_ts_t w3 = f104_window(tl);
    bool reads3 = f104_live(tl, 3);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, end);
    TEST_ASSERT_EQ((tl_ts_t)655360000000, w_ns);
    TEST_ASSERT_EQ(2, (long long)l1_ns);
    TEST_ASSERT_STATUS(TL_EOF, end3);
    TEST_ASSERT_EQ(TL_TS_MAX, w3);
    TEST_ASSERT_MSG(reads3, "the log does not read its three records");
}

/* F-222 (CP6d): no switch starts past TL_TS_MAX. Target 16: 40 records 1,000
 * apart compact into 3 windows of 16,000; TL_TS_MAX - 1,000 and TL_TS_MAX - 1,
 * the largest stamp (D5), into the top window; then 60 records 1 tick apart
 * from TL_TS_MAX - 999 double the stored records. Their estimate, 16, is 1,000x
 * off, but the L1 segment below the head reaches TL_TS_MAX - 1: the only gap
 * past it starts at TL_TS_MAX, where no record can be, and the grid stays. */
TEST_DECLARE(f222_no_switch_past_ts_max) {
    tl_timelog_t* tl = f104_open_target(16, 0);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t recs[128];
    test_model_t model = {recs, 0};
    for (tl_ts_t i = 0; i < 40; i++) {
        f044_append(tl, &model, i * 1000, (tl_handle_t)(i + 1));
    }
    tl_status_t history = f104_fold(tl);
    f044_append(tl, &model, TL_TS_MAX - 1000, 100);
    f044_append(tl, &model, TL_TS_MAX - 1, 101);
    tl_status_t top = f104_fold(tl);
    uint32_t epochs = tl->grid.n;
    for (tl_ts_t i = 0; i < 60; i++) {
        f044_append(tl, &model, TL_TS_MAX - 999 + i, (tl_handle_t)(1000 + i));
    }
    tl_status_t dense = f104_fold(tl);
    uint32_t n_l1 = tl_manifest_l1_count(tl->manifest);
    bool reads = f044_reads_model(tl, &model);
    uint32_t epochs_after = tl->grid.n;
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, history);
    TEST_ASSERT_STATUS(TL_EOF, top);
    TEST_ASSERT_STATUS(TL_EOF, dense);
    TEST_ASSERT_EQ(4, (long long)n_l1);
    TEST_ASSERT_EQ((long long)epochs, (long long)epochs_after);   /* no epoch at TL_TS_MAX */
    TEST_ASSERT_MSG(reads, "the log does not read what was written (102 records)");
}

/* The window that 20,000 records one tick apart get under adaptive cfg a. */
static tl_ts_t f213_window(const tl_adaptive_config_t* a) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.adaptive = *a;
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return -1;
    }
    tl_status_t st = TL_OK;
    for (tl_ts_t i = 0; i < 20000 && st == TL_OK; i++) {
        st = tl_append(tl, i, (tl_handle_t)(i + 1));
    }
    tl_ts_t w = (st == TL_OK && f104_fold(tl) == TL_EOF) ? f104_window(tl) : -1;
    tl_close(tl);
    return w;
}

/* F-213 (CP6d): what still shapes the window. One record per tick: target
 * 5,000 gives 5,000; min_window 8,000 gives 8,000; max_window 3,000 gives
 * 3,000; quantum 3,000 snaps half-up to 6,000. The six settings that do
 * nothing until 2.0 (alpha, the warm-up, stale and hysteresis settings and the
 * failure backoff), at extreme values, change nothing: 5,000. */
TEST_DECLARE(f213_target_bounds_and_quantum_shape_the_window) {
    tl_adaptive_config_t a = {0};
    a.target_records = 5000;
    TEST_ASSERT_EQ(5000, f213_window(&a));
    a.min_window = 8000;
    TEST_ASSERT_EQ(8000, f213_window(&a));
    a.min_window = 0;
    a.max_window = 3000;
    TEST_ASSERT_EQ(3000, f213_window(&a));
    a.max_window = 0;
    a.window_quantum = 3000;
    TEST_ASSERT_EQ(6000, f213_window(&a));
    a.window_quantum = 0;
    a.alpha = 1.0;
    a.warmup_flushes = UINT32_MAX;
    a.stale_flushes = 1;
    a.hysteresis_pct = 100;
    a.failure_backoff_threshold = 1;
    a.failure_backoff_pct = UINT32_MAX;
    TEST_ASSERT_MSG(f213_window(&a) == 5000, "F-213: a setting that does nothing until 2.0 changed the window");
}

/* CP6B-B-2's straggler shape: 5,000 hourly records flushed and compacted,
 * then 720,000 records at 100 per second, every 10,000th up to one hour late,
 * through a 64 KiB memtable, drained every 20,000 appends. The L1 records the
 * compactions of the stream rewrote. */
static tl_status_t f206_stragglers(tl_ts_t window, uint64_t* rewritten) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window;
    cfg.memtable_max_bytes = (size_t)64 << 10;
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) {
        return st;
    }
    tl_handle_t h = 0;
    for (tl_ts_t i = 0; i < 5000 && st == TL_OK; i++) {
        st = tl_append(tl, i * F206_HOUR, ++h);
    }
    st = (st == TL_OK) ? f104_fold(tl) : st;
    st = (st == TL_EOF) ? TL_OK : st;
    f206_run_t run = {TL_OK, 0, false, 0, 0, 0};
    uint64_t r = 88172645463325252ull;
    const tl_ts_t t0 = 5000 * F206_HOUR;
    for (tl_ts_t i = 0; i < 720000 && st == TL_OK; i++) {
        tl_ts_t ts = t0 + i * 10;
        if (i % 10000 == 9999) {   /* late by up to an hour, never before the stream */
            r ^= r << 13; r ^= r >> 7; r ^= r << 17;
            ts -= 1 + (tl_ts_t)(r % TL_MIN((uint64_t)F206_HOUR, (uint64_t)(ts - t0)));
        }
        st = tl_append(tl, ts, ++h);
        st = (st == TL_EBUSY) ? TL_OK : st;
        if (st == TL_OK && i % 20000 == 19999) {
            f206_maint(tl, &run);
            st = run.st;
        }
    }
    if (st == TL_OK && (st = tl_flush(tl)) == TL_OK && (st = tl_compact(tl)) == TL_OK) {
        f206_maint(tl, &run);
        st = run.st;
    }
    *rewritten = run.rewritten;
    tl_close(tl);
    return st;
}

/* CP6B-B-2: a sparse backfill followed by a 100/s stream with stragglers up to
 * an hour late. The default window must cost no more than an explicit hour:
 * at most half the L1 records an hour's run rewrites. D6's 24-hour window cost
 * 7.8 rewrites per record against 1.6 for the hour; estimating only once (the
 * backfill's 65,536 hours) about 5.2. */
TEST_DECLARE(f206_stragglers_cost_no_more_than_an_hour) {
    uint64_t def = 0, hour = 0;
    TEST_ASSERT_STATUS(TL_OK, f206_stragglers(0, &def));
    TEST_ASSERT_STATUS(TL_OK, f206_stragglers(F206_HOUR, &hour));
    char msg[200];
    snprintf(msg, sizeof msg, "CP6B-B-2: the default window rewrote %llu L1 records, an explicit hour %llu "
             "(want at most half)", (unsigned long long)def, (unsigned long long)hour);
    TEST_ASSERT_MSG(hour > 0, "trigger not reached: the hour's run rewrote nothing");
    TEST_ASSERT_MSG(2 * def <= hour, msg);
}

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

    /* The default window from the data (F-104, F-216, F-205) */
    RUN_TEST(f104_an_explicit_window_keeps_its_window);
    RUN_TEST(f104_stats_report_the_effective_window);
    RUN_TEST(f216_the_unit_does_not_change_the_segments);
    RUN_TEST(f104_sparse_data_gets_wide_windows);
    RUN_TEST(f104_small_first_compaction_does_not_set_the_grid);
    RUN_TEST(f205_one_far_record_never_sets_the_grid);
    RUN_TEST(f235_one_timestamp_loads_keep_the_open_window);

    /* Compaction due on pending tombstones (F-102 item 5) */
    RUN_TEST(f102_tombstones_make_compaction_due);
    RUN_TEST(f102_idle_background_log_folds_deletes);
    RUN_TEST(f102_trigger_write_amplification);

    /* Shared pages (F-103, F-108 b, F-206) */
    RUN_TEST(f103_in_order_compactions_keep_the_window_pages);
    RUN_TEST(f103_kept_pages_stay_full);
    RUN_TEST(f103_late_record_keeps_the_pages_before_it);
    RUN_TEST(f103_window_without_new_records_keeps_its_segment);
    RUN_TEST(f103_delete_of_the_first_record_keeps_no_page);
    RUN_TEST(f103_validate_checks_that_l1_pages_are_full);
    RUN_TEST(f103_old_snapshot_reads_its_shared_pages);
    RUN_TEST(f103_readers_share_pages_with_compactions);
    RUN_TEST(f103_page_release_orders_reads_before_the_free);
    RUN_TEST(f108_compaction_holds_one_page_of_its_window);
    RUN_TEST(f206_backfill_then_dense_rewrites_new_records_only);
#ifdef TL_TEST_HOOKS
    RUN_TEST(f103_shared_pages_match_a_full_rewrite);
#endif

    /* The window from the data (CP6d) */
    RUN_TEST(f104_validate_checks_the_watermark_across_levels);
    RUN_TEST(f104_a_cut_changes_no_read);
    RUN_TEST(f104_reads_across_a_cut_window);
    RUN_TEST(f104_cut_rebases_over_a_flush);
    RUN_TEST(f104_warmup_switches_once_per_doubling);
    RUN_TEST(f104_switch_beside_readers);
    RUN_TEST(f104_history_below_live_data_keeps_both_grids);
    RUN_TEST(f104_an_epoch_is_sized_from_l0);
    RUN_TEST(f104_far_records_do_not_place_the_epoch);
    RUN_TEST(f104_enomem_in_an_estimating_step_changes_nothing);
    RUN_TEST(f221_one_record_at_ts0_does_not_set_the_adaptive_window);
    RUN_TEST(f222_an_estimate_past_int64_saturates);
    RUN_TEST(f222_no_switch_past_ts_max);
    RUN_TEST(f213_target_bounds_and_quantum_shape_the_window);
    RUN_TEST(f206_stragglers_cost_no_more_than_an_hour);

    /* Compaction manual mode tests (1 test) */
    RUN_TEST(cint_manual_mode_explicit_request);

#ifdef TL_TEST_HOOKS
    RUN_TEST(cint_delete_debt_matches_reference);
    RUN_TEST(cint_delete_debt_unbounded_returns_max);
    /* Delete debt extreme range (1 test) */
    RUN_TEST(cint_delete_debt_extreme_range);
    RUN_TEST(f104_delete_debt_reads_each_window_by_its_own_length);
    /* A failed publish */
    RUN_TEST(cint_failed_publish_keeps_inputs_and_request);
    RUN_TEST(f118_compaction_drops_only_after_publish);
#endif
}
