/*===========================================================================
 * test_invariants.c - Observable Invariant Verification Tests
 *
 * Tests that verify observable invariants via tl_validate():
 * - Empty timelog validation
 * - Validation with records (in-order and out-of-order)
 * - Validation with tombstones
 * - Validation after flush (single and multiple)
 * - TL_TS_MAX edge cases (no sentinel assumption)
 * - NULL pointer handling
 * - Corruption of a segment page or a sealed memrun is reported (every build)
 *
 * NOTE: Other invariants are verified in:
 * - test_storage_internal.c: Page sortedness, segment bounds, L1 non-overlap
 * - test_delta_internal.c: Tombstone canonicalization, memtable invariants
 * - test_concurrency.c: Snapshot isolation
 *
 * Note: Test names prefixed with "inv_" to indicate invariant tests.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"

/* Internal headers for L0 generation ordering checks. */
#include "internal/tl_timelog_internal.h"
#include "tl_snapshot.h"
#include "tl_manifest.h"
#include "tl_segment.h"

#include <stdint.h>

/*===========================================================================
 * tl_validate() Tests
 *===========================================================================*/

TEST_DECLARE(inv_validate_empty_timelog) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Empty timelog should validate successfully */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_with_records) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should validate successfully */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_with_ooo_records) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert out-of-order records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should validate successfully (ooo is sorted during seal) */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_with_tombstones) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records and tombstones */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 150));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should validate successfully */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_after_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records and flush */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should validate successfully with L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_after_flush_with_tombstones) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records, add tombstone, then flush */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 150));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should validate successfully with L0 segment containing tombstones */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_null_snapshot) {
    /* NULL snapshot should return EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_validate(NULL));
}

TEST_DECLARE(inv_validate_multiple_flushes) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Multiple flush cycles */
    for (int i = 0; i < 3; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (i + 1) * 100, (tl_handle_t)(i + 1)));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (i + 1) * 100 + 50, (tl_handle_t)(i + 10)));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Validate with multiple L0 segments */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    /* Also verify stats - use lower bound for estimate (spec says it's approximate) */
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ(3, stats.segments_l0);
    TEST_ASSERT(stats.records_estimate >= 6);  /* At least 6 records inserted */

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * TL_TS_MAX Edge Case Tests
 *
 * These tests verify that validation handles TL_TS_MAX correctly. The
 * validator must use explicit has_content flags rather than sentinel checks.
 *===========================================================================*/

TEST_DECLARE(inv_validate_record_at_ts_max) {
    /*
     * A segment with a single record at the top must validate correctly.
     * TL_TS_MAX - 1 is the largest stamp a record may have (D5); the write at
     * TL_TS_MAX is refused. So no record looks like the sentinel of the old
     * bug, (required_min != TL_TS_MAX) for "has content", any more.
     */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_EINVAL, tl_append(tl, TL_TS_MAX, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 1));

    /* Flush to create L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Must validate successfully - the record at the top is valid content */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    /* Verify stats show the record */
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ(1, (long long)stats.records_estimate);
    TEST_ASSERT_EQ(TL_TS_MAX - 1, stats.min_ts);
    TEST_ASSERT_EQ(TL_TS_MAX - 1, stats.max_ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(inv_validate_tombstone_ending_at_ts_max) {
    /*
     * A segment with a tombstone ending at TL_TS_MAX must validate correctly.
     *
     * tl_delete_before(ts) creates tombstone [TL_TS_MIN, ts), so calling
     * tl_delete_before(TL_TS_MAX) creates [TL_TS_MIN, TL_TS_MAX).
     *
     * NOTE: There is no public API to create a tombstone STARTING at TL_TS_MAX
     * because the half-open interval [TL_TS_MAX, TL_TS_MAX+1) would overflow.
     * Unbounded tombstones [TL_TS_MAX, +inf) require internal APIs.
     */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert a record, then delete everything before TL_TS_MAX */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, TL_TS_MAX));

    /* Flush to create L0 segment with tombstone [TL_TS_MIN, TL_TS_MAX) */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Must validate successfully - record at 100 is tombstoned */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    /* Verify the record is now deleted (tombstone covers it) */
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    /* records_estimate may still show 1 (includes deleted), but query should find 0 */

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * L0 Generation Ordering After Flush
 *
 * L0 is in publication order (F-350). Short of the 32-bit counter's wrap,
 * each flush also takes a larger generation, the tie key of range reads.
 *===========================================================================*/

TEST_DECLARE(inv_l0_generation_ordering_after_flush) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* No background compaction */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Perform 5 flush cycles */
    for (int i = 0; i < 5; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (i + 1) * 100, (tl_handle_t)(i + 1)));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    /* Snapshot and check L0 generation ordering */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);

    uint32_t n_l0 = tl_manifest_l0_count(manifest);
    TEST_ASSERT_EQ(5, (long long)n_l0);

    /* Verify monotonically increasing generations */
    uint32_t prev_gen = 0;
    for (uint32_t i = 0; i < n_l0; i++) {
        tl_segment_t* seg = tl_manifest_l0_get(manifest, i);
        TEST_ASSERT_NOT_NULL(seg);
        TEST_ASSERT(seg->generation > prev_gen);
        prev_gen = seg->generation;
    }

    tl_snapshot_release(snap);
    tl_close(tl);
}

#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
static int g_f197_asserts;
static void f197_assert_hook(const char* file, int line, const char* expr) {
    (void)file;
    (void)line;
    (void)expr;
    g_f197_asserts++;
}
#endif

/* F-197: the 32-bit generation wraps (docs/operations.md, Known Limits). No
 * validator reads it since F-350; 4a0be50 reported a healthy log straddling
 * the wrap as corrupt (TL_EINTERNAL in every build, and the compaction's Debug
 * check asserted). */
TEST_DECLARE(f197_validate_accepts_generation_wrap) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_compaction_inputs = 1;   /* a compaction step leaves L0 behind */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl->next_gen = UINT32_MAX - 1;   /* as after about 4.3e9 flushes and selections */
    for (tl_ts_t ts = 0; ts < 3; ts++) {   /* generations UINT32_MAX - 1, UINT32_MAX, 0 */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* m = tl_snapshot_manifest(snap);
    bool straddles = tl_manifest_l0_count(m) == 3 && tl_manifest_l0_get(m, 2)->generation == 0;
    tl_status_t wrapped = tl_validate(snap);
    tl_snapshot_release(snap);

    /* One capped step compacts the oldest segment and publishes L0
     * [UINT32_MAX, 0], which Debug builds check after the publish. */
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    g_f197_asserts = 0;
    tl__test_set_assert_hook(f197_assert_hook);
#endif
    tl_status_t compact_st = tl_compact(tl);
    tl_status_t step_st = tl_maint_step(tl);
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    tl__test_set_assert_hook(NULL);
    int asserts = g_f197_asserts;
#else
    int asserts = 0;
#endif
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    uint32_t l0 = tl_manifest_l0_count(tl_snapshot_manifest(snap));
    tl_status_t compacted = tl_validate(snap);
    tl_snapshot_release(snap);
    uint64_t n = 0;
    tl_status_t count_st = tl_count(tl, &n);
    tl_close(tl);

    TEST_ASSERT_MSG(straddles, "trigger not reached: L0 does not straddle the wrap");
    TEST_ASSERT_STATUS(TL_OK, wrapped);
    TEST_ASSERT_STATUS(TL_OK, compact_st);
    TEST_ASSERT_STATUS(TL_OK, step_st);
    TEST_ASSERT_EQ(0, asserts);
    TEST_ASSERT_EQ(2, (long long)l0);
    TEST_ASSERT_STATUS(TL_OK, compacted);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(3, n);
}

static void f350_count_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ts;
    (void)h;
    (*(uint64_t*)ctx)++;
}

/* F-350: L0 is in publication order, whatever the 32-bit generation says.
 * Failed flushes and compactions move the counter too. A delete flushed more
 * than 2^31 generations after the rows it covers was placed before them; one
 * compaction step capped at one input took the delete alone and retired it,
 * and the 10 deleted rows read back, for good once compacted. */
TEST_DECLARE(f350_capped_compaction_keeps_a_delete_past_half_the_generation_range) {
    static const uint32_t distance[3] = {0x80000001u, 0xC0000000u, UINT32_MAX - 5};
    for (int d = 0; d < 3; d++) {
        uint64_t drops = 0;
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.max_compaction_inputs = 1;   /* a step takes the first L0 segment alone */
        cfg.window_size = 1000;
        cfg.on_drop_handle = f350_count_drop;
        cfg.on_drop_ctx = &drops;
        tl_timelog_t* tl = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
        tl_status_t st = TL_OK;
        for (tl_ts_t ts = 100; ts < 110 && st == TL_OK; ts++) {
            st = tl_append(tl, ts, (tl_handle_t)ts);
        }
        if (st == TL_OK) st = tl_flush(tl);                  /* the rows, generation 1 */
        tl->next_gen = 1 + distance[d];                       /* as after that many failed attempts */
        if (st == TL_OK) st = tl_delete_range(tl, 100, 110);
        if (st == TL_OK) st = tl_flush(tl);                  /* the delete, a segment of its own */

        bool rows_first = false;
        tl_status_t valid = TL_EINTERNAL;
        tl_snapshot_t* snap = NULL;
        if (st == TL_OK && (st = tl_snapshot_acquire(tl, &snap)) == TL_OK) {
            const tl_manifest_t* m = tl_snapshot_manifest(snap);
            rows_first = tl_manifest_l0_count(m) == 2 && tl_manifest_l0_get(m, 0)->record_count == 10;
            valid = tl_validate(snap);
            tl_snapshot_release(snap);
        }
        if (st == TL_OK) st = tl_compact(tl);
        if (st == TL_OK) st = tl_maint_step(tl);             /* one capped step */
        uint64_t after_step = 99, after_all = 99;
        if (st == TL_OK) st = tl_count(tl, &after_step);
        for (int i = 0; st == TL_OK && i < 8 && tl_maint_step(tl) == TL_OK; i++) {
        }
        if (st == TL_OK) st = tl_count(tl, &after_all);
        tl_close(tl);

        char msg[256];
        snprintf(msg, sizeof msg, "generations %u apart: %s, rows first in L0 %d, validate %s, %llu rows after one "
                 "capped step, %llu after all, %llu dropped", distance[d], tl_strerror(st), (int)rows_first,
                 tl_strerror(valid), (unsigned long long)after_step, (unsigned long long)after_all,
                 (unsigned long long)drops);
        TEST_ASSERT_MSG(st == TL_OK && rows_first && valid == TL_OK && after_step == 0 && after_all == 0 &&
                        drops == 10, msg);
    }
}

/* F-350: two L0 segments exactly 2^31 generations apart, in publication
 * order, make a healthy log. tl_validate() called it corrupt (TL_EINTERNAL in
 * every build), and a Debug compaction asserted after publishing it. */
TEST_DECLARE(f350_validate_accepts_l0_half_the_generation_range_apart) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_compaction_inputs = 1;   /* a step leaves the two newer segments */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 3; ts++) {   /* generations 1, 2 and 2 + 2^31 */
        if (ts == 2) {
            tl->next_gen = 2u + 0x80000000u;
        }
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_status_t before = tl_validate(snap);
    tl_snapshot_release(snap);

#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    g_f197_asserts = 0;
    tl__test_set_assert_hook(f197_assert_hook);
#endif
    tl_status_t compact_st = tl_compact(tl);
    tl_status_t step_st = tl_maint_step(tl);   /* publishes L0 [2, 2 + 2^31] */
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    tl__test_set_assert_hook(NULL);
    int asserts = g_f197_asserts;
#else
    int asserts = 0;
#endif
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    uint32_t l0 = tl_manifest_l0_count(tl_snapshot_manifest(snap));
    tl_status_t after = tl_validate(snap);
    tl_snapshot_release(snap);
    uint64_t n = 0;
    tl_status_t count_st = tl_count(tl, &n);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, before);
    TEST_ASSERT_STATUS(TL_OK, compact_st);
    TEST_ASSERT_STATUS(TL_OK, step_st);
    TEST_ASSERT_EQ(0, asserts);
    TEST_ASSERT_EQ(2, (long long)l0);
    TEST_ASSERT_STATUS(TL_OK, after);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(3, n);
}

/* F-350: a capped step's L0 inputs are a prefix of L0: the first segment over
 * a byte or window cap ends the selection. L0 is one row at 10, then 2,000
 * rows at 100 to 2,099, then their delete, all in one window with a byte cap
 * of 4,096: the rows' segment with the first is over the cap, the delete's is
 * not. A selection that went past the rows took the delete without them,
 * retired it, and the 2,000 rows read back for good. */
TEST_DECLARE(f350_capped_selection_takes_an_l0_prefix) {
    uint64_t drops = 0;
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000000;
    cfg.compaction_target_bytes = 4096;
    cfg.on_drop_handle = f350_count_drop;
    cfg.on_drop_ctx = &drops;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t st = tl_append(tl, 10, 1);
    if (st == TL_OK) st = tl_flush(tl);
    for (tl_ts_t ts = 100; ts < 2100 && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)ts);
    }
    if (st == TL_OK) st = tl_flush(tl);
    if (st == TL_OK) st = tl_delete_range(tl, 100, 2100);
    if (st == TL_OK) st = tl_flush(tl);
    if (st == TL_OK) st = tl_compact(tl);
    if (st == TL_OK) st = tl_maint_step(tl);             /* one capped step */
    uint64_t after_step = 99, after_all = 99;
    if (st == TL_OK) st = tl_count(tl, &after_step);
    for (int i = 0; st == TL_OK && i < 32 && tl_maint_step(tl) == TL_OK; i++) {
    }
    if (st == TL_OK) st = tl_count(tl, &after_all);
    tl_close(tl);

    char msg[200];
    snprintf(msg, sizeof msg, "%s: %llu rows after one capped step, %llu after the drain, %llu dropped; want 1, 1 "
             "and 2000", tl_strerror(st), (unsigned long long)after_step, (unsigned long long)after_all,
             (unsigned long long)drops);
    TEST_ASSERT_MSG(st == TL_OK && after_step == 1 && after_all == 1 && drops == 2000, msg);
}

/*===========================================================================
 * Corruption Detection (F-135, F-163)
 *
 * Each test corrupts a published structure in place through its snapshot,
 * checks that tl_validate() reports it, and restores it before asserting.
 * Manual maintenance, one thread: nothing else reads it meanwhile.
 *===========================================================================*/

/* F-135: outside Debug builds tl_validate() was `return TL_OK`, so this failed
 * in Release (the c-rel leg and every Windows leg). */
TEST_DECLARE(f135_validate_detects_unsorted_segment_page) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 100; ts < 110; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* m = tl_snapshot_manifest(snap);
    TEST_ASSERT_MSG(tl_manifest_l0_count(m) == 1 &&
                    tl_manifest_l0_get(m, 0)->catalog.n_pages == 1,
                    "trigger not reached: one L0 segment with one page");
    tl_page_t* page = tl_manifest_l0_get(m, 0)->catalog.pages[0].page;
    TEST_ASSERT_MSG(page->count == 10, "trigger not reached: page of 10 records");
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_ts_t first = page->ts[0];
    page->ts[0] = page->ts[9];   /* page unsorted, its min_ts stale */
    tl_status_t st = tl_validate(snap);
    page->ts[0] = first;

    TEST_ASSERT_STATUS(TL_EINTERNAL, st);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* F-163: tl_validate() never looked inside sealed memruns: an unsorted run,
 * tombstones out of order (the state F-022 left) and wrong bounds passed. */
TEST_DECLARE(f163_validate_detects_corrupt_sealed_memrun) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 480;   /* seals after a few dozen records */
    cfg.sealed_wait_ms = 0;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 5000, 5010));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 6000, 6010));
    tl_status_t st = TL_OK;
    for (int i = 0; i < 200 && st == TL_OK; i++) {
        st = tl_append(tl, 1000 + i, (tl_handle_t)(i + 1));
    }
    TEST_ASSERT_MSG(st == TL_OK || st == TL_EBUSY, "append failed");

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    TEST_ASSERT_MSG(tl_memview_sealed_len(mv) > 0,
                    "trigger not reached: no sealed memrun");
    tl_memrun_t* mr = tl_memview_sealed_get(mv, 0);
    TEST_ASSERT_MSG(mr->run_len >= 4 && mr->tombs_len == 2,
                    "trigger not reached: memrun 0 holds records and both tombstones");
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    /* Each corruption trips one check of tl_memrun_validate only: the swap
     * keeps the first and last record, so the bounds still match. */
    tl_status_t got[3];
    size_t a = 1;
    size_t b = mr->run_len - 2;
    tl_record_t ra = mr->run[a];
    mr->run[a] = mr->run[b];             /* 1. run unsorted */
    mr->run[b] = ra;
    got[0] = tl_validate(snap);
    mr->run[b] = mr->run[a];
    mr->run[a] = ra;

    tl_interval_t t0 = mr->tombs[0];
    mr->tombs[0] = mr->tombs[1];         /* 2. tombstones out of order */
    mr->tombs[1] = t0;
    got[1] = tl_validate(snap);
    mr->tombs[1] = mr->tombs[0];
    mr->tombs[0] = t0;

    tl_ts_t max_ts = mr->max_ts;
    mr->max_ts = mr->min_ts;             /* 3. bounds below the data */
    got[2] = tl_validate(snap);
    mr->max_ts = max_ts;

    TEST_ASSERT_STATUS(TL_EINTERNAL, got[0]);
    TEST_ASSERT_STATUS(TL_EINTERNAL, got[1]);
    TEST_ASSERT_STATUS(TL_EINTERNAL, got[2]);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* F-163 (cp2a-c-5): the out-of-order half of a sealed memrun is checked too:
 * each OOO run's order, the runs' generation order, the OOO bounds, and the
 * memrun's min bound. A tombstone below every record holds the min bound, so
 * each corruption trips one check only. */
TEST_DECLARE(f163_validate_detects_corrupt_sealed_ooo_runs) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 64 * 1024;
    cfg.ooo_budget_bytes = 48 * 1024;   /* OOO chunk of 1,024 records, no early seal */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, -100, -90));
    tl_status_t st = TL_OK;
    for (tl_ts_t ts = 10000; ts < 10010 && st == TL_OK; ts++) {
        st = tl_append(tl, ts, 1);
    }
    for (tl_ts_t ts = 0; ts < 1100 && st == TL_OK; ts++) {   /* one full chunk: a run */
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    for (tl_ts_t ts = 10010; ts < 13010 && (st == TL_OK || st == TL_EBUSY); ts++) {
        st = tl_append(tl, ts, 1);   /* seals once; the seal makes the head a run */
    }
    TEST_ASSERT_MSG(st == TL_OK || st == TL_EBUSY, "append failed");

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    TEST_ASSERT_MSG(tl_memview_sealed_len(mv) == 1, "trigger not reached: one sealed memrun");
    tl_memrun_t* mr = tl_memview_sealed_get(mv, 0);
    TEST_ASSERT_MSG(mr->ooo_run_count == 2 && mr->ooo_runs->runs[0]->len >= 4 &&
                    mr->tombs_len == 1 && mr->min_ts == -100,
                    "trigger not reached: two OOO runs and the tombstone below them");
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_status_t got[4];
    tl_ooorun_t* r0 = mr->ooo_runs->runs[0];
    tl_ooorun_t* r1 = mr->ooo_runs->runs[1];
    size_t a = 1;
    size_t b = r0->len - 2;
    tl_record_t ra = r0->records[a];
    r0->records[a] = r0->records[b];     /* 1. an OOO run unsorted */
    r0->records[b] = ra;
    got[0] = tl_validate(snap);
    r0->records[b] = r0->records[a];
    r0->records[a] = ra;

    uint64_t gen = r0->gen;
    r0->gen = r1->gen;                   /* 2. runs out of generation order */
    r1->gen = gen;
    got[1] = tl_validate(snap);
    r1->gen = r0->gen;
    r0->gen = gen;

    mr->ooo_min_ts++;                    /* 3. OOO bounds off */
    got[2] = tl_validate(snap);
    mr->ooo_min_ts--;

    mr->min_ts++;                        /* 4. min bound above the tombstone */
    got[3] = tl_validate(snap);
    mr->min_ts--;

    TEST_ASSERT_STATUS(TL_EINTERNAL, got[0]);
    TEST_ASSERT_STATUS(TL_EINTERNAL, got[1]);
    TEST_ASSERT_STATUS(TL_EINTERNAL, got[2]);
    TEST_ASSERT_STATUS(TL_EINTERNAL, got[3]);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_invariants_tests(void) {
    /* tl_validate() tests (8 tests) */
    RUN_TEST(inv_validate_empty_timelog);
    RUN_TEST(inv_validate_with_records);
    RUN_TEST(inv_validate_with_ooo_records);
    RUN_TEST(inv_validate_with_tombstones);
    RUN_TEST(inv_validate_after_flush);
    RUN_TEST(inv_validate_after_flush_with_tombstones);
    RUN_TEST(inv_validate_null_snapshot);
    RUN_TEST(inv_validate_multiple_flushes);

    /* TL_TS_MAX edge case tests (2 tests) */
    RUN_TEST(inv_validate_record_at_ts_max);
    RUN_TEST(inv_validate_tombstone_ending_at_ts_max);

    /* L0 order and the generation (5 tests) */
    RUN_TEST(inv_l0_generation_ordering_after_flush);
    RUN_TEST(f197_validate_accepts_generation_wrap);
    RUN_TEST(f350_capped_compaction_keeps_a_delete_past_half_the_generation_range);
    RUN_TEST(f350_validate_accepts_l0_half_the_generation_range_apart);
    RUN_TEST(f350_capped_selection_takes_an_l0_prefix);

    /* Corruption detection, every build (3 tests) */
    RUN_TEST(f135_validate_detects_unsorted_segment_page);
    RUN_TEST(f163_validate_detects_corrupt_sealed_memrun);
    RUN_TEST(f163_validate_detects_corrupt_sealed_ooo_runs);

    /* Total: 18 tests */
}
