/*===========================================================================
 * test_snapshot_lifetime.c - Snapshot Lifetime Enforcement Tests
 *
 * P0 CRITICAL: Tests for snapshot and iterator lifetime management.
 *
 * These tests verify correct behavior when:
 * - Iterators outlive their parent snapshot
 * - Snapshots are released with outstanding iterators
 * - Multiple iterators share a snapshot
 * - Snapshots are reacquired after release
 *
 * In debug builds (TL_DEBUG), these conditions trigger assertions.
 * Tests use the tl__test_assert_hook mechanism to intercept assertions
 * without terminating the process.
 *
 * tl_close() with a snapshot open is refused in every build (F-347): see
 * the section of that name.
 *
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"
#include "internal/tl_defs.h"
#include "internal/tl_alloc.h"
#include "internal/tl_atomic.h"
#include "internal/tl_sync.h"

#include <string.h>
#include <stdint.h>

/*===========================================================================
 * Assert Hook Infrastructure
 *
 * In TL_DEBUG builds, TL_ASSERT can be configured to call a test hook
 * instead of aborting. This allows testing assertion conditions.
 *
 * The hook is set via tl__test_set_assert_hook() and cleared after test.
 * Hook signature: void hook(const char* file, int line, const char* expr)
 *===========================================================================*/

#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)

#include "internal/tl_platform.h"

/* Thread-local flag to track if assertion was triggered */
static TL_THREAD_LOCAL bool g_assert_triggered = false;
static TL_THREAD_LOCAL const char* g_assert_file = NULL;
static TL_THREAD_LOCAL int g_assert_line = 0;
static TL_THREAD_LOCAL const char* g_assert_expr = NULL;

/* Test assert hook - sets flags instead of aborting */
static void lifetime_test_assert_hook(const char* file, int line, const char* expr) {
    g_assert_triggered = true;
    g_assert_file = file;
    g_assert_line = line;
    g_assert_expr = expr;
    /* Return instead of abort - test will check flags */
}

/* Helper macros for assert hook tests */
#define EXPECT_ASSERT_BEGIN() \
    do { \
        g_assert_triggered = false; \
        g_assert_file = NULL; \
        g_assert_line = 0; \
        g_assert_expr = NULL; \
        tl__test_set_assert_hook(lifetime_test_assert_hook); \
    } while (0)

#define EXPECT_ASSERT_END() \
    do { \
        tl__test_set_assert_hook(NULL); \
    } while (0)

#define EXPECT_ASSERT_TRIGGERED() (g_assert_triggered)
#define EXPECT_ASSERT_FILE() (g_assert_file)
#define EXPECT_ASSERT_LINE() (g_assert_line)
#define EXPECT_ASSERT_EXPR() (g_assert_expr)

#endif /* TL_DEBUG && TL_TEST_HOOKS */

/*===========================================================================
 * Snapshot Lifetime Tests
 *
 * These tests verify proper snapshot and iterator lifetime management.
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Test: lifetime_iter_outlive_snapshot_debug_assert
 *
 * Purpose: Verify debug assertion fires when iterator outlives snapshot.
 *
 * In TL_DEBUG builds, releasing a snapshot with outstanding iterators
 * triggers TL_ASSERT(snap->iter_count == 0). This test verifies that
 * behavior using the assert hook mechanism.
 *---------------------------------------------------------------------------*/
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
TEST_DECLARE(lifetime_iter_outlive_snapshot_debug_assert) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Acquire snapshot */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Create iterator on snapshot */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    /* Install assert hook */
    EXPECT_ASSERT_BEGIN();

    /*
     * Release snapshot WITHOUT closing iterator.
     * This should trigger assertion: snap->iter_count == 0
     */
    tl_snapshot_release(snap);

    /* Verify assertion was triggered */
    TEST_ASSERT(EXPECT_ASSERT_TRIGGERED());
    TEST_ASSERT(EXPECT_ASSERT_EXPR() != NULL);
    /* The assertion message should mention iter_count */

    /* Clear hook */
    EXPECT_ASSERT_END();

    /*
     * INTENTIONAL MEMORY LEAK (iterator 'it'):
     *
     * We do NOT call tl_iter_destroy(it) here because it would cause UAF:
     *   - tl_snapshot_release() already freed the snapshot memory
     *   - tl_iter_destroy() dereferences it->snapshot in TL_DEBUG mode
     *   - The iterator holds a raw pointer, NOT a reference - iter_count is
     *     a debug counter for detecting misuse, not a refcount
     *
     * This leak is acceptable because:
     *   1. This test specifically verifies misuse detection (releasing
     *      snapshot with outstanding iterators)
     *   2. The assertion would abort() in production, so this path is
     *      only reachable in test builds with hook suppression
     *   3. A few hundred bytes of leaked test memory is preferable to UAF
     */
    (void)it;  /* Suppress unused warning - intentionally leaked */

    /*
     * Clean up timelog. The released snapshot is no longer counted, so
     * tl_close() is not refused (F-347); the hook stays on for any
     * assertion the leaked iterator trips on the way.
     */
    EXPECT_ASSERT_BEGIN();
    tl_close(tl);
    EXPECT_ASSERT_END();
}
#endif /* TL_DEBUG && TL_TEST_HOOKS */

/*---------------------------------------------------------------------------
 * Test: lifetime_close_with_outstanding_debug_assert
 *
 * Purpose: Verify debug assertion fires when closing with outstanding snapshot.
 *
 * In TL_DEBUG builds, calling tl_close() with unreleased snapshots
 * triggers TL_ASSERT_MSG(outstanding == 0, ...). This test verifies
 * that behavior using the assert hook mechanism. The close itself is
 * refused (F-347), so the test releases and closes: nothing leaks.
 *---------------------------------------------------------------------------*/
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
TEST_DECLARE(lifetime_close_with_outstanding_debug_assert) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));

    /* Acquire snapshot (do NOT release) */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Install assert hook */
    EXPECT_ASSERT_BEGIN();

    /*
     * Close timelog WITHOUT releasing snapshot.
     * This should trigger assertion: outstanding == 0
     */
    tl_close(tl);

    /* Verify assertion was triggered */
    TEST_ASSERT(EXPECT_ASSERT_TRIGGERED());
    TEST_ASSERT(EXPECT_ASSERT_EXPR() != NULL);
    /* The assertion message should mention outstanding snapshots */

    /* Clear hook */
    EXPECT_ASSERT_END();

    /* The close was refused: the log and the snapshot are as they were. */
    tl_snapshot_release(snap);
    tl_close(tl);
}
#endif /* TL_DEBUG && TL_TEST_HOOKS */

/*---------------------------------------------------------------------------
 * Test: lifetime_multiple_iterators_lifecycle
 *
 * Purpose: Verify multiple iterators can share a snapshot safely.
 *
 * This test verifies that:
 * - Multiple iterators can be created on the same snapshot
 * - Iterators can be closed in any order
 * - Snapshot can be released after all iterators are closed
 * - No assertions fire (proper lifecycle management)
 *---------------------------------------------------------------------------*/
TEST_DECLARE(lifetime_multiple_iterators_lifecycle) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 4));

    /* Acquire snapshot */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Create 3 iterators on the same snapshot */
    tl_iter_t* it1 = NULL;
    tl_iter_t* it2 = NULL;
    tl_iter_t* it3 = NULL;

    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it1));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 150, 350, &it2));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 200, &it3));

    /* Use all iterators to verify they work independently */
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it1, &rec)); /* 100 */
    TEST_ASSERT_EQ(100, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it2, &rec)); /* 200 (first in range 150-350) */
    TEST_ASSERT_EQ(200, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it3, &rec)); /* 200 (first >= 200) */
    TEST_ASSERT_EQ(200, rec.ts);

    /* Close iterators in reverse order (should not affect correctness) */
    tl_iter_destroy(it3);
    tl_iter_destroy(it1);
    tl_iter_destroy(it2);

    /* Release snapshot - should succeed without assertion */
    tl_snapshot_release(snap);

    /* Close timelog */
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: lifetime_reacquire_after_release
 *
 * Purpose: Verify snapshot reacquisition after release works correctly.
 *
 * This test verifies that:
 * - Releasing a snapshot doesn't affect data
 * - New snapshot can be acquired after release
 * - New snapshot sees the same data
 * - No stale references or corruption
 *---------------------------------------------------------------------------*/
/*
 * Helper: Count records via iterator.
 */
static size_t lifetime_count_records(const tl_snapshot_t* snap) {
    tl_iter_t* it = NULL;
    if (tl_iter_since(snap, TL_TS_MIN, &it) != TL_OK) {
        return 0;
    }
    size_t count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    tl_iter_destroy(it);
    return count;
}

TEST_DECLARE(lifetime_reacquire_after_release) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Acquire first snapshot and verify data */
    tl_snapshot_t* snap1 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap1));

    TEST_ASSERT_EQ(3, lifetime_count_records(snap1));

    /* Release first snapshot */
    tl_snapshot_release(snap1);
    snap1 = NULL;

    /* Acquire second snapshot - should see same data */
    tl_snapshot_t* snap2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap2));

    TEST_ASSERT_EQ(3, lifetime_count_records(snap2));

    /* Verify data with iterator */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap2, 0, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(200, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);
    TEST_ASSERT_EQ(3, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec)); /* End of data */

    tl_iter_destroy(it);
    tl_snapshot_release(snap2);

    /* Add more data after release */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 4));

    /* Third snapshot should see new data */
    tl_snapshot_t* snap3 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap3));

    TEST_ASSERT_EQ(4, lifetime_count_records(snap3));

    tl_snapshot_release(snap3);
    tl_close(tl);
}

/*===========================================================================
 * tl_close() With a Snapshot Open (F-347)
 *
 * A snapshot the caller still holds points into what tl_close() frees. A
 * release build did not look: it freed the log under it, the next use of
 * the snapshot read freed memory and the next call on the log died in a
 * destroyed lock. tl_close() now counts the caller's snapshots and refuses
 * while one is open: one TL_LOG_ERROR line that counts them, nothing freed,
 * the log as it was, its worker running. A build with TL_DEBUG logs the
 * same line and then asserts; these tests take the assertion through the
 * hook. The count under failed allocations: f347_sweep_snapshot_acquire.
 *===========================================================================*/

static struct {
    tl_atomic_u32 refusals;  /* ERROR lines that name the snapshots and say nothing was freed */
    tl_atomic_u32 open;      /* the snapshots the last of them counted */
    tl_atomic_u32 closing;   /* "timelog closing" lines: a close that went on */
    tl_atomic_u32 drops;
    tl_atomic_u32 parked;    /* a drop callback is waiting for tl_close() */
} g_f347;

static void f347_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    const char* at = strstr(msg, "tl_close: ");
    if (level == TL_LOG_ERROR && at != NULL && strstr(at, "snapshot(s) not released") != NULL &&
        strstr(at, "nothing was freed") != NULL) {
        tl_atomic_store_relaxed_u32(&g_f347.open, (uint32_t)strtoul(at + strlen("tl_close: "), NULL, 10));
        tl_atomic_fetch_add_u32(&g_f347.refusals, 1, TL_MO_RELAXED);
    }
    if (level == TL_LOG_INFO && strstr(msg, "timelog closing") != NULL) {
        tl_atomic_fetch_add_u32(&g_f347.closing, 1, TL_MO_RELAXED);
    }
}

/* The first drop parks its thread until tl_close() is past its checks, or
 * refused (up to 5 s). */
static void f347_on_drop(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    (void)ctx;
    (void)ts;
    (void)handle;
    if (tl_atomic_fetch_add_u32(&g_f347.drops, 1, TL_MO_RELAXED) != 0) {
        return;
    }
    tl_atomic_store_u32(&g_f347.parked, 1, TL_MO_RELEASE);
    for (int i = 0; i < 500 && tl_atomic_load_u32(&g_f347.closing, TL_MO_ACQUIRE) == 0 &&
                    tl_atomic_load_u32(&g_f347.refusals, TL_MO_ACQUIRE) == 0; i++) {
        tl_sleep_ms(10);
    }
}

static tl_status_t f347_open(tl_maint_mode_t mode, tl_timelog_t** out) {
    tl_atomic_store_relaxed_u32(&g_f347.refusals, 0);
    tl_atomic_store_relaxed_u32(&g_f347.open, 0);
    tl_atomic_store_relaxed_u32(&g_f347.closing, 0);
    tl_atomic_store_relaxed_u32(&g_f347.drops, 0);
    tl_atomic_store_relaxed_u32(&g_f347.parked, 0);

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = mode;
    cfg.memtable_max_bytes = 4096;  /* 256 records */
    cfg.max_delta_segments = 100;   /* only an explicit request compacts */
    cfg.on_drop_handle = f347_on_drop;
    cfg.log_fn = f347_log_fn;
    cfg.log_level = TL_LOG_INFO;
    return tl_open(&cfg, out);
}

/* tl_close() on a log with `open` snapshots of the caller's: true when it
 * was refused, once more than before, its line counts them, and no close
 * went on. A caller that gets false must not touch the log again: it may be
 * freed. */
static bool f347_close_is_refused(tl_timelog_t* tl, uint32_t open) {
    uint32_t before = tl_atomic_load_relaxed_u32(&g_f347.refusals);
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    EXPECT_ASSERT_BEGIN();
#endif
    tl_close(tl);
    bool refused = tl_atomic_load_relaxed_u32(&g_f347.refusals) == before + 1 &&
                   tl_atomic_load_relaxed_u32(&g_f347.open) == open &&
                   tl_atomic_load_relaxed_u32(&g_f347.closing) == 0;
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    refused = refused && EXPECT_ASSERT_TRIGGERED();  /* a Debug build asserts as well */
    EXPECT_ASSERT_END();
#endif
    return refused;
}

/* F-347: every snapshot the caller acquired counts once and every release
 * uncounts once; while one is open tl_close() is refused and the log, its
 * records and the held snapshots stay as they were. */
TEST_DECLARE(f347_close_with_a_snapshot_is_refused) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, f347_open(TL_MAINT_DISABLED, &tl));
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    tl_snapshot_t* snaps[3] = { NULL, NULL, NULL };
    for (int i = 0; i < 3; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snaps[i]));
    }
    uint64_t n = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &n));  /* its own snapshot comes and goes */

    TEST_ASSERT_MSG(f347_close_is_refused(tl, 3), "tl_close() with three snapshots open was not refused for three");

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000, 1001));
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &n));
    TEST_ASSERT_EQ(101, n);
    TEST_ASSERT_EQ(100, lifetime_count_records(snaps[0]));  /* the held view, not the new record */

    tl_snapshot_release(snaps[0]);
    tl_snapshot_release(snaps[1]);
    TEST_ASSERT_MSG(f347_close_is_refused(tl, 1), "tl_close() with one snapshot left open was not refused for one");

    tl_snapshot_release(snaps[2]);
    tl_close(tl);  /* every snapshot released: this one closes */
    TEST_ASSERT_EQ(2, tl_atomic_load_relaxed_u32(&g_f347.refusals));
    TEST_ASSERT_EQ(1, tl_atomic_load_relaxed_u32(&g_f347.closing));
}

/* F-347: the check comes before the worker is stopped, so a refused close
 * leaves the worker running: a run sealed after it still reaches L0, which
 * only the worker does in background mode. */
TEST_DECLARE(f347_refused_close_leaves_the_worker_running) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, f347_open(TL_MAINT_BACKGROUND, &tl));
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    TEST_ASSERT_MSG(f347_close_is_refused(tl, 1), "tl_close() with a snapshot open was not refused");

    for (tl_ts_t ts = 0; ts < 300; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    bool flushed = false;
    for (int i = 0; i < 500 && !flushed; i++) {
        tl_snapshot_t* now = NULL;
        tl_stats_t stats;
        memset(&stats, 0, sizeof(stats));
        if (tl_snapshot_acquire(tl, &now) == TL_OK) {
            (void)tl_stats(now, &stats);
            tl_snapshot_release(now);
        }
        flushed = stats.flushes_total > 0;
        if (!flushed) {
            tl_sleep_ms(10);  /* until the worker flushed (up to 5 s) */
        }
    }
    tl_snapshot_release(snap);
    tl_close(tl);

    TEST_ASSERT_MSG(flushed, "the worker did not flush after the refused close");
    TEST_ASSERT_EQ(1, tl_atomic_load_relaxed_u32(&g_f347.refusals));
    TEST_ASSERT_EQ(1, tl_atomic_load_relaxed_u32(&g_f347.closing));
}

/* F-347: the engine's own snapshots are not counted. A compaction holds one
 * while it fires its drops; the worker is parked there when tl_close() looks,
 * and the close goes on: it is not refused for a snapshot the caller cannot
 * release. */
TEST_DECLARE(f347_close_during_maintenance_is_not_refused) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, f347_open(TL_MAINT_BACKGROUND, &tl));
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    (void)tl_flush(tl);
    (void)tl_delete_range(tl, 10, 50);
    (void)tl_flush(tl);    /* the tombstone and its records are in L0 */
    uint32_t early = tl_atomic_load_relaxed_u32(&g_f347.drops);
    (void)tl_compact(tl);  /* the worker's compaction drops them */
    for (int i = 0; i < 500 && tl_atomic_load_u32(&g_f347.parked, TL_MO_ACQUIRE) == 0; i++) {
        tl_sleep_ms(10);  /* until the worker is inside the first drop (up to 5 s) */
    }
    bool parked = tl_atomic_load_u32(&g_f347.parked, TL_MO_ACQUIRE) != 0;

    tl_close(tl);  /* no snapshot of the caller's is open */

    TEST_ASSERT_EQ(0, early);
    TEST_ASSERT_MSG(parked, "trigger not reached: no compaction drop parked the worker");
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&g_f347.refusals));
    TEST_ASSERT_EQ(1, tl_atomic_load_relaxed_u32(&g_f347.closing));
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_snapshot_lifetime_tests(void) {
    /* Debug-only assertion tests (require TL_DEBUG + TL_TEST_HOOKS) */
#if defined(TL_DEBUG) && defined(TL_TEST_HOOKS)
    RUN_TEST(lifetime_iter_outlive_snapshot_debug_assert);
    RUN_TEST(lifetime_close_with_outstanding_debug_assert);
#else
    printf("  [SKIP] lifetime_iter_outlive_snapshot_debug_assert (requires TL_DEBUG + TL_TEST_HOOKS)\n");
    printf("  [SKIP] lifetime_close_with_outstanding_debug_assert (requires TL_DEBUG + TL_TEST_HOOKS)\n");
#endif

    /* These tests run in all builds */
    RUN_TEST(lifetime_multiple_iterators_lifecycle);
    RUN_TEST(lifetime_reacquire_after_release);

    /* tl_close() with a snapshot open; the two with a worker end the run if
     * they fail, their log may still be open */
    RUN_TEST(f347_close_with_a_snapshot_is_refused);
    RUN_TEST_OR_EXIT(f347_refused_close_leaves_the_worker_running);
    RUN_TEST_OR_EXIT(f347_close_during_maintenance_is_not_refused);
}
