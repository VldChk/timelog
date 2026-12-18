/*===========================================================================
 * test_api_semantics.c - API Contract and Semantics Tests
 *
 * Tests for public API contracts:
 * - NULL parameter validation (EINVAL returns)
 * - Invalid parameter detection (EINVAL, ERANGE)
 * - State machine validation (ESTATE returns)
 * - Lifecycle correctness (init/destroy ordering)
 * - Idempotency guarantees
 * - Error code consistency
 *
 * These tests ensure the public API behaves predictably and safely
 * when given invalid inputs or called in invalid states.
 *
 * Test names are prefixed with "api_" to keep their symbols unique.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"
#include "internal/tl_atomic.h"
#include "internal/tl_sync.h"
#include "internal/tl_timelog_internal.h"   /* maint_mu, for F-030 */

#include <string.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <setjmp.h>

#ifndef _WIN32
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <sys/resource.h>
#endif

/*===========================================================================
 * Status Code Tests
 *===========================================================================*/

TEST_DECLARE(api_strerror_returns_non_null) {
    /* All defined status codes should return non-NULL */
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_OK));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_EOF));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_EINVAL));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_ESTATE));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_EBUSY));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_ENOMEM));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_EOVERFLOW));
    TEST_ASSERT_NOT_NULL(tl_strerror(TL_EINTERNAL));
}

TEST_DECLARE(api_strerror_unknown_code) {
    /* Unknown status codes should return non-NULL (fallback message) */
    const char* unknown = tl_strerror((tl_status_t)999);
    TEST_ASSERT_NOT_NULL(unknown);
}

/*===========================================================================
 * Configuration Tests
 *===========================================================================*/

TEST_DECLARE(api_config_defaults) {
    tl_config_t cfg;
    tl_status_t s = tl_config_init_defaults(&cfg);

    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_EQ(TL_TIME_MS, cfg.time_unit);
    TEST_ASSERT_EQ(64 * 1024, cfg.target_page_bytes);
    TEST_ASSERT_EQ(1024 * 1024, cfg.memtable_max_bytes);
    TEST_ASSERT_EQ(0, cfg.ooo_budget_bytes);  /* 0 means use default */
    TEST_ASSERT_EQ(4, cfg.sealed_max_runs);
    TEST_ASSERT_EQ(100, cfg.sealed_wait_ms);
    TEST_ASSERT_EQ(0, cfg.maintenance_wakeup_ms); /* 0 means use default (100ms) */
    TEST_ASSERT_EQ(8, cfg.max_delta_segments);
    TEST_ASSERT_EQ(0, cfg.window_size);  /* 0 means use default */
    TEST_ASSERT_EQ(0, cfg.window_origin);

    /* Compaction policy fields */
    TEST_ASSERT(cfg.delete_debt_threshold == 0.0);  /* Disabled */
    TEST_ASSERT_EQ(0, cfg.compaction_target_bytes); /* Unlimited */
    TEST_ASSERT_EQ(0, cfg.max_compaction_inputs);   /* Unlimited */
    TEST_ASSERT_EQ(0, cfg.max_compaction_windows);  /* 0 = unlimited (greedy selection) */

    TEST_ASSERT_EQ(TL_MAINT_BACKGROUND, cfg.maintenance_mode);

    /* Allocator is zeroed (default system allocator) */
    TEST_ASSERT_NULL(cfg.allocator.malloc_fn);
    TEST_ASSERT_NULL(cfg.allocator.free_fn);
    TEST_ASSERT_NULL(cfg.allocator.realloc_fn);
    TEST_ASSERT_NULL(cfg.allocator.ctx);

    /* Logging and callbacks */
    TEST_ASSERT_NULL(cfg.log_fn);
    TEST_ASSERT_NULL(cfg.log_ctx);
    TEST_ASSERT_EQ(TL_LOG_INFO, cfg.log_level);     /* Explicit default per API docs */
    TEST_ASSERT_NULL(cfg.on_drop_handle);
    TEST_ASSERT_NULL(cfg.on_drop_ctx);
}

TEST_DECLARE(api_config_null_returns_einval) {
    tl_status_t s = tl_config_init_defaults(NULL);
    TEST_ASSERT_STATUS(TL_EINVAL, s);
}

/* tl_open(cfg) and, when it succeeds, tl_close at once; returns tl_open's status. */
static tl_status_t api_try_open(const tl_config_t* cfg) {
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(cfg, &tl);
    if (st == TL_OK) {
        tl_close(tl);
    }
    return st;
}

/* F-114: NaN fails every comparison, so v1.4.0's `< 0.0 || > 1.0` let it
 * through and the delete-debt trigger was silently off. */
TEST_DECLARE(f114_config_rejects_nan_threshold) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.delete_debt_threshold = NAN;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.delete_debt_threshold = -NAN;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.delete_debt_threshold = 0.0;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));
    cfg.delete_debt_threshold = 1.0;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));
}

/* F-153: sizes v1.4.0 accepted although they wreck the engine: a memtable or
 * OOO budget under 256 bytes seals on (almost) every append, and the sealed
 * queue is allocated at open (2^33 runs reserved 64 GiB). 0 = the default. */
TEST_DECLARE(f153_config_rejects_degenerate_sizes) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 1;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.memtable_max_bytes = 255;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.memtable_max_bytes = 256;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));

    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.ooo_budget_bytes = 1;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.ooo_budget_bytes = 255;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.ooo_budget_bytes = 256;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));

    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.sealed_max_runs = 65537;
    TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    cfg.sealed_max_runs = 65536;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));
}

/*===========================================================================
 * Lifecycle Tests
 *===========================================================================*/

TEST_DECLARE(api_open_null_out_returns_einval) {
    tl_status_t s = tl_open(NULL, NULL);
    TEST_ASSERT_STATUS(TL_EINVAL, s);
}

TEST_DECLARE(api_open_with_defaults) {
    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(NULL, &tl);

    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_NOT_NULL(tl);

    tl_close(tl);
}

TEST_DECLARE(api_open_with_explicit_config) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.time_unit = TL_TIME_US;
    cfg.target_page_bytes = 32 * 1024;

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_NOT_NULL(tl);

    tl_close(tl);
}

TEST_DECLARE(api_close_null_is_safe) {
    tl_close(NULL);  /* Should not crash */
    TEST_ASSERT(1);  /* If we get here, test passed */
}

TEST_DECLARE(api_open_close_lifecycle) {
    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(NULL, &tl);
    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_NOT_NULL(tl);

    tl_close(tl);
    /* Instance is now freed. Caller is responsible for not reusing pointer.
     * A higher-level wrapper could NULL the pointer for safety. */
}

TEST_DECLARE(api_open_invalid_time_unit) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.time_unit = (tl_time_unit_t)99;  /* Invalid */

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_EINVAL, s);
    TEST_ASSERT_NULL(tl);
}

TEST_DECLARE(api_open_invalid_maint_mode) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = (tl_maint_mode_t)99;  /* Invalid */

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_EINVAL, s);
    TEST_ASSERT_NULL(tl);
}

TEST_DECLARE(api_open_negative_time_unit) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.time_unit = (tl_time_unit_t)-1;  /* Invalid negative */

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_EINVAL, s);
    TEST_ASSERT_NULL(tl);
}

/*===========================================================================
 * Custom Allocator Tests
 *===========================================================================*/

static int api_alloc_call_count = 0;
static int api_free_call_count = 0;

static void* api_test_malloc(void* ctx, size_t size) {
    (void)ctx;
    api_alloc_call_count++;
    return malloc(size);
}

static void* api_test_calloc(void* ctx, size_t count, size_t size) {
    (void)ctx;
    api_alloc_call_count++;
    return calloc(count, size);
}

static void* api_test_realloc(void* ctx, void* ptr, size_t size) {
    (void)ctx;
    return realloc(ptr, size);
}

static void api_test_free(void* ctx, void* ptr) {
    (void)ctx;
    api_free_call_count++;
    free(ptr);
}

TEST_DECLARE(api_custom_allocator) {
    api_alloc_call_count = 0;
    api_free_call_count = 0;

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.allocator.ctx = NULL;
    cfg.allocator.malloc_fn = api_test_malloc;
    cfg.allocator.calloc_fn = api_test_calloc;
    cfg.allocator.realloc_fn = api_test_realloc;
    cfg.allocator.free_fn = api_test_free;

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_NOT_NULL(tl);
    TEST_ASSERT(api_alloc_call_count > 0);  /* Should have allocated something */

    tl_close(tl);
    TEST_ASSERT(api_free_call_count > 0);   /* Should have freed something */
}

/* F-113: a custom allocator is all or nothing. v1.4.0 accepted a partial set
 * and silently served every allocation from libc instead. */
TEST_DECLARE(f113_config_rejects_partial_allocator) {
    const tl_allocator_t partial[] = {
        {.malloc_fn = api_test_malloc, .realloc_fn = api_test_realloc},
        {.free_fn = api_test_free},
        {.realloc_fn = api_test_realloc, .free_fn = api_test_free},
        {.calloc_fn = api_test_calloc, .realloc_fn = api_test_realloc, .free_fn = api_test_free},
        {.malloc_fn = api_test_malloc, .free_fn = api_test_free},   /* no realloc (cp2a-c-7) */
        {.calloc_fn = api_test_calloc},                             /* calloc alone */
    };
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    for (size_t i = 0; i < sizeof(partial) / sizeof(partial[0]); i++) {
        cfg.allocator = partial[i];
        TEST_ASSERT_STATUS(TL_EINVAL, api_try_open(&cfg));
    }

    /* calloc_fn stays optional (emulated with malloc + memset). */
    api_alloc_call_count = 0;
    api_free_call_count = 0;
    cfg.allocator = (tl_allocator_t){.malloc_fn = api_test_malloc,
                                     .realloc_fn = api_test_realloc,
                                     .free_fn = api_test_free};
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));
    TEST_ASSERT(api_alloc_call_count > 0 && api_free_call_count > 0);
    cfg.allocator.calloc_fn = api_test_calloc;
    TEST_ASSERT_STATUS(TL_OK, api_try_open(&cfg));
}

/*===========================================================================
 * Custom Logger Tests
 *===========================================================================*/

static int api_logger_call_count = 0;

static void api_test_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    (void)level;
    (void)msg;
    api_logger_call_count++;
}

TEST_DECLARE(api_custom_logger) {
    api_logger_call_count = 0;

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.log_fn = api_test_log_fn;
    cfg.log_ctx = NULL;

    tl_timelog_t* tl = NULL;
    tl_status_t s = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT(api_logger_call_count > 0);  /* Should have logged open message */

    tl_close(tl);
}

/*===========================================================================
 * Timestamp Type Tests
 *===========================================================================*/

TEST_DECLARE(api_timestamp_type_range) {
    /*
     * tl_ts_t should be able to represent full int64_t range.
     * Use TL_TS_MIN/TL_TS_MAX from public contract (not INT64_MIN/MAX).
     */
    tl_ts_t min_ts = TL_TS_MIN;
    tl_ts_t max_ts = TL_TS_MAX;

    TEST_ASSERT(min_ts < 0);
    TEST_ASSERT(max_ts > 0);
    TEST_ASSERT(min_ts < max_ts);

    /* Verify it's actually int64_t sized */
    TEST_ASSERT_EQ(8, sizeof(tl_ts_t));

    /* Verify TL_TS_MIN/MAX match documented values (INT64_MIN/MAX) */
    TEST_ASSERT_EQ(INT64_MIN, TL_TS_MIN);
    TEST_ASSERT_EQ(INT64_MAX, TL_TS_MAX);
}

/*===========================================================================
 * Write Path API Tests
 *===========================================================================*/

TEST_DECLARE(api_write_append_single) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));
    TEST_ASSERT_NOT_NULL(tl);

    /* Single append should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000, 42));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 2000, 43));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 3000, 44));

    tl_close(tl);
}

TEST_DECLARE(api_write_append_batch) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_record_t batch[3] = {
        {.ts = 100, .handle = 1},
        {.ts = 200, .handle = 2},
        {.ts = 300, .handle = 3},
    };

    /* Batch append should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_append_batch(tl, batch, 3, 0));

    /* Empty batch with valid pointer is no-op */
    TEST_ASSERT_STATUS(TL_OK, tl_append_batch(tl, batch, 0, 0));

    /* Empty batch with NULL pointer should be allowed as no-op (n=0) */
    TEST_ASSERT_STATUS(TL_OK, tl_append_batch(tl, NULL, 0, 0));

    /* NULL pointer with n > 0 is invalid */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(tl, NULL, 1, 0));

    tl_close(tl);
}

/* F-351 (CB-108-6): a count whose byte size overflows size_t describes no
 * array, so tl_append_batch refuses it with TL_EOVERFLOW before it reads a
 * record, as 1.4.0 did; 3cc6b7d's reserved-timestamp scan read past the
 * caller's array first. Nothing is stored, and a valid batch still gets the
 * reserved-timestamp check. */
TEST_DECLARE(f351_batch_count_past_size_max_is_eoverflow) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    tl_record_t rec[2] = {{.ts = 100, .handle = 1}, {.ts = 200, .handle = 2}};
    TEST_ASSERT_STATUS(TL_EOVERFLOW,
                       tl_append_batch(tl, rec, SIZE_MAX / sizeof(tl_record_t) + 1, 0));
    TEST_ASSERT_STATUS(TL_EOVERFLOW, tl_append_batch(tl, rec, SIZE_MAX, 0));
    uint64_t count = 1;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(0, count);

    rec[1].ts = TL_TS_MAX;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(tl, rec, 2, 0));
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(0, count);

    tl_close(tl);
}

/* F-010, D5: no record is stored at TL_TS_MAX, so a range [t1, t2) with
 * t2 <= TL_TS_MAX can cover every record and every delete can reach it.
 * tl_append and tl_append_batch refuse such a record with TL_EINVAL, and a
 * batch that holds one, anywhere, stores nothing. */
TEST_DECLARE(f010_append_at_ts_max_is_rejected) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 5, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 2));   /* the largest valid stamp */

    TEST_ASSERT_STATUS(TL_EINVAL, tl_append(tl, TL_TS_MAX, 3));
    const tl_record_t mid[3] = {{10, 4}, {TL_TS_MAX, 5}, {20, 6}};      /* out of order */
    const tl_record_t last[3] = {{30, 7}, {40, 8}, {TL_TS_MAX, 9}};     /* sorted */
    const tl_record_t only[1] = {{TL_TS_MAX, 10}};
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(tl, mid, 3, 0));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(tl, last, 3, TL_APPEND_HINT_MOSTLY_IN_ORDER));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(tl, only, 1, 0));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    uint64_t n = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &n));
    TEST_ASSERT_EQ_U64(2, n);
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_ts_t max_ts = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_max_ts(snap, &max_ts));
    TEST_ASSERT_EQ(TL_TS_MAX - 1, max_ts);
    tl_snapshot_release(snap);

    /* Every stored record is below TL_TS_MAX, so a bounded delete takes all. */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, TL_TS_MIN, TL_TS_MAX));
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &n));
    TEST_ASSERT_EQ_U64(0, n);
    tl_close(tl);
}

TEST_DECLARE(api_write_delete_range) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Delete range should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 200));

    /* Empty range is no-op (t1 == t2) */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 100));

    /* Invalid range (t1 > t2) should fail */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_delete_range(tl, 200, 100));

    tl_close(tl);
}

TEST_DECLARE(f051_delete_range_empty_is_a_no_op_reversed_is_einval) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 100));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, TL_TS_MIN, TL_TS_MIN));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, TL_TS_MAX, TL_TS_MAX));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, TL_TS_MIN));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_delete_range(tl, 101, 100));

    tl_snapshot_t* snap = NULL;
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_MSG(stats.tombstone_count == 0, "an empty or reversed range left a tombstone");
    tl_snapshot_release(snap);

    /* The check above can see a tombstone: a real range counts. */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 101));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_MSG(stats.tombstone_count == 1, "trigger not reached: a real delete left no tombstone");
    tl_snapshot_release(snap);

    tl_close(tl);
}

TEST_DECLARE(api_write_delete_before) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Delete before should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 1000));

    tl_close(tl);
}

TEST_DECLARE(api_write_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert some data */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 2000, 2));

    /* Flush should succeed (seals memtable) */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Flush empty is also OK */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_close(tl);
}

TEST_DECLARE(api_write_null_checks) {
    /* NULL timelog should return EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append(NULL, 1000, 1));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_append_batch(NULL, NULL, 0, 0));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_delete_range(NULL, 0, 100));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_delete_before(NULL, 100));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_flush(NULL));
}

/*===========================================================================
 * Maintenance API Mode Validation Tests
 *
 * These tests verify the maintenance API behaves correctly w.r.t. mode.
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Test: api_maint_start_wrong_mode_estate
 *
 * Purpose: Verify maint_start returns ESTATE when mode is TL_MAINT_DISABLED.
 *
 * When timelog is opened with TL_MAINT_DISABLED (must be explicit - the
 * default is now TL_MAINT_BACKGROUND), calling tl_maint_start() should
 * return TL_ESTATE since background maintenance is not enabled.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(api_maint_start_wrong_mode_estate) {
    /* Open with explicit TL_MAINT_DISABLED mode */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* maint_start should return ESTATE - background mode not enabled */
    TEST_ASSERT_STATUS(TL_ESTATE, tl_maint_start(tl));

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: api_maint_step_wrong_mode_estate
 *
 * Purpose: Verify maint_step returns ESTATE when mode is TL_MAINT_BACKGROUND.
 *
 * API semantics (per implementation):
 * - TL_MAINT_DISABLED: Manual mode - tl_maint_step() is the only way to
 *   perform maintenance work. Returns TL_OK/TL_EOF.
 * - TL_MAINT_BACKGROUND: Background thread does maintenance. Manual stepping
 *   is not allowed - tl_maint_step() returns TL_ESTATE.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(api_maint_step_wrong_mode_estate) {
    /*
     * Test 1: DISABLED mode (manual mode) - maint_step should WORK
     * In this mode, maint_step is the intended way to do maintenance.
     * Returns TL_EOF if no work available, TL_OK if work done.
     * NOTE: Must explicitly set DISABLED since default is now BACKGROUND.
     */
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* maint_step should succeed (TL_EOF = no work to do) */
    tl_status_t st = tl_maint_step(tl);
    TEST_ASSERT(st == TL_OK || st == TL_EOF);

    tl_close(tl);

    /*
     * Test 2: BACKGROUND mode (now the default) - maint_step should return ESTATE
     * In this mode, the background thread handles maintenance.
     * Manual stepping is not allowed.
     */
    tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));  /* Uses default BACKGROUND mode */

    /* In background mode, manual step is not allowed */
    TEST_ASSERT_STATUS(TL_ESTATE, tl_maint_step(tl));

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: api_maint_start_idempotent
 *
 * Purpose: Verify calling maint_start twice is safe and idempotent.
 *
 * Starting maintenance when already started should be a no-op or return
 * a status indicating already started (not crash or corrupt state).
 *---------------------------------------------------------------------------*/
TEST_DECLARE(api_maint_start_idempotent) {
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* First start should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));

    /*
     * Second start should be idempotent - per API contract:
     * "Idempotency: If already running, returns TL_OK without action."
     */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));

    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: api_maint_stop_idempotent
 *
 * Purpose: Verify calling maint_stop when not started is safe.
 *
 * Stopping maintenance when not started should be a no-op.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(api_maint_stop_idempotent) {
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /*
     * Stop before start should be safe - per API contract:
     * "Idempotency: Returns TL_OK if already stopped..."
     */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));

    /* Start then stop */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));

    /* Double stop should also be safe - per API contract */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: api_compact_sets_pending
 *
 * Purpose: Verify tl_compact() requests compaction (sets pending flag).
 *
 * Calling tl_compact() should signal that compaction should run.
 * This test verifies the call succeeds and doesn't corrupt state.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(api_compact_sets_pending) {
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert data and flush to create segments */
    for (int i = 0; i < 100; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(i * 100), (tl_handle_t)(i + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Request compaction - should succeed */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));

    /* Multiple calls should be safe (idempotent) */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));

    /* Verify state is still valid */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);

    tl_close(tl);
}

/*===========================================================================
 * on_drop_handle Contract Verification
 *===========================================================================*/

static int g_h05_drop_count = 0;

static void h05_track_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    (void)ts;
    (void)h;
    g_h05_drop_count++;
}

/**
 * Test: on_drop_handle NOT invoked at close.
 *
 * This test documents and verifies the intended behavior:
 * on_drop_handle fires ONLY when tombstones physically delete records
 * (compaction or flush). It is NOT invoked during tl_close().
 */
TEST_DECLARE(api_on_drop_handle_not_called_at_close) {
    g_h05_drop_count = 0;

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.on_drop_handle = h05_track_drop;
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert some records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Seal and flush to create a segment.
     * No tombstones: flush should not invoke on_drop_handle. */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_EQ(0, g_h05_drop_count);  /* Flush doesn't drop */

    /* Close WITHOUT any tombstones - callback should NOT fire.
     * on_drop_handle only fires during compaction when tombstones
     * actually delete records. */
    tl_close(tl);

    /* Verify: callback was never called (handles NOT dropped at close) */
    TEST_ASSERT_EQ(0, g_h05_drop_count);
}

/*===========================================================================
 * Maintenance Lifecycle
 *===========================================================================*/

/* F-031: after tl_maint_stop() nothing can free a sealed-queue slot, so a
 * write that finds the queue full must return TL_EBUSY at once instead of
 * waiting sealed_wait_ms (2 s here) for a worker that does not run. */
TEST_DECLARE(f031_backpressure_no_wait_after_maint_stop) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 2000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));

    int busy = 0;
    for (tl_ts_t ts = 0; ts < 100000 && busy < 2; ts++) {
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        if (st == TL_EBUSY) {
            busy++;  /* accepted; the full queue refused the seal */
        } else {
            TEST_ASSERT_STATUS(TL_OK, st);
        }
    }

    tl_snapshot_t* snap = NULL;
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    tl_snapshot_release(snap);

    /* Trigger state: the one queue slot holds a run that nobody flushes. */
    TEST_ASSERT_MSG(busy == 2 && stats.memtable_sealed_runs == 1,
                    "trigger not reached: the sealed queue never filled");
    TEST_ASSERT_EQ_U64(0, stats.backpressure_waits);

    tl_close(tl);
}

#ifndef _WIN32
/* Run fn(tl) in a fork() child. Returns its exit code, or -1 if it still
 * runs after 5 s (a hang; the child is killed). _exit skips atexit handlers
 * and LeakSanitizer: a child may leave an inherited instance unfreed. */
static int api_run_in_child(tl_timelog_t* tl, int (*fn)(tl_timelog_t*)) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        _exit(fn(tl));
    }
    if (pid < 0) {
        return -2;
    }
    for (int i = 0; i < 500; i++) {
        int status = 0;
        if (waitpid(pid, &status, WNOHANG) == pid) {
            return WIFEXITED(status) ? WEXITSTATUS(status)
                                     : 128 + WTERMSIG(status);
        }
        struct timespec pause = {0, 10 * 1000 * 1000};
        nanosleep(&pause, NULL);
    }
    kill(pid, SIGKILL);
    waitpid(pid, NULL, 0);
    return -1;
}

static int f030_child_close(tl_timelog_t* tl) {
    tl_close(tl);
    return 0;
}

static int f030_child_maint(tl_timelog_t* tl) {
    if (tl_maint_start(tl) != TL_ESTATE) {
        return 2;  /* there is no worker to start in a fork child */
    }
    if (tl_maint_stop(tl) != TL_OK) {
        return 3;  /* nor one to join */
    }
    tl_close(tl);
    return 0;
}

/* A parent thread in the worker's condvar wait at fork time, as the idle
 * worker is once the scheduler lets it get there. It sets in_wait under
 * maint_mu, which the wait alone gives up, so a thread that holds maint_mu
 * and reads it set knows the waiter sits in the wait (F-343). */
typedef struct {
    tl_timelog_t* tl;
    bool in_wait;   /* both under maint_mu */
    bool done;
} f030_waiter_t;

static void* f030_waiter(void* arg) {
    f030_waiter_t* w = (f030_waiter_t*)arg;
    tl_mutex_lock(&w->tl->maint_mu);
    w->in_wait = true;
    while (!w->done) {
        (void)tl_cond_timedwait(&w->tl->maint_cond, &w->tl->maint_mu, 60000);
    }
    tl_mutex_unlock(&w->tl->maint_mu);
    return NULL;
}

/* F-030: a fork() child of a process that owns a background instance can
 * close it. v1.4.0 hung in tl_close(): pthread_cond_destroy() waited for the
 * parent's worker, which sat in its condvar wait at fork time. */
TEST_DECLARE(f030_fork_child_close_does_not_hang) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_wakeup_ms = 60000;  /* the idle worker waits on its condvar */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 1000; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    /* Trigger state: the worker runs (start is idempotent), and a parent
     * thread sits in its condvar wait at fork time: the test's own, by
     * receipt, so the worker's timing does not decide the test (F-343). */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));
    f030_waiter_t w = { .tl = tl };
    tl_thread_t th;
    bool started = tl_thread_create(&th, f030_waiter, &w) == TL_OK;
    bool waiting = false;
    for (int i = 0; started && !waiting && i < 5000; i++) {
        tl_mutex_lock(&tl->maint_mu);
        waiting = w.in_wait;
        tl_mutex_unlock(&tl->maint_mu);
        if (!waiting) {
            tl_sleep_ms(1);   /* liveness poll, up to 5 s */
        }
    }

    int rc_close = api_run_in_child(tl, f030_child_close);
    /* Fork with maint_mu held, as when the worker holds it at fork time: the
     * child inherits it locked, so a tl_maint_stop() there that took it would
     * block (cp2a-c-3). The waiter sleeps in its wait meanwhile, and leaves it
     * before tl_close(), whose stop signals one waiter of maint_cond. */
    tl_mutex_lock(&tl->maint_mu);
    int rc_maint = api_run_in_child(tl, f030_child_maint);
    w.done = true;
    tl_cond_broadcast(&tl->maint_cond);
    tl_mutex_unlock(&tl->maint_mu);
    if (started) {
        tl_thread_join(&th, NULL);
    }

    uint64_t n = 0;
    tl_status_t count_st = tl_count(tl, &n);
    tl_close(tl);

    TEST_ASSERT_MSG(waiting, "trigger not reached: no parent thread sat in the worker's condvar wait");
    TEST_ASSERT_MSG(rc_close != -1, "fork child hung in tl_close()");
    TEST_ASSERT_EQ(0, rc_close);
    TEST_ASSERT_MSG(rc_maint != 2, "fork child: tl_maint_start() did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc_maint != 3, "fork child: tl_maint_stop() did not return TL_OK");
    TEST_ASSERT_MSG(rc_maint != -1, "fork child hung in tl_maint_stop() or tl_close()");
    TEST_ASSERT_EQ(0, rc_maint);
    /* The parent's instance is untouched by its children. */
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(1000, n);
}
#endif /* !_WIN32 */

#ifdef __linux__
static int g_f154_errors = 0;
static char g_f154_msg[256];

static void f154_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    if (level == TL_LOG_ERROR) {
        g_f154_errors++;
        snprintf(g_f154_msg, sizeof(g_f154_msg), "%s", msg);
    }
}

/* Child: RLIMIT_NPROC 1 lets no thread start, so a background open fails. */
static int f154_child(tl_timelog_t* unused) {
    (void)unused;
    struct rlimit rl;
    if (getrlimit(RLIMIT_NPROC, &rl) != 0) {
        return 10;
    }
    rl.rlim_cur = 1;
    if (setrlimit(RLIMIT_NPROC, &rl) != 0) {
        return 10;
    }

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.log_fn = f154_log_fn;
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st == TL_OK) {
        return 77;  /* the worker thread started anyway */
    }
    if (st != TL_EINTERNAL || tl != NULL) {
        return 3;
    }
    if (g_f154_errors != 1 || strstr(g_f154_msg, "maintenance thread") == NULL) {
        return 4;
    }
    return 0;
}

/* F-154 (core half): a failed maintenance-thread start is logged through
 * log_fn before tl_open()/tl_maint_start() return TL_EINTERNAL. */
TEST_DECLARE(f154_thread_create_failure_is_logged) {
    int rc = api_run_in_child(NULL, f154_child);
    if (rc == 77 && geteuid() == 0) {
        printf("[SKIP: root ignores RLIMIT_NPROC] ");
        return;
    }
    TEST_ASSERT_MSG(rc != 10, "setrlimit(RLIMIT_NPROC) failed in the child");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: the worker started under RLIMIT_NPROC 1");
    TEST_ASSERT_MSG(rc != 3, "background tl_open did not fail with TL_EINTERNAL and *out == NULL");
    TEST_ASSERT_MSG(rc != 4, "no single TL_LOG_ERROR line names the maintenance thread");
    TEST_ASSERT_EQ(0, rc);
}
#endif /* __linux__ */

/*===========================================================================
 * Maintenance Errors and Stop Latency (F-028, F-042)
 *===========================================================================*/

/* Stats of a fresh snapshot; zeroed when no snapshot can be taken. */
static tl_stats_t api_stats(tl_timelog_t* tl) {
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) == TL_OK) {
        (void)tl_stats(snap, &s);
        tl_snapshot_release(snap);
    }
    return s;
}

/* Append ascending records until `runs` memruns wait in the sealed queue.
 * Returns how many records were appended (TL_EBUSY ones are stored too). */
static tl_ts_t api_fill_sealed(tl_timelog_t* tl, uint64_t runs) {
    tl_ts_t ts = 0;
    while (ts < 100000 && api_stats(tl).memtable_sealed_runs < runs) {
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        if (st != TL_OK && st != TL_EBUSY) {
            break;
        }
        ts++;
    }
    return ts;
}

/* F-136: TL_EBUSY from a write means the write is applied: each write below
 * finds the sealed queue full, returns TL_EBUSY and takes effect, exactly once;
 * the relief is a flush, not a retry. */
TEST_DECLARE(f136_ebusy_means_committed) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 480;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 0;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    static tl_record_t recs[1100];
    test_model_t model = { recs, 0 };
    tl_snapshot_t* snap = NULL;

    tl_status_t st = TL_OK;
    tl_ts_t ts = 0;
    while (st == TL_OK && ts < 1000) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        model.recs[model.len++] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
        ts++;
    }
    TEST_ASSERT_MSG(st == TL_EBUSY, "trigger not reached: the sealed queue never filled");

    /* One more append, one batch, then the two deletes: all still busy. */
    TEST_ASSERT_STATUS(TL_EBUSY, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    model.recs[model.len++] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
    ts++;
    tl_record_t batch[3];
    for (int i = 0; i < 3; i++) {
        batch[i] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
        model.recs[model.len++] = batch[i];
        ts++;
    }
    TEST_ASSERT_STATUS(TL_EBUSY, tl_append_batch(tl, batch, 3, 0));
    TEST_ASSERT_STATUS(TL_EBUSY, tl_delete_range(tl, 5, 10));
    test_model_delete(&model, 5, 10);
    TEST_ASSERT_STATUS(TL_EBUSY, tl_delete_before(tl, 3));
    test_model_delete(&model, TL_TS_MIN, 3);

    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    bool matches = test_model_matches(&model, snap);
    tl_ts_t last = 0;
    tl_status_t last_st = tl_max_ts(snap, &last);
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(matches, "a busy write is not stored as written");
    TEST_ASSERT_STATUS(TL_OK, last_st);
    TEST_ASSERT_EQ(ts - 1, last);       /* the last timestamp is readable */

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    matches = test_model_matches(&model, snap);
    tl_snapshot_release(snap);
    tl_close(tl);
    TEST_ASSERT_MSG(matches, "the flush that relieved the queue changed the records");
}

#ifdef TL_TEST_HOOKS
extern tl_atomic_u32 tl_test_flush_fail_status;    /* tl_timelog.c */
extern volatile int tl_test_force_ebusy_count;     /* tl_compaction.c */

static void api_fail_flushes(tl_status_t st) {
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)st);
}

/* F-028: tl_maint_step() returns a failing flush's status. v1.4.0 fell through
 * to the compaction branch and returned TL_EOF ("no work") with the memrun
 * still queued, so `while (tl_maint_step(tl) == TL_OK)` stopped early. */
TEST_DECLARE(f028_maint_step_reports_flush_failure) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 512;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_ts_t n = api_fill_sealed(tl, 1);
    uint64_t sealed = api_stats(tl).memtable_sealed_runs;

    api_fail_flushes(TL_EINVAL);
    tl_status_t st_inval = tl_maint_step(tl);
    api_fail_flushes(TL_EBUSY);
    tl_status_t st_busy = tl_maint_step(tl);
    uint64_t sealed_failed = api_stats(tl).memtable_sealed_runs;
    api_fail_flushes(TL_OK);
    tl_status_t st_ok = tl_maint_step(tl);
    tl_stats_t s = api_stats(tl);
    tl_close(tl);

    TEST_ASSERT_MSG(sealed == 1, "trigger not reached: no sealed memrun");
    TEST_ASSERT_STATUS(TL_EINVAL, st_inval);
    TEST_ASSERT_STATUS(TL_EBUSY, st_busy);
    TEST_ASSERT_EQ_U64(1, sealed_failed);  /* the memrun stays queued */
    TEST_ASSERT_STATUS(TL_OK, st_ok);
    TEST_ASSERT_EQ_U64(0, s.memtable_sealed_runs);
    TEST_ASSERT_EQ_U64((uint64_t)n, s.records_estimate);
}

/* Counts the WARN lines the worker logs (from its own thread). */
static tl_atomic_u32 g_f028_warns;

static void f028_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    (void)msg;
    if (level == TL_LOG_WARN) {
        tl_atomic_fetch_add_u32(&g_f028_warns, 1, TL_MO_RELAXED);
    }
}

/* F-028: a worker whose flush keeps failing backs off (at most ~10 attempts
 * per second), logs one WARN per failure streak and counts the failures; it
 * drains the queue once the flush works again. v1.4.0 retried a TL_EINVAL
 * flush at once, forever, without a log line: one core at 100 %. */
TEST_DECLARE(f028_worker_backs_off_on_persistent_failure) {
    tl_atomic_store_relaxed_u32(&g_f028_warns, 0);
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.log_fn = f028_log_fn;
    cfg.log_level = TL_LOG_WARN;

    api_fail_flushes(TL_EINVAL);
    tl_timelog_t* tl = NULL;
    tl_status_t open_st = tl_open(&cfg, &tl);
    if (open_st != TL_OK) {
        api_fail_flushes(TL_OK);
        TEST_ASSERT_STATUS(TL_OK, open_st);
    }
    (void)api_fill_sealed(tl, 1);
    tl_stats_t s = api_stats(tl);
    for (int i = 0; i < 500 && s.maint_failures == 0; i++) {
        tl_sleep_ms(10);  /* until the first failure is counted (up to 5 s) */
        s = api_stats(tl);
    }
    uint64_t first = s.maint_failures;
    tl_sleep_ms(500);  /* about 7 attempts with backoff; millions without */
    tl_stats_t failing = api_stats(tl);
    uint32_t warns = tl_atomic_load_relaxed_u32(&g_f028_warns);
    api_fail_flushes(TL_OK);
    s = api_stats(tl);
    for (int i = 0; i < 500 && s.memtable_sealed_runs != 0; i++) {
        tl_sleep_ms(10);  /* liveness poll: the next retry comes within 100 ms */
        s = api_stats(tl);
    }
    tl_close(tl);

    TEST_ASSERT_MSG(failing.memtable_sealed_runs >= 1,
                    "trigger not reached: no memrun waited for the failing flush");
    TEST_ASSERT_MSG(first >= 1, "failed flushes not counted in maint_failures");
    TEST_ASSERT_MSG(failing.maint_failures - first <= 25,
                    "over 25 failed attempts in 0.5 s: no backoff");
    TEST_ASSERT_EQ(1, warns);
    TEST_ASSERT_EQ_U64(0, s.memtable_sealed_runs);
}

/* F-028: flush and compaction keep separate failure streaks. With every
 * compaction publish failing while flushes succeed, the worker logs one WARN
 * in total. v1.4.0 shared one backoff: each successful flush reset it, so every
 * failed compaction logged again (about 100 WARN lines per second). */
TEST_DECLARE(f028_compaction_failure_warns_once_per_streak) {
    tl_atomic_store_relaxed_u32(&g_f028_warns, 0);
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.max_delta_segments = 2;
    cfg.log_fn = f028_log_fn;
    cfg.log_level = TL_LOG_WARN;

    /* Set while no worker exists and reset after tl_close: the worker is the
     * only thread that touches the counter in between. */
    tl_test_force_ebusy_count = 1 << 30;
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) {
        tl_test_force_ebusy_count = 0;
        TEST_ASSERT_STATUS(TL_OK, st);
    }
    /* Ingest until flushes have succeeded between three failed compactions,
     * for at most 5 s. */
    uint64_t start = tl_monotonic_ms();
    tl_stats_t s = api_stats(tl);
    for (tl_ts_t ts = 0; (s.maint_failures < 3 || s.flushes_total < 4) &&
                         tl_monotonic_ms() - start < 5000; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        if (st != TL_OK && st != TL_EBUSY) {
            break;  /* TL_EBUSY: stored; the failing compaction holds L0 back */
        }
        if (ts % 64 == 0) {
            s = api_stats(tl);
        }
    }
    s = api_stats(tl);
    uint32_t warns = tl_atomic_load_relaxed_u32(&g_f028_warns);
    tl_close(tl);
    tl_test_force_ebusy_count = 0;

    TEST_ASSERT(st == TL_OK || st == TL_EBUSY);
    TEST_ASSERT_MSG(s.maint_failures >= 3 && s.flushes_total >= 4,
                    "trigger not reached: no flushes between failed compactions");
    TEST_ASSERT_EQ(1, warns);
}

/* F-028 (cp2a-c-2): an explicit compact() whose publish keeps failing is
 * retried with backoff, at most about 10 times per second, and the worker
 * waits between attempts instead of spinning a core. */
TEST_DECLARE(f028_failing_compaction_backs_off) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.max_delta_segments = 100;   /* only the explicit request compacts */

    tl_test_force_ebusy_count = 1 << 30;   /* as above: no worker yet */
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) {
        tl_test_force_ebusy_count = 0;
        TEST_ASSERT_STATUS(TL_OK, st);
    }
    for (tl_ts_t ts = 0; ts < 2; ts++) {   /* two L0 segments */
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
        (void)tl_flush(tl);
    }
    (void)tl_compact(tl);
    tl_stats_t s = api_stats(tl);
    for (int i = 0; i < 500 && s.maint_failures == 0; i++) {
        tl_sleep_ms(10);  /* until the first failure is counted (up to 5 s) */
        s = api_stats(tl);
    }
    uint64_t first = s.maint_failures;
    clock_t cpu0 = clock();
    tl_sleep_ms(500);  /* about 5 attempts with backoff; thousands without */
    clock_t cpu = clock() - cpu0;
    tl_stats_t failing = api_stats(tl);
    tl_close(tl);
    tl_test_force_ebusy_count = 0;

    TEST_ASSERT_MSG(first >= 1, "trigger not reached: the compaction never failed");
    TEST_ASSERT_MSG(failing.maint_failures - first <= 25,
                    "over 25 failed compactions in 0.5 s: no backoff");
#ifndef _WIN32  /* clock() is process CPU time on POSIX, wall time on Windows */
    TEST_ASSERT_MSG(cpu < CLOCKS_PER_SEC / 4, "the worker spins while the compaction backs off");
#else
    (void)cpu;
#endif
}

/* F-198: while every compaction fails, the worker keeps flushing: a failed
 * compaction backs off until a deadline instead of sleeping the worker, and
 * the drain loop does not stop for it before then. A writer in lock step with
 * the worker (seal one memrun, wait for its flush) makes each round one
 * wake-up. 4a0be50 attempted (and failed) a compaction after every flush and
 * then slept up to 100 ms: one failure per flush, writers in backpressure. */
TEST_DECLARE(f198_failing_compaction_keeps_flushing) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.max_delta_segments = 1;   /* compaction is due after every flush */

    tl_test_force_ebusy_count = 1 << 30;   /* as above: no worker yet */
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) {
        tl_test_force_ebusy_count = 0;
        TEST_ASSERT_STATUS(TL_OK, st);
    }
    tl_ts_t ts = 0;
    for (int round = 0; round < 40; round++) {
        uint64_t seals = api_stats(tl).seals_total;
        while (ts < 100000 && api_stats(tl).seals_total == seals) {
            (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));   /* TL_EBUSY: stored */
            ts++;
        }
        for (int i = 0; i < 5000 && api_stats(tl).flushes_total <= seals; i++) {
            tl_sleep_ms(1);   /* until the worker flushed this round's run (5 s) */
        }
    }
    tl_stats_t s = api_stats(tl);
    tl_close(tl);
    tl_test_force_ebusy_count = 0;

    TEST_ASSERT_MSG(s.flushes_total >= 40 && s.maint_failures >= 1,
                    "trigger not reached: 40 flushes while compaction fails");
    TEST_ASSERT_MSG(s.maint_failures * 2 <= s.flushes_total,
                    "a failed compaction per flush: the backoff throttles flushing");
}
/*---------------------------------------------------------------------------
 * A compaction publish that fails, and on_drop_handle (F-087 item 3)
 *---------------------------------------------------------------------------*/

#define F087_RECORDS 100
static uint8_t g_f087_drops[F087_RECORDS + 1];   /* by handle */

static void f087_on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    (void)ts;
    TEST_ASSERT(h >= 1 && h <= F087_RECORDS);
    if (g_f087_drops[h] < UINT8_MAX) {
        g_f087_drops[h]++;
    }
}

/* True if the handles of [first, last] dropped want times each and no other dropped. */
static bool f087_dropped(tl_handle_t first, tl_handle_t last, uint8_t want) {
    for (tl_handle_t h = 1; h <= F087_RECORDS; h++) {
        if (g_f087_drops[h] != ((h >= first && h <= last) ? want : 0)) {
            return false;
        }
    }
    return true;
}

static bool f087_matches(tl_timelog_t* tl, test_model_t* model) {
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return false;
    }
    bool same = test_model_matches(model, snap);
    tl_snapshot_release(snap);
    return same;
}

/* A compaction whose publish fails (twice) fires no drop; the one that
 * publishes fires each covered handle once. f118_compaction_drops_only_after_publish
 * counts the drops of one failure; this checks them by handle, so a drop that
 * fires twice cannot hide behind one that never fires. */
TEST_DECLARE(f087_compaction_drops_each_handle_once) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 100;   /* only the explicit request compacts */
    cfg.on_drop_handle = f087_on_drop;
    memset(g_f087_drops, 0, sizeof(g_f087_drops));

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    static tl_record_t recs[F087_RECORDS];
    test_model_t model = { recs, 0 };
    for (tl_ts_t ts = 0; ts < F087_RECORDS; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        model.recs[model.len++] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 10, 50));
    test_model_delete(&model, 10, 50);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_MSG(f087_dropped(1, 0, 0), "trigger not reached: a record dropped before the compaction");

    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_test_force_ebusy_count = 2;
    tl_status_t first = tl_maint_step(tl);
    bool none_first = f087_dropped(1, 0, 0);
    tl_status_t second = tl_maint_step(tl);
    bool none_second = f087_dropped(1, 0, 0);
    bool same_failed = f087_matches(tl, &model);
    tl_status_t third = tl_maint_step(tl);
    tl_test_force_ebusy_count = 0;
    bool once = f087_dropped(11, 50, 1);
    bool same = f087_matches(tl, &model);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EBUSY, first);
    TEST_ASSERT_MSG(none_first, "a failed publish fired a drop");
    TEST_ASSERT_STATUS(TL_EBUSY, second);
    TEST_ASSERT_MSG(none_second, "a failed publish fired a drop");
    TEST_ASSERT_MSG(same_failed, "a failed publish changed the visible records");
    TEST_ASSERT_STATUS(TL_OK, third);
    TEST_ASSERT_MSG(once, "a covered handle did not drop exactly once");
    TEST_ASSERT_MSG(same, "the published compaction changed the visible records");
}
#endif /* TL_TEST_HOOKS */

/* F-136's gated allocator (bpwait.c): while the gate is closed, every
 * allocation off the test's own threads waits, so the worker parks in the
 * first allocation of its flush (the flush's snapshot; flush_mu is its only
 * engine lock then). */
static tl_atomic_u32 g_gate_closed;
static tl_atomic_u32 g_gate_waiters;
static TL_THREAD_LOCAL int g_gate_test_thread;

static void api_gate(void) {
    if (!g_gate_test_thread && tl_atomic_load_relaxed_u32(&g_gate_closed)) {
        tl_atomic_fetch_add_u32(&g_gate_waiters, 1, TL_MO_RELAXED);
        while (tl_atomic_load_relaxed_u32(&g_gate_closed)) {
            tl_sleep_ms(1);
        }
    }
}
/* The thread that set g_gate_can_fail takes the one failure g_gate_fail_next arms. */
static tl_atomic_u32 g_gate_fail_next;
static TL_THREAD_LOCAL int g_gate_can_fail;
static bool api_gate_fails(void) {
    api_gate();
    return g_gate_can_fail && tl_atomic_load_relaxed_u32(&g_gate_fail_next) &&
           tl_atomic_fetch_sub_u32(&g_gate_fail_next, 1, TL_MO_RELAXED) == 1;
}
static void* api_gate_malloc(void* c, size_t n) { (void)c; return api_gate_fails() ? NULL : malloc(n); }
static void* api_gate_calloc(void* c, size_t k, size_t n) { (void)c; return api_gate_fails() ? NULL : calloc(k, n); }
static void* api_gate_realloc(void* c, void* p, size_t n) { (void)c; return api_gate_fails() ? NULL : realloc(p, n); }
static void api_gate_free(void* c, void* p) { (void)c; free(p); }

typedef struct {
    tl_timelog_t* tl;
    tl_status_t   st;
} api_stop_arg_t;

static void* api_stopper(void* arg) {
    api_stop_arg_t* a = (api_stop_arg_t*)arg;
    g_gate_test_thread = 1;
    a->st = tl_maint_stop(a->tl);
    return NULL;
}

/* Opens a background log on the gated allocator (gate open, no waiter
 * counted); extra settings come from cfg. */
static tl_status_t api_open_gated(tl_config_t* cfg, tl_timelog_t** out) {
    cfg->allocator.malloc_fn = api_gate_malloc;
    cfg->allocator.calloc_fn = api_gate_calloc;
    cfg->allocator.realloc_fn = api_gate_realloc;
    cfg->allocator.free_fn = api_gate_free;
    g_gate_test_thread = 1;
    tl_atomic_store_relaxed_u32(&g_gate_waiters, 0);
    tl_atomic_store_relaxed_u32(&g_gate_closed, 0);
    return tl_open(cfg, out);
}

/* With the gate closed: waits (up to 5 s) for the worker to park at it, stops
 * the worker from a second thread, waits until that stop is in flight
 * (tl_maint_start() returns TL_EBUSY exactly then: the parked worker cannot be
 * joined), checks that a second stop is TL_EBUSY too, opens the gate and joins
 * the stop. Opens the gate on every path. True if the worker parked and the
 * stop, in flight while it was parked, returned TL_OK. */
static bool api_stop_parked_worker(tl_timelog_t* tl) {
    for (int i = 0; i < 5000 && tl_atomic_load_relaxed_u32(&g_gate_waiters) == 0; i++) {
        tl_sleep_ms(1);
    }
    bool parked = tl_atomic_load_relaxed_u32(&g_gate_waiters) > 0;
    api_stop_arg_t stop = { tl, TL_EINTERNAL };
    tl_thread_t stopper;
    bool started = parked && tl_thread_create(&stopper, api_stopper, &stop) == TL_OK;
    bool stopping = false;
    for (int i = 0; started && !stopping && i < 5000; i++) {
        stopping = (tl_maint_start(tl) == TL_EBUSY);
        if (!stopping) {
            tl_sleep_ms(1);
        }
    }
    bool second_busy = stopping && tl_maint_stop(tl) == TL_EBUSY;
    tl_atomic_store_relaxed_u32(&g_gate_closed, 0);  /* the parked step completes */
    if (started) {
        (void)tl_thread_join(&stopper, NULL);
    }
    return parked && stopping && second_busy && stop.st == TL_OK;
}

/* Polls stats (up to 5 s) until done(s) holds; returns the last stats. */
static tl_stats_t api_poll(tl_timelog_t* tl, bool (*done)(const tl_stats_t*)) {
    tl_stats_t s = api_stats(tl);
    for (int i = 0; i < 5000 && !done(&s); i++) {
        tl_sleep_ms(1);
        s = api_stats(tl);
    }
    return s;
}
static bool api_compacted(const tl_stats_t* s) { return s->compactions_total > 0; }
static bool api_no_sealed(const tl_stats_t* s) { return s->memtable_sealed_runs == 0; }

/* F-042: tl_maint_stop() (and so tl_close) waits for the one step in flight,
 * not for the whole sealed queue; the runs left behind stay readable. v1.4.0's
 * drain loop ignored the stop: it flushed every sealed run first. */
TEST_DECLARE(f042_stop_returns_after_step_in_flight) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 8;  /* room for the runs below: no backpressure */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));

    /* The worker wakes at the first seal and parks inside that flush. */
    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    tl_ts_t n = api_fill_sealed(tl, 4);
    uint64_t sealed = api_stats(tl).memtable_sealed_runs;
    bool stopped = api_stop_parked_worker(tl);
    tl_stats_t s = api_stats(tl);
    tl_close(tl);

    TEST_ASSERT_MSG(sealed == 4, "trigger not reached: 4 runs queued");
    TEST_ASSERT_MSG(stopped, "trigger not reached: no stop in flight while the flush was parked");
    TEST_ASSERT_EQ_U64(1, s.flushes_total);          /* the step in flight only */
    TEST_ASSERT_EQ_U64(3, s.memtable_sealed_runs);   /* the rest stays queued */
    TEST_ASSERT_EQ_U64((uint64_t)n, s.records_estimate);  /* and readable */
}

/* F-042 (cp2a-c-1): a stop that lands during a flush after which compaction is
 * due skips the compaction too; the restarted worker runs it. Without the
 * stop check of the compaction branch the stopping worker ran a full merge. */
TEST_DECLARE(f042_stop_skips_due_compaction) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 8;
    cfg.max_delta_segments = 2;   /* due once the parked flush adds L0 #2 */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, -1, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));   /* L0 #1, by this thread */

    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    (void)api_fill_sealed(tl, 3);   /* the worker parks in its first flush */
    bool stopped = api_stop_parked_worker(tl);
    tl_stats_t at_stop = api_stats(tl);
    tl_status_t start_st = tl_maint_start(tl);
    tl_stats_t s = api_poll(tl, api_compacted);
    tl_close(tl);

    TEST_ASSERT_MSG(stopped, "trigger not reached: no stop in flight while the flush was parked");
    TEST_ASSERT_MSG(at_stop.segments_l0 == 2, "trigger not reached: compaction not due at the stop");
    TEST_ASSERT_EQ_U64(0, at_stop.compactions_total);   /* the stop skipped it */
    TEST_ASSERT_STATUS(TL_OK, start_st);
    TEST_ASSERT_MSG(s.compactions_total >= 1, "the restarted worker did not compact");
}

/* F-196: a stop that lands after the worker sampled an explicit compact() (it
 * parks in the flush it sampled with it) keeps the request for the restarted
 * worker. 4a0be50 skipped the step and dropped the request. */
TEST_DECLARE(f196_stop_keeps_sampled_compaction) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 8;
    cfg.max_delta_segments = 100;          /* only the explicit request compacts */
    cfg.maintenance_wakeup_ms = 60000;     /* no timed wake-up during the test */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 3; ts++) {   /* three L0 segments */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, -100 + ts, 1));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    /* Queue a flush and the request while no worker runs, so that the next
     * worker samples both in one iteration and parks in that flush. */
    tl_status_t stop_st = tl_maint_stop(tl);
    (void)api_fill_sealed(tl, 1);
    tl_status_t compact_st = tl_compact(tl);
    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    tl_status_t start_st = tl_maint_start(tl);
    bool stopped = api_stop_parked_worker(tl);
    tl_stats_t at_stop = api_stats(tl);
    tl_status_t restart_st = tl_maint_start(tl);
    tl_stats_t s = api_poll(tl, api_compacted);
    /* A fresh snapshot: the counter is bumped after the publish, so the
     * stats that saw it may hold the snapshot taken before it. */
    uint64_t l0_after = api_stats(tl).segments_l0;
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, stop_st);
    TEST_ASSERT_STATUS(TL_OK, compact_st);
    TEST_ASSERT_STATUS(TL_OK, start_st);
    TEST_ASSERT_MSG(stopped, "trigger not reached: no stop in flight while the flush was parked");
    TEST_ASSERT_EQ_U64(0, at_stop.compactions_total);   /* skipped by the stop */
    TEST_ASSERT_STATUS(TL_OK, restart_st);
    TEST_ASSERT_MSG(s.compactions_total >= 1, "the restarted worker dropped the compact() request");
    TEST_ASSERT_EQ_U64(0, l0_after);   /* all L0 work, as compact() promises */
}

/* F-196: a stop that lands after the worker sampled its flush work but before
 * its drain loop (it parks in the compaction check's delete-debt sweep) leaves
 * the run queued; the restarted worker flushes it at once. 4a0be50 waited for
 * the timed wake-up (maintenance_wakeup_ms) while writes reported busy. */
TEST_DECLARE(f196_restart_flushes_runs_left) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 8;
    cfg.maintenance_wakeup_ms = 60000;     /* no timed wake-up during the test */
    cfg.delete_debt_threshold = 1.0;       /* the debt sweep allocates, never due */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));
    for (tl_ts_t ts = -10; ts < 0; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, -10, -5));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));   /* L0 with a tombstone */

    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    (void)api_fill_sealed(tl, 1);   /* the worker wakes and parks in the sweep */
    bool stopped = api_stop_parked_worker(tl);
    tl_stats_t at_stop = api_stats(tl);
    tl_status_t restart_st = tl_maint_start(tl);
    tl_stats_t s = api_poll(tl, api_no_sealed);
    tl_close(tl);

    TEST_ASSERT_MSG(stopped, "trigger not reached: no stop in flight while the worker was parked");
    TEST_ASSERT_MSG(at_stop.memtable_sealed_runs == 1,
                    "trigger not reached: the stop did not land before the drain loop");
    TEST_ASSERT_STATUS(TL_OK, restart_st);
    TEST_ASSERT_EQ_U64(0, s.memtable_sealed_runs);   /* flushed without a timed wake-up */
}

/* FW-1, under F-196: a tl_flush that fails after its own seal asks the worker to flush. 0deec50 asked for nothing, so
 * with sealed_max_runs 1 the run waited for the timed wake-up: the next sealing write said TL_EBUSY and its wait
 * timed out with every row stored. */
TEST_DECLARE(f196_failed_flush_asks_the_worker) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 256;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 0;               /* as the binding opens it */
    cfg.maintenance_wakeup_ms = 60000;    /* no timed wake-up during the test */
    tl_timelog_t* tl = NULL;
    tl_status_t flush_st = TL_OK;
    uint64_t seals = 0;
    /* The first allocation of tl_flush whose failure comes after its seal: seals_total is 1, whatever the worker
     * has flushed since. */
    for (uint32_t k = 1; k <= 64 && !(flush_st == TL_ENOMEM && seals == 1); k++) {
        if (tl != NULL) {
            tl_close(tl);
        }
        TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));
        for (tl_ts_t ts = 0; ts < 3; ts++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        }
        g_gate_can_fail = 1;
        tl_atomic_store_relaxed_u32(&g_gate_fail_next, k);
        flush_st = tl_flush(tl);
        g_gate_can_fail = 0;
        tl_atomic_store_relaxed_u32(&g_gate_fail_next, 0);
        seals = api_stats(tl).seals_total;
    }
    /* Writes until one needs the queue's only slot while the run is still in it. */
    tl_ts_t n = 3;
    tl_status_t st = TL_OK;
    while (st == TL_OK && n < 1000) {
        st = tl_append(tl, n, (tl_handle_t)(n + 1));
        n++;
    }
    tl_status_t wait_st = (st == TL_EBUSY) ? tl_wait_backpressure(tl, 5000) : st;
    tl_status_t later_st = tl_flush(tl);
    uint64_t stored = 0;
    tl_status_t count_st = tl_count(tl, &stored);
    tl_close(tl);

    TEST_ASSERT_MSG(flush_st == TL_ENOMEM && seals == 1, "trigger not reached: no tl_flush failed after its seal");
    TEST_ASSERT_STATUS(TL_OK, wait_st);   /* 0deec50: TL_EBUSY, the worker never asked */
    TEST_ASSERT_STATUS(TL_OK, later_st);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64((uint64_t)n, stored);   /* every row, the failed flush's three among them */
}

/* Waits (up to 5 s) until a backpressure wait has begun, arms one allocation failure for the writer, opens the gate:
 * the worker flushes, the writer wakes, and its seal cannot allocate. */
static void* f136_seal_releaser(void* arg) {
    tl_timelog_t* tl = (tl_timelog_t*)arg;
    g_gate_test_thread = 1;
    for (int i = 0; i < 5000 && api_stats(tl).backpressure_waits == 0; i++) {
        tl_sleep_ms(1);
    }
    tl_atomic_store_relaxed_u32(&g_gate_fail_next, 1);
    tl_atomic_store_relaxed_u32(&g_gate_closed, 0);
    return NULL;
}

/* F-136, contract case b (cp9a-a-4): a stored write whose seal fails after its wait says TL_EBUSY, in the write's own
 * wait and in tl_wait_backpressure's: never TL_ENOMEM, which reads "not stored", and never a relieved TL_OK. */
static void f136_seal_fails_after_the_wait(uint32_t sealed_wait_ms) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = sealed_wait_ms;
    cfg.maintenance_wakeup_ms = 1;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));
    tl_atomic_store_relaxed_u32(&g_gate_fail_next, 0);
    g_gate_can_fail = 1;
    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    tl_ts_t n = 0;
    tl_status_t st = TL_OK;
    tl_thread_t releaser;
    bool started = tl_thread_create(&releaser, f136_seal_releaser, tl) == TL_OK;
    while (started && st == TL_OK && n < 100000) {   /* the queue fills, the worker parks, a write waits or says busy */
        st = tl_append(tl, n, (tl_handle_t)(n + 1));
        n++;
    }
    tl_status_t wait_st = st;
    if (sealed_wait_ms == 0 && st == TL_EBUSY) {
        wait_st = tl_wait_backpressure(tl, 5000);
    }
    if (started) {
        (void)tl_thread_join(&releaser, NULL);
    }
    g_gate_can_fail = 0;
    tl_atomic_store_relaxed_u32(&g_gate_closed, 0);
    uint32_t armed = tl_atomic_load_relaxed_u32(&g_gate_fail_next);
    tl_status_t flush_st = tl_flush(tl);
    static tl_record_t recs[100000];
    for (tl_ts_t ts = 0; ts < n; ts++) {
        recs[ts] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
    }
    test_model_t model = { recs, (size_t)n };
    tl_snapshot_t* snap = NULL;
    tl_status_t snap_st = tl_snapshot_acquire(tl, &snap);   /* asserted after the close, as every verdict (F-343) */
    bool same = snap_st == TL_OK && test_model_matches(&model, snap);
    if (snap_st == TL_OK) {
        tl_snapshot_release(snap);
    }
    tl_close(tl);

    TEST_ASSERT_MSG(started && armed == 0, "trigger not reached: no allocation of the writer failed after its wait");
    TEST_ASSERT_STATUS(TL_EBUSY, wait_st);
    TEST_ASSERT_STATUS(TL_OK, flush_st);
    TEST_ASSERT_STATUS(TL_OK, snap_st);
    TEST_ASSERT_MSG(same, "a record of a write that said TL_EBUSY is gone");
}

TEST_DECLARE(f136_seal_fails_after_the_writes_wait) {
    f136_seal_fails_after_the_wait(5000);
}

TEST_DECLARE(f136_seal_fails_after_tl_wait_backpressure) {
    f136_seal_fails_after_the_wait(0);
}

typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32 errors;     /* a status neither TL_OK nor TL_EBUSY */
    tl_atomic_u32 finished;   /* threads done */
} f087_cycle_t;

/* tl_maint_start and tl_maint_stop in a loop; TL_EBUSY is the other thread's stop. */
static void* f087_cycle_worker(void* arg) {
    f087_cycle_t* c = (f087_cycle_t*)arg;
    g_gate_test_thread = 1;
    for (int i = 0; i < 100; i++) {
        uint64_t before = api_stats(c->tl).flushes_total;
        tl_status_t start_st = tl_maint_start(c->tl);
        /* A stop right after a start finds a worker with nothing done: let it flush first, or the race has no flush in it. */
        for (int w = 0; w < 5 && api_stats(c->tl).flushes_total == before; w++) {
            tl_sleep_ms(1);
        }
        tl_status_t stop_st = tl_maint_stop(c->tl);
        if ((start_st != TL_OK && start_st != TL_EBUSY) || (stop_st != TL_OK && stop_st != TL_EBUSY)) {
            tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
        }
    }
    tl_atomic_fetch_add_u32(&c->finished, 1, TL_MO_RELAXED);
    return NULL;
}

static uint64_t g_f087_flushes_before;
static bool f087_flushed_all(const tl_stats_t* s) {
    return s->memtable_sealed_runs == 0 && s->flushes_total > g_f087_flushes_before;
}

/* F-087: tl_maint_start and tl_maint_stop from two threads next to a writer.
 * A stop in flight answers a start and a second stop with TL_EBUSY, forced by
 * parking the worker inside a flush (api_stop_parked_worker). Then two threads
 * cycle the worker while this thread writes, a free race for the sanitizer
 * legs. After it every record is stored once, and a last start leaves a worker
 * that flushes. */
TEST_DECLARE(f087_start_stop_race_keeps_every_record) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 4;
    cfg.sealed_wait_ms = 0;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, api_open_gated(&cfg, &tl));

    tl_atomic_store_relaxed_u32(&g_gate_closed, 1);
    tl_ts_t n = api_fill_sealed(tl, 1);
    bool stopped = api_stop_parked_worker(tl);

    f087_cycle_t c = { .tl = tl };
    tl_atomic_init_u32(&c.errors, 0);
    tl_atomic_init_u32(&c.finished, 0);
    tl_thread_t a, b;
    bool started_a = tl_thread_create(&a, f087_cycle_worker, &c) == TL_OK;
    bool started_b = tl_thread_create(&b, f087_cycle_worker, &c) == TL_OK;
    uint64_t flushes_at_race = api_stats(tl).flushes_total;
    static tl_record_t recs[101000];
    while (started_a && started_b && n < 100000 && tl_atomic_load_relaxed_u32(&c.finished) < 2) {
        tl_status_t st = tl_append(tl, n, (tl_handle_t)(n + 1));
        if (st == TL_EBUSY) {   /* the queue is full: give the worker its turn, or the writer ends the race alone */
            (void)tl_wait_backpressure(tl, 1);
        } else if (st != TL_OK) {
            tl_atomic_fetch_add_u32(&c.errors, 1, TL_MO_RELAXED);
        }
        n++;
    }
    if (started_a) {
        (void)tl_thread_join(&a, NULL);
    }
    if (started_b) {
        (void)tl_thread_join(&b, NULL);
    }
    uint64_t race_flushes = api_stats(tl).flushes_total - flushes_at_race;

    /* The cyclers stopped the worker for good: a last start, and a seal for it. */
    g_f087_flushes_before = api_stats(tl).flushes_total;
    tl_status_t last_start = tl_maint_start(tl);
    for (tl_ts_t end = n + 64; n < end; n++) {
        tl_status_t st = tl_append(tl, n, (tl_handle_t)(n + 1));
        if (st != TL_OK && st != TL_EBUSY) {
            tl_atomic_fetch_add_u32(&c.errors, 1, TL_MO_RELAXED);
        }
    }
    tl_stats_t s = api_poll(tl, f087_flushed_all);

    tl_status_t flush_st = tl_flush(tl);
    test_model_t model = { recs, (size_t)n };
    for (tl_ts_t ts = 0; ts < n; ts++) {
        recs[ts] = (tl_record_t){ ts, (tl_handle_t)(ts + 1) };
    }
    tl_snapshot_t* snap = NULL;
    tl_status_t snap_st = tl_snapshot_acquire(tl, &snap);
    bool same = snap_st == TL_OK && test_model_matches(&model, snap);
    if (snap_st == TL_OK) {
        tl_snapshot_release(snap);
    }
    tl_close(tl);

    TEST_ASSERT_MSG(stopped, "trigger not reached: no stop in flight while the flush was parked");
    TEST_ASSERT_MSG(started_a && started_b, "trigger not reached: no threads to race with");
    TEST_ASSERT_MSG(race_flushes > 0, "trigger not reached: no flush while the threads raced");
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&c.errors));
    TEST_ASSERT_STATUS(TL_OK, last_start);
    TEST_ASSERT_MSG(f087_flushed_all(&s), "the worker of the last start did not flush");
    TEST_ASSERT_STATUS(TL_OK, flush_st);
    TEST_ASSERT_MSG(same, "a record was lost or stored twice");
}

/*===========================================================================
 * Timelog Calls From a Callback (F-337)
 *
 * tl_flush(), tl_maint_step(), tl_maint_stop() and tl_close() on any log are
 * refused when the calling thread runs a callback: inside on_drop_handle of
 * a log, or anywhere on a log's maintenance worker. Before F-337 a
 * flush from a drop that a flush fired waited for the flush lock its own
 * thread held, a stop on the worker failed its join and left tl_close() to
 * abort, and a close freed the log under the code that called the callback.
 *===========================================================================*/

static struct {
    tl_timelog_t* tl;
    bool          with_close;  /* the callback also calls tl_close() */
    tl_atomic_u32 armed;       /* 1: the next drop calls; 2: the worker's next WARN line */
    tl_atomic_u32 done;        /* the calls returned */
    tl_atomic_u32 drops;
    tl_atomic_u32 refusals;    /* ERROR lines that say "refused" */
    int           on_owner;    /* the calls ran on the thread that opened the log */
    tl_status_t   flush, step, stop, append, count;
    tl_timelog_t* b;           /* nested: the trigger writes to b, and b's drop makes the calls */
} g_f337;
static TL_THREAD_LOCAL int g_f337_owner;  /* 1 on the thread that opened the log */

/* The calls under test, once: the four that are refused, then a write and a
 * read, which stay allowed. */
static void f337_calls(void) {
    tl_timelog_t* tl = g_f337.tl;
    uint64_t n = 0;
    g_f337.on_owner = g_f337_owner;
    g_f337.flush = tl_flush(tl);
    g_f337.step = tl_maint_step(tl);
    g_f337.stop = tl_maint_stop(tl);
    if (g_f337.with_close) {
        tl_close(tl);
    }
    g_f337.append = tl_append(tl, 1000000, 1);
    g_f337.count = tl_count(tl, &n);
    tl_atomic_store_u32(&g_f337.done, 1, TL_MO_RELEASE);
}

static bool f337_take(uint32_t armed) {
    return tl_atomic_cas_u32(&g_f337.armed, &armed, 0, TL_MO_ACQ_REL, TL_MO_RELAXED);
}

/* Nested: thirty records into the second log b, on this thread. Its 512-byte
 * memtable seals there, and the seal drops the ten records under its delete:
 * b's drop then makes the calls on this log, two callbacks deep. */
static void f337_trigger(void) {
    if (g_f337.b == NULL) {
        f337_calls();
        return;
    }
    tl_atomic_store_u32(&g_f337.armed, 3, TL_MO_RELEASE);
    for (tl_ts_t ts = 100; ts < 130; ts++) {
        (void)tl_append(g_f337.b, ts, (tl_handle_t)(ts + 1));
    }
}

static void f337_on_drop(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    (void)ctx;
    (void)ts;
    (void)handle;
    tl_atomic_fetch_add_u32(&g_f337.drops, 1, TL_MO_RELAXED);
    if (f337_take(1)) {
        f337_trigger();
    }
}

static void f337_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    if (level == TL_LOG_ERROR && strstr(msg, "refused") != NULL) {
        tl_atomic_fetch_add_u32(&g_f337.refusals, 1, TL_MO_RELAXED);
    }
    if (level == TL_LOG_WARN && !g_f337_owner && f337_take(2)) {
        f337_trigger();
    }
}

static bool f337_done(void) {
    return tl_atomic_load_u32(&g_f337.done, TL_MO_ACQUIRE) != 0;
}

static tl_status_t f337_open(tl_maint_mode_t mode, size_t memtable_max_bytes,
                             bool with_close, tl_timelog_t** out) {
    tl_atomic_store_relaxed_u32(&g_f337.armed, 0);
    tl_atomic_store_relaxed_u32(&g_f337.done, 0);
    tl_atomic_store_relaxed_u32(&g_f337.drops, 0);
    tl_atomic_store_relaxed_u32(&g_f337.refusals, 0);
    g_f337.with_close = with_close;
    g_f337.b = NULL;
    g_f337_owner = 1;

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = mode;
    cfg.memtable_max_bytes = memtable_max_bytes;  /* 0: the default, 1 MiB */
    cfg.max_delta_segments = 100;                 /* only an explicit request compacts */
    cfg.on_drop_handle = f337_on_drop;
    cfg.log_fn = f337_log_fn;
    cfg.log_level = TL_LOG_WARN;
    tl_status_t st = tl_open(&cfg, out);
    g_f337.tl = *out;
    return st;
}

/* Ten records, half of them under a tombstone: the next seal drops five. */
static void f337_fill(tl_timelog_t* tl) {
    for (tl_ts_t ts = 0; ts < 10; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    (void)tl_delete_range(tl, 0, 5);
}

/* A seal inside tl_append() fires the drop on the writer's own thread, with
 * no engine lock held: the calls from it hung nothing before F-337, they
 * returned TL_OK and ran a flush inside the append. In-process, so this one
 * runs on every platform. */
TEST_DECLARE(f337_seal_drop_calls_return_estate) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, f337_open(TL_MAINT_DISABLED, 512, false, &tl));
    f337_fill(tl);
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    for (tl_ts_t ts = 10; ts < 10000 && !f337_done(); ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    bool done = f337_done();
    tl_status_t owner_flush = tl_flush(tl);   /* outside the callback: allowed */
    tl_status_t owner_stop = tl_maint_stop(tl);
    tl_close(tl);

    TEST_ASSERT_MSG(done, "trigger not reached: no seal dropped a record");
    TEST_ASSERT_STATUS(TL_ESTATE, g_f337.flush);
    TEST_ASSERT_STATUS(TL_ESTATE, g_f337.step);
    TEST_ASSERT_STATUS(TL_ESTATE, g_f337.stop);
    TEST_ASSERT_STATUS(TL_OK, g_f337.append);
    TEST_ASSERT_STATUS(TL_OK, g_f337.count);
    TEST_ASSERT_STATUS(TL_OK, owner_flush);
    TEST_ASSERT_STATUS(TL_OK, owner_stop);
}

#ifndef _WIN32
/* The child's verdict once the callback made its calls: 0, or what went
 * wrong. rw: what the append and the count returned, TL_OK from a drop and
 * TL_ESTATE from a log line. Then the owner's own calls: the log is open, its
 * worker was left running, and tl_close() neither aborts nor frees twice. */
static int f337_verdict(tl_timelog_t* tl, bool on_owner, tl_status_t rw) {
    if (!f337_done()) {
        return 77;
    }
    if (g_f337.on_owner != (int)on_owner) {
        return 78;
    }
    if (g_f337.flush != TL_ESTATE) {
        return 2;
    }
    if (g_f337.step != TL_ESTATE) {
        return 3;
    }
    if (g_f337.stop != TL_ESTATE) {
        return 4;
    }
    if (tl_atomic_load_relaxed_u32(&g_f337.refusals) != 1) {
        return 5;
    }
    if (g_f337.append != rw || g_f337.count != rw) {
        return 6;
    }
    if (tl_flush(tl) != TL_OK || tl_maint_stop(tl) != TL_OK) {
        return 7;
    }
    tl_close(tl);
    return 0;
}

static void f337_expect(int rc) {
    TEST_ASSERT_MSG(rc != -1, "the child hung: a call from the callback, or the owner's after it, did not return");
    TEST_ASSERT_MSG(rc != 10, "tl_open failed in the child");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: the callback made no calls");
    TEST_ASSERT_MSG(rc != 78, "trigger not reached: the callback ran on the wrong thread");
    TEST_ASSERT_MSG(rc != 2, "tl_flush() from the callback did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 3, "tl_maint_step() from the callback did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 4, "tl_maint_stop() from the callback did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 5, "tl_close() from the callback did not log one refusal");
    TEST_ASSERT_MSG(rc != 6, "an append or a count from the callback: not TL_OK from a drop, "
                             "or not TL_ESTATE from a log line");
    TEST_ASSERT_MSG(rc != 7, "the owner's tl_flush() or tl_maint_stop() failed after the callback");
    TEST_ASSERT_EQ(0, rc);  /* any other code: the child died, 128 + its signal */
}

/* tl_flush() fires the drops of its own seal with the flush lock held. */
static int f337_child_flush(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_DISABLED, 0, true, &tl) != TL_OK) {
        return 10;
    }
    f337_fill(tl);
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    (void)tl_flush(tl);
    return f337_verdict(tl, true, TL_OK);
}

/* tl_maint_step()'s compaction fires its drops with no engine lock held. */
static int f337_child_compaction(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_DISABLED, 0, true, &tl) != TL_OK) {
        return 10;
    }
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    (void)tl_flush(tl);
    (void)tl_delete_range(tl, 10, 50);
    (void)tl_flush(tl);  /* the tombstone reaches L0: no record is dropped yet */
    if (tl_atomic_load_relaxed_u32(&g_f337.drops) != 0) {
        return 77;
    }
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    (void)tl_compact(tl);
    (void)tl_maint_step(tl);
    return f337_verdict(tl, true, TL_OK);
}

/* A drop on the worker's thread: with the worker stopped, a sealed run and a
 * tombstone over its records wait; the restarted worker's flush drops them. */
static void f337_worker_drop(tl_timelog_t* tl) {
    (void)tl_maint_stop(tl);
    for (tl_ts_t ts = 0; ts < 300; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    (void)tl_delete_range(tl, 0, 50);
    (void)tl_maint_start(tl);
    for (int i = 0; i < 500 && tl_atomic_load_relaxed_u32(&g_f337.drops) == 0; i++) {
        tl_sleep_ms(10);  /* until the worker's flush dropped a record (up to 5 s) */
    }
}

static int f337_child_worker_drop(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_BACKGROUND, 4096, true, &tl) != TL_OK) {
        return 10;
    }
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    f337_worker_drop(tl);
    for (int i = 0; i < 500 && !f337_done(); i++) {
        tl_sleep_ms(10);  /* until the calls returned (up to 5 s) */
    }
    return f337_verdict(tl, false, TL_OK);
}

/* F-337: tl_flush() from a drop that tl_flush() fired returns TL_ESTATE. It
 * waited for its own thread's flush lock, forever. */
TEST_DECLARE(f337_flush_drop_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_flush));
}

/* F-337: tl_close() from a drop is refused with one ERROR line and the log
 * stays open. It freed the log, and the compaction that called the callback
 * went on in freed memory. */
TEST_DECLARE(f337_compaction_drop_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_compaction));
}

/* F-337: tl_maint_stop() from a drop on the worker returns TL_ESTATE and the
 * worker runs on. Its join of itself failed (TL_EINTERNAL) and left the
 * worker STOPPING: every later stop returned TL_EBUSY and tl_close() aborted. */
TEST_DECLARE(f337_worker_drop_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_worker_drop));
}

/* Two logs whose drops call each other: log 0's flush fires its drop with
 * log 0's flush lock held; the drop calls the four refused calls on log 1,
 * whose drop, had its flush run, would call them on log 0. */
static struct {
    tl_timelog_t* log[2];
    tl_status_t   flush_other[2], step_other[2], stop_other[2];
    int           drops[2];
    int           refusals;   /* ERROR lines that say "refused" */
} g_f337x;

static void f337x_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    if (level == TL_LOG_ERROR && strstr(msg, "refused") != NULL) {
        g_f337x.refusals++;
    }
}

static void f337x_on_drop(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    (void)ts;
    (void)handle;
    int i = (int)(intptr_t)ctx;
    if (g_f337x.drops[i]++ == 0) {
        tl_timelog_t* other = g_f337x.log[1 - i];
        g_f337x.flush_other[i] = tl_flush(other);
        g_f337x.step_other[i] = tl_maint_step(other);
        g_f337x.stop_other[i] = tl_maint_stop(other);
        tl_close(other);  /* refused: one line */
    }
}

static bool f337x_refused(int i) {
    return g_f337x.flush_other[i] == TL_ESTATE && g_f337x.step_other[i] == TL_ESTATE &&
           g_f337x.stop_other[i] == TL_ESTATE;
}

static int f337_child_cross_log(tl_timelog_t* unused) {
    (void)unused;
    for (int i = 0; i < 2; i++) {
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.on_drop_handle = f337x_on_drop;
        cfg.on_drop_ctx = (void*)(intptr_t)i;
        cfg.log_fn = f337x_log_fn;
        if (tl_open(&cfg, &g_f337x.log[i]) != TL_OK) {
            return 10;
        }
        for (tl_ts_t ts = 0; ts < 100; ts++) {
            (void)tl_append(g_f337x.log[i], ts, (tl_handle_t)(ts + 1));
        }
        (void)tl_delete_range(g_f337x.log[i], 0, 50);
    }
    (void)tl_flush(g_f337x.log[0]);
    if (g_f337x.drops[0] == 0) {
        return 77;
    }
    if (g_f337x.refusals != 1) {
        return 4;  /* before log 1 is used again: a close that ran freed it */
    }
    if (!f337x_refused(0)) {
        return 2;
    }
    (void)tl_flush(g_f337x.log[1]);
    if (g_f337x.drops[1] == 0) {
        return 77;
    }
    if (g_f337x.refusals != 2) {
        return 4;
    }
    if (!f337x_refused(1)) {
        return 3;
    }
    tl_close(g_f337x.log[0]);
    tl_close(g_f337x.log[1]);
    return 0;
}

/* F-337: the four calls on another log from a drop are refused. A drop of
 * log 0 that flushed log 1, whose drop flushed log 0, waited forever for log
 * 0's flush lock, which its own thread held. */
TEST_DECLARE(f337_cross_log_calls_are_refused) {
    int rc = api_run_in_child(NULL, f337_child_cross_log);
    TEST_ASSERT_MSG(rc != -1, "the child hung: a flush through the second log's drop waited for its own lock");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: a flush dropped no record");
    TEST_ASSERT_MSG(rc != 2, "a call on the second log from the first log's drop did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 3, "a call on the first log from the second log's drop did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 4, "tl_close() of the other log from a drop was not refused with one line");
    TEST_ASSERT_EQ(0, rc);
}

/* A drop loop inside a drop loop: log 0's flush fires its drop with log 0's
 * flush lock held; the drop appends to log 1 until log 1's seal fires log 1's
 * drops on the same thread. The inner loop gives the outer mark back, so a
 * tl_flush() of log 0 after it is still refused. */
static struct {
    tl_timelog_t* log[2];
    int           drops[2];
    int           fired;
    tl_status_t   flush_after;
} g_f337n;

static void f337n_on_drop(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    (void)ts;
    (void)handle;
    int i = (int)(intptr_t)ctx;
    g_f337n.drops[i]++;
    if (i == 0 && !g_f337n.fired) {
        g_f337n.fired = 1;
        for (tl_ts_t t = 100; t < 10000 && g_f337n.drops[1] == 0; t++) {
            (void)tl_append(g_f337n.log[1], t, (tl_handle_t)(t + 1));  /* its seal drops five */
        }
        g_f337n.flush_after = tl_flush(g_f337n.log[0]);
    }
}

static int f337_child_nested(tl_timelog_t* unused) {
    (void)unused;
    for (int i = 0; i < 2; i++) {
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.memtable_max_bytes = i == 1 ? 512 : 0;
        cfg.on_drop_handle = f337n_on_drop;
        cfg.on_drop_ctx = (void*)(intptr_t)i;
        if (tl_open(&cfg, &g_f337n.log[i]) != TL_OK) {
            return 10;
        }
        for (tl_ts_t ts = 0; ts < 10; ts++) {
            (void)tl_append(g_f337n.log[i], ts, (tl_handle_t)(ts + 1));
        }
        (void)tl_delete_range(g_f337n.log[i], 0, 5);
    }
    (void)tl_flush(g_f337n.log[0]);
    if (!g_f337n.fired || g_f337n.drops[1] == 0) {
        return 77;
    }
    if (g_f337n.flush_after != TL_ESTATE) {
        return 2;
    }
    tl_close(g_f337n.log[0]);
    tl_close(g_f337n.log[1]);
    return 0;
}

/* F-337: a drop loop that runs inside another gives the outer loop's mark
 * back. Restored to none, a tl_flush() of the outer log from its drop waits
 * forever for the flush lock its own thread holds. */
TEST_DECLARE(f337_nested_drop_loop_keeps_the_mark) {
    int rc = api_run_in_child(NULL, f337_child_nested);
    TEST_ASSERT_MSG(rc != -1, "the child hung: the inner drop loop cleared the outer mark");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: no drop loop ran inside the first");
    TEST_ASSERT_MSG(rc != 2, "tl_flush() of the outer log after the inner drop loop was not refused");
    TEST_ASSERT_EQ(0, rc);
}

/* The caller's allocator and log_fn: a timelog call from them is refused. */
static struct {
    tl_timelog_t* tl;
    int           armed;      /* 1: the next malloc_fn calls; 2: log_fn closes on a refusal line; 3: and on "closing";
                                 4: free_fn appends when tl_close() frees the log's own block;
                                 5, 6, 7: the next calloc_fn, realloc_fn or free_fn appends */
    int           fired;
    int           refusals;   /* ERROR lines that say "refused" */
    int           depth, max_depth;
    tl_status_t   append, snap, stop;
} g_f337u;

static void* f337u_malloc(void* ctx, size_t n) {
    (void)ctx;
    if (g_f337u.armed == 1) {
        g_f337u.armed = 0;
        tl_snapshot_t* snap = NULL;
        g_f337u.append = tl_append(g_f337u.tl, 5000000, 1);
        g_f337u.snap = tl_snapshot_acquire(g_f337u.tl, &snap);
        if (g_f337u.snap == TL_OK) {
            tl_snapshot_release(snap);
        }
        g_f337u.stop = tl_maint_stop(g_f337u.tl);
        tl_close(g_f337u.tl);
        g_f337u.fired = 1;
    }
    return malloc(n);
}
static void f337u_append_once(void) {
    g_f337u.armed = 0;
    g_f337u.append = tl_append(g_f337u.tl, 8000000, 1);
    g_f337u.fired = 1;
}
static void* f337u_calloc(void* ctx, size_t count, size_t size) {
    (void)ctx;
    if (g_f337u.armed == 5) {
        f337u_append_once();
    }
    return calloc(count, size);
}
static void* f337u_realloc(void* ctx, void* ptr, size_t n) {
    (void)ctx;
    if (g_f337u.armed == 6) {
        f337u_append_once();
    }
    return realloc(ptr, n);
}
static void f337u_free(void* ctx, void* ptr) {
    (void)ctx;
    if (g_f337u.armed == 4 && ptr == (void*)g_f337u.tl) {
        g_f337u.armed = 0;
        g_f337u.append = tl_append(g_f337u.tl, 7000000, 1);
    } else if (g_f337u.armed == 7 && ptr != NULL) {
        f337u_append_once();
    }
    free(ptr);
}

static void f337u_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    if (level == TL_LOG_ERROR && strstr(msg, "refused") != NULL) {
        g_f337u.refusals++;
    }
    if ((g_f337u.armed >= 2 && strstr(msg, "refused") != NULL) ||
        (g_f337u.armed == 3 && strstr(msg, "timelog closing") != NULL)) {
        if (++g_f337u.depth > g_f337u.max_depth) {
            g_f337u.max_depth = g_f337u.depth;
        }
        tl_close(g_f337u.tl);
        g_f337u.depth--;
    }
}

static tl_status_t f337u_open(bool with_allocator, bool with_log_fn) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.log_fn = with_log_fn ? f337u_log_fn : NULL;
    cfg.log_level = TL_LOG_INFO;
    if (with_allocator) {
        cfg.allocator.malloc_fn = f337u_malloc;
        cfg.allocator.calloc_fn = f337u_calloc;
        cfg.allocator.realloc_fn = f337u_realloc;
        cfg.allocator.free_fn = f337u_free;
    }
    memset(&g_f337u, 0, sizeof(g_f337u));
    return tl_open(&cfg, &g_f337u.tl);
}

/* The first allocation of a write runs under its engine lock. The gate
 * starts closed, as in a process that never opened a log with an allocator
 * or a log_fn: tl_open must open it. */
static int f337_child_allocator(tl_timelog_t* unused) {
    (void)unused;
    tl_atomic_store_relaxed_u32(&tl__cb_user_any, 0);
    if (f337u_open(true, true) != TL_OK) {
        return 10;
    }
    g_f337u.armed = 1;
    for (tl_ts_t ts = 0; ts < 200000 && !g_f337u.fired; ts++) {
        (void)tl_append(g_f337u.tl, ts, (tl_handle_t)(ts + 1));
    }
    if (!g_f337u.fired) {
        return 77;
    }
    if (g_f337u.append != TL_ESTATE || g_f337u.snap != TL_ESTATE || g_f337u.stop != TL_ESTATE) {
        return 2;
    }
    if (g_f337u.refusals != 1) {
        return 5;
    }
    uint64_t n = 0;
    if (tl_append(g_f337u.tl, 6000000, 1) != TL_OK || tl_count(g_f337u.tl, &n) != TL_OK) {
        return 6;
    }
    g_f337u.armed = 4;
    g_f337u.append = TL_OK;
    tl_close(g_f337u.tl);
    return g_f337u.append == TL_ESTATE ? 0 : 7;
}

/* calloc_fn, realloc_fn and free_fn, each called inside a write or a flush,
 * of a log with an allocator and no log_fn: the allocator alone opens the
 * gate, and a write from each function is refused. */
static int f337_child_allocator_each(tl_timelog_t* unused) {
    (void)unused;
    tl_atomic_store_relaxed_u32(&tl__cb_user_any, 0);
    if (f337u_open(true, false) != TL_OK) {
        return 10;
    }
    for (int armed = 5; armed <= 7; armed++) {
        g_f337u.armed = armed;
        g_f337u.fired = 0;
        g_f337u.append = TL_OK;
        for (tl_ts_t ts = 0; ts < 200000 && !g_f337u.fired; ts++) {
            (void)tl_append(g_f337u.tl, ts, (tl_handle_t)(ts + 1));
            if (ts % 64 == 63) {
                (void)tl_flush(g_f337u.tl);
            }
        }
        if (!g_f337u.fired) {
            return 77;
        }
        if (g_f337u.append != TL_ESTATE) {
            return armed;  /* 5 calloc_fn, 6 realloc_fn, 7 free_fn */
        }
    }
    uint64_t n = 0;
    return tl_append(g_f337u.tl, 9000000, 1) == TL_OK && tl_count(g_f337u.tl, &n) == TL_OK ? 0 : 8;
}

/* log_fn closes the log on a refusal line, then on the closing line. */
static int f337_child_log_fn(tl_timelog_t* unused) {
    (void)unused;
    if (f337u_open(false, true) != TL_OK) {
        return 10;
    }
    (void)tl_append(g_f337u.tl, 1, 1);
#ifndef TL_DEBUG  /* a TL_DEBUG build asserts after this refusal's line */
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(g_f337u.tl, &snap) != TL_OK) {
        return 10;
    }
    g_f337u.armed = 2;
    tl_close(g_f337u.tl);  /* refused: a snapshot is open; each refusal line closes again */
    if (g_f337u.max_depth != 2 || g_f337u.refusals != 2) {
        return 2;  /* the second refusal's line, logged inside log_fn twice, is dropped */
    }
    tl_snapshot_release(snap);
#endif
    g_f337u.armed = 3;
    g_f337u.max_depth = 0;
    g_f337u.refusals = 0;
    tl_close(g_f337u.tl);  /* closes; its closing line and that refusal's line close again */
    return g_f337u.max_depth == 2 && g_f337u.refusals == 1 ? 0 : 3;
}

/* F-337: a call from the caller's allocator returns TL_ESTATE, and tl_close()
 * from it is refused. A write from it under the engine lock of the write that
 * allocated waited forever, and a close freed the log under that write. */
TEST_DECLARE(f337_allocator_calls_are_refused) {
    int rc = api_run_in_child(NULL, f337_child_allocator);
    TEST_ASSERT_MSG(rc != -1, "the child hung: a call from malloc_fn waited for its own write's lock");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: no write allocated");
    TEST_ASSERT_MSG(rc != 2, "a call from malloc_fn did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 5, "tl_close() from malloc_fn did not log one refusal");
    TEST_ASSERT_MSG(rc != 6, "the log did not work after the callback");
    TEST_ASSERT_MSG(rc != 7, "a call from free_fn, when tl_close() freed the log's own block, was not refused");
    TEST_ASSERT_EQ(0, rc);
}

/* F-337: a write from calloc_fn, realloc_fn or free_fn returns TL_ESTATE, in
 * a log whose only callback is the allocator. Uncounted, such a write waited
 * forever for the lock of the write or flush that allocated. */
TEST_DECLARE(f337_each_allocator_function_is_refused) {
    int rc = api_run_in_child(NULL, f337_child_allocator_each);
    TEST_ASSERT_MSG(rc != -1, "the child hung: a write from an allocator function waited for its own lock");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: an allocator function was not called");
    TEST_ASSERT_MSG(rc != 5, "a write from calloc_fn did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 6, "a write from realloc_fn did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 7, "a write from free_fn did not return TL_ESTATE");
    TEST_ASSERT_MSG(rc != 8, "the log did not work after the callbacks");
    TEST_ASSERT_EQ(0, rc);
}

/* F-337: tl_close() from log_fn is refused; its line reaches log_fn once,
 * and a line logged inside that call is dropped. A log_fn that closed on an
 * error line recursed through the refusal lines until the stack ended; one
 * that closed on the closing line freed the log under the close that logged
 * it. */
TEST_DECLARE(f337_log_fn_close_is_refused) {
    int rc = api_run_in_child(NULL, f337_child_log_fn);
    TEST_ASSERT_MSG(rc != -1, "the child hung");
    TEST_ASSERT_MSG(rc != 2, "tl_close() from log_fn on a refusal line recursed, or its lines reached log_fn "
                             "other than twice");
    TEST_ASSERT_MSG(rc != 3, "tl_close() from log_fn on the closing line: not refused once, or its line "
                             "reached log_fn other than once");
    TEST_ASSERT_EQ(0, rc);
}

/* F-337: a longjmp out of a drop leaves its thread marked as inside it (the
 * header's rule 5: a callback returns), so the calls refused there stay
 * refused, and the refused tl_close() names the longjmp. */
static jmp_buf g_f337j_jb;
static int g_f337j_lines;   /* refusal lines that name the longjmp */

static void f337j_on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    (void)ts;
    (void)h;
    longjmp(g_f337j_jb, 1);
}

static void f337j_log_fn(void* ctx, int level, const char* msg) {
    (void)ctx;
    if (level == TL_LOG_ERROR && strstr(msg, "longjmp") != NULL) {
        g_f337j_lines++;
    }
}

static int f337_child_longjmp(tl_timelog_t* unused) {
    (void)unused;
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 64 * 1024;
    cfg.on_drop_handle = f337j_on_drop;
    cfg.log_fn = f337j_log_fn;
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return 10;
    }
    if (setjmp(g_f337j_jb) == 0) {
        for (tl_ts_t i = 0; i < 100; i++) {
            (void)tl_append(tl, i, 1);
        }
        (void)tl_delete_range(tl, 0, 50);
        for (tl_ts_t i = 1000; i < 100000; i++) {
            (void)tl_append(tl, i, 1);   /* a seal fires the drop, which jumps */
        }
        return 77;
    }
    if (tl_flush(tl) != TL_ESTATE) {
        return 2;
    }
    tl_close(tl);   /* refused; the log is the child's to leak */
    return g_f337j_lines == 1 ? 0 : 3;
}

TEST_DECLARE(f337_longjmp_out_of_a_drop_is_named) {
    int rc = api_run_in_child(NULL, f337_child_longjmp);
    TEST_ASSERT_MSG(rc != -1, "the child hung");
    TEST_ASSERT_MSG(rc != 77, "trigger not reached: no seal fired a drop");
    TEST_ASSERT_MSG(rc != 2, "tl_flush() after a longjmp out of a drop was not refused");
    TEST_ASSERT_MSG(rc != 3, "the refused tl_close() did not name the longjmp once");
    TEST_ASSERT_EQ(0, rc);
}

/* b's drop, beside its only use: on Windows an unused static fails the /W4 /WX build (C4505). */
static void f337_b_drop(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    (void)ctx;
    (void)ts;
    (void)handle;
    if (f337_take(3)) {
        f337_calls();
    }
}

/* The second log of the nested cases: manual, 512 bytes, ten records under a
 * delete; the thirty more that f337_trigger writes seal it. */
static tl_status_t f337_open_b(void) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 512;
    cfg.on_drop_handle = f337_b_drop;
    tl_status_t st = tl_open(&cfg, &g_f337.b);
    if (st != TL_OK) {
        g_f337.b = NULL;
        return st;
    }
    for (tl_ts_t ts = 0; ts < 10; ts++) {
        (void)tl_append(g_f337.b, ts, (tl_handle_t)(ts + 1));
    }
    return tl_delete_range(g_f337.b, 0, 10);
}

/* Two callbacks deep on the owner's thread: tl_flush() fires a drop of this
 * log, which writes to the second log, whose drop calls back into this one. */
static int f337_child_nested_drop(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_DISABLED, 0, true, &tl) != TL_OK || f337_open_b() != TL_OK) {
        return 10;
    }
    f337_fill(tl);
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    (void)tl_flush(tl);
    return f337_verdict(tl, true, TL_OK);
}

/* The same on the worker's thread: its flush fires the first drop. */
static int f337_child_nested_worker(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_BACKGROUND, 4096, true, &tl) != TL_OK || f337_open_b() != TL_OK) {
        return 10;
    }
    tl_atomic_store_relaxed_u32(&g_f337.armed, 1);
    f337_worker_drop(tl);
    for (int i = 0; i < 500 && !f337_done(); i++) {
        tl_sleep_ms(10);  /* until the calls returned (up to 5 s) */
    }
    return f337_verdict(tl, false, TL_OK);
}

/* F-337 two callbacks deep, through a second log's drop. With one pointer the
 * inner drop hid the outer mark: tl_flush() waited for the flush lock its own
 * thread held, and tl_maint_stop() on the worker failed its join, after which
 * tl_close() aborted. */
TEST_DECLARE(f337_nested_drop_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_nested_drop));
}

TEST_DECLARE(f337_nested_worker_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_nested_worker));
}

#ifdef TL_TEST_HOOKS
/* The worker's WARN line for a failed flush: a callback on the worker's
 * thread that is no drop. Before it the worker has run both drop loops, a
 * flush's and a compaction's, which must leave nothing behind that changes
 * what is refused in it. */
static int f337_child_worker_log(tl_timelog_t* unused) {
    (void)unused;
    tl_timelog_t* tl = NULL;
    if (f337_open(TL_MAINT_BACKGROUND, 4096, true, &tl) != TL_OK) {
        return 10;
    }
    f337_worker_drop(tl);  /* its flush drops the 50 records under [0, 50), no more */
    for (tl_ts_t ts = 500; ts < 600; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    (void)tl_flush(tl);
    (void)tl_delete_range(tl, 510, 550);
    (void)tl_flush(tl);    /* the tombstone and its records are in L0 */
    (void)tl_compact(tl);  /* only the worker compacts: its loop drops them */
    for (int i = 0; i < 500 && tl_atomic_load_relaxed_u32(&g_f337.drops) <= 50; i++) {
        tl_sleep_ms(10);  /* until a 51st drop, the compaction's (up to 5 s) */
    }
    if (tl_atomic_load_relaxed_u32(&g_f337.drops) <= 50) {
        return 77;
    }
    api_fail_flushes(TL_ENOMEM);
    tl_atomic_store_relaxed_u32(&g_f337.armed, 2);
    for (tl_ts_t ts = 1000; ts < 1300; ts++) {
        (void)tl_append(tl, ts, (tl_handle_t)(ts + 1));  /* seals a run for the failing flush */
    }
    for (int i = 0; i < 500 && !f337_done(); i++) {
        tl_sleep_ms(10);  /* until the calls returned (up to 5 s) */
    }
    api_fail_flushes(TL_OK);
    return f337_verdict(tl, false, TL_ESTATE);  /* from log_fn: every call refused */
}

/* F-337: the worker's thread is refused in any callback, a log line too:
 * from a log line every call that takes the log is refused, the append and
 * the count too, also after the worker's drop loops. */
TEST_DECLARE(f337_worker_log_line_calls_are_refused) {
    f337_expect(api_run_in_child(NULL, f337_child_worker_log));
}
#endif /* TL_TEST_HOOKS */
#endif /* !_WIN32 */

/*===========================================================================
 * Statistics Bounds (F-039)
 *===========================================================================*/

/* F-039: stats min_ts/max_ts are the bounds of the stored records; tombstones
 * do not widen them. v1.4.0 reported the snapshot's pruning bounds, which
 * include tombstone extents: [INT64_MIN, 1999] below instead of [50, 99], and
 * [INT64_MIN, 99] for a log that holds only a delete. */
TEST_DECLARE(f039_stats_bounds_are_record_bounds) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 1000, 2000));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 50));
    tl_stats_t mem = api_stats(tl);  /* 0..49 deleted but still stored */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    tl_stats_t seg = api_stats(tl);  /* the flush dropped 0..49 */
    tl_close(tl);

    TEST_ASSERT_MSG(mem.tombstone_count == 2 && seg.tombstone_count == 2,
                    "trigger not reached: no tombstones beyond the records");
    TEST_ASSERT_EQ(50, seg.min_ts);
    TEST_ASSERT_EQ(99, seg.max_ts);
    TEST_ASSERT(mem.min_ts >= 0 && mem.min_ts <= 50);
    TEST_ASSERT_EQ(99, mem.max_ts);

    /* Only a tombstone: the empty sentinels. */
    tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 100));
    tl_stats_t none = api_stats(tl);
    tl_close(tl);
    TEST_ASSERT_MSG(none.tombstone_count == 1, "trigger not reached: no tombstone");
    TEST_ASSERT_EQ(TL_TS_MAX, none.min_ts);
    TEST_ASSERT_EQ(TL_TS_MIN, none.max_ts);
}

/* Stats of a manual log whose smallest record (ts 0) lives in one source only,
 * above it the active run 100000..100009: 0 the OOO head, 1 an OOO run, 2 a
 * sealed memrun, 3 an L1 segment. */
static tl_stats_t f039_min_in(int source) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = (source == 2) ? 512 : 0;   /* 512: seals after ~21 records */
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return s;
    }
    if (source >= 2) {
        for (tl_ts_t ts = 0; ts < 22; ts++) {
            (void)tl_append(tl, ts, 1);
        }
    }
    if (source == 3) {
        (void)tl_flush(tl);
        (void)tl_compact(tl);
        while (tl_maint_step(tl) == TL_OK) {
        }
    }
    for (tl_ts_t ts = 100000; ts < 100010; ts++) {
        (void)tl_append(tl, ts, 1);
    }
    for (tl_ts_t ts = 0; ts < (source == 0 ? 1 : source == 1 ? 1024 : 0); ts++) {
        (void)tl_append(tl, ts, 1);   /* below the run; 1,024 fill one chunk: a run */
    }
    s = api_stats(tl);
    tl_close(tl);
    return s;
}

/* F-039 (cp2a-c-4): every record source widens the bounds on its own: the OOO
 * head, an OOO run, a sealed memrun and an L1 segment. */
TEST_DECLARE(f039_stats_bounds_cover_every_source) {
    tl_stats_t head = f039_min_in(0);
    tl_stats_t run = f039_min_in(1);
    tl_stats_t sealed = f039_min_in(2);
    tl_stats_t l1 = f039_min_in(3);

    TEST_ASSERT_MSG(head.memtable_ooo_records == 1 && run.memtable_ooo_records == 1024 &&
                    sealed.memtable_sealed_runs == 1 && l1.segments_l1 >= 1 &&
                    l1.segments_l0 == 0, "trigger not reached: the sources");
    TEST_ASSERT_EQ(0, head.min_ts);
    TEST_ASSERT_EQ(0, run.min_ts);
    TEST_ASSERT_EQ(0, sealed.min_ts);
    TEST_ASSERT_EQ(0, l1.min_ts);
    TEST_ASSERT_EQ(100009, head.max_ts);
    TEST_ASSERT_EQ(100009, l1.max_ts);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_api_semantics_tests(void) {
    /* Status codes (2 tests) */
    RUN_TEST(api_strerror_returns_non_null);
    RUN_TEST(api_strerror_unknown_code);

    /* Configuration (4 tests) */
    RUN_TEST(api_config_defaults);
    RUN_TEST(api_config_null_returns_einval);
    RUN_TEST(f114_config_rejects_nan_threshold);
    RUN_TEST(f153_config_rejects_degenerate_sizes);

    /* Lifecycle (8 tests) */
    RUN_TEST(api_open_null_out_returns_einval);
    RUN_TEST(api_open_with_defaults);
    RUN_TEST(api_open_with_explicit_config);
    RUN_TEST(api_close_null_is_safe);
    RUN_TEST(api_open_close_lifecycle);
    RUN_TEST(api_open_invalid_time_unit);
    RUN_TEST(api_open_invalid_maint_mode);
    RUN_TEST(api_open_negative_time_unit);

    /* Custom allocator (2 tests) */
    RUN_TEST(api_custom_allocator);
    RUN_TEST(f113_config_rejects_partial_allocator);

    /* Custom logger (1 test) */
    RUN_TEST(api_custom_logger);

    /* Timestamp type (1 test) */
    RUN_TEST(api_timestamp_type_range);

    /* Write path API (9 tests) */
    RUN_TEST(api_write_append_single);
    RUN_TEST(api_write_append_batch);
    RUN_TEST(f351_batch_count_past_size_max_is_eoverflow);
    RUN_TEST(f010_append_at_ts_max_is_rejected);
    RUN_TEST(api_write_delete_range);
    RUN_TEST(f051_delete_range_empty_is_a_no_op_reversed_is_einval);
    RUN_TEST(api_write_delete_before);
    RUN_TEST(api_write_flush);
    RUN_TEST(api_write_null_checks);

    /* Maintenance API mode validation (5 tests) */
    RUN_TEST(api_maint_start_wrong_mode_estate);
    RUN_TEST(api_maint_step_wrong_mode_estate);
    RUN_TEST(api_maint_start_idempotent);
    RUN_TEST(api_maint_stop_idempotent);
    RUN_TEST(api_compact_sets_pending);

    /* on_drop_handle contract verification (1 test) */
    RUN_TEST(api_on_drop_handle_not_called_at_close);

    /* Maintenance lifecycle */
    RUN_TEST(f031_backpressure_no_wait_after_maint_stop);
#ifndef _WIN32
    RUN_TEST(f030_fork_child_close_does_not_hang);
#endif
#ifdef __linux__
    RUN_TEST(f154_thread_create_failure_is_logged);
#endif

    /* TL_EBUSY contract of the write calls */
    RUN_TEST(f136_ebusy_means_committed);

    /* Maintenance errors and stop latency */
#ifdef TL_TEST_HOOKS
    RUN_TEST(f028_maint_step_reports_flush_failure);
    RUN_TEST(f028_worker_backs_off_on_persistent_failure);
    RUN_TEST(f028_compaction_failure_warns_once_per_streak);
    RUN_TEST(f028_failing_compaction_backs_off);
    RUN_TEST(f198_failing_compaction_keeps_flushing);
    RUN_TEST(f087_compaction_drops_each_handle_once);
#endif
    RUN_TEST(f042_stop_returns_after_step_in_flight);
    RUN_TEST(f042_stop_skips_due_compaction);
    RUN_TEST(f196_stop_keeps_sampled_compaction);
    RUN_TEST(f196_restart_flushes_runs_left);
    RUN_TEST(f196_failed_flush_asks_the_worker);
    /* No assertion of these three returns while a thread of theirs or their
     * log is open, so a failure leaves nothing running and the tests after it
     * still run (F-343). */
    RUN_TEST(f136_seal_fails_after_the_writes_wait);
    RUN_TEST(f136_seal_fails_after_tl_wait_backpressure);
    RUN_TEST(f087_start_stop_race_keeps_every_record);

    /* Timelog calls from a callback */
    RUN_TEST(f337_seal_drop_calls_return_estate);
#ifndef _WIN32
    RUN_TEST(f337_flush_drop_calls_are_refused);
    RUN_TEST(f337_compaction_drop_calls_are_refused);
    RUN_TEST(f337_worker_drop_calls_are_refused);
    RUN_TEST(f337_cross_log_calls_are_refused);
    RUN_TEST(f337_nested_drop_loop_keeps_the_mark);
    RUN_TEST(f337_nested_drop_calls_are_refused);
    RUN_TEST(f337_nested_worker_calls_are_refused);
    RUN_TEST(f337_allocator_calls_are_refused);
    RUN_TEST(f337_each_allocator_function_is_refused);
    RUN_TEST(f337_log_fn_close_is_refused);
    RUN_TEST(f337_longjmp_out_of_a_drop_is_named);
#ifdef TL_TEST_HOOKS
    RUN_TEST(f337_worker_log_line_calls_are_refused);
#endif
#endif

    /* Statistics bounds */
    RUN_TEST(f039_stats_bounds_are_record_bounds);
    RUN_TEST(f039_stats_bounds_cover_every_source);
}
