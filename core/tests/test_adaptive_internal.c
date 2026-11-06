/*===========================================================================
 * test_adaptive_internal.c - Adaptive Segmentation Internal Tests
 *
 * These tests verify invariants and internal API behavior for the adaptive
 * segmentation subsystem: configuration, the quantum snap, the density
 * feed, and the window a compaction commits.
 *
 * CLASSIFICATION: Implementation tests, not public API contract tests.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"

/* TL_ADAPTIVE_INTERNAL_TEST is defined via CMake (target_compile_definitions) */
#include "tl_adaptive.h"
#include "tl_window.h"  /* tl_floor_div_i64 */
#include "internal/tl_timelog_internal.h"

#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <math.h>
#include <float.h>

/*===========================================================================
 * Test Helpers
 *===========================================================================*/

/**
 * Create a default adaptive config with sensible test values.
 */
static tl_adaptive_config_t make_test_config(void) {
    tl_adaptive_config_t cfg = {0};
    cfg.target_records = 10000;
    cfg.min_window = 1000;
    cfg.max_window = 100000;
    cfg.hysteresis_pct = 10;
    cfg.window_quantum = 1000;
    cfg.alpha = 0.3;
    cfg.warmup_flushes = 3;
    cfg.stale_flushes = 10;
    cfg.failure_backoff_threshold = 3;
    cfg.failure_backoff_pct = 20;
    return cfg;
}

/**
 * Create a default adaptive state with EWMA initialized.
 */
static tl_adaptive_state_t make_initialized_state(double density) {
    tl_adaptive_state_t state = {0};
    state.ewma_density = density;
    state.ewma_initialized = true;
    state.flush_count = 10;  /* Past warmup */
    state.last_density_update_flush = 9;  /* Not stale */
    return state;
}

/**
 * Check if two doubles are approximately equal (within tolerance).
 */
static bool approx_eq(double a, double b, double tol) {
    if (isnan(a) && isnan(b)) return true;
    if (isinf(a) && isinf(b)) return (a > 0) == (b > 0);
    return fabs(a - b) <= tol;
}

/*===========================================================================
 * Configuration Validation Tests
 *===========================================================================*/

TEST_DECLARE(adapt_config_valid) {
    tl_adaptive_config_t cfg = make_test_config();
    TEST_ASSERT_STATUS(TL_OK, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_disabled_valid) {
    /* All zeros: the default picker's config (CP6d), valid */
    tl_adaptive_config_t cfg = {0};
    TEST_ASSERT_STATUS(TL_OK, tl_adaptive_config_validate(&cfg));
}

/* CP6d: the default log picks its window too, so the bounds and the quantum
 * are checked without target_records; alpha and hysteresis_pct, which act on
 * nothing, are checked only with it, as in 1.4.0. */
TEST_DECLARE(adapt_config_bounds_checked_without_target) {
    tl_adaptive_config_t cfg = {0};
    cfg.min_window = 50000;
    cfg.max_window = 10000;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
    cfg = (tl_adaptive_config_t){0};
    cfg.window_quantum = -1;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
    cfg = (tl_adaptive_config_t){0};
    cfg.alpha = 1.5;
    cfg.hysteresis_pct = 101;
    TEST_ASSERT_STATUS(TL_OK, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_min_max) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.min_window = 50000;
    cfg.max_window = 10000;  /* max < min */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_alpha_too_high) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.alpha = 1.5;  /* > 1.0 */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_alpha_negative) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.alpha = -0.1;  /* < 0 */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_hysteresis) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.hysteresis_pct = 101;  /* > 100 */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_valid_zero_guardrails) {
    /* Zero guardrails = no enforcement, should be valid */
    tl_adaptive_config_t cfg = make_test_config();
    cfg.min_window = 0;
    cfg.max_window = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_alpha_nan) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.alpha = NAN;  /* Not finite */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_alpha_inf) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.alpha = INFINITY;  /* Not finite */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_negative_min_window) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.min_window = -100;  /* Negative is invalid */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_negative_max_window) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.max_window = -100;  /* Negative is invalid */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

TEST_DECLARE(adapt_config_invalid_negative_quantum) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.window_quantum = -10;  /* Negative is invalid */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_adaptive_config_validate(&cfg));
}

/*===========================================================================
 * Quantum Snapping Tests (NEAREST-quantum, not floor!)
 *===========================================================================*/

TEST_DECLARE(adapt_quantum_round_down) {
    TEST_ASSERT_EQ(10000, tl__adaptive_snap(10300, 1000));  /* 300 < 500, snap down */
}

TEST_DECLARE(adapt_quantum_round_up) {
    TEST_ASSERT_EQ(11000, tl__adaptive_snap(10500, 1000));  /* 500 >= 500, snap up */
}

TEST_DECLARE(adapt_quantum_round_up_600) {
    TEST_ASSERT_EQ(11000, tl__adaptive_snap(10600, 1000));  /* 600 > 500, snap up */
}

TEST_DECLARE(adapt_quantum_exact) {
    TEST_ASSERT_EQ(10000, tl__adaptive_snap(10000, 1000));
}

TEST_DECLARE(adapt_quantum_zero) {
    /* quantum = 0 means no snapping */
    TEST_ASSERT_EQ(10300, tl__adaptive_snap(10300, 0));
}

TEST_DECLARE(adapt_quantum_overflow_guard) {
    /* A round-up past TL_TS_MAX is skipped: TL_TS_MAX - 100 snaps down */
    TEST_ASSERT_EQ(TL_TS_MAX - 807, tl__adaptive_snap(TL_TS_MAX - 100, 1000));
}

TEST_DECLARE(adapt_quantum_small_value) {
    TEST_ASSERT_EQ(110, tl__adaptive_snap(105, 10));  /* 5 >= 5, round up */
}

/*---------------------------------------------------------------------------
 * Odd Quantum Tests
 *
 * For odd quantum q=7, threshold = ceil(7/2) = 4
 * Values 0, 1, 2, 3 round down
 * Values 4, 5, 6 round up
 *---------------------------------------------------------------------------*/

TEST_DECLARE(adapt_quantum_odd_round_down) {
    TEST_ASSERT_EQ(7, tl__adaptive_snap(10, 7));   /* rem 3 < 4 */
}

TEST_DECLARE(adapt_quantum_odd_round_up) {
    TEST_ASSERT_EQ(14, tl__adaptive_snap(11, 7));  /* rem 4 >= 4 */
}

TEST_DECLARE(adapt_quantum_odd_boundary) {
    TEST_ASSERT_EQ(14, tl__adaptive_snap(17, 7));  /* rem 3 -> down */
    TEST_ASSERT_EQ(21, tl__adaptive_snap(18, 7));  /* rem 4 -> up */
}

TEST_DECLARE(adapt_quantum_odd_larger) {
    /* q = 13: threshold 7 */
    TEST_ASSERT_EQ(26, tl__adaptive_snap(26, 13));  /* exact multiple */
    TEST_ASSERT_EQ(26, tl__adaptive_snap(32, 13));  /* rem 6 < 7 */
    TEST_ASSERT_EQ(39, tl__adaptive_snap(33, 13));  /* rem 7 >= 7 */
}

/* F-026: the half-up threshold was (q + 1) / 2, a signed overflow at
 * window_quantum = INT64_MAX (UBSan reports it; the value happened to come
 * out right). The exact midpoint 2^62 rounds up to one quantum. */
TEST_DECLARE(f026_snap_quantum_int64_max_no_overflow) {
    TEST_ASSERT_EQ(INT64_MAX, tl__adaptive_snap((tl_ts_t)1 << 62, INT64_MAX));
}

/* F-032: a window that rounds to less than half a quantum snapped to 0, and
 * the snap then kept the current window: the window could never shrink to
 * one quantum. It snaps to one quantum. */
TEST_DECLARE(f032_snap_small_candidate_is_one_quantum) {
    TEST_ASSERT_EQ(1000, tl__adaptive_snap(250, 1000));
    TEST_ASSERT_EQ(1000, tl__adaptive_snap(100, 1000));
    TEST_ASSERT_EQ(1000, tl__adaptive_snap(1, 1000));
    TEST_ASSERT_EQ(1, tl__adaptive_snap(1, 0));
}

/* Floor-division oracle: q = floor(a / b) iff 0 <= a - q*b < b. Unsigned
 * arithmetic is exact modulo 2^64, which is all that check needs. */
static bool floor_div_ok(int64_t a, int64_t b) {
    int64_t q = tl_floor_div_i64(a, b);
    return (uint64_t)a - (uint64_t)q * (uint64_t)b < (uint64_t)b;
}

/* F-118 (ratchet row M20): the floor correction of tl_floor_div_i64 for
 * negative numerators, against the oracle: every a on, just below and just
 * above the multiples of small divisors, and the int64 edges. No caller
 * passes a negative numerator, so no adaptive test can reach the correction. */
TEST_DECLARE(f118_floor_div_matches_floor_oracle) {
    static const int64_t small[] = {1, 2, 3, 7, 10, 3600};
    for (size_t i = 0; i < sizeof(small) / sizeof(small[0]); i++) {
        for (int64_t a = -3 * small[i] - 1; a <= 3 * small[i] + 1; a++) {
            TEST_ASSERT(floor_div_ok(a, small[i]));
        }
    }

    static const int64_t edges[] = {INT64_MIN, INT64_MIN + 1, -1, 1, INT64_MAX};
    static const int64_t big[] = {1, 3, 1000, INT64_MAX};
    for (size_t i = 0; i < sizeof(big) / sizeof(big[0]); i++) {
        for (size_t j = 0; j < sizeof(edges) / sizeof(edges[0]); j++) {
            TEST_ASSERT(floor_div_ok(edges[j], big[i]));
        }
    }
}

/*===========================================================================
 * State Initialization Tests
 *===========================================================================*/

TEST_DECLARE(adapt_state_init_zeros) {
    tl_adaptive_state_t state;
    memset(&state, 0xFF, sizeof(state));  /* Garbage fill */
    tl_adaptive_state_init(&state);

    TEST_ASSERT_EQ_U64(0, state.last_flush_records);
    TEST_ASSERT_EQ(0, state.last_flush_min_ts);
    TEST_ASSERT_EQ(0, state.last_flush_max_ts);
    TEST_ASSERT_EQ_U64(0, state.flush_count);
    TEST_ASSERT_EQ_U64(0, state.last_density_update_flush);
    TEST_ASSERT(approx_eq(state.ewma_density, 0.0, 0.0001));
    TEST_ASSERT(!state.ewma_initialized);
    TEST_ASSERT_EQ(0, state.consecutive_failures);
    /* NOTE: last_compact_windows removed - not used in implementation */
}

/*===========================================================================
 * Density Update Tests
 *===========================================================================*/

TEST_DECLARE(adapt_density_first_sample) {
    tl_adaptive_config_t cfg = make_test_config();
    tl_adaptive_state_t state = {0};

    tl_flush_metrics_t metrics = {
        .record_count = 1000,
        .min_ts = 0,
        .max_ts = 999   /* span = 1000 */
    };

    tl_adaptive_update_density(&state, &cfg, &metrics);

    /* First sample initializes directly (no smoothing) */
    /* density = 1000 / 1000 = 1.0 */
    TEST_ASSERT(state.ewma_initialized);
    TEST_ASSERT(approx_eq(state.ewma_density, 1.0, 0.0001));
    TEST_ASSERT_EQ_U64(1, state.flush_count);
}

TEST_DECLARE(adapt_density_ewma_smoothing) {
    tl_adaptive_config_t cfg = make_test_config();
    cfg.alpha = 0.5;  /* 50% weight on new sample */

    tl_adaptive_state_t state = {0};
    state.ewma_density = 1.0;
    state.ewma_initialized = true;
    state.flush_count = 5;

    tl_flush_metrics_t metrics = {
        .record_count = 2000,
        .min_ts = 0,
        .max_ts = 999   /* span = 1000, density = 2.0 */
    };

    tl_adaptive_update_density(&state, &cfg, &metrics);

    /* EWMA: new = alpha * sample + (1 - alpha) * old */
    /* new = 0.5 * 2.0 + 0.5 * 1.0 = 1.5 */
    TEST_ASSERT(approx_eq(state.ewma_density, 1.5, 0.0001));
    TEST_ASSERT_EQ_U64(6, state.flush_count);
}

TEST_DECLARE(adapt_density_empty_ignored) {
    tl_adaptive_config_t cfg = make_test_config();
    tl_adaptive_state_t state = make_initialized_state(1.0);
    uint64_t old_flush_count = state.flush_count;

    tl_flush_metrics_t metrics = {
        .record_count = 0,
        .min_ts = 0,
        .max_ts = 0
    };

    tl_adaptive_update_density(&state, &cfg, &metrics);

    /* State should be unchanged */
    TEST_ASSERT(approx_eq(state.ewma_density, 1.0, 0.0001));
    /* flush_count still increments (we did flush, just no records) */
    TEST_ASSERT_EQ_U64(old_flush_count + 1, state.flush_count);
    /* But density was not updated */
    TEST_ASSERT_EQ_U64(old_flush_count - 1, state.last_density_update_flush);
}

TEST_DECLARE(adapt_density_negative_span) {
    tl_adaptive_config_t cfg = make_test_config();
    tl_adaptive_state_t state = make_initialized_state(1.0);

    tl_flush_metrics_t metrics = {
        .record_count = 1000,
        .min_ts = 1000,
        .max_ts = 500   /* Invalid: max < min */
    };

    tl_adaptive_update_density(&state, &cfg, &metrics);

    /* Should skip update due to invalid span */
    TEST_ASSERT(approx_eq(state.ewma_density, 1.0, 0.0001));
}

TEST_DECLARE(adapt_density_overflow_span) {
    tl_adaptive_config_t cfg = make_test_config();
    tl_adaptive_state_t state = make_initialized_state(1.0);

    tl_flush_metrics_t metrics = {
        .record_count = 1000,
        .min_ts = TL_TS_MIN,
        .max_ts = TL_TS_MAX   /* span would overflow */
    };

    tl_adaptive_update_density(&state, &cfg, &metrics);

    /* Should skip update due to overflow */
    TEST_ASSERT(approx_eq(state.ewma_density, 1.0, 0.0001));
}

/*===========================================================================
 * Span Computation Tests
 *===========================================================================*/

TEST_DECLARE(adapt_span_basic) {
    int64_t span = tl__adaptive_compute_span(0, 999);
    TEST_ASSERT_EQ(1000, span);  /* max - min + 1 */
}

TEST_DECLARE(adapt_span_single_point) {
    int64_t span = tl__adaptive_compute_span(100, 100);
    TEST_ASSERT_EQ(1, span);  /* Single point has span 1 */
}

TEST_DECLARE(adapt_span_negative) {
    int64_t span = tl__adaptive_compute_span(1000, 500);
    TEST_ASSERT_EQ(0, span);  /* Invalid: max < min -> 0 */
}

TEST_DECLARE(adapt_span_overflow) {
    int64_t span = tl__adaptive_compute_span(TL_TS_MIN, TL_TS_MAX);
    TEST_ASSERT_EQ(0, span);  /* Would overflow -> 0 */
}

TEST_DECLARE(adapt_span_large_valid) {
    /* Large but valid span */
    tl_ts_t min_ts = -1000000000LL;
    tl_ts_t max_ts = 1000000000LL;
    int64_t span = tl__adaptive_compute_span(min_ts, max_ts);
    TEST_ASSERT_EQ(2000000001LL, span);
}

/*===========================================================================
 * E2E Configuration Tests
 *
 * These tests verify that adaptive configuration is properly validated
 * and integrated at tl_open() time.
 *===========================================================================*/

TEST_DECLARE(adapt_e2e_config_defaults_zeros) {
    /* tl_config_init_defaults zeroes adaptive: the default picker,
     * 65,536 records per window (CP6d) */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    /* adaptive struct should be zeroed */
    TEST_ASSERT_EQ((uint64_t)0, cfg.adaptive.target_records);
    TEST_ASSERT_EQ((tl_ts_t)0, cfg.adaptive.min_window);
    TEST_ASSERT_EQ((tl_ts_t)0, cfg.adaptive.max_window);
    TEST_ASSERT_EQ((uint32_t)0, cfg.adaptive.hysteresis_pct);
    TEST_ASSERT_EQ((tl_ts_t)0, cfg.adaptive.window_quantum);
}

TEST_DECLARE(adapt_e2e_open_invalid_rejected) {
    /* Opening with invalid adaptive config should fail */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    /* Set invalid config: max < min */
    cfg.adaptive.target_records = 10000;
    cfg.adaptive.min_window = 50000;
    cfg.adaptive.max_window = 10000;  /* Invalid: max < min */

    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_EINVAL, st);
    TEST_ASSERT_PTR_EQ(NULL, tl);
}

TEST_DECLARE(adapt_e2e_open_valid_accepted) {
    /* Opening with valid adaptive config should succeed */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    /* Set valid adaptive config */
    cfg.adaptive.target_records = 10000;
    cfg.adaptive.min_window = 1000;
    cfg.adaptive.max_window = 100000;
    cfg.adaptive.alpha = 0.3;
    cfg.adaptive.warmup_flushes = 3;

    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);

    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT(tl != NULL);

    /* Clean up */
    tl_close(tl);
}

TEST_DECLARE(adapt_e2e_stats_disabled_shows_window) {
    /* Without target_records, stats show the effective window, one hour at
     * open until the first compaction picks it (F-104, CP6d), and zeros
     * elsewhere */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    /* adaptive all zeros: the default picker */

    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_snapshot_t* snap = NULL;
    st = tl_snapshot_acquire(tl, &snap);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_stats_t stats;
    st = tl_stats(snap, &stats);
    TEST_ASSERT_STATUS(TL_OK, st);

    TEST_ASSERT_EQ(tl_window_default_size(TL_TIME_MS), stats.adaptive_window);
    TEST_ASSERT_EQ((uint64_t)0, stats.adaptive_flush_count);
    TEST_ASSERT_EQ((uint32_t)0, stats.adaptive_failures);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(adapt_e2e_stats_enabled_window) {
    /* When adaptive is enabled, stats show current window */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    cfg.adaptive.target_records = 10000;
    cfg.adaptive.min_window = 1000;
    cfg.adaptive.max_window = 100000;
    cfg.adaptive.alpha = 0.3;
    cfg.adaptive.warmup_flushes = 3;

    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_snapshot_t* snap = NULL;
    st = tl_snapshot_acquire(tl, &snap);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_stats_t stats;
    st = tl_stats(snap, &stats);
    TEST_ASSERT_STATUS(TL_OK, st);

    /* adaptive_window should be the effective window size */
    TEST_ASSERT(stats.adaptive_window > 0);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(f032_adapt_e2e_compaction_commits_window) {
    /*
     * E2E test: a manually flushed log's next compaction commits the window
     * its stored records ask for (F-032: the window once kept its
     * configured 50000 for ever).
     */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    /* Configure adaptive with specific parameters for predictable behavior */
    cfg.adaptive.target_records = 100;     /* Low target for quick test */
    cfg.adaptive.min_window = 1000;        /* 1000 time units minimum */
    cfg.adaptive.max_window = 1000000;     /* 1M time units maximum */
    cfg.adaptive.alpha = 0.5;              /* Fast EWMA adaptation */
    cfg.adaptive.warmup_flushes = 1;       /* Minimal warmup for test */
    cfg.adaptive.hysteresis_pct = 0;       /* No hysteresis (accept all changes) */
    cfg.adaptive.window_quantum = 100;     /* Snap to 100-unit boundaries */
    cfg.adaptive.stale_flushes = 100;      /* Don't go stale during test */

    /* Set base window_size within guardrails (fallback uses this).
     * Default is 1 hour in ns which exceeds max_window. */
    cfg.window_size = 50000;               /* Within [min_window, max_window] */

    /* Small memtable to trigger seals quickly */
    cfg.memtable_max_bytes = 512;
    cfg.max_delta_segments = 2;            /* Trigger compaction at 2 L0 segments */
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for control */

    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    TEST_ASSERT_STATUS(TL_OK, st);

    /* Append many records to ensure multiple seals.
     * ~500 records at 16 bytes each = 8000 bytes >> 512 byte memtable.
     * Spread across time range [0, 50000) for density calculation. */
    for (int i = 0; i < 500; i++) {
        tl_ts_t ts = i * 100;  /* 0, 100, 200, ... 49900 */
        st = tl_append(tl, ts, (tl_handle_t)(uintptr_t)(i + 1));
        TEST_ASSERT(st == TL_OK || st == TL_EBUSY);
    }

    /* One tl_flush drains the sealed runs and the active memtable. */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Run compaction to trigger adaptive window commit.
     * Use tl_compact() (public API) followed by tl_maint_step() for manual mode. */
    st = tl_compact(tl);  /* Sets pending flag */
    TEST_ASSERT_STATUS(TL_OK, st);

    /* Run maintenance step to execute the compaction */
    st = tl_maint_step(tl);
    /* TL_EOF is acceptable (no work needed), TL_OK means compaction ran */
    TEST_ASSERT(st == TL_OK || st == TL_EOF);

    /* Get stats and verify adaptive window was set */
    tl_snapshot_t* snap = NULL;
    st = tl_snapshot_acquire(tl, &snap);
    TEST_ASSERT_STATUS(TL_OK, st);

    tl_stats_t stats;
    st = tl_stats(snap, &stats);
    TEST_ASSERT_STATUS(TL_OK, st);

    /* 500 records 100 apart with target 100 ask for 10000, not 50000. */
    TEST_ASSERT_EQ(10000, stats.adaptive_window);

    /* Within the guardrails */
    TEST_ASSERT(stats.adaptive_window > 0);
    TEST_ASSERT(stats.adaptive_window >= cfg.adaptive.min_window);
    TEST_ASSERT(stats.adaptive_window <= cfg.adaptive.max_window);

    /* Verify window is snapped to quantum */
    TEST_ASSERT(stats.adaptive_window % cfg.adaptive.window_quantum == 0);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/* Every timestamp equal: every fill time is 0, and the window is one tick,
 * not "no estimate" (the picker's floor, wd < 1 gives 1). */
TEST_DECLARE(f032_every_timestamp_equal_gives_one_tick) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.adaptive.target_records = 4;
    cfg.window_size = 50000;
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (int i = 0; i < 100; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 5000, (tl_handle_t)(uintptr_t)(i + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ(1, stats.adaptive_window);
    TEST_ASSERT_EQ_U64(1, stats.segments_l1);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_adaptive_internal_tests(void) {
    /* Configuration Validation */
    RUN_TEST(adapt_config_valid);
    RUN_TEST(adapt_config_disabled_valid);
    RUN_TEST(adapt_config_bounds_checked_without_target);
    RUN_TEST(adapt_config_invalid_min_max);
    RUN_TEST(adapt_config_invalid_alpha_too_high);
    RUN_TEST(adapt_config_invalid_alpha_negative);
    RUN_TEST(adapt_config_invalid_hysteresis);
    RUN_TEST(adapt_config_valid_zero_guardrails);
    RUN_TEST(adapt_config_invalid_alpha_nan);
    RUN_TEST(adapt_config_invalid_alpha_inf);
    RUN_TEST(adapt_config_invalid_negative_min_window);
    RUN_TEST(adapt_config_invalid_negative_max_window);
    RUN_TEST(adapt_config_invalid_negative_quantum);

    /* Quantum Snapping */
    RUN_TEST(adapt_quantum_round_down);
    RUN_TEST(adapt_quantum_round_up);
    RUN_TEST(adapt_quantum_round_up_600);
    RUN_TEST(adapt_quantum_exact);
    RUN_TEST(adapt_quantum_zero);
    RUN_TEST(adapt_quantum_overflow_guard);
    RUN_TEST(adapt_quantum_small_value);

    /* Odd Quantum Values (threshold ceil(q/2)) */
    RUN_TEST(adapt_quantum_odd_round_down);
    RUN_TEST(adapt_quantum_odd_round_up);
    RUN_TEST(adapt_quantum_odd_boundary);
    RUN_TEST(adapt_quantum_odd_larger);
    RUN_TEST(f026_snap_quantum_int64_max_no_overflow);
    RUN_TEST(f032_snap_small_candidate_is_one_quantum);
    RUN_TEST(f118_floor_div_matches_floor_oracle);

    /* State Initialization */
    RUN_TEST(adapt_state_init_zeros);

    /* Density Updates */
    RUN_TEST(adapt_density_first_sample);
    RUN_TEST(adapt_density_ewma_smoothing);
    RUN_TEST(adapt_density_empty_ignored);
    RUN_TEST(adapt_density_negative_span);
    RUN_TEST(adapt_density_overflow_span);

    /* Span Computation */
    RUN_TEST(adapt_span_basic);
    RUN_TEST(adapt_span_single_point);
    RUN_TEST(adapt_span_negative);
    RUN_TEST(adapt_span_overflow);
    RUN_TEST(adapt_span_large_valid);

    /* E2E Configuration Tests */
    RUN_TEST(adapt_e2e_config_defaults_zeros);
    RUN_TEST(adapt_e2e_open_invalid_rejected);
    RUN_TEST(adapt_e2e_open_valid_accepted);
    RUN_TEST(adapt_e2e_stats_disabled_shows_window);
    RUN_TEST(adapt_e2e_stats_enabled_window);
    RUN_TEST(f032_adapt_e2e_compaction_commits_window);
    RUN_TEST(f032_every_timestamp_equal_gives_one_tick);
}
