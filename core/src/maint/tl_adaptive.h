#ifndef TL_ADAPTIVE_H
#define TL_ADAPTIVE_H

/*===========================================================================
 * Adaptive Segmentation Module
 *
 * Sizes the L1 window from the data: the window is the time target_records
 * records take to arrive, the lower median over a sample of the stored
 * timestamps, in ticks of any unit. Used when target_records > 0; compaction
 * estimates during a warm-up and commits a new epoch of the grid when the
 * window moves more than 2x (tl_compaction.c, tl_compact_one).
 *
 * Thread Safety:
 * - The picker reads a pinned manifest and allocates its sample from the
 *   log's allocator: it runs off every lock.
 * - The density state below is fed under maint_mu after flushes; nothing
 *   reads it to size a window.
 *===========================================================================*/

#include "timelog/timelog.h"  /* For tl_adaptive_config_t, tl_ts_t, tl_status_t */
#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "../storage/tl_manifest.h"

#include <stdint.h>
#include <stdbool.h>
#include <math.h>  /* For isfinite */

/*===========================================================================
 * Forward Declarations
 *===========================================================================*/

struct tl_timelog;
typedef struct tl_timelog tl_timelog_t;

/*
 * NOTE: tl_adaptive_config_t is now defined in timelog.h (public API).
 * This allows users to configure adaptive segmentation via tl_config_t.adaptive.
 */

/*===========================================================================
 * The Picker's Constants
 *===========================================================================*/

#define TL_WINDOW_TARGET ((uint64_t)65536)    /* records per window when target_records is 0 */
#define TL_WINDOW_SAMPLE ((uint64_t)65536)    /* the most timestamps one estimate sorts */
#define TL_WINDOW_WARMUP ((uint64_t)1 << 20)  /* the warm-up's records at the default target */

/*===========================================================================
 * Adaptive Runtime State
 *
 * Protected by maint_mu (writers: flushes). The density the flushes feed
 * sizes no window: the picker reads the stored records.
 *===========================================================================*/

typedef struct tl_adaptive_state {
    /* Density tracking (from the last flush that fed a sample) */
    uint64_t        last_flush_records;
    tl_ts_t         last_flush_min_ts;
    tl_ts_t         last_flush_max_ts;
    uint64_t        flush_count;
    uint64_t        last_density_update_flush;

    /* EWMA state */
    double          ewma_density;
    bool            ewma_initialized;

    /* Failure tracking */
    uint32_t        consecutive_failures;
} tl_adaptive_state_t;

/*===========================================================================
 * Flush Metrics
 *
 * Metrics captured during flush for the adaptive policy.
 * Bounds cover records only (tombstones excluded).
 *===========================================================================*/

typedef struct tl_flush_metrics {
    uint64_t    record_count;   /* run_len + ooo_len */
    tl_ts_t     min_ts;         /* Min of record timestamps */
    tl_ts_t     max_ts;         /* Max of record timestamps */
} tl_flush_metrics_t;

/*===========================================================================
 * Configuration Validation
 *
 * Validates adaptive configuration parameters, at every tl_open().
 *
 * Validation rules, for every config (the default log picks its window too):
 * - min_window, max_window and window_quantum >= 0
 * - min_window <= max_window (if both > 0)
 * With target_records > 0 only, as in 1.4.0:
 * - alpha in [0.0, 1.0]
 * - hysteresis_pct in [0, 100]
 *
 * @param cfg  Adaptive configuration to validate
 * @return TL_OK if valid, TL_EINVAL if invalid
 *===========================================================================*/

tl_status_t tl_adaptive_config_validate(const tl_adaptive_config_t* cfg);

/*===========================================================================
 * The Picker
 *
 * The window that target records take to arrive: over a sample of at most
 * TL_WINDOW_SAMPLE stored timestamps (every stride-th record of the L0
 * segments of m, and of its L1 segments unless l0_only), sorted, the lower
 * median of the fill times ts[i + r] - ts[i], r samples standing for target
 * records, scaled to target. All in ticks; a far record moves one fill time.
 * Past int64 it saturates at TL_TS_MAX (F-222), below one tick it is one.
 * Then clamped to [min_window, max_window], snapped to the quantum and
 * clamped again, so the bounds win.
 *
 * @param w    Out: the window; 0 when the sample holds fewer than 2 records
 * @param mid  Out: the sample's median timestamp, half the sampled records at
 *             or below it (set when *w > 0)
 * @return TL_OK, or TL_ENOMEM when the sample buffer cannot be allocated
 *         (never "no estimate": the caller must not build L1 without one)
 *===========================================================================*/

tl_status_t tl_adaptive_window(const tl_manifest_t* m, bool l0_only, uint64_t target,
                               const tl_adaptive_config_t* cfg, tl_alloc_ctx_t* alloc,
                               tl_ts_t* w, tl_ts_t* mid);

/**
 * w (>= 1) snapped half-up to a multiple of q, at least one q; w when q <= 0.
 * The threshold ceil(q/2) = q/2 + q%2 rounds half up for odd and even quanta
 * and cannot overflow, unlike (q+1)/2 at q = INT64_MAX (F-026); a round-up
 * past TL_TS_MAX is skipped.
 */
tl_ts_t tl__adaptive_snap(tl_ts_t w, tl_ts_t q);

/*===========================================================================
 * State Lifecycle
 *
 * Initializes adaptive state to all zeros.
 * Called during tl_open() after config normalization.
 *
 * @param state  State to initialize
 *===========================================================================*/

void tl_adaptive_state_init(tl_adaptive_state_t* state);

/*===========================================================================
 * Density Update
 *
 * Updates EWMA density based on flush metrics.
 * Called after a flush: per memrun by the worker and tl_maint_step(), once
 * per tl_flush() call that flushed records.
 *
 * LOCK CONSTRAINT: Caller must hold maint_mu, taken after flush_mu is
 * released (maint_mu sits to its left in the lock order).
 *
 * Density = record_count / span, where span = max_ts - min_ts + 1
 * (The +1 accounts for the fact that a single record has span = 1)
 *
 * Skips update if:
 * - record_count == 0
 * - span <= 0 (invalid or overflow)
 * - Computed density is NaN or Inf
 *
 * @param state    Adaptive state (modified)
 * @param cfg      Adaptive configuration
 * @param metrics  Flush metrics (record-only bounds)
 *===========================================================================*/

void tl_adaptive_update_density(tl_adaptive_state_t* state,
                                const tl_adaptive_config_t* cfg,
                                const tl_flush_metrics_t* metrics);

/*===========================================================================
 * Internal Computation Helpers (Exposed for Testing)
 *
 * These are implementation details but exposed in the header for unit testing.
 * Do NOT call these directly in production code.
 *===========================================================================*/

#ifdef TL_ADAPTIVE_INTERNAL_TEST

/**
 * Compute span from min_ts to max_ts with overflow check.
 * Returns span on success (always >= 1 for valid input), or 0 on overflow.
 * Note: span = max_ts - min_ts + 1 (single record has span 1)
 */
int64_t tl__adaptive_compute_span(tl_ts_t min_ts, tl_ts_t max_ts);

#endif /* TL_ADAPTIVE_INTERNAL_TEST */

#endif /* TL_ADAPTIVE_H */
