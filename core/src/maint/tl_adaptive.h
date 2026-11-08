#ifndef TL_ADAPTIVE_H
#define TL_ADAPTIVE_H

/*===========================================================================
 * Adaptive Segmentation Module
 *
 * Sizes the L1 window from the data: the window is the time target_records
 * records take to arrive, the lower median over a sample of the stored
 * timestamps, in ticks of any unit. Every log but one with an explicit
 * window_size and target_records 0 uses it: compaction estimates during a
 * warm-up and commits a new epoch of the grid when the window moves more
 * than 2x (tl_compaction.c, tl_compact_one).
 *
 * Thread Safety: the picker reads a pinned manifest and allocates its sample
 * from the log's allocator: it runs off every lock.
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
 * Past int64 it saturates at TL_TS_MAX (F-222), below one tick it is one; a
 * median of 0 is no estimate (F-235). Then clamped to [min_window,
 * max_window], snapped to the quantum and clamped again, so the bounds win.
 *
 * @param w    Out: the window; 0, no estimate, when the sample holds fewer
 *             than 2 records or its median fill time is 0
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

#endif /* TL_ADAPTIVE_H */
