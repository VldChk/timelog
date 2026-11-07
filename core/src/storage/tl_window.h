#ifndef TL_WINDOW_H
#define TL_WINDOW_H

#include "../internal/tl_defs.h"
#include "../internal/tl_math.h"

/*===========================================================================
 * Window Mapping
 *
 * Computes window boundaries for L1 time partitioning.
 * All L1 segments align to window boundaries.
 *
 * Window ID formula (mathematical floor), with the origin reduced into
 * [0, window_size) so that no step overflows:
 *   r         = window_origin mod window_size
 *   window_id = floor((ts - r) / window_size)
 *
 * Window bounds (clipped to the int64 range):
 *   window_start = r + window_id * window_size
 *   window_end   = window_start + window_size  (may be unbounded)
 *
 * This is the grid of floor((ts - window_origin) / window_size), with every
 * id shifted by the constant floor(window_origin / window_size).
 *
 * IMPORTANT: C integer division truncates toward zero, NOT floor.
 * For negative numerators, we must use floor division.
 *
 * The last window containing TL_TS_MAX has an unbounded end because
 * window_start + window_size would exceed int64_t range. This is
 * represented by end_unbounded=true, similar to unbounded tombstones.
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Floor Division for Signed Integers
 *
 * C's / operator truncates toward zero. For correct window mapping,
 * we need mathematical floor(a / b), which always rounds toward -infinity.
 *
 * Examples:
 *   tl_floor_div_i64(-1, 10)  = -1   (C gives 0)
 *   tl_floor_div_i64(-10, 10) = -1   (C gives -1, same)
 *   tl_floor_div_i64(-11, 10) = -2   (C gives -1)
 *   tl_floor_div_i64(9, 10)   = 0    (C gives 0, same)
 *   tl_floor_div_i64(10, 10)  = 1    (C gives 1, same)
 *
 * If b <= 0, returns 0 as defensive fallback to prevent UB.
 * Callers should validate b > 0 before calling.
 *---------------------------------------------------------------------------*/

TL_INLINE int64_t tl_floor_div_i64(int64_t a, int64_t b) {
    /* Runtime guard against division by zero.
     * TL_ASSERT becomes UB in release builds. Return 0 as safe fallback. */
    if (b <= 0) {
        return 0;
    }
    int64_t q = a / b;
    int64_t r = a % b;
    /* Adjust if remainder is non-zero and numerator is negative */
    if (r != 0 && a < 0) {
        q -= 1;
    }
    return q;
}

/*---------------------------------------------------------------------------
 * Default Window Size
 *
 * Returns 1 hour in the specified time unit.
 * Uses constants from tl_defs.h.
 *---------------------------------------------------------------------------*/

tl_ts_t tl_window_default_size(tl_time_unit_t unit);

/*---------------------------------------------------------------------------
 * Window ID Computation
 *
 * Computes the window ID for a given timestamp.
 * Uses floor division for correctness with negative timestamps.
 *
 * @param ts            Timestamp
 * @param window_size   Window width (must be > 0)
 * @param window_origin Origin for window alignment
 * @param out_id        Output: window ID (may be negative)
 * @return TL_OK on success,
 *         TL_EINVAL if window_size <= 0
 *
 * Total for every (ts, origin). Ids are numbered from the origin reduced into
 * [0, window_size): the same grid as floor((ts - origin) / window_size), with
 * every id shifted by the constant floor(origin / window_size).
 *---------------------------------------------------------------------------*/

tl_status_t tl_window_id_for_ts(tl_ts_t ts, tl_ts_t window_size,
                                 tl_ts_t window_origin, int64_t* out_id);

/*---------------------------------------------------------------------------
 * Window Bounds Computation
 *
 * Computes the start and end boundaries for a given window ID.
 * Uses overflow-safe arithmetic.
 *
 * When window_end would exceed INT64_MAX, end_unbounded is set to true
 * and out_end is set to TL_TS_MAX. Callers must check end_unbounded
 * when comparing timestamps against window_end.
 *
 * Returns the exact window clipped to the int64 range: the window containing
 * TL_TS_MIN starts at TL_TS_MIN, a window entirely below TL_TS_MIN is empty.
 * Bounds are consistent with tl_window_id_for_ts(): ts lies in the window of
 * its own id, and consecutive ids tile the range without gap or overlap.
 *
 * If window_size <= 0, returns degenerate empty window [origin, origin)
 * with end_unbounded = false. Callers should validate window_size > 0
 * before calling; this defensive behavior prevents UB on bad input.
 *
 * @param window_id      Window ID
 * @param window_size    Window width (must be > 0; returns degenerate if not)
 * @param window_origin  Origin for window alignment
 * @param out_start      Output: window start (inclusive)
 * @param out_end        Output: window end (exclusive), or TL_TS_MAX if unbounded
 * @param end_unbounded  Output: true if end extends to +infinity
 *---------------------------------------------------------------------------*/

void tl_window_bounds(int64_t window_id, tl_ts_t window_size, tl_ts_t window_origin,
                      tl_ts_t* out_start, tl_ts_t* out_end, bool* end_unbounded);

/*---------------------------------------------------------------------------
 * The Window Grid
 *
 * The windows of L1, in epochs. Epoch i covers [e[i].start, e[i+1].start)
 * with windows of e[i].size. Epoch 0 starts at TL_TS_MIN and aligns its
 * windows at the grid's origin; every other epoch aligns at its own start. A
 * window that would reach past the next epoch's start ends there. One epoch
 * is the plain grid of the functions above. Adaptive sizing adds epochs
 * during its warm-up (tl_compact_one); then the grid freezes (C-10).
 *---------------------------------------------------------------------------*/

#define TL_GRID_MAX 48   /* the default target reaches 1 + 2 x 22 = 45: one epoch, then 2 per estimate */

typedef struct {
    tl_ts_t start;   /* TL_TS_MIN for epoch 0 */
    tl_ts_t size;    /* > 0 */
} tl_epoch_t;

typedef struct {
    uint32_t   n;                /* epochs, 1 to TL_GRID_MAX, ascending by start */
    tl_ts_t    origin;           /* the alignment of epoch 0 */
    tl_epoch_t e[TL_GRID_MAX];
} tl_grid_t;

/* One epoch of windows of size (> 0) from TL_TS_MIN, aligned at origin. */
void tl_grid_init(tl_grid_t* g, tl_ts_t size, tl_ts_t origin);

/* The last epoch that starts at or below ts. */
uint32_t tl_grid_epoch(const tl_grid_t* g, tl_ts_t ts);

/* The window that holds ts: [*start, *end), or [*start, +inf) when
 * *unbounded (then *end is TL_TS_MAX), as tl_window_bounds reports it. */
void tl_grid_window(const tl_grid_t* g, tl_ts_t ts, tl_ts_t* start, tl_ts_t* end, bool* unbounded);

/* The windows from a's to b's, both counted, a <= b; UINT64_MAX if more. */
uint64_t tl_grid_span(const tl_grid_t* g, tl_ts_t a, tl_ts_t b);

/* g with an epoch of windows of w (> 0) over [b, c), into out (not g). The
 * epochs that start below b stay; with resume, g's grid starts again at c (the
 * epoch that held c, restarted there, then the epochs past c), else the new
 * epoch runs on. b == TL_TS_MIN makes the new epoch epoch 0, aligned at c.
 * Returns false, out unwritten, when out would pass TL_GRID_MAX epochs. */
bool tl_grid_split(const tl_grid_t* g, tl_ts_t b, tl_ts_t c, bool resume, tl_ts_t w, tl_grid_t* out);

#endif /* TL_WINDOW_H */
