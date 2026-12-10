#include "tl_window.h"

/*===========================================================================
 * Default Window Size
 *===========================================================================*/

tl_ts_t tl_window_default_size(tl_time_unit_t unit) {
    /* Unknown values fall through to 1 hour in seconds so that a misconfigured
     * time unit cannot return 0 and trigger division-by-zero downstream. */
    switch (unit) {
    case TL_TIME_S:  return TL_WINDOW_1H_S;
    case TL_TIME_MS: return TL_WINDOW_1H_MS;
    case TL_TIME_US: return TL_WINDOW_1H_US;
    case TL_TIME_NS: return TL_WINDOW_1H_NS;
    default:
        /* Production-unreachable: tl_open's validate_config rejects any
         * time_unit outside [TL_TIME_S, TL_TIME_NS] before normalize_config
         * calls this. The 1H_S fallback contract is pinned by
         * test_storage_internal.c. */
        return TL_WINDOW_1H_S;
    }
}

/*===========================================================================
 * Window Grid Kernel
 *
 * The grid is { [origin + k*size, origin + (k+1)*size) : k in Z }. Reducing
 * the origin into [0, size) gives the same grid with every id shifted by the
 * constant floor(origin / size). With a reduced origin neither function below
 * has to form ts - origin, which does not fit in int64 for every pair, and
 * the exact start of a window can be told apart from "below TL_TS_MIN" and
 * "above TL_TS_MAX" with checked arithmetic alone.
 *===========================================================================*/

/* origin mod size, in [0, size). Two statements on purpose: the one-expression
 * form ((origin % size) + size) % size overflows for size > 2^62. */
static int64_t tl__window_norm_origin(int64_t origin, int64_t size) {
    int64_t r = origin % size;
    if (r < 0) r += size;
    return r;
}

typedef enum { TL__WPOS_BELOW, TL__WPOS_VAL, TL__WPOS_ABOVE } tl__wpos_t;

/* Exact start origin + id*size for 0 <= origin < size. An overflow report
 * means the exact start is outside int64: below for id < 0, above otherwise. */
static tl__wpos_t tl__window_start_exact(int64_t id, int64_t size, int64_t origin,
                                         int64_t* out) {
    int64_t p;
    if (id >= 0) {
        if (tl_mul_overflow_i64(id, size, &p)) return TL__WPOS_ABOVE;
        if (tl_add_overflow_i64(p, origin, out)) return TL__WPOS_ABOVE;
        return TL__WPOS_VAL;
    }
    if (tl_mul_overflow_i64(id + 1, size, &p)) return TL__WPOS_BELOW;
    if (tl_add_overflow_i64(p, origin - size, out)) return TL__WPOS_BELOW;
    return TL__WPOS_VAL;
}

/*===========================================================================
 * Window ID Computation
 *===========================================================================*/

tl_status_t tl_window_id_for_ts(tl_ts_t ts, tl_ts_t window_size,
                                 tl_ts_t window_origin, int64_t* out_id) {
    TL_ASSERT(out_id != NULL);

    /* Reject non-positive window sizes in release builds; the division
     * would otherwise hit UB. */
    if (window_size <= 0) {
        return TL_EINVAL;
    }

    /* floor((ts - origin) / size) for the reduced origin, from the floored
     * quotient and remainder of ts alone. Total: nothing here can overflow. */
    int64_t origin = tl__window_norm_origin(window_origin, window_size);
    int64_t q = ts / window_size;
    int64_t r = ts % window_size;
    if (r < 0) { q -= 1; r += window_size; }
    *out_id = (r >= origin) ? q : q - 1;
    return TL_OK;
}

/*===========================================================================
 * Window Bounds Computation
 *===========================================================================*/

void tl_window_bounds(int64_t window_id, tl_ts_t window_size, tl_ts_t window_origin,
                      tl_ts_t* out_start, tl_ts_t* out_end, bool* end_unbounded) {
    TL_ASSERT(out_start != NULL);
    TL_ASSERT(out_end != NULL);
    TL_ASSERT(end_unbounded != NULL);

    /* A non-positive window size cannot describe a real window; collapse to
     * an empty range at the origin instead of taking division-by-zero UB. */
    if (window_size <= 0) {
        *out_start = window_origin;
        *out_end = window_origin;
        *end_unbounded = false;
        return;
    }

    /* The exact window clipped to the int64 range. */
    int64_t origin = tl__window_norm_origin(window_origin, window_size);
    int64_t s = 0;
    int64_t e = 0;
    tl__wpos_t ps = tl__window_start_exact(window_id, window_size, origin, &s);
    if (ps == TL__WPOS_ABOVE) {
        /* No timestamp has such an id: empty, as a window below the range. */
        *out_start = TL_TS_MAX;
        *out_end = TL_TS_MAX;
        *end_unbounded = false;
        return;
    }
    int64_t start = (ps == TL__WPOS_VAL) ? s : TL_TS_MIN;
    if (window_id == INT64_MAX) {
        *out_start = start;
        *out_end = TL_TS_MAX;
        *end_unbounded = true;
        return;
    }

    tl__wpos_t pe = tl__window_start_exact(window_id + 1, window_size, origin, &e);
    if (pe == TL__WPOS_BELOW) {
        /* The whole window lies below TL_TS_MIN: empty. */
        *out_start = TL_TS_MIN;
        *out_end = TL_TS_MIN;
        *end_unbounded = false;
    } else if (pe == TL__WPOS_ABOVE) {
        /* Trailing window that extends to +infinity. Encode it as
         * (start, TL_TS_MAX, end_unbounded=true). */
        *out_start = start;
        *out_end = TL_TS_MAX;
        *end_unbounded = true;
    } else {
        *out_start = start;
        *out_end = e;
        *end_unbounded = false;
    }
}

/*===========================================================================
 * The Window Grid
 *===========================================================================*/

void tl_grid_init(tl_grid_t* g, tl_ts_t size, tl_ts_t origin) {
    TL_ASSERT(g != NULL);
    g->n = 1;
    g->origin = origin;
    g->e[0].start = TL_TS_MIN;
    g->e[0].size = size;
}

uint32_t tl_grid_epoch(const tl_grid_t* g, tl_ts_t ts) {
    uint32_t i = g->n - 1;
    while (i > 0 && ts < g->e[i].start) {
        i--;
    }
    return i;
}

/* The id of ts's window within epoch i. */
static int64_t tl__grid_id(const tl_grid_t* g, uint32_t i, tl_ts_t ts) {
    int64_t id = 0;
    (void)tl_window_id_for_ts(ts, g->e[i].size, (i == 0) ? g->origin : g->e[i].start, &id);
    return id;
}

void tl_grid_window(const tl_grid_t* g, tl_ts_t ts, tl_ts_t* start, tl_ts_t* end, bool* unbounded) {
    uint32_t i = tl_grid_epoch(g, ts);
    tl_window_bounds(tl__grid_id(g, i, ts), g->e[i].size, (i == 0) ? g->origin : g->e[i].start,
                     start, end, unbounded);
    if (i + 1 < g->n && (*unbounded || *end > g->e[i + 1].start)) {
        *end = g->e[i + 1].start;
        *unbounded = false;
    }
}

uint64_t tl_grid_span(const tl_grid_t* g, tl_ts_t a, tl_ts_t b) {
    uint64_t n = 0;
    for (uint32_t i = tl_grid_epoch(g, a);; i++) {
        bool last = (i + 1 == g->n || b < g->e[i + 1].start);
        int64_t d = 0;
        if (tl_sub_overflow_i64(tl__grid_id(g, i, last ? b : g->e[i + 1].start - 1), tl__grid_id(g, i, a), &d) ||
            (uint64_t)d >= UINT64_MAX - n) {
            return UINT64_MAX;
        }
        n += (uint64_t)d + 1;
        if (last) {
            return n;
        }
        a = g->e[i + 1].start;
    }
}

bool tl_grid_split(const tl_grid_t* g, tl_ts_t b, tl_ts_t c, bool resume, tl_ts_t w, tl_grid_t* out) {
    TL_ASSERT(out != g);
    uint32_t below = 0;
    while (below < g->n && g->e[below].start < b) {
        below++;
    }
    uint32_t held = tl_grid_epoch(g, c);
    uint32_t n = below + 1 + (resume ? g->n - held : 0);
    if (n > TL_GRID_MAX) {
        return false;
    }
    out->n = 0;
    out->origin = (below == 0) ? c : g->origin;
    for (uint32_t i = 0; i < below; i++) {
        out->e[out->n++] = g->e[i];
    }
    out->e[out->n].start = b;
    out->e[out->n++].size = w;
    if (resume) {
        out->e[out->n].start = c;
        out->e[out->n++].size = g->e[held].size;
        for (uint32_t i = held + 1; i < g->n; i++) {
            out->e[out->n++] = g->e[i];
        }
    }
    return true;
}
