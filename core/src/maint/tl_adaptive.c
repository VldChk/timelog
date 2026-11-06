/*===========================================================================
 * tl_adaptive.c - Adaptive Segmentation Implementation
 *
 * The L1 window from the stored timestamps: the lower median of the time
 * target records take to arrive, over a sample of at most TL_WINDOW_SAMPLE.
 *===========================================================================*/

#include "tl_adaptive.h"
#include "../internal/tl_sort.h"
#include "../storage/tl_window.h"  /* For tl_sub_overflow_i64 */

#include <math.h>   /* llround, isnan, isinf */
#include <string.h> /* memset */

/*===========================================================================
 * Configuration Validation
 *===========================================================================*/

tl_status_t tl_adaptive_config_validate(const tl_adaptive_config_t* cfg) {
    if (cfg == NULL) {
        return TL_EINVAL;
    }

    /* The bounds and the quantum act on every log that picks its window, the
     * default included (CP6d): checked whatever target_records says. Non-
     * negative (tl_ts_t is signed), and min <= max when both are set. */
    if (cfg->min_window < 0 || cfg->max_window < 0 || cfg->window_quantum < 0) {
        return TL_EINVAL;
    }
    if (cfg->min_window > 0 && cfg->max_window > 0 && cfg->min_window > cfg->max_window) {
        return TL_EINVAL;
    }

    /* alpha and hysteresis_pct act on nothing; checked, as in 1.4.0, only
     * with target_records > 0. */
    if (cfg->target_records == 0) {
        return TL_OK;
    }

    /* Validate alpha: must be finite and in [0.0, 1.0] */
    if (!isfinite(cfg->alpha) || cfg->alpha < 0.0 || cfg->alpha > 1.0) {
        return TL_EINVAL;
    }

    /* Validate hysteresis: must be in [0, 100] */
    if (cfg->hysteresis_pct > 100) {
        return TL_EINVAL;
    }

    return TL_OK;
}

/*===========================================================================
 * State Lifecycle
 *===========================================================================*/

void tl_adaptive_state_init(tl_adaptive_state_t* state) {
    TL_ASSERT(state != NULL);
    memset(state, 0, sizeof(*state));
}

/*===========================================================================
 * Internal Computation Helpers
 *
 * These are exposed in the header when TL_ADAPTIVE_INTERNAL_TEST is defined.
 *===========================================================================*/

/**
 * Compute span from min_ts to max_ts with overflow check.
 * Returns span on success (always >= 1 for valid input), or 0 on overflow.
 * Note: span = max_ts - min_ts + 1 (single record has span 1)
 */
int64_t tl__adaptive_compute_span(tl_ts_t min_ts, tl_ts_t max_ts) {
    /* Invalid: max < min */
    if (max_ts < min_ts) {
        return 0;
    }

    /* Compute max_ts - min_ts with overflow check */
    int64_t diff;
    if (tl_sub_overflow_i64(max_ts, min_ts, &diff)) {
        return 0;  /* Overflow */
    }

    /* Add 1 for inclusive span, check for overflow */
    if (diff > INT64_MAX - 1) {
        return 0;  /* Would overflow when adding 1 */
    }

    return diff + 1;
}

/*===========================================================================
 * Density Update
 *===========================================================================*/

void tl_adaptive_update_density(tl_adaptive_state_t* state,
                                const tl_adaptive_config_t* cfg,
                                const tl_flush_metrics_t* metrics) {
    TL_ASSERT(state != NULL);
    TL_ASSERT(cfg != NULL);
    TL_ASSERT(metrics != NULL);

    /* Always increment flush count (even if no records) */
    state->flush_count++;

    /* Skip if no records */
    if (metrics->record_count == 0) {
        return;
    }

    /* Compute span with overflow check */
    int64_t span = tl__adaptive_compute_span(metrics->min_ts, metrics->max_ts);
    if (span <= 0) {
        return;  /* Invalid span (overflow or max < min) */
    }

    /* Compute density: records / span */
    double sample_density = (double)metrics->record_count / (double)span;

    /* Validate computed density */
    if (sample_density <= 0.0 || isnan(sample_density) || isinf(sample_density)) {
        return;
    }

    if (!state->ewma_initialized) {
        /* Seed EWMA with the first sample directly. */
        state->ewma_density = sample_density;
        state->ewma_initialized = true;
    } else {
        /* new = alpha * sample + (1 - alpha) * old */
        state->ewma_density = cfg->alpha * sample_density +
                              (1.0 - cfg->alpha) * state->ewma_density;

        /* Reset on NaN/Inf/non-positive to stop bad state propagating. */
        if (!isfinite(state->ewma_density) || state->ewma_density <= 0.0) {
            state->ewma_density = sample_density;
        }
    }

    /* Update tracking fields */
    state->last_flush_records = metrics->record_count;
    state->last_flush_min_ts = metrics->min_ts;
    state->last_flush_max_ts = metrics->max_ts;
    state->last_density_update_flush = state->flush_count;
}

/*===========================================================================
 * The Picker
 *===========================================================================*/

tl_ts_t tl__adaptive_snap(tl_ts_t w, tl_ts_t q) {
    if (q <= 0) {
        return w;
    }
    tl_ts_t snapped = w - w % q;
    if (w % q >= q / 2 + q % 2 && snapped <= TL_TS_MAX - q) {
        snapped += q;
    }
    return (snapped > 0) ? snapped : q;   /* never below one quantum (F-032) */
}

static tl_ts_t tl__adaptive_bound(tl_ts_t w, const tl_adaptive_config_t* cfg) {
    if (cfg->min_window > 0 && w < cfg->min_window) {
        w = cfg->min_window;
    }
    if (cfg->max_window > 0 && w > cfg->max_window) {
        w = cfg->max_window;
    }
    return w;
}

static int tl__cmp_i64(const void* a, const void* b) {
    int64_t x = *(const int64_t*)a;
    int64_t y = *(const int64_t*)b;
    return (x > y) - (x < y);
}

static int tl__cmp_u64(const void* a, const void* b) {
    uint64_t x = *(const uint64_t*)a;
    uint64_t y = *(const uint64_t*)b;
    return (x > y) - (x < y);
}

/* Every stride-th record timestamp of seg into out[k..cap), the phase carried
 * across pages and segments in *skip. */
static size_t tl__sample_ts(const tl_segment_t* seg, uint64_t stride, uint64_t* skip,
                            int64_t* out, size_t k, size_t cap) {
    for (uint32_t p = 0; p < seg->page_count && k < cap; p++) {
        const tl_page_t* pg = seg->catalog.pages[p].page;
        uint64_t i = *skip;
        for (; i < pg->count && k < cap; i += stride) {
            out[k++] = pg->ts[i];
        }
        *skip = (i >= pg->count) ? i - pg->count : 0;
    }
    return k;
}

tl_status_t tl_adaptive_window(const tl_manifest_t* m, bool l0_only, uint64_t target,
                               const tl_adaptive_config_t* cfg, tl_alloc_ctx_t* alloc,
                               tl_ts_t* w, tl_ts_t* mid) {
    TL_ASSERT(m != NULL && cfg != NULL && w != NULL && mid != NULL && target > 0);
    *w = 0;
    uint32_t n_l0 = tl_manifest_l0_count(m);
    uint32_t n_l1 = l0_only ? 0 : tl_manifest_l1_count(m);
    uint64_t n = 0;
    for (uint32_t i = 0; i < n_l0; i++) {
        n += tl_manifest_l0_get(m, i)->record_count;
    }
    for (uint32_t i = 0; i < n_l1; i++) {
        n += tl_manifest_l1_get(m, i)->record_count;
    }
    if (n < 2) {
        return TL_OK;
    }
    uint64_t stride = n / TL_WINDOW_SAMPLE + (n % TL_WINDOW_SAMPLE != 0);
    size_t cap = (size_t)(n / stride + (n % stride != 0));   /* at most TL_WINDOW_SAMPLE */
    int64_t* ts = (int64_t*)tl__mallocarray(alloc, cap, sizeof *ts);
    if (ts == NULL) {
        return TL_ENOMEM;   /* never "no estimate": that would build L1 on the open-time window */
    }
    size_t k = 0;
    uint64_t skip = 0;
    for (uint32_t i = 0; i < n_l0; i++) {
        k = tl__sample_ts(tl_manifest_l0_get(m, i), stride, &skip, ts, k, cap);
    }
    for (uint32_t i = 0; i < n_l1; i++) {
        k = tl__sample_ts(tl_manifest_l1_get(m, i), stride, &skip, ts, k, cap);
    }
    if (k >= 2) {
        tl__sort(ts, k, sizeof *ts, tl__cmp_i64);
        *mid = ts[k / 2];   /* read before the fill times overwrite the buffer */
        uint64_t r = TL_MIN(target / stride + (target % stride != 0), (uint64_t)k / 2);
        size_t s = k - (size_t)r;
        uint64_t* d = (uint64_t*)ts;   /* in place: d[i] is stored after ts[i] and ts[i + r] are read */
        for (size_t i = 0; i < s; i++) {
            d[i] = (uint64_t)ts[i + r] - (uint64_t)ts[i];
        }
        tl__sort(d, s, sizeof *d, tl__cmp_u64);
        double wd = (double)d[(s - 1) / 2] * ((double)target / ((double)r * (double)stride));
        tl_ts_t x = (wd >= 0x1p63) ? TL_TS_MAX : (wd < 1.0) ? 1 : (tl_ts_t)llround(wd);
        *w = tl__adaptive_bound(tl__adaptive_snap(tl__adaptive_bound(x, cfg), cfg->window_quantum), cfg);
    }
    tl__free(alloc, ts);
    return TL_OK;
}
