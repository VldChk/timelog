/*===========================================================================
 * tl_adaptive.c - Adaptive Segmentation Implementation
 *
 * The L1 window from the stored timestamps: the lower median of the time
 * target records take to arrive, over a sample of at most TL_WINDOW_SAMPLE.
 *===========================================================================*/

#include "tl_adaptive.h"
#include "../internal/tl_sort.h"

#include <math.h>   /* llround, isfinite */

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
        /* A zero median fill time is no estimate (F-235): most sampled records
         * share their timestamp, so the sample shows no spacing to size by. */
        if (d[(s - 1) / 2] > 0) {
            double wd = (double)d[(s - 1) / 2] * ((double)target / ((double)r * (double)stride));
            tl_ts_t x = (wd >= 0x1p63) ? TL_TS_MAX : (wd < 1.0) ? 1 : (tl_ts_t)llround(wd);
            *w = tl__adaptive_bound(tl__adaptive_snap(tl__adaptive_bound(x, cfg), cfg->window_quantum), cfg);
        }
    }
    tl__free(alloc, ts);
    return TL_OK;
}
