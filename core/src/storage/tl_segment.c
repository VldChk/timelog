#include "tl_segment.h"
#include "../internal/tl_refcount.h"
#include <string.h>  /* memcpy */

/*
 * Derive timestamp bounds from a tombstone interval set. min_ts is the
 * smallest start; max_ts is the largest inclusive end (end - 1 for bounded
 * intervals, or TL_TS_MAX when any interval is unbounded). The end field is
 * only meaningful when end_unbounded is false, so the unbounded branch must
 * skip it entirely.
 */
static void compute_tombstone_bounds(const tl_interval_t* tombstones, size_t n,
                                      tl_ts_t* out_min, tl_ts_t* out_max) {
    TL_ASSERT(n > 0 && tombstones != NULL);

    /* Canonicalization guarantees end > start, so end - 1 cannot underflow. */
    tl_ts_t min_ts = TL_TS_MAX;
    tl_ts_t max_ts = TL_TS_MIN;

    for (size_t i = 0; i < n; i++) {
        const tl_interval_t* t = &tombstones[i];

        if (t->start < min_ts) {
            min_ts = t->start;
        }

        if (t->end_unbounded) {
            max_ts = TL_TS_MAX;
        } else {
            TL_ASSERT(t->end > t->start && "Tombstone must be non-empty (canonicalized)");
            tl_ts_t end_inclusive = t->end - 1;
            if (end_inclusive > max_ts) {
                max_ts = end_inclusive;
            }
        }
    }

    *out_min = min_ts;
    *out_max = max_ts;
}

/*===========================================================================
 * Internal: Allocate and Copy Tombstones
 *===========================================================================*/

static tl_status_t create_tombstones(tl_alloc_ctx_t* alloc,
                                      const tl_interval_t* src, size_t n,
                                      tl_tombstones_t** out) {
    /* Explicitly NULL on every failure path so callers can hand a partially
     * built segment to segment_destroy without relying on TL_NEW's calloc
     * semantics for this field. */
    *out = NULL;

    if (n == 0) {
        return TL_OK;
    }

    tl_tombstones_t* ts = TL_NEW(alloc, tl_tombstones_t);
    if (ts == NULL) {
        return TL_ENOMEM;
    }

    ts->v = TL_NEW_ARRAY(alloc, tl_interval_t, n);
    if (ts->v == NULL) {
        TL_FREE(alloc, ts);
        return TL_ENOMEM;
    }

    memcpy(ts->v, src, n * sizeof(tl_interval_t));
    ts->n = (uint32_t)n;

    *out = ts;
    return TL_OK;
}

static void destroy_tombstones(tl_tombstones_t* ts, tl_alloc_ctx_t* alloc) {
    if (ts == NULL) {
        return;
    }
    if (ts->v != NULL) {
        TL_FREE(alloc, ts->v);
    }
    TL_FREE(alloc, ts);
}

/*===========================================================================
 * Internal: Destroy Segment (called when refcnt hits 0)
 *===========================================================================*/

static void segment_destroy(tl_segment_t* seg) {
    TL_ASSERT(seg != NULL);
    tl_alloc_ctx_t* alloc = seg->alloc;

    /* A page can belong to the segment's successor too (F-103). */
    for (uint32_t i = 0; i < seg->catalog.n_pages; i++) {
        tl_page_release(seg->catalog.pages[i].page, alloc);
    }

    tl_page_catalog_destroy(&seg->catalog);

    if (seg->page_prefix_counts != NULL) {
        TL_FREE(alloc, seg->page_prefix_counts);
    }

    destroy_tombstones(seg->tombstones, alloc);
    TL_FREE(alloc, seg);
}

/*
 * Partition a sorted record stream into fixed-capacity pages and populate
 * the catalog. The capacity is computed from target_page_bytes; the final
 * page may be short. On failure, pages already pushed stay in the catalog
 * and are freed by the caller via segment_destroy().
 */
static tl_status_t build_pages(tl_segment_t* seg,
                                const tl_record_t* records, size_t record_count,
                                size_t target_page_bytes) {
    tl_alloc_ctx_t* alloc = seg->alloc;

    size_t cap = tl_page_builder_compute_capacity(target_page_bytes);
    /* Overflow-safe ceiling division */
    size_t n_pages = record_count / cap + (record_count % cap != 0 ? 1 : 0);

    tl_status_t st = tl_page_catalog_reserve(&seg->catalog, n_pages);
    if (st != TL_OK) {
        return st;
    }

    size_t offset = 0;
    while (offset < record_count) {
        size_t chunk = record_count - offset;
        if (chunk > cap) {
            chunk = cap;
        }

        /* Sortedness is checked across the page boundary too: each page
         * verifies its own interior, so this catches a regression where the
         * input stream is sorted within slices but not across them. */
        if (offset > 0) {
            if (records[offset - 1].ts > records[offset].ts) {
                return TL_EINVAL;
            }
        }

        tl_page_t* page = NULL;
        st = tl_page_build(alloc, &records[offset], chunk, &page);
        if (st != TL_OK) {
            return st;
        }

        st = tl_page_catalog_push(&seg->catalog, page);
        if (st != TL_OK) {
            /* Not yet in the catalog, so segment_destroy() would miss it. */
            tl_page_destroy(page, alloc);
            return st;
        }

        offset += chunk;
    }

    return TL_OK;
}

/* Populate seg->page_prefix_counts from the catalog (page_count > 0). */
static tl_status_t build_prefix_counts(tl_segment_t* seg) {
    size_t prefix_len = (size_t)seg->page_count + 1;
    seg->page_prefix_counts = TL_NEW_ARRAY(seg->alloc, uint64_t, prefix_len);
    if (seg->page_prefix_counts == NULL) {
        return TL_ENOMEM;
    }
    seg->page_prefix_counts[0] = 0;
    for (uint32_t i = 0; i < seg->page_count; i++) {
        seg->page_prefix_counts[i + 1] =
            seg->page_prefix_counts[i] + seg->catalog.pages[i].count;
    }
    return TL_OK;
}

/*===========================================================================
 * L0 Segment Builder
 *===========================================================================*/

tl_status_t tl_segment_build_l0(tl_alloc_ctx_t* alloc,
                                 const tl_record_t* records, size_t record_count,
                                 const tl_interval_t* tombstones, size_t tombstones_len,
                                 size_t target_page_bytes,
                                 uint32_t generation,
                                 tl_seq_t applied_seq,
                                 tl_segment_t** out) {
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(out != NULL);

    if (record_count == 0 && tombstones_len == 0) {
        return TL_EINVAL;
    }
    if (applied_seq == 0) {
        return TL_EINVAL;
    }

    if (tombstones_len > UINT32_MAX) {
        return TL_EINVAL;
    }

    /* memcpy of (NULL, N>0) would be UB; reject before the copy. */
    if (tombstones_len > 0 && tombstones == NULL) {
        return TL_EINVAL;
    }
    if (record_count > 0 && records == NULL) {
        return TL_EINVAL;
    }

    /* Tombstones must arrive canonical: sorted, non-overlapping, coalesced,
     * with seq <= applied_seq and at most one trailing unbounded interval.
     * Enforced in release builds because a violation here would corrupt
     * read-path tombstone filtering. tl_intervals_arr_validate covers every
     * canonical-form rule except the applied_seq cap. */
    if (!tl_intervals_arr_validate(tombstones, tombstones_len)) {
        return TL_EINVAL;
    }
    for (size_t i = 0; i < tombstones_len; i++) {
        if (tombstones[i].max_seq > applied_seq) {
            return TL_EINVAL;
        }
    }

    tl_segment_t* seg = TL_NEW(alloc, tl_segment_t);
    if (seg == NULL) {
        return TL_ENOMEM;
    }

    /* TL_NEW is calloc-backed: window/bounds/prefix fields start zeroed. */
    seg->alloc = alloc;
    seg->level = TL_SEG_L0;
    seg->generation = generation;
    seg->applied_seq = applied_seq;
    tl_atomic_init_u32(&seg->refcnt, 1);

    tl_page_catalog_init(&seg->catalog, alloc);

    tl_status_t st = create_tombstones(alloc, tombstones, tombstones_len, &seg->tombstones);
    if (st != TL_OK) {
        segment_destroy(seg);
        return st;
    }

    if (record_count > 0) {
        TL_ASSERT(records != NULL);
        st = build_pages(seg, records, record_count, target_page_bytes);
        if (st != TL_OK) {
            segment_destroy(seg);
            return st;
        }
    }

    seg->record_count = (uint64_t)record_count;
    seg->page_count = seg->catalog.n_pages;

    if (seg->page_count > 0) {
        st = build_prefix_counts(seg);
        if (st != TL_OK) {
            segment_destroy(seg);
            return st;
        }
    }

    /* L0 bounds must span records AND tombstones: pruning a segment that
     * holds an out-of-record-range tombstone would silently lose deletes. */
    if (record_count > 0) {
        seg->record_min_ts = seg->catalog.pages[0].min_ts;
        seg->record_max_ts = seg->catalog.pages[seg->catalog.n_pages - 1].max_ts;
    }
    if (tombstones_len > 0) {
        compute_tombstone_bounds(tombstones, tombstones_len,
                                  &seg->tomb_min_ts, &seg->tomb_max_ts);
    }

    if (record_count > 0 && tombstones_len > 0) {
        seg->min_ts = TL_MIN(seg->record_min_ts, seg->tomb_min_ts);
        seg->max_ts = TL_MAX(seg->record_max_ts, seg->tomb_max_ts);
    } else if (record_count > 0) {
        seg->min_ts = seg->record_min_ts;
        seg->max_ts = seg->record_max_ts;
    } else {
        TL_ASSERT(tombstones_len > 0);
        seg->min_ts = seg->tomb_min_ts;
        seg->max_ts = seg->tomb_max_ts;
    }

    *out = seg;
    return TL_OK;
}

/*===========================================================================
 * L1 Segment Builders
 *===========================================================================*/

/* An L1 segment for the window with an empty catalog, or NULL (ENOMEM).
 * Invariant enforced in release builds by both builders: an unbounded window
 * is encoded by (window_end_unbounded=true, window_end=TL_TS_MAX); any other
 * window_end would break window-comparison logic downstream. */
static tl_segment_t* l1_new(tl_alloc_ctx_t* alloc,
                            tl_ts_t window_start, tl_ts_t window_end,
                            bool window_end_unbounded,
                            uint32_t generation, tl_seq_t applied_seq) {
    tl_segment_t* seg = TL_NEW(alloc, tl_segment_t);
    if (seg == NULL) {
        return NULL;
    }

    /* TL_NEW is calloc-backed: tombstones/bounds/prefix fields start zeroed. */
    seg->alloc = alloc;
    seg->level = TL_SEG_L1;
    seg->generation = generation;
    seg->applied_seq = applied_seq;
    seg->window_start = window_start;
    seg->window_end = window_end;
    seg->window_end_unbounded = window_end_unbounded;
    tl_atomic_init_u32(&seg->refcnt, 1);

    tl_page_catalog_init(&seg->catalog, alloc);
    return seg;
}

/* Complete an L1 segment whose catalog holds its pages: counts, prefix sums
 * and bounds. Checked in release builds, because the pages can come from
 * several segments (F-103): records sorted across every page edge (H-13; each
 * page is sorted inside) and inside the window (H-12), else neighbouring L1
 * segments could overlap. Destroys the segment on failure. */
static tl_status_t l1_finish(tl_segment_t* seg, tl_segment_t** out) {
    const tl_page_catalog_t* cat = &seg->catalog;
    for (uint32_t i = 1; i < cat->n_pages; i++) {
        if (cat->pages[i - 1].max_ts > cat->pages[i].min_ts) {
            segment_destroy(seg);
            return TL_EINVAL;
        }
    }

    seg->page_count = cat->n_pages;
    tl_status_t st = build_prefix_counts(seg);
    if (st != TL_OK) {
        segment_destroy(seg);
        return st;
    }
    seg->record_count = seg->page_prefix_counts[seg->page_count];

    /* L1 segments never carry tombstones, so the segment bounds collapse to
     * the page bounds. */
    seg->record_min_ts = cat->pages[0].min_ts;
    seg->record_max_ts = cat->pages[cat->n_pages - 1].max_ts;
    seg->min_ts = seg->record_min_ts;
    seg->max_ts = seg->record_max_ts;

    if (seg->min_ts < seg->window_start ||
        (!seg->window_end_unbounded && seg->max_ts >= seg->window_end)) {
        segment_destroy(seg);
        return TL_EINVAL;
    }

    *out = seg;
    return TL_OK;
}

tl_status_t tl_segment_build_l1(tl_alloc_ctx_t* alloc,
                                 const tl_record_t* records, size_t record_count,
                                 size_t target_page_bytes,
                                 tl_ts_t window_start, tl_ts_t window_end,
                                 bool window_end_unbounded,
                                 uint32_t generation,
                                 tl_seq_t applied_seq,
                                 tl_segment_t** out) {
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(out != NULL);
    *out = NULL;

    /* An L1 segment exists only to hold records; tombstone-only L1 segments
     * are not produced by compaction. */
    if ((window_end_unbounded && window_end != TL_TS_MAX) || applied_seq == 0 ||
        record_count == 0 || records == NULL) {
        return TL_EINVAL;
    }

    tl_segment_t* seg = l1_new(alloc, window_start, window_end, window_end_unbounded,
                               generation, applied_seq);
    if (seg == NULL) {
        return TL_ENOMEM;
    }

    tl_status_t st = build_pages(seg, records, record_count, target_page_bytes);
    if (st != TL_OK) {
        segment_destroy(seg);
        return st;
    }
    return l1_finish(seg, out);
}

tl_status_t tl_segment_build_l1_pages(tl_alloc_ctx_t* alloc,
                                       tl_page_t* const* pages, size_t n_pages,
                                       tl_ts_t window_start, tl_ts_t window_end,
                                       bool window_end_unbounded,
                                       uint32_t generation,
                                       tl_seq_t applied_seq,
                                       tl_segment_t** out) {
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(out != NULL);
    *out = NULL;

    if ((window_end_unbounded && window_end != TL_TS_MAX) || applied_seq == 0 ||
        n_pages == 0 || pages == NULL) {
        return TL_EINVAL;
    }

    tl_segment_t* seg = l1_new(alloc, window_start, window_end, window_end_unbounded,
                               generation, applied_seq);
    if (seg == NULL) {
        return TL_ENOMEM;
    }

    tl_status_t st = tl_page_catalog_reserve(&seg->catalog, n_pages);
    for (size_t i = 0; i < n_pages && st == TL_OK; i++) {
        st = tl_page_catalog_push(&seg->catalog, pages[i]);
        if (st == TL_OK) {
            tl_page_acquire(pages[i]);
        }
    }
    if (st != TL_OK) {
        segment_destroy(seg);   /* releases the pages it took */
        return st;
    }
    return l1_finish(seg, out);
}

/*===========================================================================
 * Reference Counting
 *===========================================================================*/

tl_segment_t* tl_segment_acquire(tl_segment_t* seg) {
    if (seg == NULL) {
        return NULL;
    }
    /* The caller already owns a reference, so the increment cannot race
     * with destruction; relaxed ordering is sufficient. */
    TL_REFCOUNT_ACQUIRE(&seg->refcnt,
                        "segment acquire after final release",
                        "segment refcount overflow");
    return seg;
}

void tl_segment_release(tl_segment_t* seg) {
    if (seg == NULL) {
        return;
    }

    /* Release ordering on the decrement publishes any writes the releaser
     * made to the segment to whichever thread observes refcnt==0 and runs
     * destruction. A pre-check load would introduce a TOCTOU window;
     * the atomic fetch_sub plus the assert in TL_REFCOUNT_RELEASE catches
     * double-release without one. */
    TL_REFCOUNT_RELEASE(&seg->refcnt,
                        segment_destroy(seg),
                        "segment double-release: refcnt was 0 before decrement");
}

/*===========================================================================
 * Validation
 *===========================================================================*/

bool tl_segment_validate(const tl_segment_t* seg) {
    if (seg == NULL) {
        return false;
    }

    if (seg->level != TL_SEG_L0 && seg->level != TL_SEG_L1) {
        return false;
    }
    if (seg->applied_seq == 0) {
        return false;
    }

    /* Bail before any catalog indexing so a corrupted page_count cannot
     * trigger OOB reads in the loops below. */
    if (seg->page_count != seg->catalog.n_pages) {
        return false;
    }

    if (seg->level == TL_SEG_L0) {
        if (seg->window_start != 0 || seg->window_end != 0) {
            return false;
        }

        if (seg->tombstones != NULL && seg->tombstones->n > 0) {
            if (!tl_intervals_arr_validate(seg->tombstones->v, seg->tombstones->n)) {
                return false;
            }
            for (uint32_t i = 0; i < seg->tombstones->n; i++) {
                if (seg->tombstones->v[i].max_seq > seg->applied_seq) {
                    return false;
                }
            }
        }

        /* The bounds must cover every record AND every tombstone. The
         * has_content flag is used instead of sentinel timestamps because
         * TL_TS_MAX is a legitimate value in real data. */
        bool has_content = false;
        tl_ts_t required_min = TL_TS_MAX;
        tl_ts_t required_max = TL_TS_MIN;

        if (seg->catalog.n_pages > 0) {
            const tl_page_meta_t* first = &seg->catalog.pages[0];
            const tl_page_meta_t* last = &seg->catalog.pages[seg->catalog.n_pages - 1];
            if (seg->record_min_ts != first->min_ts) {
                return false;
            }
            if (seg->record_max_ts != last->max_ts) {
                return false;
            }
            required_min = first->min_ts;
            required_max = last->max_ts;
            has_content = true;
        }

        if (seg->tombstones != NULL && seg->tombstones->n > 0) {
            tl_ts_t tomb_min_check, tomb_max_check;
            compute_tombstone_bounds(seg->tombstones->v, seg->tombstones->n,
                                     &tomb_min_check, &tomb_max_check);
            if (seg->tomb_min_ts != tomb_min_check) {
                return false;
            }
            if (seg->tomb_max_ts != tomb_max_check) {
                return false;
            }
            tl_ts_t tomb_min = seg->tombstones->v[0].start;
            if (!has_content || tomb_min < required_min) {
                required_min = tomb_min;
            }

            const tl_interval_t* last_tomb = &seg->tombstones->v[seg->tombstones->n - 1];
            tl_ts_t tomb_max;
            if (last_tomb->end_unbounded) {
                tomb_max = TL_TS_MAX;
            } else {
                tomb_max = last_tomb->end - 1;
            }
            if (!has_content || tomb_max > required_max) {
                required_max = tomb_max;
            }
            has_content = true;
        }

        if (has_content) {
            if (seg->min_ts > required_min) {
                return false;
            }
            if (seg->max_ts < required_max) {
                return false;
            }
        }

        /* An L0 segment with neither pages nor tombstones is not a thing
         * the builder will ever produce; treat it as corruption. */
        if (seg->catalog.n_pages == 0 && seg->record_count == 0) {
            if (seg->tombstones == NULL || seg->tombstones->n == 0) {
                return false;
            }
        }
    }

    else if (seg->level == TL_SEG_L1) {
        /* Tombstones are folded into records during compaction, so a
         * non-NULL pointer here means an invariant has been broken. */
        if (seg->tombstones != NULL) {
            return false;
        }

        if (seg->record_count == 0) {
            return false;
        }

        if (seg->window_end_unbounded) {
            if (seg->window_end != TL_TS_MAX) {
                return false;
            }
        } else {
            if (seg->window_start >= seg->window_end) {
                return false;
            }
        }

        if (seg->catalog.n_pages > 0) {
            if (seg->min_ts < seg->window_start) {
                return false;
            }

            if (!seg->window_end_unbounded) {
                if (seg->max_ts >= seg->window_end) {
                    return false;
                }
            }

            const tl_page_meta_t* first = &seg->catalog.pages[0];
            const tl_page_meta_t* last = &seg->catalog.pages[seg->catalog.n_pages - 1];

            if (seg->record_min_ts != first->min_ts) {
                return false;
            }
            if (seg->record_max_ts != last->max_ts) {
                return false;
            }
            if (seg->min_ts != first->min_ts) {
                return false;
            }
            if (seg->max_ts != last->max_ts) {
                return false;
            }
        }
    }

    if (seg->min_ts > seg->max_ts) {
        return false;
    }

    uint64_t computed_records = 0;
    for (uint32_t i = 0; i < seg->catalog.n_pages; i++) {
        computed_records += seg->catalog.pages[i].count;
    }
    if (seg->record_count != computed_records) {
        return false;
    }

    if (!tl_page_catalog_validate(&seg->catalog)) {
        return false;
    }

    return true;
}
