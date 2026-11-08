#include "tl_snapshot.h"
#include "../internal/tl_timelog_internal.h"
#include "../internal/tl_locks.h"
#include "../internal/tl_intervals.h"
#include "../internal/tl_range.h"
#include "../internal/tl_tombstone_utils.h"
#include "../storage/tl_segment.h"
#include "tl_plan.h"
#include "tl_merge_iter.h"
#include "tl_filter.h"
#include "tl_count.h"
#include <string.h>

#ifdef TL_TEST_HOOKS
tl_atomic_u32 tl_test_tomb_visits_on;   /* tl_tombstone_utils.h: the tombstone intervals a read walks */
tl_atomic_u64 tl_test_tomb_visits;
tl_atomic_u64 tl_test_record_checks;     /* tl_tombstone_utils.h: the memtable records a count checks */
#endif

/*===========================================================================
 * Internal Helpers
 *===========================================================================*/

/** Compute global bounds from manifest and memview. */
static void snap_compute_bounds(tl_snapshot_t* snap) {
    snap->has_data = false;
    snap->min_ts = 0;
    snap->max_ts = 0;

    /* Bounds from manifest */
    const tl_manifest_t* m = snap->manifest;
    if (m->has_bounds) {
        snap->min_ts = m->min_ts;
        snap->max_ts = m->max_ts;
        snap->has_data = true;
    }

    /* Bounds from memview */
    const tl_memview_t* mv = tl_memview_shared_view(snap->memview);
    if (mv != NULL && mv->has_data) {
        if (!snap->has_data) {
            snap->min_ts = mv->min_ts;
            snap->max_ts = mv->max_ts;
            snap->has_data = true;
        } else {
            if (mv->min_ts < snap->min_ts) {
                snap->min_ts = mv->min_ts;
            }
            if (mv->max_ts > snap->max_ts) {
                snap->max_ts = mv->max_ts;
            }
        }
    }
}

/*===========================================================================
 * Debug Iterator Tracking
 *===========================================================================*/

#ifdef TL_DEBUG
/* Atomic: threads may share one snapshot (F-034). Relaxed is enough, the
 * counter orders nothing; the release check runs after the caller's own
 * synchronisation with every thread that used the snapshot. */
void tl_snapshot_iter_created(tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    tl_atomic_fetch_add_u32(&snap->iter_count, 1, TL_MO_RELAXED);
}

void tl_snapshot_iter_destroyed(tl_snapshot_t* snap) {
    TL_ASSERT(snap != NULL);
    uint32_t prev = tl_atomic_fetch_sub_u32(&snap->iter_count, 1, TL_MO_RELAXED);
    TL_ASSERT(prev > 0);
    (void)prev;
}
#endif

/*===========================================================================
 * Snapshot Acquisition
 *===========================================================================*/

tl_status_t tl_snapshot_acquire_internal(struct tl_timelog* tl,
                                          tl_alloc_ctx_t* alloc,
                                          tl_snapshot_t** out) {
    TL_ASSERT(tl != NULL);
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(out != NULL);

    *out = NULL;

    /* malloc, not TL_NEW's calloc: glibc serves calloc without its thread
     * cache, and the memset zeroes it anyway (F-109). */
    tl_snapshot_t* snap = tl__malloc(alloc, sizeof(*snap));
    if (snap == NULL) {
        return TL_ENOMEM;
    }

    memset(snap, 0, sizeof(*snap));
    snap->alloc = alloc;

    /* writer_mu serialises publishers (manifest swap and memtable pop)
     * AND snapshot acquisition, so the manifest pin and the memview
     * capture taken below are guaranteed to belong to the same state.
     * No seqlock retry loop is needed. */
    tl_manifest_t* manifest = NULL;
    tl_memview_shared_t* mv = NULL;
    bool used_cache = false;

    TL_LOCK_WRITER(tl);

    manifest = tl_manifest_acquire(tl->manifest);

    /* Reuse the cached memview if it still matches the memtable epoch,
     * otherwise capture a fresh one (capture locks memtable_mu). */
    uint64_t epoch = tl_memtable_epoch(&tl->memtable);
    if (tl->memview_cache != NULL && tl->memview_cache_epoch == epoch) {
        mv = tl_memview_shared_acquire(tl->memview_cache);
        used_cache = true;
    } else {
        tl_status_t st = tl_memview_shared_capture(&mv,
                                                    &tl->memtable,
                                                    &tl->memtable_mu,
                                                    alloc,
                                                    epoch);
        if (st != TL_OK) {
            tl_manifest_release(manifest);
            TL_UNLOCK_WRITER(tl);
            tl__free(alloc, snap);
            return st;
        }
    }

    snap->op_seq = tl->op_seq;

    TL_UNLOCK_WRITER(tl);

    /* Sort the OOO head off writer_mu for fresh captures so we never
     * block publishers on what can be an O(N log N) cost. The result
     * is cached only if the memtable epoch has not advanced
     * (two-phase capture). */
    if (!used_cache) {
        tl_status_t sort_st = tl_memview_sort_head(&mv->view);
        if (sort_st != TL_OK) {
            tl_memview_shared_release(mv);
            tl_manifest_release(manifest);
            tl__free(alloc, snap);
            return sort_st;
        }

        TL_LOCK_WRITER(tl);
        if (tl_memtable_epoch(&tl->memtable) == epoch) {
            if (tl->memview_cache == NULL ||
                tl->memview_cache_epoch != epoch) {
                if (tl->memview_cache != NULL) {
                    tl_memview_shared_release(tl->memview_cache);
                }
                tl->memview_cache = tl_memview_shared_acquire(mv);
                tl->memview_cache_epoch = epoch;
            }
        }
        TL_UNLOCK_WRITER(tl);
    }

    snap->manifest = manifest;
    snap->memview = mv;

    snap_compute_bounds(snap);
    snap->parent = tl;

#ifdef TL_DEBUG
    tl_atomic_init_u32(&snap->iter_count, 0);
    tl_atomic_fetch_add_u32(&tl->snapshot_count, 1, TL_MO_RELAXED);
#endif

    *out = snap;
    return TL_OK;
}

void tl_snapshot_release_internal(tl_snapshot_t* snap) {
    if (snap == NULL) {
        return;
    }

#ifdef TL_DEBUG
    TL_ASSERT(tl_atomic_load_relaxed_u32(&snap->iter_count) == 0 &&
              "Outstanding iterators on snapshot release");
    if (snap->parent != NULL) {
        tl_atomic_fetch_sub_u32(&((struct tl_timelog*)snap->parent)->snapshot_count, 1, TL_MO_RELAXED);
    }
#endif

    tl_memview_shared_release(snap->memview);
    if (snap->manifest != NULL) {
        tl_manifest_release(snap->manifest);
    }
    tl__free(snap->alloc, snap);
}

/*===========================================================================
 * Tombstone Collection
 *===========================================================================*/

tl_status_t tl_snapshot_tombstones(const tl_snapshot_t* snap,
                                   tl_intervals_t* acc,
                                   tl_intervals_imm_t* out,
                                   tl_ts_t t1, tl_ts_t t2,
                                   bool t2_unbounded) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(acc != NULL && acc->len == 0);
    TL_ASSERT(out != NULL);

    const tl_manifest_t* manifest = snap->manifest;
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    out->data = NULL;
    out->len = 0;

    /* Active memview tombstones */
    tl_status_t st = tl_tombstones_view_add(acc, out,
        tl_tombstones_slice(tl_memview_tombs_imm(mv), t1, t2, t2_unbounded));

    /* Sealed memrun tombstones */
    for (size_t i = 0; st == TL_OK && i < tl_memview_sealed_len(mv); i++) {
        const tl_memrun_t* mr = tl_memview_sealed_get(mv, i);
        if (tl_range_overlaps(tl_memrun_min_ts(mr), tl_memrun_max_ts(mr),
                              t1, t2, t2_unbounded)) {
            st = tl_tombstones_view_add(acc, out,
                tl_tombstones_slice(tl_memrun_tombs_imm(mr), t1, t2, t2_unbounded));
        }
    }

    /* L0 segment tombstones. L1 segments hold none (both L1 builders,
     * tl_segment_validate). */
    for (size_t i = 0; st == TL_OK && i < tl_manifest_l0_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(manifest, i);
        if (tl_segment_has_tombstones(seg) &&
            tl_range_overlaps(seg->tomb_min_ts, seg->tomb_max_ts,
                              t1, t2, t2_unbounded)) {
            st = tl_tombstones_view_add(acc, out,
                tl_tombstones_slice(tl_segment_tombstones_imm(seg), t1, t2, t2_unbounded));
        }
    }

    return st;
}

tl_status_t tl_snapshot_collect_tombstones(const tl_snapshot_t* snap,
                                           tl_intervals_t* out,
                                           tl_ts_t t1, tl_ts_t t2,
                                           bool t2_unbounded) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(out != NULL);

    tl_intervals_clear(out);
    tl_intervals_imm_t view;
    tl_status_t st = tl_snapshot_tombstones(snap, out, &view, t1, t2, t2_unbounded);
    if (st == TL_OK && view.len > 0 && tl_intervals_is_empty(out)) {
        /* One source: copy the slice it lent. */
        st = tl_tombstones_add_intervals(out, view, TL_TS_MIN, 0, true);
    }
    return st;
}


/*===========================================================================
 * Snapshot Count API
 *===========================================================================*/

/* The records of L1 segment seg in skyline interval f; L1 holds no tombstones. */
static uint64_t l1_records_in(const tl_segment_t* seg, const tl_interval_t* f) {
    return f->end_unbounded ? tl_count_records_in_segment_since(seg, f->start)
                            : tl_count_records_in_segment_range(seg, f->start, f->end);
}

/*
 * Visible L1 records in [t1, t2) (F-089). L1 is sorted, disjoint and holds no
 * tombstones, so the segments the range overlaps are the index range
 * [lo, hi), found by binary search. Its two edge segments are counted exactly;
 * those between them lie inside the range, and the manifest's prefix sums
 * count them. A skyline interval is deducted from the inner segments it
 * overlaps only, where it is newer than the segment: the skyline is disjoint,
 * so no record is deducted twice. An interval newer than every L1 segment
 * deducts the inner segments wholly inside it by the prefix sums and counts
 * only the two it may cover in part: O(log S + log P). An older one steps over
 * each inner segment it overlaps (cp7-a-2).
 */
static uint64_t count_l1_range(const tl_manifest_t* m,
                               const tl_interval_t* sky, size_t sky_len,
                               tl_ts_t t1, tl_ts_t t2, bool t2_unbounded) {
    size_t n = tl_manifest_l1_count(m);
    size_t lo = tl_manifest_l1_find_first_overlap(m, t1);
    size_t hi = n;
    if (!t2_unbounded) {
        hi = tl_manifest_l1_find_first_overlap(m, t2);   /* the first that reaches t2 ... */
        if (hi < n && m->l1[hi]->min_ts < t2) {
            hi++;                                         /* ... straddles it when it starts before */
        }
    }
    if (lo >= hi) {
        return 0;
    }

    uint64_t total = tl__visible_records_in_segment_range(tl_manifest_l1_get(m, lo), sky, sky_len,
                                                           t1, t2, t2_unbounded);
    if (hi - lo == 1) {
        return total;
    }
    total += tl__visible_records_in_segment_range(tl_manifest_l1_get(m, hi - 1), sky, sky_len,
                                                   t1, t2, t2_unbounded);
    total += m->l1_prefix[hi - 1] - m->l1_prefix[lo + 1];

    TL_TEST_TOMB_VISITS(sky_len);
    for (size_t k = 0; k < sky_len; k++) {
        const tl_interval_t* f = &sky[k];
        size_t i = TL_MAX(tl_manifest_l1_find_first_overlap(m, f->start), lo + 1);
        if (f->max_seq > m->l1_max_applied_seq) {
            /* The inner segments [i, b) overlap f; those between i and
             * b - 1 lie inside it. */
            size_t b = hi - 1;
            if (!f->end_unbounded) {
                b = tl_manifest_l1_find_first_overlap(m, f->end);
                if (b < n && m->l1[b]->min_ts < f->end) {
                    b++;   /* it straddles f's end */
                }
                b = TL_MIN(b, hi - 1);
            }
            if (i < b) {
                total -= l1_records_in(tl_manifest_l1_get(m, i), f);
            }
            if (i + 1 < b) {
                total -= l1_records_in(tl_manifest_l1_get(m, b - 1), f);
                total -= m->l1_prefix[b - 1] - m->l1_prefix[i + 1];
            }
            continue;
        }
        for (; i < hi - 1; i++) {
            const tl_segment_t* seg = tl_manifest_l1_get(m, i);
            if (!f->end_unbounded && seg->min_ts >= f->end) {
                break;
            }
            if (f->max_seq > tl_segment_applied_seq(seg)) {
                total -= l1_records_in(seg, f);
            }
        }
    }
    return total;
}

tl_status_t tl_snapshot_count_range_internal(const tl_snapshot_t* snap,
                                              tl_ts_t t1, tl_ts_t t2,
                                              bool t2_unbounded,
                                              uint64_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    *out = 0;

    /* Short-circuit for empty bounded ranges */
    if (!t2_unbounded && t1 >= t2) {
        return TL_OK;
    }

    /* The tombstone skyline over the range: one source's slice is read in
     * place, several are unioned into skyline (F-102). */
    tl_intervals_t skyline;
    tl_intervals_init(&skyline, snap->alloc);
    tl_intervals_imm_t sky_imm;
    tl_status_t st = tl_snapshot_tombstones(snap, &skyline, &sky_imm,
                                            t1, t2, t2_unbounded);
    if (st != TL_OK) {
        tl_intervals_destroy(&skyline);
        return st;
    }

    const tl_interval_t* sky_data = sky_imm.data;
    size_t sky_len = sky_imm.len;

    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);
    const tl_memview_t* memview = tl_snapshot_memview(snap);

    uint64_t total = 0;

    /* L0 segments */
    for (uint32_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(manifest, i);
        total += tl__visible_records_in_segment_range(seg, sky_data, sky_len,
                                                       t1, t2, t2_unbounded);
    }

    total += count_l1_range(manifest, sky_data, sky_len, t1, t2, t2_unbounded);

    /* Sealed memruns */
    for (size_t i = 0; i < tl_memview_sealed_len(memview); i++) {
        const tl_memrun_t* mr = tl_memview_sealed_get(memview, i);
        total += tl__visible_records_in_memrun_range(mr, sky_data, sky_len,
                                                      t1, t2, t2_unbounded);
    }

    /* Active buffers (per-record watermark filtering) */
    total += tl__count_active_visible_range(memview, sky_imm,
                                             t1, t2, t2_unbounded);

    tl_intervals_destroy(&skyline);
    *out = total;
    return TL_OK;
}
