#ifndef TL_COUNT_H
#define TL_COUNT_H

#include "../internal/tl_defs.h"
#include "../internal/tl_search.h"
#include "../internal/tl_intervals.h"
#include "../internal/tl_tombstone_utils.h"
#include "../storage/tl_segment.h"
#include "../delta/tl_memrun.h"
#include "../delta/tl_memview.h"
#include "../delta/tl_ooorun.h"
#include "tl_segment_range.h"

/*===========================================================================
 * Count Helpers (Shared between tl_snapshot.c and tl_timelog.c)
 *
 * These count records without row-level scanning, intersected with a query
 * range [t1, t2) or [t1, +inf). Full-extent counts (tl_stats) use the same
 * helpers with the unbounded range (TL_TS_MIN, 0, true). Each source binary-
 * searches the tombstone skyline for the deletes over its part of the range
 * and deducts those only (F-102): O(log T + k log P) for k such deletes.
 *
 * Tombstone deduction uses watermark-aware semantics:
 *   - tomb_seq > source_watermark    tombstone is newer, deduct records
 *   - tomb_seq <= source_watermark   already applied, skip tombstone
 *
 * Active buffers use per-record watermarks (seqs[]) since they lack a single
 * source-level watermark; OOO runs use a run-level watermark.
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Range Overlap
 *---------------------------------------------------------------------------*/

/** Compute intersection of two half-open ranges. Returns true if non-empty. */
TL_INLINE bool tl__range_overlap_half_open(tl_ts_t a1,
                                                   tl_ts_t a2,
                                                   bool a2_unbounded,
                                                   tl_ts_t b1,
                                                   tl_ts_t b2,
                                                   bool b2_unbounded,
                                                   tl_ts_t* out_lo,
                                                   tl_ts_t* out_hi,
                                                   bool* out_hi_unbounded) {
    tl_ts_t lo = (a1 > b1) ? a1 : b1;

    bool hi_unbounded = a2_unbounded && b2_unbounded;
    tl_ts_t hi = 0;
    if (!hi_unbounded) {
        hi = a2_unbounded ? b2 : (b2_unbounded ? a2 : TL_MIN(a2, b2));
        if (lo >= hi) {
            return false;
        }
    }

    if (out_lo != NULL) *out_lo = lo;
    if (out_hi != NULL) *out_hi = hi;
    if (out_hi_unbounded != NULL) *out_hi_unbounded = hi_unbounded;
    return true;
}

/*---------------------------------------------------------------------------
 * Sorted-Array Binary Search Count
 *---------------------------------------------------------------------------*/

/** Count records in sorted array within [t1, t2) or [t1, +inf). */
TL_INLINE uint64_t tl__count_records_sorted_range(
        const tl_record_t* data,
        size_t len,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded) {
    if (data == NULL || len == 0) {
        return 0;
    }

    size_t lo = tl_record_lower_bound(data, len, t1);
    size_t hi = t2_unbounded ? len : tl_record_lower_bound(data, len, t2);
    if (hi <= lo) {
        return 0;
    }
    return (uint64_t)(hi - lo);
}

/*---------------------------------------------------------------------------
 * Memrun Record Counting
 *---------------------------------------------------------------------------*/

/** Count records in memrun within [t1, t2). Sums run + OOO runs. */
TL_INLINE uint64_t tl__count_records_in_memrun_range(
        const tl_memrun_t* mr,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded) {
    uint64_t total = 0;
    total += tl__count_records_sorted_range(tl_memrun_run_data(mr),
                                            tl_memrun_run_len(mr),
                                            t1, t2, t2_unbounded);

    size_t run_count = tl_memrun_ooo_run_count(mr);
    for (size_t i = 0; i < run_count; i++) {
        const tl_ooorun_t* run = tl_memrun_ooo_run_at(mr, i);
        total += tl__count_records_sorted_range(tl_ooorun_records(run),
                                                tl_ooorun_len(run),
                                                t1, t2, t2_unbounded);
    }

    return total;
}

/** Compute record bounds for a memrun. Returns false if empty. */
TL_INLINE bool tl__memrun_record_bounds(const tl_memrun_t* mr,
                                                tl_ts_t* out_min,
                                                tl_ts_t* out_max) {
    bool has = false;
    tl_ts_t min_ts = TL_TS_MAX;
    tl_ts_t max_ts = TL_TS_MIN;

    if (tl_memrun_run_len(mr) > 0) {
        const tl_record_t* run = tl_memrun_run_data(mr);
        min_ts = TL_MIN(min_ts, run[0].ts);
        max_ts = TL_MAX(max_ts, run[tl_memrun_run_len(mr) - 1].ts);
        has = true;
    }

    for (size_t i = 0; i < tl_memrun_ooo_run_count(mr); i++) {
        const tl_ooorun_t* run = tl_memrun_ooo_run_at(mr, i);
        if (tl_ooorun_len(run) == 0) {
            continue;
        }
        min_ts = TL_MIN(min_ts, tl_ooorun_min_ts(run));
        max_ts = TL_MAX(max_ts, tl_ooorun_max_ts(run));
        has = true;
    }

    if (!has) {
        return false;
    }

    *out_min = min_ts;
    *out_max = max_ts;
    return true;
}

/*---------------------------------------------------------------------------
 * Range-Intersected Visible Counting (for count API and tl_stats)
 *---------------------------------------------------------------------------*/

/**
 * Count visible records in segment within [t1, t2).
 * Uses triple-intersect (query x source x tombstone) for deductions.
 */
TL_INLINE uint64_t tl__visible_records_in_segment_range(
        const tl_segment_t* seg,
        const tl_interval_t* tombs,
        size_t tomb_count,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded) {
    if (!tl_segment_has_records(seg)) {
        return 0;
    }

    tl_ts_t src_start = tl_segment_record_min_ts(seg);
    tl_ts_t src_end = tl_segment_record_max_ts(seg);
    bool src_end_unbounded = (src_end == TL_TS_MAX);
    tl_ts_t src_end_exclusive = src_end_unbounded ? 0 : (src_end + 1);

    /* Intersect query range with source extent */
    tl_ts_t eff_lo = 0, eff_hi = 0;
    bool eff_hi_unbounded = false;
    if (!tl__range_overlap_half_open(t1, t2, t2_unbounded,
                                     src_start, src_end_exclusive, src_end_unbounded,
                                     &eff_lo, &eff_hi, &eff_hi_unbounded)) {
        return 0;
    }

    /* Segment fully inside the query range: use its cached total, touch no pages. */
    bool covers_all = (eff_lo <= src_start) &&
                      (eff_hi_unbounded || (!src_end_unbounded && eff_hi > src_end));
    uint64_t gross = covers_all ? seg->record_count
        : (eff_hi_unbounded
            ? tl_count_records_in_segment_since(seg, eff_lo)
            : tl_count_records_in_segment_range(seg, eff_lo, eff_hi));

    /* Only the deletes over the segment's part of the range (F-102). */
    tl_intervals_imm_t over = tl_tombstones_slice((tl_intervals_imm_t){tombs, tomb_count},
                                                  eff_lo, eff_hi, eff_hi_unbounded);
    tl_seq_t watermark = tl_segment_applied_seq(seg);
    TL_TEST_TOMB_VISITS(over.len);
    for (size_t i = 0; i < over.len; i++) {
        const tl_interval_t* f = &over.data[i];
        if (f->max_seq <= watermark) {
            continue;
        }

        /* Triple-intersect: effective range and tombstone */
        tl_ts_t ov_lo = 0, ov_hi = 0;
        bool ov_hi_unbounded = false;
        if (!tl__range_overlap_half_open(eff_lo, eff_hi, eff_hi_unbounded,
                                         f->start, f->end, f->end_unbounded,
                                         &ov_lo, &ov_hi, &ov_hi_unbounded)) {
            continue;
        }

        uint64_t dec = ov_hi_unbounded
            ? tl_count_records_in_segment_since(seg, ov_lo)
            : tl_count_records_in_segment_range(seg, ov_lo, ov_hi);
        TL_ASSERT(dec <= gross);
        gross = (dec <= gross) ? (gross - dec) : 0;
    }

    return gross;
}

/* Per-source watermarks (F-021): the in-order run uses the memrun watermark,
 * every OOO run its own (lower) applied_seq. Each sorted source is clipped to
 * its own extent first, so a source the query misses costs O(1) (F-172), and
 * deducts only the deletes over that extent (F-102). */
TL_INLINE uint64_t tl__visible_sorted_wm(
        const tl_record_t* data, size_t len, tl_seq_t watermark,
        const tl_interval_t* tombs, size_t tomb_count,
        tl_ts_t t1, tl_ts_t t2, bool t2_unbounded) {
    if (data == NULL || len == 0) {
        return 0;
    }
    tl_ts_t src_max = data[len - 1].ts;
    bool src_end_unbounded = (src_max == TL_TS_MAX);
    tl_ts_t eff_lo = 0, eff_hi = 0;
    bool eff_hi_unbounded = false;
    if (!tl__range_overlap_half_open(t1, t2, t2_unbounded,
                                     data[0].ts, src_end_unbounded ? 0 : src_max + 1,
                                     src_end_unbounded,
                                     &eff_lo, &eff_hi, &eff_hi_unbounded)) {
        return 0;
    }
    uint64_t gross = tl__count_records_sorted_range(data, len, eff_lo, eff_hi,
                                                    eff_hi_unbounded);
    tl_intervals_imm_t over = tl_tombstones_slice((tl_intervals_imm_t){tombs, tomb_count},
                                                  eff_lo, eff_hi, eff_hi_unbounded);
    TL_TEST_TOMB_VISITS(over.len);
    for (size_t i = 0; i < over.len; i++) {
        const tl_interval_t* f = &over.data[i];
        if (f->max_seq <= watermark) {
            continue;
        }
        tl_ts_t ov_lo = 0, ov_hi = 0;
        bool ov_hi_unbounded = false;
        if (!tl__range_overlap_half_open(eff_lo, eff_hi, eff_hi_unbounded,
                                         f->start, f->end, f->end_unbounded,
                                         &ov_lo, &ov_hi, &ov_hi_unbounded)) {
            continue;
        }
        uint64_t dec = tl__count_records_sorted_range(data, len, ov_lo, ov_hi,
                                                      ov_hi_unbounded);
        gross = (dec <= gross) ? (gross - dec) : 0;
    }
    return gross;
}

TL_INLINE uint64_t tl__visible_records_in_memrun_range(
        const tl_memrun_t* mr,
        const tl_interval_t* tombs,
        size_t tomb_count,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded) {
    uint64_t total = tl__visible_sorted_wm(tl_memrun_run_data(mr), tl_memrun_run_len(mr),
                                           tl_memrun_applied_seq(mr),
                                           tombs, tomb_count, t1, t2, t2_unbounded);
    size_t run_count = tl_memrun_ooo_run_count(mr);
    for (size_t i = 0; i < run_count; i++) {
        const tl_ooorun_t* run = tl_memrun_ooo_run_at(mr, i);
        total += tl__visible_sorted_wm(tl_ooorun_records(run), tl_ooorun_len(run),
                                       tl_ooorun_applied_seq(run),
                                       tombs, tomb_count, t1, t2, t2_unbounded);
    }
    return total;
}

/*---------------------------------------------------------------------------
 * Active Buffer Visible Counting (per-record watermarks)
 *
 * Active buffers (run, OOO head, OOO runs) have per-record watermarks
 * stored in seqs[]. Each record under a delete is checked against it.
 *
 * This is O(log R + k log R + D) per sorted source of R records, for the k
 * deletes over its records and the D records under them (cp7-c-4).
 *---------------------------------------------------------------------------*/

/**
 * Count visible records in a sorted (records, seqs) array within [t1, t2).
 *
 * Two binary searches per delete over the records find those under it;
 * only they are checked.
 *
 * @param data      Sorted record array
 * @param seqs      Per-record watermark array (parallel to data), or NULL
 *                  to use the source-level watermark for every record
 * @param watermark Source-level watermark; used only when seqs == NULL
 * @param len       Array length
 * @param t1        Range start (inclusive)
 * @param t2        Range end (exclusive); ignored if t2_unbounded
 * @param t2_unbounded True => [t1, +inf)
 * @param skyline   Tombstone skyline (immutable)
 * @return Count of visible records in range
 */
TL_INLINE uint64_t tl__count_visible_sorted_range(
        const tl_record_t* data,
        const tl_seq_t* seqs,
        tl_seq_t watermark,
        size_t len,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded,
        tl_intervals_imm_t skyline) {
    if (data == NULL || len == 0) {
        return 0;
    }

    size_t lo = tl_record_lower_bound(data, len, t1);
    size_t hi = t2_unbounded ? len : tl_record_lower_bound(data, len, t2);
    if (hi <= lo) {
        return 0;
    }

    /* No tombstones: all records visible */
    if (skyline.len == 0) {
        return (uint64_t)(hi - lo);
    }

    /* Only the records under a delete are checked (cp7-c-4). The deletes
     * over these records come from the slice (F-102); the skyline is
     * disjoint, so each record lies under one interval at most, and two
     * binary searches find the records under each. */
    tl_ts_t last = data[hi - 1].ts;
    tl_intervals_imm_t over = tl_tombstones_slice(skyline, data[lo].ts,
                                                  (last == TL_TS_MAX) ? 0 : last + 1,
                                                  last == TL_TS_MAX);
    TL_TEST_TOMB_VISITS(over.len);
    uint64_t visible = (uint64_t)(hi - lo);
    for (size_t k = 0; k < over.len; k++) {
        const tl_interval_t* f = &over.data[k];
        size_t a = TL_MAX(lo, tl_record_lower_bound(data, len, f->start));
        size_t b = f->end_unbounded ? hi : TL_MIN(hi, tl_record_lower_bound(data, len, f->end));
        TL_TEST_RECORD_CHECKS(b > a ? b - a : 0);
        for (size_t i = a; i < b; i++) {
            if (f->max_seq > ((seqs != NULL) ? seqs[i] : watermark)) {
                visible--;
            }
        }
    }
    return visible;
}

/**
 * Count visible records in active buffers (memview) within [t1, t2).
 *
 * Iterates active_run, active_ooo_head, and active_ooo_runs, checking each
 * record's individual watermark (seqs[i]) against the tombstone skyline.
 *
 * Precondition: active_ooo_head must be sorted (asserted).
 *
 * @param mv          Memview (immutable snapshot of memtable)
 * @param skyline     Tombstone skyline covering the query range
 * @param t1          Range start (inclusive)
 * @param t2          Range end (exclusive); ignored if t2_unbounded
 * @param t2_unbounded True => [t1, +inf)
 * @return Count of visible active records in range
 */
TL_INLINE uint64_t tl__count_active_visible_range(
        const tl_memview_t* mv,
        tl_intervals_imm_t skyline,
        tl_ts_t t1,
        tl_ts_t t2,
        bool t2_unbounded) {
    uint64_t total = 0;

    /* Active run */
    total += tl__count_visible_sorted_range(
        tl_memview_run_data(mv),
        tl_memview_run_seqs(mv),
        0,
        tl_memview_run_len(mv),
        t1, t2, t2_unbounded,
        skyline);

    /* Active OOO head (must be sorted for the binary searches) */
    TL_ASSERT(mv->active_ooo_head_sorted ||
              tl_memview_ooo_head_len(mv) == 0);
    total += tl__count_visible_sorted_range(
        tl_memview_ooo_head_data(mv),
        tl_memview_ooo_head_seqs(mv),
        0,
        tl_memview_ooo_head_len(mv),
        t1, t2, t2_unbounded,
        skyline);

    /* Active OOO runs (each run is individually sorted). OOO runs have
     * a run-level watermark instead of per-record seqs. */
    const tl_ooorunset_t* runset = tl_memview_ooo_runs(mv);
    if (runset != NULL) {
        for (size_t i = 0; i < tl_ooorunset_count(runset); i++) {
            const tl_ooorun_t* run = tl_ooorunset_run_at(runset, i);
            total += tl__count_visible_sorted_range(
                tl_ooorun_records(run),
                NULL,
                tl_ooorun_applied_seq(run),
                tl_ooorun_len(run),
                t1, t2, t2_unbounded,
                skyline);
        }
    }

    return total;
}

#endif /* TL_COUNT_H */
