#ifndef TL_TOMBSTONE_UTILS_H
#define TL_TOMBSTONE_UTILS_H

#include "tl_intervals.h"
#include "tl_atomic.h"

#ifdef TL_TEST_HOOKS
/* Tests count the tombstone intervals a read walks one by one (F-102): while
 * tl_test_tomb_visits_on is set, TL_TEST_TOMB_VISITS(n) adds n to
 * tl_test_tomb_visits. Binary searches count nothing. Unset, it costs one
 * relaxed load. Defined in tl_snapshot.c. */
extern tl_atomic_u32 tl_test_tomb_visits_on;
extern tl_atomic_u64 tl_test_tomb_visits;
#define TL_TEST_TOMB_VISITS(n)                                                      \
    do {                                                                            \
        if (tl_atomic_load_relaxed_u32(&tl_test_tomb_visits_on)) {                  \
            tl_atomic_fetch_add_u64(&tl_test_tomb_visits, (uint64_t)(n), TL_MO_RELAXED); \
        }                                                                           \
    } while (0)
/* And the records a count of a memtable run checks against a delete one by
 * one (cp7-c-4), in tl_test_record_checks under the same switch. */
extern tl_atomic_u64 tl_test_record_checks;
#define TL_TEST_RECORD_CHECKS(n)                                                    \
    do {                                                                            \
        if (tl_atomic_load_relaxed_u32(&tl_test_tomb_visits_on)) {                  \
            tl_atomic_fetch_add_u64(&tl_test_record_checks, (uint64_t)(n), TL_MO_RELAXED); \
        }                                                                           \
    } while (0)
#else
#define TL_TEST_TOMB_VISITS(n) ((void)0)
#define TL_TEST_RECORD_CHECKS(n) ((void)0)
#endif

/*
 * The intervals of the canonical set tombs that overlap [t1, t2), or
 * [t1, +inf) when t2_unbounded: one slice, found by two binary searches
 * (F-102). In a sorted, disjoint set the ends are sorted too, so the intervals
 * that end past t1 are a suffix and those that start before t2 a prefix.
 */
static inline tl_intervals_imm_t
tl_tombstones_slice(tl_intervals_imm_t tombs, tl_ts_t t1, tl_ts_t t2,
                    bool t2_unbounded) {
    size_t lo = 0;
    size_t hi = tombs.len;
    while (lo < hi) {   /* the first interval that ends past t1 */
        size_t mid = lo + (hi - lo) / 2;
        if (!tombs.data[mid].end_unbounded && tombs.data[mid].end <= t1) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    size_t first = lo;
    hi = tombs.len;
    while (!t2_unbounded && lo < hi) {   /* the first that starts at or past t2 */
        size_t mid = lo + (hi - lo) / 2;
        if (tombs.data[mid].start < t2) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    tl_intervals_imm_t slice = {NULL, 0};
    if (hi > first) {
        slice.data = tombs.data + first;
        slice.len = hi - first;
    }
    return slice;
}

/* acc becomes the union of a and b, which may view acc itself. On error acc
 * is unchanged. */
static inline tl_status_t
tl_tombstones_union_into(tl_intervals_t* acc, tl_intervals_imm_t a,
                         tl_intervals_imm_t b) {
    tl_intervals_t merged;
    tl_intervals_init(&merged, acc->alloc);
    TL_TEST_TOMB_VISITS(a.len + b.len);   /* the union walks both */
    tl_status_t st = tl_intervals_union_imm(&merged, a, b);
    if (st != TL_OK) {
        tl_intervals_destroy(&merged);
        return st;
    }
    tl_intervals_destroy(acc);
    *acc = merged;
    return TL_OK;
}

/*
 * Fold one source's slice s into the view *v of the tombstones a read
 * collects (F-102): the first non-empty slice is borrowed, not copied, so it
 * must outlive *v; a later one is unioned with *v into acc, which *v then
 * views. acc starts empty and the caller destroys it.
 */
static inline tl_status_t
tl_tombstones_view_add(tl_intervals_t* acc, tl_intervals_imm_t* v,
                       tl_intervals_imm_t s) {
    if (s.len == 0) {
        return TL_OK;
    }
    if (v->len == 0) {
        *v = s;
        return TL_OK;
    }
    tl_status_t st = tl_tombstones_union_into(acc, *v, s);
    if (st == TL_OK) {
        *v = tl_intervals_as_imm(acc);
    }
    return st;
}

/*
 * Add the intervals of tombs that overlap [t1, t2) or [t1, +inf) to accum,
 * which owns its copy, preserving per-interval max_seq.
 */
static inline tl_status_t
tl_tombstones_add_intervals(tl_intervals_t* accum,
                            tl_intervals_imm_t tombs,
                            tl_ts_t t1, tl_ts_t t2,
                            bool t2_unbounded) {
    tl_intervals_imm_t slice = tl_tombstones_slice(tombs, t1, t2, t2_unbounded);
    if (slice.len == 0) {
        return TL_OK;
    }
    return tl_tombstones_union_into(accum, tl_intervals_as_imm(accum), slice);
}

#endif /* TL_TOMBSTONE_UTILS_H */
