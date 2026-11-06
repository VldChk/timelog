#ifndef TL_TOMBSTONE_UTILS_H
#define TL_TOMBSTONE_UTILS_H

#include "tl_intervals.h"
#include "tl_range.h"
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
#else
#define TL_TEST_TOMB_VISITS(n) ((void)0)
#endif

/*
 * Shared tombstone collection helper.
 *
 * Adds tombstone intervals that overlap the query range [t1, t2)
 * into the accumulator, preserving per-interval max_seq.
 */
static inline tl_status_t
tl_tombstones_add_intervals(tl_intervals_t* accum,
                            tl_intervals_imm_t tombs,
                            tl_ts_t t1, tl_ts_t t2,
                            bool t2_unbounded) {
    if (tombs.len == 0) {
        return TL_OK;
    }

    size_t first = tombs.len;
    size_t last = tombs.len;
    for (size_t i = 0; i < tombs.len; i++) {
        TL_TEST_TOMB_VISITS(1);
        const tl_interval_t* interval = &tombs.data[i];

        /* Skip if interval doesn't overlap query range */
        tl_ts_t int_max = interval->end_unbounded ? TL_TS_MAX : interval->end - 1;
        if (!tl_range_overlaps(interval->start, int_max,
                               t1, t2, t2_unbounded)) {
            if (!t2_unbounded && interval->start >= t2) {
                break;
            }
            continue;
        }

        if (first == tombs.len) {
            first = i;
        }
        last = i;
    }

    if (first == tombs.len) {
        return TL_OK;
    }

    tl_intervals_imm_t filtered = {
        .data = &tombs.data[first],
        .len = (last - first) + 1
    };

    tl_intervals_t merged;
    tl_intervals_init(&merged, accum->alloc);
    TL_TEST_TOMB_VISITS(accum->len + filtered.len);   /* the union walks both */
    tl_status_t st = tl_intervals_union_imm(&merged, tl_intervals_as_imm(accum), filtered);
    if (st != TL_OK) {
        tl_intervals_destroy(&merged);
        return st;
    }

    tl_intervals_destroy(accum);
    *accum = merged;
    return TL_OK;
}

#endif /* TL_TOMBSTONE_UTILS_H */
