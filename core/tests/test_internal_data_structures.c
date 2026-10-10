/*===========================================================================
 * test_internal_data_structures.c - Internal Data Structure Tests
 *
 * Tests for fundamental data structures:
 * - Record Vector (recvec): Dynamic array of (ts, handle) pairs
 * - Intervals: Tombstone interval set with coalescing
 * - Heap: Min-heap for k-way merge iteration
 *
 * These tests validate the building blocks used by storage,
 * query, and maintenance subsystems.
 *
 * Test names are prefixed with "ds_" to keep their symbols unique.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"
#include "internal/tl_alloc.h"
#include "internal/tl_recvec.h"
#include "internal/tl_intervals.h"
#include "internal/tl_heap.h"
#include "internal/tl_math.h"

#include <string.h>

static tl_status_t intervals_insert_seq(tl_intervals_t* iv,
                                        tl_ts_t t1,
                                        tl_ts_t t2,
                                        tl_seq_t seq) {
    return tl_intervals_insert(iv, t1, t2, seq);
}

static tl_status_t intervals_insert_unbounded_seq(tl_intervals_t* iv,
                                                  tl_ts_t t1,
                                                  tl_seq_t seq) {
    return tl_intervals_insert_unbounded(iv, t1, seq);
}

static tl_status_t test_intervals_insert(tl_intervals_t* iv,
                                          tl_ts_t t1,
                                          tl_ts_t t2) {
    return tl_intervals_insert(iv, t1, t2, 1);
}

static tl_status_t test_intervals_insert_unbounded(tl_intervals_t* iv,
                                                    tl_ts_t t1) {
    return tl_intervals_insert_unbounded(iv, t1, 1);
}

#define tl_intervals_insert test_intervals_insert
#define tl_intervals_insert_unbounded test_intervals_insert_unbounded

/* The mutable contains/union wrappers were removed as dead production code;
 * exercise the live imm primitives through equivalent shims. */
static bool test_intervals_contains(const tl_intervals_t* iv, tl_ts_t ts) {
    return tl_intervals_imm_max_seq(tl_intervals_as_imm(iv), ts) > 0;
}

static tl_status_t test_intervals_union(tl_intervals_t* out,
                                        const tl_intervals_t* a,
                                        const tl_intervals_t* b) {
    return tl_intervals_union_imm(out, tl_intervals_as_imm(a),
                                  tl_intervals_as_imm(b));
}

#define tl_intervals_contains test_intervals_contains
#define tl_intervals_union test_intervals_union

static bool tl_intervals_cursor_is_deleted(tl_intervals_cursor_t* cur, tl_ts_t ts) {
    return tl_intervals_cursor_max_seq(cur, ts) > 0;
}

/*===========================================================================
 * Record Vector Tests
 *===========================================================================*/

TEST_DECLARE(ds_recvec_init_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    TEST_ASSERT_EQ(0, tl_recvec_len(&rv));
    TEST_ASSERT(tl_recvec_is_empty(&rv));
    TEST_ASSERT_NULL(tl_recvec_data(&rv));

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_push_single) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    tl_status_t s = tl_recvec_push(&rv, 100, 0xDEADBEEF);
    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_EQ(1, tl_recvec_len(&rv));

    const tl_record_t* r = tl_recvec_get(&rv, 0);
    TEST_ASSERT_EQ(100, r->ts);
    TEST_ASSERT_EQ(0xDEADBEEF, r->handle);

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_push_growth) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    /* Push enough to trigger growth */
    for (size_t i = 0; i < 1000; i++) {
        tl_status_t s = tl_recvec_push(&rv, (tl_ts_t)i, i);
        TEST_ASSERT_STATUS(TL_OK, s);
    }
    TEST_ASSERT_EQ(1000, tl_recvec_len(&rv));

    /* Verify data */
    for (size_t i = 0; i < 1000; i++) {
        const tl_record_t* r = tl_recvec_get(&rv, i);
        TEST_ASSERT_EQ((tl_ts_t)i, r->ts);
    }

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Math Helper Tests
 *===========================================================================*/

TEST_DECLARE(ds_math_overflow_i64) {
    int64_t out = 0;

    /* Addition */
    TEST_ASSERT(!tl_add_overflow_i64(10, -3, &out));
    TEST_ASSERT_EQ(7, out);
    TEST_ASSERT(tl_add_overflow_i64(INT64_MAX, 1, &out));
    TEST_ASSERT(tl_add_overflow_i64(INT64_MIN, -1, &out));

    /* Subtraction */
    TEST_ASSERT(!tl_sub_overflow_i64(5, 7, &out));
    TEST_ASSERT_EQ(-2, out);
    TEST_ASSERT(tl_sub_overflow_i64(INT64_MIN, 1, &out));
    TEST_ASSERT(tl_sub_overflow_i64(INT64_MAX, -1, &out));

    /* Multiplication */
    TEST_ASSERT(!tl_mul_overflow_i64(6, -7, &out));
    TEST_ASSERT_EQ(-42, out);
    TEST_ASSERT(tl_mul_overflow_i64(INT64_MAX, 2, &out));
    TEST_ASSERT(tl_mul_overflow_i64(INT64_MIN, -1, &out));
    TEST_ASSERT(!tl_mul_overflow_i64(0, INT64_MIN, &out));
    TEST_ASSERT_EQ(0, out);
}

TEST_DECLARE(ds_recvec_clear_and_reuse) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    for (size_t i = 0; i < 100; i++) {
        tl_recvec_push(&rv, (tl_ts_t)i, 0);
    }
    TEST_ASSERT_EQ(100, tl_recvec_len(&rv));

    tl_recvec_clear(&rv);
    TEST_ASSERT_EQ(0, tl_recvec_len(&rv));
    TEST_ASSERT(rv.cap >= 100); /* Capacity preserved */

    /* Reuse */
    tl_recvec_push(&rv, 999, 0);
    TEST_ASSERT_EQ(1, tl_recvec_len(&rv));

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_take_ownership) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    tl_recvec_push(&rv, 100, 42);
    tl_recvec_push(&rv, 200, 43);

    size_t len;
    tl_record_t* arr = tl_recvec_take(&rv, &len);

    TEST_ASSERT_NOT_NULL(arr);
    TEST_ASSERT_EQ(2, len);
    TEST_ASSERT_EQ(100, arr[0].ts);
    TEST_ASSERT_EQ(200, arr[1].ts);

    /* Vector is now empty */
    TEST_ASSERT_EQ(0, tl_recvec_len(&rv));
    TEST_ASSERT_NULL(tl_recvec_data(&rv));

    /* Caller must free */
    tl__free(&alloc, arr);
    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_take_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    size_t len;
    tl_record_t* arr = tl_recvec_take(&rv, &len);

    TEST_ASSERT_NULL(arr);
    TEST_ASSERT_EQ(0, len);

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_reserve_zero) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    /* reserve(0) should be no-op */
    TEST_ASSERT_STATUS(TL_OK, tl_recvec_reserve(&rv, 0));
    TEST_ASSERT_EQ(0, rv.cap);
    TEST_ASSERT_NULL(rv.data);

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_push_n_zero) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    /* push_n with n=0 should be no-op */
    TEST_ASSERT_STATUS(TL_OK, tl_recvec_push_n(&rv, NULL, 0));
    TEST_ASSERT_EQ(0, tl_recvec_len(&rv));

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_destroy_idempotent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    tl_recvec_push(&rv, 100, 0);
    tl_recvec_destroy(&rv);

    /* Second destroy should be safe */
    tl_recvec_destroy(&rv);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_recvec_sort_with_seqs_tie_breaker) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_recvec_t rv;
    tl_recvec_init(&rv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_recvec_push(&rv, 100, 7));
    TEST_ASSERT_STATUS(TL_OK, tl_recvec_push(&rv, 100, 7));
    TEST_ASSERT_STATUS(TL_OK, tl_recvec_push(&rv, 100, 7));

    tl_seq_t seqs[3] = {9, 1, 5};
    TEST_ASSERT_STATUS(TL_OK, tl_recvec_sort_with_seqs(&rv, seqs));

    TEST_ASSERT_EQ(1, seqs[0]);
    TEST_ASSERT_EQ(5, seqs[1]);
    TEST_ASSERT_EQ(9, seqs[2]);

    tl_recvec_destroy(&rv);
    tl__alloc_destroy(&alloc);
}

typedef struct { tl_record_t rec; tl_seq_t seq; } ds_recseq_t;

static int ds_recseq_cmp(const void* a, const void* b) {
    const ds_recseq_t* x = a;
    const ds_recseq_t* y = b;
    if (x->rec.ts != y->rec.ts) return x->rec.ts < y->rec.ts ? -1 : 1;
    if (x->rec.handle != y->rec.handle) return x->rec.handle < y->rec.handle ? -1 : 1;
    return (x->seq > y->seq) - (x->seq < y->seq);
}

/* F-166: (ts, handle, seq) order with each seq kept on its record, for every size and input shape. */
TEST_DECLARE(ds_recvec_sort_with_seqs_shapes) {
    static const size_t sizes[] = {0, 1, 2, 1023, 1024, 1025, 4097, 100000};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    uint64_t x = 88172645463325252ull;
    for (size_t si = 0; si < sizeof sizes / sizeof sizes[0]; si++) {
        size_t n = sizes[si];
        for (int shape = 0; shape < 7; shape++) {
            tl_recvec_t rv;
            tl_recvec_init(&rv, &alloc);
            tl_seq_t* seqs = malloc((n + 1) * sizeof *seqs);
            ds_recseq_t* want = malloc((n + 1) * sizeof *want);
            TEST_ASSERT(seqs != NULL && want != NULL);
            for (size_t i = 0; i < n; i++) {
                x ^= x << 13; x ^= x >> 7; x ^= x << 17;
                tl_ts_t ts = shape == 0 ? (tl_ts_t)(x % (n + 1))                  /* random */
                           : shape == 1 ? (tl_ts_t)i                              /* sorted */
                           : shape == 2 ? (tl_ts_t)(n - i)                        /* reverse */
                           : shape == 3 ? 42                                      /* all equal */
                           : shape == 4 ? (tl_ts_t)(x % 4)                        /* few distinct */
                           : shape == 5 ? (tl_ts_t)(i < n / 2 ? i : n - i)        /* organ pipe */
                           : (tl_ts_t)(i % 64);                                   /* sawtooth */
                tl_handle_t h = (tl_handle_t)((x >> 32) % 3);   /* equal (ts, handle) pairs: seq decides */
                seqs[i] = (tl_seq_t)((i * 7919u) % 1000003u);   /* unique: 1000003 is prime */
                want[i] = (ds_recseq_t){{ts, h}, seqs[i]};
                TEST_ASSERT_STATUS(TL_OK, tl_recvec_push(&rv, ts, h));
            }
            qsort(want, n, sizeof *want, ds_recseq_cmp);
            TEST_ASSERT_STATUS(TL_OK, tl_recvec_sort_with_seqs(&rv, seqs));
            for (size_t i = 0; i < n; i++) {
                const tl_record_t* r = tl_recvec_get(&rv, i);
                TEST_ASSERT(r->ts == want[i].rec.ts && r->handle == want[i].rec.handle && seqs[i] == want[i].seq);
            }
            free(seqs);
            free(want);
            tl_recvec_destroy(&rv);
        }
    }
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Interval Set Tests
 *===========================================================================*/

TEST_DECLARE(ds_intervals_init_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_EQ(0, tl_intervals_len(&iv));
    TEST_ASSERT(tl_intervals_is_empty(&iv));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_insert_single) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    tl_status_t s = tl_intervals_insert(&iv, 10, 20);
    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));

    const tl_interval_t* i = tl_intervals_get(&iv, 0);
    TEST_ASSERT_EQ(10, i->start);
    TEST_ASSERT_EQ(20, i->end);
    TEST_ASSERT(!i->end_unbounded);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_insert_empty_is_noop) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* t1 == t2 is a no-op (empty half-open interval) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 10));
    TEST_ASSERT_EQ(0, tl_intervals_len(&iv)); /* Nothing stored */

    /* t1 > t2 is invalid */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_intervals_insert(&iv, 20, 10));
    TEST_ASSERT_EQ(0, tl_intervals_len(&iv));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_coalesce_overlapping) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert [10, 30), then [20, 40) => should coalesce to [10, 40) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 20, 40));

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(10, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(40, tl_intervals_get(&iv, 0)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_coalesce_adjacent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* [10, 20) and [20, 30) are adjacent => [10, 30) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 20, 30));

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(10, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(30, tl_intervals_get(&iv, 0)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_piecewise_max_overlap) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, 0, 100, 5));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, 50, 200, 10));

    TEST_ASSERT_EQ(2, iv.len);
    TEST_ASSERT_EQ(0, iv.data[0].start);
    TEST_ASSERT_EQ(50, iv.data[0].end);
    TEST_ASSERT_EQ(5, iv.data[0].max_seq);

    TEST_ASSERT_EQ(50, iv.data[1].start);
    TEST_ASSERT_EQ(200, iv.data[1].end);
    TEST_ASSERT_EQ(10, iv.data[1].max_seq);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_max_seq_cursor_mixed) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, 0, 100, 5));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, 20, 40, 8));

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tl_intervals_as_imm(&iv));

    TEST_ASSERT_EQ(5, tl_intervals_cursor_max_seq(&cur, 10));
    TEST_ASSERT_EQ(8, tl_intervals_cursor_max_seq(&cur, 30));
    TEST_ASSERT_EQ(5, tl_intervals_cursor_max_seq(&cur, 50));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_no_coalesce_gap) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* [10, 20) and [30, 40) have gap => remain separate */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));

    TEST_ASSERT_EQ(2, tl_intervals_len(&iv));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_coalesce_multi) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Three intervals, then one that spans all */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 50, 60));
    TEST_ASSERT_EQ(3, tl_intervals_len(&iv));

    /* Insert [15, 55) => merges all three into [10, 60) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 15, 55));
    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(10, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(60, tl_intervals_get(&iv, 0)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_contains_basic) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));

    /* In first interval */
    TEST_ASSERT(tl_intervals_contains(&iv, 10));
    TEST_ASSERT(tl_intervals_contains(&iv, 15));
    TEST_ASSERT(!tl_intervals_contains(&iv, 20)); /* Exclusive end */

    /* In gap */
    TEST_ASSERT(!tl_intervals_contains(&iv, 25));

    /* In second interval */
    TEST_ASSERT(tl_intervals_contains(&iv, 30));
    TEST_ASSERT(tl_intervals_contains(&iv, 39));
    TEST_ASSERT(!tl_intervals_contains(&iv, 40));

    /* Outside all */
    TEST_ASSERT(!tl_intervals_contains(&iv, 5));
    TEST_ASSERT(!tl_intervals_contains(&iv, 100));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&iv, 50, 2));

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT(tl_intervals_get(&iv, 0)->end_unbounded);
    TEST_ASSERT_EQ(2, tl_intervals_get(&iv, 0)->max_seq);

    TEST_ASSERT(!tl_intervals_contains(&iv, 49));
    TEST_ASSERT(tl_intervals_contains(&iv, 50));
    TEST_ASSERT(tl_intervals_contains(&iv, TL_TS_MAX));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_basic) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&a, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&b, 20, 40));

    tl_status_t s = tl_intervals_union(&out, &a, &b);
    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_EQ(1, tl_intervals_len(&out));
    TEST_ASSERT_EQ(10, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT_EQ(40, tl_intervals_get(&out, 0)->end);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_max_seq) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&a, 0, 50, 3));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&b, 25, 75, 7));

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_union(&out, &a, &b));
    TEST_ASSERT_EQ(2, tl_intervals_len(&out));
    TEST_ASSERT_EQ(0, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT_EQ(25, tl_intervals_get(&out, 0)->end);
    TEST_ASSERT_EQ(3, tl_intervals_get(&out, 0)->max_seq);
    TEST_ASSERT_EQ(25, tl_intervals_get(&out, 1)->start);
    TEST_ASSERT_EQ(75, tl_intervals_get(&out, 1)->end);
    TEST_ASSERT_EQ(7, tl_intervals_get(&out, 1)->max_seq);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_ts_max_unbounded_start) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&a, TL_TS_MAX, 5));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_union(&out, &a, &b));

    TEST_ASSERT_EQ(1, tl_intervals_len(&out));
    TEST_ASSERT_EQ(TL_TS_MAX, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT(tl_intervals_get(&out, 0)->end_unbounded);
    TEST_ASSERT_EQ(5, tl_intervals_get(&out, 0)->max_seq);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_bounded_at_ts_max_preserved) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&a, TL_TS_MAX - 2, TL_TS_MAX, 7));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&b, TL_TS_MAX, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_union(&out, &a, &b));

    TEST_ASSERT_EQ(2, tl_intervals_len(&out));
    TEST_ASSERT_EQ(TL_TS_MAX - 2, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT_EQ(TL_TS_MAX, tl_intervals_get(&out, 0)->end);
    TEST_ASSERT(!tl_intervals_get(&out, 0)->end_unbounded);
    TEST_ASSERT_EQ(7, tl_intervals_get(&out, 0)->max_seq);
    TEST_ASSERT_EQ(TL_TS_MAX, tl_intervals_get(&out, 1)->start);
    TEST_ASSERT(tl_intervals_get(&out, 1)->end_unbounded);
    TEST_ASSERT_EQ(3, tl_intervals_get(&out, 1)->max_seq);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_ts_max_seq_piecewise) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&a, TL_TS_MAX - 2, TL_TS_MAX, 2));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&b, TL_TS_MAX - 1, 9));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_union(&out, &a, &b));

    TEST_ASSERT_EQ(2, tl_intervals_len(&out));
    TEST_ASSERT_EQ(TL_TS_MAX - 2, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT_EQ(TL_TS_MAX - 1, tl_intervals_get(&out, 0)->end);
    TEST_ASSERT(!tl_intervals_get(&out, 0)->end_unbounded);
    TEST_ASSERT_EQ(2, tl_intervals_get(&out, 0)->max_seq);
    TEST_ASSERT_EQ(TL_TS_MAX - 1, tl_intervals_get(&out, 1)->start);
    TEST_ASSERT(tl_intervals_get(&out, 1)->end_unbounded);
    TEST_ASSERT_EQ(9, tl_intervals_get(&out, 1)->max_seq);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_clip) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 0, 100));
    tl_intervals_clip(&iv, 25, 75);

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(25, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(75, tl_intervals_get(&iv, 0)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_clip_removes_outside) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 50, 60));

    /* Clip to [25, 55) => removes [10,20), keeps [30,40), clips [50,60) to [50,55) */
    tl_intervals_clip(&iv, 25, 55);

    TEST_ASSERT_EQ(2, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(30, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(40, tl_intervals_get(&iv, 0)->end);
    TEST_ASSERT_EQ(50, tl_intervals_get(&iv, 1)->start);
    TEST_ASSERT_EQ(55, tl_intervals_get(&iv, 1)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

/*---------------------------------------------------------------------------
 * clip_lower tests
 *---------------------------------------------------------------------------*/

TEST_DECLARE(ds_intervals_clip_lower_removes_before) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert [10, 20), [30, 40), [50, 60) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 50, 60));
    TEST_ASSERT_EQ(3, tl_intervals_len(&iv));

    /* clip_lower(35) removes [10,20), truncates [30,40) to [35,40), keeps [50,60) */
    tl_intervals_clip_lower(&iv, 35);

    TEST_ASSERT_EQ(2, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(35, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(40, tl_intervals_get(&iv, 0)->end);
    TEST_ASSERT_EQ(50, tl_intervals_get(&iv, 1)->start);
    TEST_ASSERT_EQ(60, tl_intervals_get(&iv, 1)->end);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_clip_lower_truncates_overlapping) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert [10, 50) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 50));

    /* clip_lower(25) truncates to [25, 50) */
    tl_intervals_clip_lower(&iv, 25);

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(25, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(50, tl_intervals_get(&iv, 0)->end);
    TEST_ASSERT(!tl_intervals_get(&iv, 0)->end_unbounded);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_clip_lower_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert bounded [10, 30) and unbounded [50, +inf) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 50));
    TEST_ASSERT_EQ(2, tl_intervals_len(&iv));

    /* clip_lower(40) removes [10,30), truncates unbounded to [50,+inf) unchanged */
    tl_intervals_clip_lower(&iv, 40);

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(50, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT(tl_intervals_get(&iv, 0)->end_unbounded);

    /* Now test with clip_lower inside unbounded range */
    tl_intervals_clip_lower(&iv, 75);

    /* Unbounded [50, +inf) truncated to [75, +inf) */
    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(75, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT(tl_intervals_get(&iv, 0)->end_unbounded);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_unbounded_merge_with_bounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert bounded [10, 30), then overlapping unbounded [20, +inf) */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 20));

    /* Should merge to [10, +inf) */
    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(10, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT(tl_intervals_get(&iv, 0)->end_unbounded);

    /* Verify containment */
    TEST_ASSERT(!tl_intervals_contains(&iv, 9));
    TEST_ASSERT(tl_intervals_contains(&iv, 10));
    TEST_ASSERT(tl_intervals_contains(&iv, TL_TS_MAX));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_unbounded_absorbs_successors) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    /* Insert multiple bounded intervals */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 50, 60));
    TEST_ASSERT_EQ(3, tl_intervals_len(&iv));

    /* Insert unbounded that overlaps first - should absorb all */
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 15));

    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(10, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT(tl_intervals_get(&iv, 0)->end_unbounded);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_union_with_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_intervals_t a, b, out;
    tl_intervals_init(&a, &alloc);
    tl_intervals_init(&b, &alloc);
    tl_intervals_init(&out, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&a, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&b, 20));

    tl_status_t s = tl_intervals_union(&out, &a, &b);
    TEST_ASSERT_STATUS(TL_OK, s);
    TEST_ASSERT_EQ(1, tl_intervals_len(&out));
    TEST_ASSERT_EQ(10, tl_intervals_get(&out, 0)->start);
    TEST_ASSERT(tl_intervals_get(&out, 0)->end_unbounded);

    tl_intervals_destroy(&out);
    tl_intervals_destroy(&b);
    tl_intervals_destroy(&a);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_clip_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 50));
    tl_intervals_clip(&iv, 25, 75);

    /* Unbounded [50, +inf) clipped to [25, 75) => [50, 75) bounded */
    TEST_ASSERT_EQ(1, tl_intervals_len(&iv));
    TEST_ASSERT_EQ(50, tl_intervals_get(&iv, 0)->start);
    TEST_ASSERT_EQ(75, tl_intervals_get(&iv, 0)->end);
    TEST_ASSERT(!tl_intervals_get(&iv, 0)->end_unbounded);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_cursor_basic) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tl_intervals_as_imm(&iv));

    /* Before first interval */
    TEST_ASSERT(!tl_intervals_cursor_is_deleted(&cur, 5));
    /* In first interval */
    TEST_ASSERT(tl_intervals_cursor_is_deleted(&cur, 10));
    TEST_ASSERT(tl_intervals_cursor_is_deleted(&cur, 15));
    /* Between intervals */
    TEST_ASSERT(!tl_intervals_cursor_is_deleted(&cur, 25));
    /* In second interval */
    TEST_ASSERT(tl_intervals_cursor_is_deleted(&cur, 35));
    /* After all */
    TEST_ASSERT(!tl_intervals_cursor_is_deleted(&cur, 50));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_cursor_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 50));

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tl_intervals_as_imm(&iv));

    TEST_ASSERT(!tl_intervals_cursor_is_deleted(&cur, 49));
    TEST_ASSERT(tl_intervals_cursor_is_deleted(&cur, 50));
    TEST_ASSERT(tl_intervals_cursor_is_deleted(&cur, TL_TS_MAX));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_cursor_skip_to) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 30));

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tl_intervals_as_imm(&iv));

    tl_ts_t out;

    /* Not covered - returns ts unchanged */
    TEST_ASSERT(tl_intervals_cursor_skip_to(&cur, 5, &out));
    TEST_ASSERT_EQ(5, out);

    /* Covered - returns end of interval */
    TEST_ASSERT(tl_intervals_cursor_skip_to(&cur, 15, &out));
    TEST_ASSERT_EQ(30, out);

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_cursor_skip_to_unbounded) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert_unbounded(&iv, 50));

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tl_intervals_as_imm(&iv));

    tl_ts_t out;

    /* Not covered */
    TEST_ASSERT(tl_intervals_cursor_skip_to(&cur, 40, &out));
    TEST_ASSERT_EQ(40, out);

    /* Covered by unbounded - returns false (no more uncovered timestamps) */
    TEST_ASSERT(!tl_intervals_cursor_skip_to(&cur, 60, &out));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_destroy_idempotent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    tl_intervals_destroy(&iv);

    /* Second destroy should be safe */
    tl_intervals_destroy(&iv);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_intervals_validate_correct) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);

    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 10, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_intervals_insert(&iv, 30, 40));

    TEST_ASSERT(tl_intervals_validate(&iv));

    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Min-Heap Tests
 *===========================================================================*/

TEST_DECLARE(ds_heap_init_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    TEST_ASSERT_EQ(0, h.len);
    TEST_ASSERT(tl_heap_is_empty(&h));
    TEST_ASSERT_NULL(tl_heap_peek(&h));

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_push_pop_single) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    tl_heap_entry_t e = { .ts = 100, .tie_break_key = 0, .handle = 42, .iter = NULL };
    TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e));
    TEST_ASSERT_EQ(1, h.len);

    const tl_heap_entry_t* top = tl_heap_peek(&h);
    TEST_ASSERT_NOT_NULL(top);
    TEST_ASSERT_EQ(100, top->ts);

    tl_heap_entry_t out;
    TEST_ASSERT_STATUS(TL_OK, tl_heap_pop(&h, &out));
    TEST_ASSERT_EQ(100, out.ts);
    TEST_ASSERT_EQ(42, out.handle);
    TEST_ASSERT(tl_heap_is_empty(&h));

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_pop_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    tl_heap_entry_t out;
    TEST_ASSERT_STATUS(TL_EOF, tl_heap_pop(&h, &out));

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_ordering) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    /* Push in reverse order */
    tl_heap_entry_t e;
    e.iter = NULL;
    e.tie_break_key = 0;
    for (tl_ts_t ts = 50; ts >= 10; ts -= 10) {
        e.ts = ts;
        e.handle = (tl_handle_t)ts;
        TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e));
    }
    TEST_ASSERT_EQ(5, h.len);

    /* Pop should be in order */
    tl_heap_entry_t out;
    for (tl_ts_t expected = 10; expected <= 50; expected += 10) {
        TEST_ASSERT_STATUS(TL_OK, tl_heap_pop(&h, &out));
        TEST_ASSERT_EQ(expected, out.ts);
    }
    TEST_ASSERT(tl_heap_is_empty(&h));

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_tie_break_by_component) {
    /*
     * NOTE: This test verifies a DOCUMENTED INVARIANT, not an implementation
     * detail. The K-way merge relies on deterministic tie-breaking by
     * tie_break_key to ensure stable, reproducible iteration order when
     * multiple components have records at the same timestamp.
     *
     * If tie-breaking order changes, update both the implementation AND
     * this test intentionally - don't just remove the test.
     */
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    /* Same ts, different tie_break_key */
    tl_heap_entry_t e1 = { .ts = 100, .tie_break_key = 5, .handle = 1, .iter = NULL };
    tl_heap_entry_t e2 = { .ts = 100, .tie_break_key = 2, .handle = 2, .iter = NULL };
    tl_heap_entry_t e3 = { .ts = 100, .tie_break_key = 8, .handle = 3, .iter = NULL };

    TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e1));
    TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e2));
    TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e3));

    /* Should pop in ascending tie_break_key order (documented tie-breaker) */
    tl_heap_entry_t out;
    TEST_ASSERT_STATUS(TL_OK, tl_heap_pop(&h, &out));
    TEST_ASSERT_EQ(2, out.tie_break_key);
    TEST_ASSERT_STATUS(TL_OK, tl_heap_pop(&h, &out));
    TEST_ASSERT_EQ(5, out.tie_break_key);
    TEST_ASSERT_STATUS(TL_OK, tl_heap_pop(&h, &out));
    TEST_ASSERT_EQ(8, out.tie_break_key);

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_replace_top) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    tl_heap_entry_t e;
    e.iter = NULL;
    e.tie_break_key = 0;
    e.handle = 0;
    for (tl_ts_t ts = 10; ts <= 50; ts += 10) {
        e.ts = ts;
        TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e));
    }

    /* Replace top (10) with 25 */
    tl_heap_entry_t new_top = { .ts = 25, .tie_break_key = 0, .handle = 0, .iter = NULL };
    tl_heap_replace_top(&h, &new_top);

    /* New min should be 20 */
    TEST_ASSERT_EQ(20, tl_heap_peek(&h)->ts);

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_stress) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    /* Push 1000 entries in pseudo-random order */
    tl_heap_entry_t e;
    e.iter = NULL;
    e.tie_break_key = 0;
    for (int i = 0; i < 1000; i++) {
        /* Simple pseudo-random: (i * 7 + 13) % 1000 */
        e.ts = (tl_ts_t)((i * 7 + 13) % 1000);
        e.handle = (tl_handle_t)i;
        TEST_ASSERT_STATUS(TL_OK, tl_heap_push(&h, &e));
    }

    TEST_ASSERT_EQ(1000, h.len);

    /* Pop all and verify sorted */
    tl_heap_entry_t out;
    tl_ts_t prev = INT64_MIN;
    size_t count = 0;
    while (tl_heap_pop(&h, &out) == TL_OK) {
        TEST_ASSERT(out.ts >= prev);
        prev = out.ts;
        count++;
    }
    TEST_ASSERT_EQ(1000, count);

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_destroy_idempotent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    tl_heap_entry_t e = { .ts = 100, .tie_break_key = 0, .handle = 0, .iter = NULL };
    tl_heap_push(&h, &e);
    tl_heap_destroy(&h);

    /* Second destroy should be safe */
    tl_heap_destroy(&h);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(ds_heap_replace_top_becomes_smallest) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_heap_t h;
    tl_heap_init(&h, &alloc);

    /* Heap with entries: 20, 30, 40 */
    tl_heap_entry_t e;
    e.iter = NULL;
    e.tie_break_key = 0;
    e.handle = 0;
    for (tl_ts_t ts = 20; ts <= 40; ts += 10) {
        e.ts = ts;
        tl_heap_push(&h, &e);
    }

    /* Replace top (20) with 5 - new entry becomes smallest */
    tl_heap_entry_t new_top = { .ts = 5, .tie_break_key = 0, .handle = 0, .iter = NULL };
    tl_heap_replace_top(&h, &new_top);

    TEST_ASSERT_EQ(5, tl_heap_peek(&h)->ts);

    tl_heap_destroy(&h);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_internal_data_structures_tests(void) {
    /* Record Vector tests */
    RUN_TEST(ds_recvec_init_empty);
    RUN_TEST(ds_recvec_push_single);
    RUN_TEST(ds_recvec_push_growth);
    RUN_TEST(ds_recvec_clear_and_reuse);
    RUN_TEST(ds_recvec_take_ownership);
    RUN_TEST(ds_recvec_take_empty);
    RUN_TEST(ds_recvec_reserve_zero);
    RUN_TEST(ds_recvec_push_n_zero);
    RUN_TEST(ds_recvec_destroy_idempotent);
    RUN_TEST(ds_recvec_sort_with_seqs_tie_breaker);
    RUN_TEST(ds_recvec_sort_with_seqs_shapes);

    /* Math helper tests */
    RUN_TEST(ds_math_overflow_i64);

    /* Interval Set tests */
    RUN_TEST(ds_intervals_init_empty);
    RUN_TEST(ds_intervals_insert_single);
    RUN_TEST(ds_intervals_insert_empty_is_noop);
    RUN_TEST(ds_intervals_coalesce_overlapping);
    RUN_TEST(ds_intervals_coalesce_adjacent);
    RUN_TEST(ds_intervals_piecewise_max_overlap);
    RUN_TEST(ds_intervals_max_seq_cursor_mixed);
    RUN_TEST(ds_intervals_no_coalesce_gap);
    RUN_TEST(ds_intervals_coalesce_multi);
    RUN_TEST(ds_intervals_contains_basic);
    RUN_TEST(ds_intervals_unbounded);
    RUN_TEST(ds_intervals_union_basic);
    RUN_TEST(ds_intervals_union_max_seq);
    RUN_TEST(ds_intervals_union_ts_max_unbounded_start);
    RUN_TEST(ds_intervals_union_bounded_at_ts_max_preserved);
    RUN_TEST(ds_intervals_union_ts_max_seq_piecewise);
    RUN_TEST(ds_intervals_clip);
    RUN_TEST(ds_intervals_clip_removes_outside);
    RUN_TEST(ds_intervals_clip_lower_removes_before);
    RUN_TEST(ds_intervals_clip_lower_truncates_overlapping);
    RUN_TEST(ds_intervals_clip_lower_unbounded);
    RUN_TEST(ds_intervals_unbounded_merge_with_bounded);
    RUN_TEST(ds_intervals_unbounded_absorbs_successors);
    RUN_TEST(ds_intervals_union_with_unbounded);
    RUN_TEST(ds_intervals_clip_unbounded);
    RUN_TEST(ds_intervals_cursor_basic);
    RUN_TEST(ds_intervals_cursor_unbounded);
    RUN_TEST(ds_intervals_cursor_skip_to);
    RUN_TEST(ds_intervals_cursor_skip_to_unbounded);
    RUN_TEST(ds_intervals_destroy_idempotent);
    RUN_TEST(ds_intervals_validate_correct);

    /* Min-Heap tests */
    RUN_TEST(ds_heap_init_empty);
    RUN_TEST(ds_heap_push_pop_single);
    RUN_TEST(ds_heap_pop_empty);
    RUN_TEST(ds_heap_ordering);
    RUN_TEST(ds_heap_tie_break_by_component);
    RUN_TEST(ds_heap_replace_top);
    RUN_TEST(ds_heap_stress);
    RUN_TEST(ds_heap_destroy_idempotent);
    RUN_TEST(ds_heap_replace_top_becomes_smallest);
}
