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
#include "internal/tl_tombstone_utils.h"
#include "internal/tl_heap.h"
#include "internal/tl_math.h"
#include "internal/tl_sort.h"
#include "internal/tl_atomic.h"
#include <math.h>

#include <string.h>
#include <time.h>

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
    /* Both negative, INT64_MIN as an operand: the overflow test's last case alone (F-041) */
    TEST_ASSERT(tl_mul_overflow_i64(-1, INT64_MIN, &out));
    TEST_ASSERT(tl_mul_overflow_i64(INT64_MIN, INT64_MIN, &out));
    TEST_ASSERT(tl_mul_overflow_i64(-2, INT64_MIN, &out));
    TEST_ASSERT(tl_mul_overflow_i64(INT64_MIN, -2, &out));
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

#ifdef TL_TEST_HOOKS
extern tl_atomic_u64 tl_test_recvec_sort_compares;   /* tl_recvec.c */

static uint64_t g_f166_ptr_cmps;

static int f166_ptr_cmp(const void* a, const void* b) {
    g_f166_ptr_cmps++;
    uintptr_t x = (uintptr_t)*(const char* const*)a;
    uintptr_t y = (uintptr_t)*(const char* const*)b;
    return (x > y) - (x < y);
}

/* CP5-A-3 (F-166, F-157 part c; F-047): the in-tree sorts make O(n log n)
 * comparisons on every input, nothing else in the suite would notice an
 * O(n^2) sort (the results are the same). At n = 100,000 a sort may make at
 * most 3 n log2 n: the bottom-up merge sort makes at most n per pass over
 * ceil(log2 n) = 17 passes, 1.03 n log2 n; the heap sort two per level of
 * each sift-down, at most 2 n log2 n + 2 n, 2.12 n log2 n. An insertion sort
 * makes about n^2 / 4 on shuffled input, 500 times the bound. Inputs sorted,
 * reversed, all equal and shuffled: tl_recvec_sort_with_seqs on (ts, seq)
 * pairs, tl__sort on pointers into one buffer. */
TEST_DECLARE(f166_in_tree_sorts_make_n_log_n_comparisons) {
    enum { N = 100000 };
    const double bound = 3.0 * N * log2((double)N);
    static const char* names[4] = {"sorted", "reversed", "equal", "shuffled"};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_seq_t* seqs = malloc(N * sizeof *seqs);
    size_t* perm = malloc(N * sizeof *perm);
    char* buf = malloc(N);
    const char** ptrs = malloc(N * sizeof *ptrs);
    TEST_ASSERT(seqs != NULL && perm != NULL && buf != NULL && ptrs != NULL);
    uint64_t x = 88172645463325252ull;
    for (size_t i = 0; i < N; i++) {   /* Fisher-Yates, xorshift64 */
        perm[i] = i;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        size_t k = (size_t)(x % (i + 1));
        size_t t = perm[k]; perm[k] = perm[i]; perm[i] = t;
    }
    for (int shape = 0; shape < 4; shape++) {
        tl_recvec_t rv;
        tl_recvec_init(&rv, &alloc);
        for (size_t i = 0; i < N; i++) {
            size_t key = shape == 0 ? i : shape == 1 ? N - 1 - i : shape == 2 ? 0 : perm[i];
            TEST_ASSERT_STATUS(TL_OK, tl_recvec_push(&rv, (tl_ts_t)key, 0));
            seqs[i] = (tl_seq_t)i;   /* equal records keep their seq order */
            ptrs[i] = buf + key;
        }
        uint64_t rv0 = tl_atomic_load_relaxed_u64(&tl_test_recvec_sort_compares);
        TEST_ASSERT_STATUS(TL_OK, tl_recvec_sort_with_seqs(&rv, seqs));
        uint64_t rv_cmps = tl_atomic_load_relaxed_u64(&tl_test_recvec_sort_compares) - rv0;
        g_f166_ptr_cmps = 0;
        tl__sort((void*)ptrs, N, sizeof *ptrs, f166_ptr_cmp);
        uint64_t ptr_cmps = g_f166_ptr_cmps;

        bool sorted = true;
        for (size_t i = 1; i < N && sorted; i++) {
            const tl_record_t* a = tl_recvec_get(&rv, i - 1);
            const tl_record_t* b = tl_recvec_get(&rv, i);
            sorted = (a->ts < b->ts || (a->ts == b->ts && seqs[i - 1] < seqs[i])) && ptrs[i - 1] <= ptrs[i];
        }
        tl_recvec_destroy(&rv);
        char msg[200];
        snprintf(msg, sizeof msg, "%s input of %d: %llu merge sort and %llu heap sort comparisons, bound %.0f",
                 names[shape], (int)N, (unsigned long long)rv_cmps, (unsigned long long)ptr_cmps, bound);
        TEST_ASSERT_MSG(rv_cmps > 0 && ptr_cmps > 0, msg);   /* else the counters missed the sorts */
        TEST_ASSERT_MSG((double)rv_cmps <= bound && (double)ptr_cmps <= bound, msg);
        TEST_ASSERT_MSG(sorted, msg);
    }
    free(seqs);
    free(perm);
    free(buf);
    free(ptrs);
    tl__alloc_destroy(&alloc);
}
#endif /* TL_TEST_HOOKS */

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

/*---------------------------------------------------------------------------
 * Random inserts against a per-cell model (F-048, F-022)
 *
 * Bounds come from {TL_TS_MIN, 0..64, TL_TS_MAX}, so a set is constant on
 * each of 67 cells: 0 = [TL_TS_MIN, 0), 1..64 = the timestamps 0..63,
 * 65 = [64, TL_TS_MAX), 66 = TL_TS_MAX. The model holds the max seq per cell.
 *---------------------------------------------------------------------------*/

#define MODEL_CELLS 67

/* Allocator that fails its countdown-th call from now (0: never) and counts
 * the failed calls that were a growth of the watched array. */
typedef struct {
    int         countdown;
    const void* watch;
    int         failed_growths;
    int         calls;          /* allocation calls, failed or not */
} fail_alloc_t;

static bool fail_now(fail_alloc_t* fa) {
    fa->calls++;
    return fa->countdown > 0 && --fa->countdown == 0;
}

static void* fail_malloc(void* ctx, size_t n) {
    return fail_now(ctx) ? NULL : malloc(n);
}

static void* fail_calloc(void* ctx, size_t count, size_t n) {
    return fail_now(ctx) ? NULL : calloc(count, n);
}

static void* fail_realloc(void* ctx, void* p, size_t n) {
    fail_alloc_t* fa = ctx;
    if (fail_now(fa)) {
        fa->failed_growths += (p == fa->watch);
        return NULL;
    }
    return realloc(p, n);
}

static void fail_free(void* ctx, void* p) {
    (void)ctx;
    free(p);
}

static uint64_t model_rand(uint64_t* r) {
    *r ^= *r << 13;
    *r ^= *r >> 7;
    *r ^= *r << 17;
    return *r;
}

static tl_ts_t model_bound(uint64_t* r) {   /* mostly 0..64, sometimes an extreme */
    uint64_t x = model_rand(r) % 72;
    return x < 2 ? (x ? TL_TS_MAX : TL_TS_MIN) : (tl_ts_t)((x - 2) % 65);
}

static size_t model_cell(tl_ts_t bound) {   /* the first cell at or after a bound */
    return bound == TL_TS_MIN ? 0
         : bound == TL_TS_MAX ? MODEL_CELLS - 1 : (size_t)bound + 1;
}

/* True if iv is canonical and equals the model at both ends of every cell. */
static bool model_matches(const tl_intervals_t* iv, const tl_seq_t* model) {
    tl_intervals_imm_t imm = tl_intervals_as_imm(iv);
    size_t runs = 0;
    for (size_t c = 0; c < MODEL_CELLS; c++) {
        tl_ts_t first = c == 0 ? TL_TS_MIN
                      : c == MODEL_CELLS - 1 ? TL_TS_MAX : (tl_ts_t)c - 1;
        tl_ts_t last = c == 0 ? -1 : c == MODEL_CELLS - 2 ? TL_TS_MAX - 1 : first;
        if (tl_intervals_imm_max_seq(imm, first) != model[c] ||
            tl_intervals_imm_max_seq(imm, last) != model[c]) {
            return false;
        }
        runs += model[c] != 0 && (c == 0 || model[c - 1] != model[c]);
    }
    return tl_intervals_validate(iv) && iv->len == runs;
}

static bool same_intervals(const tl_intervals_t* iv, const tl_interval_t* saved,
                           size_t len) {
    if (iv->len != len) {
        return false;
    }
    for (size_t i = 0; i < len; i++) {
        const tl_interval_t* a = &iv->data[i];
        if (a->start != saved[i].start || a->end != saved[i].end ||
            a->end_unbounded != saved[i].end_unbounded ||
            a->max_seq != saved[i].max_seq) {
            return false;
        }
    }
    return true;
}

/* 300 random sets of 40 inserts each (a quarter unbounded; seqs 1..4, so
 * neighbours with equal seqs must merge), checked against the model after
 * every insert. With fail set, each insert first fails each of its
 * allocations in turn, and every failure must leave the set unchanged
 * (F-022). Returns the number of failed growths of the set's own array, or
 * -1 on a mismatch. */
static int model_run(bool fail) {
    fail_alloc_t fa = {0};
    tl_allocator_t user = {&fa, fail_malloc, fail_calloc, fail_realloc, fail_free};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, &user);
    uint64_t r = 88172645463325252ull;
    bool bad = false;

    for (int set = 0; set < 300 && !bad; set++) {
        tl_intervals_t iv;
        tl_intervals_init(&iv, &alloc);
        tl_seq_t model[MODEL_CELLS] = {0};

        for (int op = 0; op < 40 && !bad; op++) {
            tl_ts_t a = model_bound(&r);
            tl_ts_t b = model_bound(&r);
            bool unbounded = model_rand(&r) % 4 == 0;
            tl_seq_t seq = 1 + model_rand(&r) % 4;
            tl_ts_t t1 = (unbounded || a < b) ? a : b;
            tl_ts_t t2 = a < b ? b : a;

            tl_interval_t saved[MODEL_CELLS];   /* len <= cells: checked below */
            size_t saved_len = iv.len;
            if (saved_len > 0) {
                memcpy(saved, iv.data, saved_len * sizeof(tl_interval_t));
            }
            tl_status_t st;
            int nth = fail ? 1 : 0;
            do {   /* fail the nth allocation of the call, then the next one */
                fa.countdown = nth++;
                fa.watch = iv.data;
                st = unbounded ? intervals_insert_unbounded_seq(&iv, t1, seq)
                               : intervals_insert_seq(&iv, t1, t2, seq);
                bad = st == TL_ENOMEM && !same_intervals(&iv, saved, saved_len);
            } while (st == TL_ENOMEM && !bad);
            fa.countdown = 0;

            size_t to = unbounded ? MODEL_CELLS : model_cell(t2);
            for (size_t c = model_cell(t1); c < to; c++) {
                model[c] = model[c] > seq ? model[c] : seq;
            }
            if (bad || st != TL_OK || !model_matches(&iv, model)) {
                printf("\n    set %d op %d: t1 %lld t2 %lld unbounded %d seq %llu -> %s%s\n",
                       set, op, (long long)t1, (long long)t2, (int)unbounded,
                       (unsigned long long)seq, tl_strerror(st),
                       bad ? ", and the failed insert changed the set" : "");
                bad = true;
            }
        }
        tl_intervals_destroy(&iv);
    }
    tl__alloc_destroy(&alloc);
    return bad ? -1 : fa.failed_growths;
}

/* F-048: the splice that replaced split + per-gap insert + full coalesce
 * gives the canonical set of the pointwise max, bounded and unbounded. */
TEST_DECLARE(f048_splice_matches_cell_model) {
    TEST_ASSERT(model_run(false) >= 0);
}

/* F-022 on the splice: an insert whose allocation fails changes nothing. The
 * run must fail some growths of the set itself: a write before the reserve
 * would show there. */
TEST_DECLARE(f022_splice_enomem_changes_nothing) {
    int failed_growths = model_run(true);
    TEST_ASSERT(failed_growths >= 0);
    TEST_ASSERT_MSG(failed_growths > 0, "trigger not reached: no growth of the set failed");
}

/* n disjoint 1-tick inserts in append order, then one insert covering them
 * all. v1.4.0 coalesced the whole set on every insert and gave every gap of
 * the covering insert its own memmove: O(n^2). */
static bool splice_workload(tl_alloc_ctx_t* alloc, size_t n) {
    tl_intervals_t iv;
    tl_intervals_init(&iv, alloc);
    bool ok = true;
    for (size_t i = 0; i < n && ok; i++) {
        ok = intervals_insert_seq(&iv, (tl_ts_t)(2 * i), (tl_ts_t)(2 * i + 1),
                                  (tl_seq_t)(i + 1)) == TL_OK;
    }
    ok = ok && iv.len == n &&
         intervals_insert_seq(&iv, -1, (tl_ts_t)(2 * n), (tl_seq_t)(n + 1)) == TL_OK &&
         iv.len == 1;
    tl_intervals_destroy(&iv);
    return ok;
}

/* clock() ticks per run of the workload, over at least 20 ms of runs, since
 * clock() counts in coarse ticks on some platforms. */
static double splice_cost(tl_alloc_ctx_t* alloc, size_t n, bool* ok) {
    clock_t t0 = clock();
    clock_t t;
    double runs = 0.0;
    do {
        *ok = splice_workload(alloc, n) && *ok;
        runs += 1.0;
    } while ((t = clock()) - t0 < CLOCKS_PER_SEC / 50);
    return (double)(t - t0) / runs;
}

/* F-048: a delete cost O(T) at T pending tombstones, and a delete over k of
 * them O(k x T). The workload's cost at 10n against n is about 12 for
 * O(n log n) and about 100 for O(n^2): a ratio of CPU time, no wall-clock
 * bound (PLAN 4a). */
TEST_DECLARE(f048_splice_cost_is_flat) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    bool ok = true;
    double ratio = 0.0;
    for (int attempt = 0; attempt < 3; attempt++) {   /* retry a noisy sample */
        ratio = splice_cost(&alloc, 40960, &ok) / splice_cost(&alloc, 4096, &ok);
        if (ratio < 40.0) {
            break;
        }
    }
    tl__alloc_destroy(&alloc);
    TEST_ASSERT(ok);
    char msg[160];
    snprintf(msg, sizeof(msg),
             "cost(10n) / cost(n) = %.1f, want < 40 (O(n log n): about 12, O(n^2): about 100)",
             ratio);
    TEST_ASSERT_MSG(ratio < 40.0, msg);
}

/* F-048 (CP5-C-4): the splice builds up to 2k + 1 pieces for k touched
 * intervals in a stack buffer, without an allocation. Here k = 3, the most
 * the buffer takes: three intervals at seq 9, then [0, 70) at seq 1 over them
 * gives the 7 pieces 1 9 1 9 1 9 1. Every allocation fails during that insert
 * (countdown 1), so it succeeds only if it allocates nothing: the set's own
 * array already holds 8. */
TEST_DECLARE(f048_splice_widest_stack_union_allocates_nothing) {
    fail_alloc_t fa = {0};
    tl_allocator_t user = {&fa, fail_malloc, fail_calloc, fail_realloc, fail_free};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, &user);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);
    for (tl_ts_t s = 10; s < 70; s += 20) {
        TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, s, s + 10, 9));
    }
    TEST_ASSERT_MSG(iv.len == 3 && iv.cap >= 7, "trigger not reached: no set of 3 intervals with room for 7");

    fa.countdown = 1;
    tl_status_t st = intervals_insert_seq(&iv, 0, 70, 1);
    fa.countdown = 0;
    tl_interval_t want[7];
    for (int i = 0; i < 7; i++) {
        want[i] = (tl_interval_t){.start = 10 * i, .end = 10 * i + 10, .max_seq = i % 2 ? 9 : 1};
    }
    bool same = same_intervals(&iv, want, 7);
    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(same, "the 7-piece union is wrong");
}

/* F-048 (CP5-C-4): point deletes in append order (one touched interval each)
 * allocate only when the set's array grows: 10 doublings from 8 to 4,096
 * entries for 4,096 deletes, O(log n). A per-delete scratch allocation would
 * make 4,096 more. */
TEST_DECLARE(f048_point_deletes_allocate_log_n_times) {
    fail_alloc_t fa = {0};
    tl_allocator_t user = {&fa, fail_malloc, fail_calloc, fail_realloc, fail_free};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, &user);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);
    bool ok = true;
    for (tl_ts_t i = 0; i < 4096 && ok; i++) {
        ok = intervals_insert_seq(&iv, 2 * i, 2 * i + 1, (tl_seq_t)(i + 1)) == TL_OK;
    }
    size_t len = iv.len;
    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
    TEST_ASSERT_MSG(ok && len == 4096, "trigger not reached: the 4,096 point deletes did not land");
    TEST_ASSERT_EQ(10, fa.calls);
}

/* tl_intervals_insert_shared against the same model while up to three readers
 * hold the set, each a reference and the prefix it was given (F-043). Every
 * insert must give the model's set and leave every reader's prefix as it was;
 * with fail set, each insert first fails each of its allocations in turn, and
 * a failure must change nothing (F-022). Bounded inserts only: the memtable's
 * deletes are bounded. Returns the inserts that kept a buffer a reader shares
 * (written in place under it), or -1 on a mismatch. */
static int model_run_shared(bool fail) {
    fail_alloc_t fa = {0};
    tl_allocator_t user = {&fa, fail_malloc, fail_calloc, fail_realloc, fail_free};
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, &user);
    uint64_t r = 88172645463325252ull;
    bool bad = false;
    int in_place_shared = 0;

    for (int set = 0; set < 300 && !bad; set++) {
        tl_rcbuf_t* rc = NULL;
        size_t len = 0;
        tl_seq_t model[MODEL_CELLS] = {0};
        struct { tl_rcbuf_t* b; size_t len; tl_interval_t saved[MODEL_CELLS]; } rd[3];
        int nrd = 0;

        for (int op = 0; op < 40 && !bad; op++) {
            if (len > 0 && model_rand(&r) % 2 == 0) {   /* a reader takes the set */
                if (nrd == 3) {
                    tl_rcbuf_release(rd[0].b);
                    memmove(&rd[0], &rd[1], 2 * sizeof(rd[0]));
                    nrd--;
                }
                rd[nrd].b = tl_rcbuf_acquire(rc);
                rd[nrd].len = len;
                memcpy(rd[nrd].saved, rc->data, len * sizeof(tl_interval_t));
                nrd++;
            }
            tl_ts_t a = model_bound(&r);
            tl_ts_t b = model_bound(&r);
            tl_seq_t seq = 1 + model_rand(&r) % 4;
            tl_ts_t t1 = a < b ? a : b;
            tl_ts_t t2 = a < b ? b : a;

            tl_rcbuf_t* rc0 = rc;
            size_t len0 = len;
            bool was_shared = rc0 != NULL && tl_rcbuf_shared(rc0);
            tl_interval_t saved[MODEL_CELLS];
            if (len0 > 0) {
                memcpy(saved, rc0->data, len0 * sizeof(tl_interval_t));
            }
            tl_status_t st;
            int nth = fail ? 1 : 0;
            do {   /* fail the nth allocation of the call, then the next one */
                fa.countdown = nth++;
                fa.watch = rc;
                st = tl_intervals_insert_shared(&rc, &len, &alloc, t1, t2, seq);
                tl_intervals_t now = { .data = (rc != NULL) ? TL_RCBUF_DATA(rc, tl_interval_t) : NULL,
                                       .len = len, .cap = 0, .alloc = &alloc };
                bad = st == TL_ENOMEM &&
                      (rc != rc0 || len != len0 || !same_intervals(&now, saved, len0));
            } while (st == TL_ENOMEM && !bad);
            fa.countdown = 0;
            in_place_shared += st == TL_OK && was_shared && rc == rc0 && len > len0;

            for (size_t c = model_cell(t1); c < model_cell(t2); c++) {
                model[c] = model[c] > seq ? model[c] : seq;
            }
            tl_intervals_t now = { .data = (rc != NULL) ? TL_RCBUF_DATA(rc, tl_interval_t) : NULL,
                                   .len = len, .cap = 0, .alloc = &alloc };
            bool readers_ok = true;
            for (int i = 0; i < nrd; i++) {
                tl_intervals_t held = { .data = TL_RCBUF_DATA(rd[i].b, tl_interval_t),
                                        .len = rd[i].len, .cap = 0, .alloc = &alloc };
                readers_ok = readers_ok && same_intervals(&held, rd[i].saved, rd[i].len);
            }
            if (bad || st != TL_OK || !model_matches(&now, model) || !readers_ok) {
                printf("\n    set %d op %d: t1 %lld t2 %lld seq %llu -> %s%s%s\n",
                       set, op, (long long)t1, (long long)t2, (unsigned long long)seq,
                       tl_strerror(st), bad ? ", and the failed insert changed the set" : "",
                       readers_ok ? "" : ", and a reader's prefix changed");
                bad = true;
            }
        }
        for (int i = 0; i < nrd; i++) {
            tl_rcbuf_release(rd[i].b);
        }
        tl_rcbuf_release(rc);
    }
    tl__alloc_destroy(&alloc);
    return bad ? -1 : in_place_shared;
}

/* F-043: the tombstone splice on a buffer that readers share gives the
 * model's set, never changes what a reader holds, and changes nothing when an
 * allocation fails; some inserts append in place under a reader. */
TEST_DECLARE(f043_shared_splice_matches_cell_model) {
    int in_place = model_run_shared(false);
    TEST_ASSERT(in_place >= 0);
    TEST_ASSERT_MSG(in_place > 0, "trigger not reached: no insert appended in place under a reader");
    TEST_ASSERT(model_run_shared(true) >= 0);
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

/* F-102: tl_tombstones_slice finds a read's deletes with two binary searches
 * instead of a scan from the first interval. It must keep exactly what the
 * scan kept: the intervals that end past t1 (an unbounded one never ends) and
 * start before t2, which are contiguous. Random canonical sets of later and
 * later deletes, some ending unbounded; range edges on, next to and between
 * interval edges, and at TL_TS_MIN and TL_TS_MAX. */
TEST_DECLARE(f102_slice_matches_an_overlap_scan) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    uint64_t x = 88172645463325252ull;
#define F102_RND(n) (x ^= x << 13, x ^= x >> 7, x ^= x << 17, (tl_ts_t)(x % (uint64_t)(n)))
    size_t nonempty = 0;
    for (int round = 0; round < 600; round++) {
        tl_intervals_t iv;
        tl_intervals_init(&iv, &alloc);
        tl_seq_t seq = 1;
        for (int i = round % 17; i > 0; i--) {
            tl_ts_t a = F102_RND(200) - 100;
            TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, a, a + 1 + F102_RND(9), seq++));
        }
        if (round % 4 == 0) {
            TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&iv, F102_RND(200) - 50, seq++));
        }
        TEST_ASSERT(tl_intervals_validate(&iv));
        tl_intervals_imm_t all = tl_intervals_as_imm(&iv);
        for (int q = 0; q < 60; q++) {
            tl_ts_t t1 = (q % 9 == 0) ? TL_TS_MIN : F102_RND(240) - 120;
            tl_ts_t t2 = (q % 7 == 0) ? TL_TS_MAX : t1 + 1 + F102_RND(30);
            bool unb = (q % 5 == 0);
            tl_intervals_imm_t s = tl_tombstones_slice(all, t1, t2, unb);
            size_t first = all.len;
            size_t n = 0;
            for (size_t i = 0; i < all.len; i++) {
                const tl_interval_t* v = &all.data[i];
                if ((v->end_unbounded || v->end > t1) && (unb || v->start < t2)) {
                    first = (n == 0) ? i : first;
                    n++;
                    TEST_ASSERT_EQ_SIZE(first + n - 1, i);   /* contiguous */
                }
            }
            TEST_ASSERT_EQ_SIZE(n, s.len);
            TEST_ASSERT(n == 0 ? s.data == NULL : s.data == all.data + first);
            nonempty += (n > 0);
        }
        tl_intervals_destroy(&iv);
    }
#undef F102_RND
    TEST_ASSERT_MSG(nonempty > 10000, "trigger not reached: few ranges overlap a delete");
    tl__alloc_destroy(&alloc);
}

/* F-041 (DARK-5): a bounded delete inside an unbounded one splits it, and the
 * clips keep the split. The unbounded interval stays last, the only place a
 * canonical set holds it. */
TEST_DECLARE(f041_intervals_unbounded_then_bounded_stays_canonical) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_intervals_t iv;
    tl_intervals_init(&iv, &alloc);
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_unbounded_seq(&iv, 2, 1));
    TEST_ASSERT_STATUS(TL_OK, intervals_insert_seq(&iv, 5, 7, 2));

    const tl_interval_t want[3] = {
        {.start = 2, .end = 5, .end_unbounded = false, .max_seq = 1},
        {.start = 5, .end = 7, .end_unbounded = false, .max_seq = 2},
        {.start = 7, .end = 0, .end_unbounded = true, .max_seq = 1},
    };
    for (int pass = 0; pass < 3; pass++) {
        if (pass == 1) {
            tl_intervals_clip_lower(&iv, 2);   /* no change */
        } else if (pass == 2) {
            tl_intervals_clip(&iv, 3, 9);      /* [3,5)s1 [5,7)s2 [7,9)s1 */
        }
        TEST_ASSERT(tl_intervals_validate(&iv));
        TEST_ASSERT_EQ_SIZE(3, tl_intervals_len(&iv));
        for (size_t i = 0; i < 3; i++) {
            const tl_interval_t* v = tl_intervals_get(&iv, i);
            TEST_ASSERT_EQ(pass == 2 && i == 0 ? 3 : want[i].start, v->start);
            TEST_ASSERT_EQ(want[i].max_seq, v->max_seq);
            if (pass == 2 && i == 2) {
                TEST_ASSERT(!v->end_unbounded);
                TEST_ASSERT_EQ(9, v->end);
            } else {
                TEST_ASSERT(v->end_unbounded == want[i].end_unbounded);
                TEST_ASSERT(v->end_unbounded || v->end == want[i].end);
            }
        }
    }
    tl_intervals_destroy(&iv);
    tl__alloc_destroy(&alloc);
}

#if defined(TL_DEBUG) && !defined(_WIN32)
#include <unistd.h>
/* F-351 (CB-108-1): a Debug build's leak warning on a context's destroy gave
 * its byte figure as if leaked; it counts every byte the context allocated.
 * One 16-byte block stays, 1,000 blocks of 1,000 bytes are freed: the line,
 * read back from fd 2, names 1 allocation not freed and 1,000,016 bytes. */
TEST_DECLARE(f351_debug_leak_warning_names_its_figure) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    void* keep = tl__malloc(&alloc, 16);
    TEST_ASSERT_NOT_NULL(keep);
    for (int i = 0; i < 1000; i++) {
        void* p = tl__malloc(&alloc, 1000);
        TEST_ASSERT_NOT_NULL(p);
        tl__free(&alloc, p);
    }
    FILE* f = tmpfile();
    TEST_ASSERT_NOT_NULL(f);
    fflush(stderr);
    int saved = dup(2);
    bool redirected = saved >= 0 && dup2(fileno(f), 2) >= 0;
    tl__alloc_destroy(&alloc);
    fflush(stderr);
    if (saved >= 0) {
        dup2(saved, 2);
        close(saved);
    }
    free(keep);   /* the default context's block, from libc */
    char line[200] = {0};
    rewind(f);
    bool got = fgets(line, sizeof(line), f) != NULL;
    fclose(f);
    TEST_ASSERT(redirected && got);
    TEST_ASSERT_MSG(strcmp(line, "[WARN] Memory leak detected: 1 allocations not freed (1000016 bytes allocated "
                                 "over the context's life, resizes not counted)\n") == 0, line);
}
#endif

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
#ifdef TL_TEST_HOOKS
    RUN_TEST(f166_in_tree_sorts_make_n_log_n_comparisons);
#endif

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
    RUN_TEST(f048_splice_matches_cell_model);
    RUN_TEST(f022_splice_enomem_changes_nothing);
    RUN_TEST(f048_splice_cost_is_flat);
    RUN_TEST(f048_splice_widest_stack_union_allocates_nothing);
    RUN_TEST(f048_point_deletes_allocate_log_n_times);
    RUN_TEST(f043_shared_splice_matches_cell_model);
    RUN_TEST(f102_slice_matches_an_overlap_scan);
    RUN_TEST(f041_intervals_unbounded_then_bounded_stays_canonical);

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

#if defined(TL_DEBUG) && !defined(_WIN32)
    /* The allocator's Debug leak warning */
    RUN_TEST(f351_debug_leak_warning_names_its_figure);
#endif
}
