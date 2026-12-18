#ifndef TEST_HARNESS_H
#define TEST_HARNESS_H

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "timelog/timelog.h"

/*===========================================================================
 * Test Framework Configuration
 *===========================================================================*/

/* Cap on RECORDED failures (passes only increment a counter). Failures
 * beyond the cap still count and fail the run; test_report() notes the
 * truncation. */
#define TEST_MAX_TESTS    1000

/*===========================================================================
 * Test Result Tracking (failures only)
 *===========================================================================*/

typedef struct test_result {
    const char* name;
    char        message[512];
} test_result_t;

typedef struct test_context {
    test_result_t results[TEST_MAX_TESTS]; /* recorded failures */
    int           count;                   /* recorded failure count */
    int           passed;
    int           failed;                  /* total failure count */
    const char*   current_test;
} test_context_t;

/* Global test context */
extern test_context_t g_test_ctx;

/*===========================================================================
 * Test Registration and Execution
 *===========================================================================*/

typedef void (*test_fn)(void);

#define TEST_DECLARE(name) void test_##name(void)

/*===========================================================================
 * Assertion Macros
 *===========================================================================*/

#define TEST_ASSERT(cond) \
    do { \
        if (!(cond)) { \
            test_fail(__FILE__, __LINE__, "Assertion failed: " #cond); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_MSG(cond, msg) \
    do { \
        if (!(cond)) { \
            test_fail(__FILE__, __LINE__, msg); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_EQ(expected, actual) \
    do { \
        if ((expected) != (actual)) { \
            test_fail_eq(__FILE__, __LINE__, #expected, #actual, \
                         (long long)(expected), (long long)(actual)); \
            return; \
        } \
    } while(0)

/**
 * Type-safe equality assertions to avoid truncation and format mismatches.
 * Use these instead of TEST_ASSERT_EQ for specific types.
 */
#define TEST_ASSERT_EQ_U64(expected, actual) \
    do { \
        uint64_t _exp = (expected); \
        uint64_t _act = (actual); \
        if (_exp != _act) { \
            test_fail_eq_u64(__FILE__, __LINE__, #expected, #actual, _exp, _act); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_EQ_SIZE(expected, actual) \
    do { \
        size_t _exp = (expected); \
        size_t _act = (actual); \
        if (_exp != _act) { \
            test_fail_eq_size(__FILE__, __LINE__, #expected, #actual, _exp, _act); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_PTR_EQ(expected, actual) \
    do { \
        const void* _exp = (expected); \
        const void* _act = (actual); \
        if (_exp != _act) { \
            test_fail_eq_ptr(__FILE__, __LINE__, #expected, #actual, _exp, _act); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_NE(a, b) \
    do { \
        if ((a) == (b)) { \
            test_fail(__FILE__, __LINE__, "Expected " #a " != " #b); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_NULL(ptr) \
    do { \
        if ((ptr) != NULL) { \
            test_fail(__FILE__, __LINE__, "Expected " #ptr " to be NULL"); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_NOT_NULL(ptr) \
    do { \
        if ((ptr) == NULL) { \
            test_fail(__FILE__, __LINE__, "Expected " #ptr " to be non-NULL"); \
            return; \
        } \
    } while(0)

#define TEST_ASSERT_STATUS(expected, actual) \
    do { \
        tl_status_t _exp = (expected); \
        tl_status_t _act = (actual); \
        if (_exp != _act) { \
            test_fail_status(__FILE__, __LINE__, _exp, _act); \
            return; \
        } \
    } while(0)

/*===========================================================================
 * Test Execution Functions
 *===========================================================================*/

void test_init(void);
void test_run(const char* name, test_fn fn);
int  test_report(void);
int  test_finish(void);

void test_fail(const char* file, int line, const char* msg);
void test_fail_eq(const char* file, int line,
                  const char* expected_expr, const char* actual_expr,
                  long long expected, long long actual);
void test_fail_eq_u64(const char* file, int line,
                      const char* expected_expr, const char* actual_expr,
                      uint64_t expected, uint64_t actual);
void test_fail_eq_size(const char* file, int line,
                       const char* expected_expr, const char* actual_expr,
                       size_t expected, size_t actual);
void test_fail_eq_ptr(const char* file, int line,
                      const char* expected_expr, const char* actual_expr,
                      const void* expected, const void* actual);
void test_fail_status(const char* file, int line,
                      tl_status_t expected, tl_status_t actual);

/*===========================================================================
 * Test Runner Macro
 *===========================================================================*/

#define RUN_TEST(name) test_run(#name, test_##name)

/* For tests that start threads: a failed TEST_ASSERT returns with the test's
 * threads and open instance still alive, so a failure ends the run there
 * instead of leaking them into the tests that follow. */
#define RUN_TEST_OR_EXIT(name) \
    do { \
        int f_ = g_test_ctx.failed; \
        RUN_TEST(name); \
        if (g_test_ctx.failed != f_) { \
            (void)test_finish(); \
        } \
    } while (0)

/*===========================================================================
 * Oracle Model for Threaded Tests (F-116)
 *
 * The records one writer stored (its appends that returned TL_OK or TL_EBUSY,
 * which both store the record), with its deletes applied in order. The
 * caller preallocates recs for every append the writer can make.
 *===========================================================================*/

typedef struct test_model {
    tl_record_t* recs;
    size_t       len;
} test_model_t;

/* A delete of [t1, t2) removes the records stored before it. */
static inline void test_model_delete(test_model_t* m, tl_ts_t t1, tl_ts_t t2) {
    size_t keep = 0;
    for (size_t i = 0; i < m->len; i++) {
        if (m->recs[i].ts < t1 || m->recs[i].ts >= t2) {
            m->recs[keep++] = m->recs[i];
        }
    }
    m->len = keep;
}

static inline int test_record_cmp(const void* a, const void* b) {
    const tl_record_t* x = (const tl_record_t*)a;
    const tl_record_t* y = (const tl_record_t*)b;
    if (x->ts != y->ts) {
        return (x->ts < y->ts) ? -1 : 1;
    }
    return (x->handle > y->handle) - (x->handle < y->handle);
}

/* True if a full scan of snap yields exactly the model's records, in time
 * order. Compared as multisets, both sides sorted by (ts, handle): the engine
 * does not order records with equal timestamps (F-343). */
static inline bool test_model_matches(test_model_t* m, const tl_snapshot_t* snap) {
    tl_record_t* got = (tl_record_t*)malloc((m->len + 1) * sizeof(*got));
    tl_iter_t* it = NULL;
    size_t n = 0;
    tl_status_t st = TL_OK;
    bool ok = (got != NULL) && tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
    while (ok && n <= m->len && (st = tl_iter_next(it, &got[n])) == TL_OK) {
        ok = n == 0 || got[n - 1].ts <= got[n].ts;
        n++;
    }
    ok = ok && st == TL_EOF && n == m->len;
    tl_iter_destroy(it);
    if (ok) {
        qsort(m->recs, m->len, sizeof(*m->recs), test_record_cmp);
        qsort(got, n, sizeof(*got), test_record_cmp);
        for (size_t i = 0; i < n && ok; i++) {
            ok = got[i].ts == m->recs[i].ts && got[i].handle == m->recs[i].handle;
        }
    }
    free(got);
    return ok;
}

#endif /* TEST_HARNESS_H */
