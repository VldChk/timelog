/* CBMC (CP12 review, written at e36001e, rerun at 5476c3e): lower_bound (core/src/internal/tl_search.h),
 * compiled unmodified. -DGATE=g redefines the size gate before the header's
 * bodies are expanded, so the branchy form is checked at small sizes too
 * (GATE=0: every n > 0 takes it). Values are any int64. */
#include <stdint.h>
#include <stdbool.h>
#include "tl_defs.h"
#ifdef GATE
#undef TL_LOWER_BOUND_BRANCHLESS_MAX
#define TL_LOWER_BOUND_BRANCHLESS_MAX ((size_t)GATE)
#endif
#include "tl_search.h"
#include "tl_page.h"
#include "tl_page.c"

extern int64_t nondet_i64(void);
extern size_t nondet_size(void);

#ifndef N
#define N 9
#endif

void harness_lb(void) {
    size_t n = nondet_size(); __CPROVER_assume(n <= N);
    tl_record_t r[N];
    tl_ts_t ts[N];
    for (size_t i = 0; i < N; i++) {
        r[i].ts = nondet_i64(); r[i].handle = 0; ts[i] = r[i].ts;
        if (i > 0 && i < n) __CPROVER_assume(r[i].ts >= r[i - 1].ts);
    }
    tl_ts_t t = nondet_i64();
    size_t want = n;
    for (size_t i = n; i > 0; i--) if (r[i - 1].ts >= t) want = i - 1;
    __CPROVER_assert(tl_record_lower_bound(r, n, t) == want, "record lower_bound");
    __CPROVER_assert(tl_ts_lower_bound(ts, n, t) == want, "ts lower_bound");
}

/* The page catalog searches over n pages with non-decreasing min and max. */
void harness_catalog(void) {
    size_t n = nondet_size(); __CPROVER_assume(n <= N);
    tl_page_meta_t m[N];
    for (size_t i = 0; i < N; i++) {
        m[i].min_ts = nondet_i64(); m[i].max_ts = nondet_i64(); m[i].count = 1; m[i].page = 0;
        __CPROVER_assume(m[i].min_ts <= m[i].max_ts);
        if (i > 0 && i < n) __CPROVER_assume(m[i].min_ts >= m[i - 1].max_ts);
    }
    tl_page_catalog_t c = {.pages = m, .n_pages = (uint32_t)n, .capacity = N, .alloc = 0};
    tl_ts_t t = nondet_i64();
    size_t ge = n, sge = n;
    for (size_t i = n; i > 0; i--) { if (m[i - 1].max_ts >= t) ge = i - 1; if (m[i - 1].min_ts >= t) sge = i - 1; }
    __CPROVER_assert(tl_page_catalog_find_first_ge(&c, t) == ge, "find_first_ge");
    __CPROVER_assert(tl_page_catalog_find_start_ge(&c, t) == sge, "find_start_ge");
}
