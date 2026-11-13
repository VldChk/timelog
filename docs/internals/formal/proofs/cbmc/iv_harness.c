/* CBMC (CP12 review, written at e36001e, rerun at 5476c3e): the interval set (core/src/internal/tl_intervals.c),
 * compiled unmodified by #include. Harness-side only: the allocator hook (any
 * request may fail while armed; realloc moves), the oracles canon() and
 * cover(), and the pre-states.
 *
 * Domain argument: tl_intervals.c and tl_tombstone_utils.h only compare and
 * copy timestamps and seqs (no arithmetic on them), so an input is
 * order-isomorphic to one over DOM values once DOM covers every distinct
 * stamp the input holds (2 NPRE + 3 with t1, t2 and the probe). */
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include "tl_intervals.h"
#include "tl_rcbuf.h"

extern int64_t nondet_i64(void);
extern uint64_t nondet_u64(void);
extern _Bool nondet_bool(void);
extern size_t nondet_size(void);

#ifndef NPRE
#define NPRE 3
#endif
#ifndef DOM
#define DOM (2 * NPRE + 3)
#endif
#ifndef SDOM
#define SDOM (NPRE + 1)
#endif
#ifndef CAP
#define CAP (NPRE + 1)
#endif

static bool g_armed = false;
static void* h_malloc(void* c, size_t n) { (void)c; if (g_armed && nondet_bool()) return NULL; return malloc(n); }
/* Element-wise stand-ins for memcpy and memmove: every copy in the code
 * under test moves whole intervals (asserted); CBMC's byte-level models of a
 * copy of symbolic length exhaust memory. */
#define IVSZ sizeof(tl_interval_t)
void* memmove(void* dst, const void* src, size_t n) {
    __CPROVER_assert(n % IVSZ == 0, "shim: whole intervals");
    struct iv_s { int64_t a, b; uint64_t c, d; };
    struct iv_s* d = dst; const struct iv_s* s = src;
    size_t k = n / IVSZ;
    if ((char*)d < (const char*)s) { for (size_t i = 0; i < k; i++) d[i] = s[i]; }
    else if ((char*)d > (const char*)s) { for (size_t i = k; i > 0; i--) d[i - 1] = s[i - 1]; }
    return dst;
}
void* memcpy(void* dst, const void* src, size_t n) { return memmove(dst, src, n); }
static void* h_realloc(void* c, void* p, size_t n) {
    (void)c;
    if (g_armed && nondet_bool()) return NULL;
    void* q = malloc(n);
    if (q == NULL) return NULL;
    size_t old = __CPROVER_OBJECT_SIZE(p);
    memmove(q, p, old < n ? old : n);
    free(p);
    return q;
}
static void h_free(void* c, void* p) { (void)c; free(p); }

#include "tl_intervals.c"
#include "tl_alloc.c"

static bool canon(const tl_interval_t* d, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (d[i].max_seq == 0) return false;
        if (!d[i].end_unbounded && !(d[i].start < d[i].end)) return false;
        if (d[i].end_unbounded && i + 1 != n) return false;
        if (i > 0) {
            if (!(d[i - 1].start < d[i].start)) return false;
            if (!d[i - 1].end_unbounded && d[i - 1].end > d[i].start) return false;
            if (!d[i - 1].end_unbounded && d[i - 1].end == d[i].start && d[i - 1].max_seq == d[i].max_seq) return false;
        }
    }
    return true;
}
static tl_seq_t cover(const tl_interval_t* d, size_t n, tl_ts_t ts) {
    tl_seq_t m = 0;
    for (size_t i = 0; i < n; i++)
        if (d[i].start <= ts && (d[i].end_unbounded || ts < d[i].end) && d[i].max_seq > m) m = d[i].max_seq;
    return m;
}
static tl_ts_t dom_ts(void) { tl_ts_t t = nondet_i64(); __CPROVER_assume(0 <= t && t < DOM); return t; }
static tl_ts_t probe_ts(void) { tl_ts_t t = nondet_i64(); __CPROVER_assume(-1 <= t && t <= DOM); return t; }
static tl_seq_t dom_seq(void) { tl_seq_t s = nondet_u64(); __CPROVER_assume(1 <= s && s <= SDOM); return s; }

static void hook_init(tl_alloc_ctx_t* ctx) {
    tl_allocator_t ua;
    memset(&ua, 0, sizeof ua);
    ua.malloc_fn = h_malloc; ua.realloc_fn = h_realloc; ua.free_fn = h_free;
    tl__alloc_init(ctx, &ua);
}

/* any canonical set of n intervals into d[0..n) */
static void make_canon(tl_interval_t* d, size_t n, bool allow_unb) {
    for (size_t i = 0; i < n; i++) {
        d[i].start = dom_ts();
        d[i].end_unbounded = allow_unb && nondet_bool();
        d[i].end = d[i].end_unbounded ? 0 : dom_ts();
        d[i].max_seq = dom_seq();
    }
    __CPROVER_assume(canon(d, n));
}

/* H1: tl_intervals_insert (the splice, private buffer). */
void harness_insert(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    size_t cap = nondet_size(); __CPROVER_assume(n <= cap && cap <= CAP);
    tl_interval_t pre[NPRE];
    make_canon(pre, n, true);
    tl_intervals_t iv; tl_intervals_init(&iv, &ctx);
    if (cap > 0) {
        iv.data = malloc(cap * sizeof(tl_interval_t));
        __CPROVER_assume(iv.data != NULL);
        iv.cap = cap;
        for (size_t i = 0; i < n; i++) iv.data[i] = pre[i];
        iv.len = n;
    }
    tl_ts_t t1 = dom_ts(), t2 = dom_ts();
    tl_seq_t seq = nondet_u64(); __CPROVER_assume(seq <= SDOM);
    g_armed = true;
    tl_status_t st = tl_intervals_insert(&iv, t1, t2, seq);
    g_armed = false;
    if (t1 == t2) {
        __CPROVER_assert(st == TL_OK && iv.len == n, "empty insert is a no-op");
    } else if (t1 > t2 || seq == 0) {
        __CPROVER_assert(st == TL_EINVAL, "invalid insert is EINVAL");
    } else {
        __CPROVER_assert(st == TL_OK || st == TL_ENOMEM, "insert status");
    }
    if (st != TL_OK) {
        __CPROVER_assert(iv.len == n, "failure leaves the length");
        for (size_t i = 0; i < n; i++)
            __CPROVER_assert(iv.data[i].start == pre[i].start && iv.data[i].end == pre[i].end &&
                             iv.data[i].end_unbounded == pre[i].end_unbounded && iv.data[i].max_seq == pre[i].max_seq,
                             "failure leaves the set");
    } else {
        __CPROVER_assert(iv.len <= iv.cap, "len within cap");
        __CPROVER_assert(canon(iv.data, iv.len), "result canonical");
        __CPROVER_assert(tl_intervals_arr_validate(iv.data, iv.len), "validator accepts");
        tl_ts_t x = probe_ts();
        tl_seq_t want = cover(pre, n, x);
        if (t1 < t2 && t1 <= x && x < t2 && seq > want) want = seq;
        __CPROVER_assert(cover(iv.data, iv.len, x) == want, "coverage = old max new");
        __CPROVER_assert(tl_intervals_imm_max_seq(tl_intervals_as_imm(&iv), x) == want, "point lookup agrees");
    }
    tl_intervals_destroy(&iv);
}

/* H2: tl_intervals_insert_unbounded. */
void harness_insert_unbounded(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    tl_interval_t pre[NPRE];
    make_canon(pre, n, true);
    tl_intervals_t iv; tl_intervals_init(&iv, &ctx);
    if (n > 0) {
        iv.data = malloc(n * sizeof(tl_interval_t));
        __CPROVER_assume(iv.data != NULL);
        iv.cap = n;
        for (size_t i = 0; i < n; i++) iv.data[i] = pre[i];
        iv.len = n;
    }
    tl_ts_t t1 = dom_ts();
    tl_seq_t seq = dom_seq();
    g_armed = true;
    tl_status_t st = tl_intervals_insert_unbounded(&iv, t1, seq);
    g_armed = false;
    if (st == TL_OK) {
        __CPROVER_assert(canon(iv.data, iv.len), "unbounded result canonical");
        tl_ts_t x = probe_ts();
        tl_seq_t want = cover(pre, n, x);
        if (t1 <= x && seq > want) want = seq;
        __CPROVER_assert(cover(iv.data, iv.len, x) == want, "unbounded coverage");
    } else {
        __CPROVER_assert(st == TL_ENOMEM && iv.len == n, "unbounded failure");
    }
    tl_intervals_destroy(&iv);
}

/* H3: tl_intervals_insert_shared under a reader that holds a prefix. */
void harness_insert_shared(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    size_t cap = nondet_size(); __CPROVER_assume(n <= cap && cap <= CAP);
    tl_interval_t pre[NPRE];
    make_canon(pre, n, false);   /* the memtable holds bounded intervals only */
    tl_rcbuf_t* rc = NULL;
    if (cap > 0) {
        rc = tl_rcbuf_create(&ctx, cap, sizeof(tl_interval_t));
        __CPROVER_assume(rc != NULL);
        for (size_t i = 0; i < n; i++) TL_RCBUF_DATA(rc, tl_interval_t)[i] = pre[i];
    }
    __CPROVER_assume(rc != NULL || n == 0);
    size_t len = n;
    bool reader = (rc != NULL) && nondet_bool();
    size_t rlen = nondet_size(); __CPROVER_assume(rlen <= n);
    tl_rcbuf_t* held = reader ? tl_rcbuf_acquire(rc) : NULL;
    tl_ts_t t1 = dom_ts(), t2 = dom_ts();
    tl_seq_t seq = dom_seq();
    g_armed = true;
    tl_status_t st = tl_intervals_insert_shared(&rc, &len, &ctx, t1, t2, seq);
    g_armed = false;
    if (held != NULL) {
        for (size_t i = 0; i < rlen; i++) {
            const tl_interval_t* h = &TL_RCBUF_DATA(held, tl_interval_t)[i];
            __CPROVER_assert(h->start == pre[i].start && h->end == pre[i].end &&
                             h->end_unbounded == pre[i].end_unbounded && h->max_seq == pre[i].max_seq,
                             "reader prefix unchanged");
        }
    }
    if (st == TL_OK) {
        const tl_interval_t* d = (rc != NULL) ? TL_RCBUF_DATA(rc, tl_interval_t) : NULL;
        __CPROVER_assert(rc == NULL || len <= rc->cap, "len within cap");
        __CPROVER_assert(canon(d, len), "shared result canonical");
        tl_ts_t x = probe_ts();
        tl_seq_t want = cover(pre, n, x);
        if (t1 < t2 && t1 <= x && x < t2 && seq > want) want = seq;
        __CPROVER_assert(cover(d, len, x) == want, "shared coverage");
    } else {
        __CPROVER_assert(len == n, "shared failure leaves the length");
        if (t1 < t2) __CPROVER_assert(st == TL_ENOMEM, "shared status");
        if (rc != NULL)
            for (size_t i = 0; i < n; i++)
                __CPROVER_assert(TL_RCBUF_DATA(rc, tl_interval_t)[i].start == pre[i].start &&
                                 TL_RCBUF_DATA(rc, tl_interval_t)[i].end == pre[i].end &&
                                 TL_RCBUF_DATA(rc, tl_interval_t)[i].max_seq == pre[i].max_seq,
                                 "shared failure leaves the set");
    }
    tl_rcbuf_release(held);
    tl_rcbuf_release(rc);
}

/* H4: union of two canonical sets. */
void harness_union(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t na = nondet_size(), nb = nondet_size();
    __CPROVER_assume(na <= NPRE && nb <= NPRE);
    tl_interval_t a[NPRE], b[NPRE];
    make_canon(a, na, true);
    make_canon(b, nb, true);
    tl_intervals_t out; tl_intervals_init(&out, &ctx);
    g_armed = true;
    tl_status_t st = tl_intervals_union_imm(&out, (tl_intervals_imm_t){a, na}, (tl_intervals_imm_t){b, nb});
    g_armed = false;
    if (st == TL_OK) {
        __CPROVER_assert(canon(out.data, out.len), "union canonical");
        tl_ts_t x = probe_ts();
        tl_seq_t ca = cover(a, na, x), cb = cover(b, nb, x);
        __CPROVER_assert(cover(out.data, out.len, x) == (ca > cb ? ca : cb), "union coverage");
    } else {
        __CPROVER_assert(st == TL_ENOMEM, "union status");
    }
    tl_intervals_destroy(&out);
}

/* H5: clip and clip_lower on a private set. */
void harness_clip(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    tl_interval_t pre[NPRE];
    make_canon(pre, n, true);
    tl_intervals_t iv; tl_intervals_init(&iv, &ctx);
    tl_interval_t buf[NPRE];
    for (size_t i = 0; i < n; i++) buf[i] = pre[i];
    iv.data = buf;
    iv.cap = NPRE;
    iv.len = n;
    tl_ts_t c1 = dom_ts(), c2 = dom_ts();
    bool lower = nondet_bool();
    if (lower) {
        tl_intervals_clip_lower(&iv, c1);
    } else {
        __CPROVER_assume(c1 < c2);
        tl_intervals_clip(&iv, c1, c2);
    }
    __CPROVER_assert(canon(iv.data, iv.len), "clip canonical");
    tl_ts_t x = probe_ts();
    tl_seq_t want = (x >= c1 && (lower || x < c2)) ? cover(pre, n, x) : 0;
    __CPROVER_assert(cover(iv.data, iv.len, x) == want, "clip coverage");
    if (!lower) for (size_t i = 0; i < iv.len; i++) __CPROVER_assert(!iv.data[i].end_unbounded, "clip bounded");
}

/* H6: the cursor over non-decreasing probes, and skip_to; the slice. */
void harness_cursor(void) {
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    tl_interval_t d[NPRE];
    make_canon(d, n, true);
    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, (tl_intervals_imm_t){d, n});
    tl_ts_t x = -1;
    for (int k = 0; k < 3; k++) {
        tl_ts_t y = probe_ts(); __CPROVER_assume(y >= x); x = y;
        if (nondet_bool()) {
            __CPROVER_assert(tl_intervals_cursor_max_seq(&cur, x) == cover(d, n, x), "cursor max_seq");
        } else {
            tl_ts_t out = 0;
            bool more = tl_intervals_cursor_skip_to(&cur, x, &out);
            if (cover(d, n, x) == 0) {
                __CPROVER_assert(more && out == x, "skip_to on uncovered");
            } else {
                /* covered: out is the end of the interval holding x */
                size_t j = 0; bool f = false;
                for (size_t i = 0; i < n; i++) if (d[i].start <= x && (d[i].end_unbounded || x < d[i].end)) { j = i; f = true; }
                __CPROVER_assert(f, "found");
                if (d[j].end_unbounded) __CPROVER_assert(!more, "skip_to unbounded");
                else __CPROVER_assert(more && out == d[j].end, "skip_to end");
            }
        }
    }
}

#include "tl_tombstone_utils.h"
void harness_slice(void) {
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    tl_interval_t d[NPRE];
    make_canon(d, n, true);
    tl_ts_t a = probe_ts(), b = probe_ts();
    bool unb = nondet_bool();
    tl_intervals_imm_t s = tl_tombstones_slice((tl_intervals_imm_t){d, n}, a, b, unb);
    for (size_t i = 0; i < n; i++) {
        bool ov = (d[i].end_unbounded || d[i].end > a) && (unb || d[i].start < b);
        bool in = s.len > 0 && &d[i] >= s.data && &d[i] < s.data + s.len;
        __CPROVER_assert(ov == in, "slice = the intervals that overlap");
    }
}

/* H1s: the splice's semantics with every allocation succeeding (FAILS=0),
 * or its all-or-nothing failure with every allocation able to fail (FAILS=1)
 * checked separately at a smaller bound. */
#ifndef FAILS
#define FAILS 0
#endif
void harness_splice(void) {
    tl_alloc_ctx_t ctx; hook_init(&ctx);
    size_t n = nondet_size(); __CPROVER_assume(n <= NPRE);
    tl_interval_t pre[NPRE];
    make_canon(pre, n, true);
    tl_intervals_t iv; tl_intervals_init(&iv, &ctx);
    iv.data = malloc(CAP * sizeof(tl_interval_t));
    __CPROVER_assume(iv.data != NULL);
    iv.cap = CAP;
    for (size_t i = 0; i < n; i++) iv.data[i] = pre[i];
    iv.len = n;
    tl_ts_t t1 = dom_ts(), t2 = dom_ts();
    __CPROVER_assume(t1 < t2);
    tl_seq_t seq = dom_seq();
    g_armed = FAILS;
    tl_status_t st = tl_intervals_insert(&iv, t1, t2, seq);
    g_armed = false;
    if (st == TL_OK) {
        __CPROVER_assert(!FAILS || 1, "");
        __CPROVER_assert(iv.len <= iv.cap, "len within cap");
        __CPROVER_assert(canon(iv.data, iv.len), "splice canonical");
        tl_ts_t x = probe_ts();
        tl_seq_t want = cover(pre, n, x);
        if (t1 <= x && x < t2 && seq > want) want = seq;
        __CPROVER_assert(cover(iv.data, iv.len, x) == want, "splice coverage");
    } else {
        __CPROVER_assert(FAILS && st == TL_ENOMEM, "only an allocation fails");
        __CPROVER_assert(iv.len == n, "failure keeps the length");
        for (size_t i = 0; i < n; i++)
            __CPROVER_assert(iv.data[i].start == pre[i].start && iv.data[i].end == pre[i].end &&
                             iv.data[i].end_unbounded == pre[i].end_unbounded && iv.data[i].max_seq == pre[i].max_seq,
                             "failure keeps the set");
    }
    tl_intervals_destroy(&iv);
}
