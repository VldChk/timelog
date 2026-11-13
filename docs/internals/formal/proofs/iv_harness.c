/* iv_harness.c: B4, the tombstone interval set at 5476c3e, compiled unmodified:
 * tl_intervals_insert, tl_intervals_insert_unbounded and tl_intervals_insert_shared
 * (core/src/internal/tl_intervals.c:106-220, the splice and its union), the union
 * of two sets (:306-443), the cursor (:510-535) and the point lookup (:226-257).
 *
 * Input, every sequence of choices: two sets, built by up to NINS1 and NINS2 inserts of
 * [a, b) or [a, +inf) with a < b on PTS points that include both extremes, at a
 * seq in 1..NSEQ in any order (a union meets older sets after newer ones); the
 * first set lives in a shared buffer that a reader may hold while the inserts run
 * (F-043); any allocation may fail.
 *
 * Oracle: at every probe point, the largest seq of the inserts that cover it
 * (0 when none) must be what the point lookup and a forward cursor return; the
 * set must be canonical (sorted, disjoint, touching pieces only at different
 * seqs); a failed insert changes nothing; what the reader holds never changes;
 * the union gives the larger of the two sets' seqs at every point.
 */
#include "choice.h"
#include <string.h>
#include "internal/tl_intervals.h"
#include "internal/tl_rcbuf.h"

#ifndef NINS1
#define NINS1 3   /* inserts into the shared set */
#endif
#ifndef NINS2
#define NINS2 2   /* inserts into the plain set */
#endif
#define NINS (NINS1 > NINS2 ? NINS1 : NINS2)
#ifndef NSEQ
#define NSEQ 3
#endif

static int faults_on, failed;
static int fault_now(void) {
    if (!faults_on || failed) {
        return 0;
    }
    if (choose(2) == 0) {
        return 0;
    }
    failed = 1;
    return 1;
}
static void* h_malloc(void* c, size_t n) { (void)c; return fault_now() ? NULL : malloc(n); }
static void* h_calloc(void* c, size_t k, size_t n) { (void)c; return fault_now() ? NULL : calloc(k, n); }
static void* h_realloc(void* c, void* p, size_t n) { (void)c; return fault_now() ? NULL : realloc(p, n); }
static void h_free(void* c, void* p) { (void)c; free(p); }

/* the insert endpoints, and the probes: every endpoint and its neighbours */
static const tl_ts_t PTS[] = {TL_TS_MIN, -1, 0, 1, TL_TS_MAX};
#define NPTS ((unsigned)(sizeof PTS / sizeof PTS[0]))
static const tl_ts_t PROBE[] = {TL_TS_MIN, TL_TS_MIN + 1, -2, -1, 0, 1, 2, TL_TS_MAX - 1, TL_TS_MAX};
#define NPROBE (sizeof PROBE / sizeof PROBE[0])

typedef struct { tl_ts_t a, b; bool unb; tl_seq_t s; } ins_t;
typedef struct { ins_t v[NINS]; int n; } model_t;

static tl_seq_t model_at(const model_t* m, tl_ts_t x) {
    tl_seq_t r = 0;
    for (int i = 0; i < m->n; i++) {
        if (m->v[i].a <= x && (m->v[i].unb || x < m->v[i].b) && m->v[i].s > r) {
            r = m->v[i].s;
        }
    }
    return r;
}

/* the set equals the model at every probe, by the lookup and by one forward cursor */
static void check_set(const tl_interval_t* d, size_t n, const model_t* m) {
    CHECK(tl_intervals_arr_validate(d, n));
    tl_intervals_imm_t imm = {d, n};
    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, imm);
    for (size_t k = 0; k < NPROBE; k++) {
        tl_seq_t want = model_at(m, PROBE[k]);
        CHECK(tl_intervals_imm_max_seq(imm, PROBE[k]) == want);
        CHECK(tl_intervals_cursor_max_seq(&cur, PROBE[k]) == want);
    }
}

static ins_t pick_insert(void) {
    ins_t x;
    unsigned a = choose(NPTS - 1);               /* not at TL_TS_MAX: no start there */
    x.a = PTS[a];
    x.unb = choose(2) == 1;
    x.b = 0;
    if (!x.unb) {
        x.b = PTS[a + 1 + choose(NPTS - 1 - a)];  /* a < b */
    }
    x.s = 1 + choose(NSEQ);
    return x;
}

/* insert into a plain set; a failure must leave it unchanged */
static void do_insert(tl_intervals_t* iv, model_t* m, ins_t x) {
    tl_interval_t before[2 * NINS + 2];
    size_t nb = iv->len;
    CHECK(nb <= 2 * NINS + 2);
    if (nb > 0) {
        memcpy(before, iv->data, nb * sizeof before[0]);
    }
    tl_status_t st = x.unb ? tl_intervals_insert_unbounded(iv, x.a, x.s)
                           : tl_intervals_insert(iv, x.a, x.b, x.s);
    CHECK(st == TL_OK || st == TL_ENOMEM);
    if (st == TL_OK) {
        m->v[m->n++] = x;
    } else {
        CHECK(iv->len == nb && (nb == 0 || memcmp(before, iv->data, nb * sizeof before[0]) == 0));
    }
    check_set(iv->data, iv->len, m);
}

void harness(void) {
    faults_on = failed = 0;
    tl_alloc_ctx_t A;
    tl_allocator_t user = {.ctx = NULL, .malloc_fn = h_malloc, .calloc_fn = h_calloc,
                           .realloc_fn = h_realloc, .free_fn = h_free};
    tl__alloc_init(&A, &user);

    /* set 1: a shared buffer, the memtable's (tl_memtable.c:612); bounded inserts only */
    tl_rcbuf_t* rc = NULL;
    size_t len1 = 0;
    model_t m1 = {.n = 0};
    tl_rcbuf_t* held = NULL;            /* a reader's reference */
    tl_interval_t seen[2 * NINS + 2];   /* what it was given */
    size_t nseen = 0;
    unsigned n1 = choose(NINS1 + 1);
    faults_on = 1;
    for (unsigned k = 0; k < n1; k++) {
        if (held == NULL && rc != NULL && choose(2)) {
            held = tl_rcbuf_acquire(rc);
            nseen = len1;
            memcpy(seen, TL_RCBUF_DATA(rc, tl_interval_t), nseen * sizeof seen[0]);
        }
        ins_t x = pick_insert();
        if (x.unb) {                    /* bounded only: [a, TL_TS_MAX); [a, 0) stays */
            x.unb = false;
            x.b = TL_TS_MAX;
        }
        tl_interval_t before[2 * NINS + 2];
        size_t nb = len1;
        if (nb > 0) {
            memcpy(before, TL_RCBUF_DATA(rc, tl_interval_t), nb * sizeof before[0]);
        }
        tl_status_t st = tl_intervals_insert_shared(&rc, &len1, &A, x.a, x.b, x.s);
        CHECK(st == TL_OK || st == TL_ENOMEM);
        if (st == TL_OK) {
            m1.v[m1.n++] = x;
        } else {
            CHECK(len1 == nb && (nb == 0 || memcmp(before, TL_RCBUF_DATA(rc, tl_interval_t), nb * sizeof before[0]) == 0));
        }
        check_set(len1 > 0 ? TL_RCBUF_DATA(rc, tl_interval_t) : NULL, len1, &m1);
        if (held != NULL) {
            CHECK(memcmp(seen, TL_RCBUF_DATA(held, tl_interval_t), nseen * sizeof seen[0]) == 0);
        }
    }

    /* set 2: a plain set with unbounded inserts too */
    tl_intervals_t iv2;
    tl_intervals_init(&iv2, &A);
    model_t m2 = {.n = 0};
    unsigned n2 = choose(NINS2 + 1);
    for (unsigned k = 0; k < n2; k++) {
        do_insert(&iv2, &m2, pick_insert());
    }

    /* the union of the two */
    tl_intervals_t u;
    tl_intervals_init(&u, &A);
    tl_intervals_imm_t a = {len1 > 0 ? TL_RCBUF_DATA(rc, tl_interval_t) : NULL, len1};
    tl_status_t st = tl_intervals_union_imm(&u, a, tl_intervals_as_imm(&iv2));
    faults_on = 0;
    CHECK(st == TL_OK || st == TL_ENOMEM);
    if (st == TL_OK) {
        /* pointwise, the larger of the two models */
        CHECK(tl_intervals_arr_validate(u.data, u.len));
        tl_intervals_imm_t ui = tl_intervals_as_imm(&u);
        tl_intervals_cursor_t cur;
        tl_intervals_cursor_init(&cur, ui);
        for (size_t k = 0; k < NPROBE; k++) {
            tl_seq_t w1 = model_at(&m1, PROBE[k]), w2 = model_at(&m2, PROBE[k]);
            tl_seq_t want = w1 > w2 ? w1 : w2;
            CHECK(tl_intervals_imm_max_seq(ui, PROBE[k]) == want);
            CHECK(tl_intervals_cursor_max_seq(&cur, PROBE[k]) == want);
        }
    }

    tl_intervals_destroy(&u);
    tl_intervals_destroy(&iv2);
    tl_rcbuf_release(held);
    tl_rcbuf_release(rc);
    tl__alloc_destroy(&A);
}
