/* CBMC (CP12 review, written at e36001e, rerun at 5476c3e): window id, bounds and the epoch grid
 * (core/src/storage/tl_window.c, compiled unmodified), over the full int64
 * range: no domain reduction, the code does arithmetic on stamps. */
#include <stdint.h>
#include <stdbool.h>
#include "tl_window.h"
#include "tl_window.c"

extern int64_t nondet_i64(void);
extern _Bool nondet_bool(void);
extern uint32_t nondet_u32(void);

static int64_t size_any(void) {
    int64_t s = nondet_i64();
#ifdef WSIZE
    __CPROVER_assume(s == WSIZE);
#else
    __CPROVER_assume(s > 0);
#endif
    return s;
}

/* P1-P4: one epoch. */
void harness_window(void) {
    int64_t ts = nondet_i64(), size = size_any(), origin = nondet_i64();
    int64_t id = 0;
    __CPROVER_assert(tl_window_id_for_ts(ts, size, origin, &id) == TL_OK, "id ok");
    tl_ts_t s, e; bool u;
    tl_window_bounds(id, size, origin, &s, &e, &u);
    __CPROVER_assert(s <= ts && (u || ts < e), "P1 ts in its window");
    __CPROVER_assert(!u || e == TL_TS_MAX, "unbounded encodes TS_MAX");
    if (!u) {
        int64_t id2 = 0;
        tl_window_id_for_ts(e, size, origin, &id2);
        __CPROVER_assert(id2 == id + 1, "P2 end starts the next id");
        tl_ts_t s2, e2; bool u2;
        tl_window_bounds(id + 1, size, origin, &s2, &e2, &u2);
        __CPROVER_assert(s2 == e, "P2 bounds tile");
    } else {
        int64_t idm = 0;
        tl_window_id_for_ts(TL_TS_MAX, size, origin, &idm);
        __CPROVER_assert(idm == id, "P3 unbounded runs to TS_MAX");
    }
    if (s > TL_TS_MIN) {
        int64_t id0 = 0;
        tl_window_id_for_ts(s - 1, size, origin, &id0);
        __CPROVER_assert(id0 == id - 1, "P4 start - 1 is the previous id");
    }
}

#ifndef NE
#define NE 3
#endif

static void make_grid(tl_grid_t* g) {
    g->n = nondet_u32();
    __CPROVER_assume(g->n >= 1 && g->n <= NE);
    g->origin = nondet_i64();
    for (uint32_t i = 0; i < NE; i++) {
        g->e[i].start = (i == 0) ? TL_TS_MIN : nondet_i64();
        g->e[i].size = size_any();
        if (i > 0 && i < g->n) __CPROVER_assume(g->e[i].start > g->e[i - 1].start);
    }
}

/* G1-G3: tl_grid_window holds ts, stays in its epoch, and tiles. */
void harness_grid(void) {
    tl_grid_t g; make_grid(&g);
    int64_t ts = nondet_i64();
    tl_ts_t s, e; bool u;
    tl_grid_window(&g, ts, &s, &e, &u);
    uint32_t i = tl_grid_epoch(&g, ts);
    __CPROVER_assert(g.e[i].start <= ts && (i + 1 == g.n || ts < g.e[i + 1].start), "epoch holds ts");
    __CPROVER_assert(s <= ts && (u || ts < e), "G1 ts in its window");
    __CPROVER_assert(s >= g.e[i].start, "G2 window starts in the epoch");
    __CPROVER_assert(i + 1 == g.n || (!u && e <= g.e[i + 1].start), "G2 window ends by the next epoch");
    if (!u) {
        tl_ts_t s2, e2; bool u2;
        tl_grid_window(&g, e, &s2, &e2, &u2);
        __CPROVER_assert(s2 == e, "G3 windows tile");
        __CPROVER_assert(tl_grid_span(&g, ts, e) == 2, "G4 next window spans 2");
    }
    int64_t t2 = nondet_i64();
    __CPROVER_assume(t2 >= s && (u || t2 < e));
    __CPROVER_assert(tl_grid_span(&g, ts < t2 ? ts : t2, ts < t2 ? t2 : ts) == 1, "G4 same window spans 1");
}

/* S1-S3: tl_grid_split keeps the windows below b, gives [b, c) windows of w
 * aligned at b (at c when b is TS_MIN), and, with resume and c a window start
 * of g, keeps the windows from c on. */
void harness_split(void) {
    tl_grid_t g; make_grid(&g);
    int64_t b = nondet_i64(), c = nondet_i64(), w = size_any();
    bool resume = nondet_bool();
    if (resume) {
        __CPROVER_assume(b < c);
        tl_ts_t cs, ce; bool cu;
        tl_grid_window(&g, c, &cs, &ce, &cu);
        __CPROVER_assume(cs == c);   /* c is hi's window start */
    } else {
        c = TL_TS_MAX;
    }
    tl_grid_t out;
    if (!tl_grid_split(&g, b, c, resume, w, &out)) return;
    __CPROVER_assert(out.n >= 1 && out.n <= TL_GRID_MAX && out.e[0].start == TL_TS_MIN, "S0 shape");
    for (uint32_t i = 1; i < out.n; i++) __CPROVER_assert(out.e[i].start > out.e[i - 1].start, "S0 ascending");
    int64_t ts = nondet_i64();
    tl_ts_t s0, e0, s1, e1; bool u0, u1;
    tl_grid_window(&g, ts, &s0, &e0, &u0);
    tl_grid_window(&out, ts, &s1, &e1, &u1);
    if (ts < b) {
        __CPROVER_assert(s1 == s0, "S1 start below b kept");
        __CPROVER_assert(!u1 && e1 == ((u0 || e0 > b) ? b : e0), "S1 end below b kept or cut at b");
    } else if (ts < c || !resume) {
        __CPROVER_assert(s1 >= b && (u1 || e1 <= c || !resume), "S2 inside [b, c)");
    } else {
        __CPROVER_assert(s1 == s0 && u1 == u0 && (u0 || e1 == e0), "S3 from c on kept");
    }
}
