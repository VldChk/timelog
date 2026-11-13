/*
 * fuzz_ops - differential fuzz of the timelog C core against a naive oracle
 * (port of the October 2026 review's algo/fuzz.c, strict in every respect).
 *
 * Drives random append / append_batch / delete_range / delete_before / flush /
 * maint_step / compact sequences and cross-checks range / since / until /
 * equal / point / scan / count / min / max / next / prev / stats / pagespan
 * results, tl_validate(), snapshot isolation, the on_drop_handle contract
 * (exactly once, only for tombstoned records), the all-or-nothing contract
 * under injected allocation failures (a failed write, delete included, leaves
 * no trace; a failed read succeeds when called again; a failure in the
 * background worker loses nothing), tl_wait_backpressure after a write's
 * TL_EBUSY with the worker running (TL_OK when relieved, TL_EBUSY on timeout;
 * cfg 14 holds the worker so that the wait must time out), full compaction to
 * zero L0 segments and zero tombstones (also with the background worker), the
 * compaction that keeps a window's segment as it is (op_keep_window), and
 * allocation balance at close.
 *
 * Oracle model: a delete removes every record that exists at the time of the
 * delete and lies in [t1, t2). Records appended later are unaffected. This is
 * exactly the "record visible iff no tombstone with seq > record seq covers
 * it" model, evaluated eagerly. Counts must be exact; every record timestamp
 * from TL_TS_MIN to TL_TS_MAX - 1 (D5 refuses TL_TS_MAX) and every window
 * origin is legal (the review's
 * fences around F-021, F-022, F-023, F-024, F-027 are gone).
 *
 * Usage: fuzz_ops <cfg_id 0..16> <seed> <n_ops> [fault_pct [readers [l3]]]
 *        fault_pct: arm one allocation failure in that share of the write,
 *        maintenance and read calls; with the worker running it may strike
 *        whichever thread allocates next.
 *        readers (F-261): 0 to 4 reader threads. Each takes a snapshot and
 *        compares its count, or one read in 8 a full scan's multiset hash,
 *        with the model at the snapshot's op_seq: the writer records the hash
 *        and count after every write call, by the engine's op_seq. One full
 *        scan in 4 pauses until the writer has moved 1 to 200 operations, so
 *        it spans flushes, compactions and rebases. The writer's operations
 *        stay the seed's.
 *        l3 (F-261): after every operation a full scan's multiset hash and
 *        tl_count against the model; two held iterators that read a prefix and
 *        finish 1 to 500 operations later against the model of their capture;
 *        in background configurations a worker stop, started again 1 to 200
 *        operations later. cfg 15 and 16 have the last two always.
 * cfg 15: the flush storm: background, 2 or 4 KiB memtables, 256-byte pages,
 *        2 L0 segments, a wide window so merges stay long, and tl_flush in 15 %
 *        of the operations, so publishes rebase over flushes.
 * cfg 16: every tl_config_t option drawn from the seed: diff_model's draws, the
 *        mode, the waits, the unit and the ignored adaptive fields.
 * Env:   FUZZ_TRACE=1  print every op. A failure prints the last 96 ops;
 *        a run replays from (cfg, seed, n_ops, fault_pct), background runs
 *        included, except background runs with faults (the worker's timing
 *        decides which thread a fault hits).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdarg.h>
#include <pthread.h>
#include <signal.h>
#include <time.h>
#include <unistd.h>

#include "timelog/timelog.h"
#include "query/tl_pagespan_iter.h"
#include "storage/tl_page.h"      /* tl_page_builder_compute_capacity */
#include "storage/tl_window.h"    /* TL_GRID_MAX, tl_grid_t, tl_grid_window */
#include "internal/tl_timelog_internal.h"   /* op_seq and the publish counters, for the readers (F-261) */
#include "query/tl_snapshot.h"              /* tl_snapshot_seq */

/* The engine's window grid, under maint_mu (tl_compaction.c; the tests' library timelog_hooks has TL_TEST_HOOKS). */
uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap);

/*---------------------------------------------------------------------------*/
/* RNG                                                                        */
/*---------------------------------------------------------------------------*/
static uint64_t g_rng;
static uint64_t rnd(void) {
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint64_t rndn(uint64_t n) { return n ? rnd() % n : 0; }
/* A seed's generator state, mixed (F-215): rnd() only adds the golden ratio to its state, so without the mix seed s + 1
 * is seed s one draw later. */
static uint64_t seed_state(int cfg_id, uint64_t seed) {
    g_rng = seed * 0x9E3779B97F4A7C15ULL + (uint64_t)cfg_id * 1000003ULL + 1;
    return rnd();
}
static bool chance(unsigned pct) { return rndn(100) < pct; }

/*---------------------------------------------------------------------------*/
/* Run configuration                                                          */
/*---------------------------------------------------------------------------*/
typedef struct {
    int         cfg_id;
    uint64_t    seed;
    uint64_t    n_ops;
    tl_config_t cfg;
    tl_ts_t     win;            /* window size for edge generation: the engine's (tl_stats) after each full check */
    tl_ts_t     origin;
    uint32_t    epochs;         /* the engine's grid after each full check (tl_test_grid): its epochs, their starts */
    tl_ts_t     grid_origin;    /* and sizes; epoch 0 aligns at grid_origin, every other epoch at its start */
    tl_ts_t     ep_start[TL_GRID_MAX], ep_size[TL_GRID_MAX];
    int         domain;         /* 0 dense, 1 drift, 2 wide, 3 mix */
    bool        background;
    bool        hold_worker;    /* cfg 14: hold the worker at each quiesce, then tl_wait_backpressure must time out */
    bool        use_maint_step_flush; /* drain the sealed queue through maint_step rather than tl_flush */
    size_t      max_live;
    unsigned    ooo_pct;        /* OOO rate in drift mode */
    unsigned    p_flush, p_maint; /* permille of ops */
    unsigned    fault_pct;      /* % of write/maint ops with an injected allocation failure */
    unsigned    warmup_records; /* appended + flushed via maint_step before the main loop */
    size_t      wide_div;       /* wide deletes remove at most live/wide_div records */
    int         readers;        /* F-261: reader threads */
    bool        every, ext;     /* F-261: the every-op check; held iterators and worker stops in the mix */
} run_t;

static run_t G;
static tl_timelog_t* g_tl;
static bool g_trace;

/*---------------------------------------------------------------------------*/
/* Failure reporting                                                          */
/*---------------------------------------------------------------------------*/
#define OPLOG_N 96
static char g_oplog[OPLOG_N][160];
static uint64_t g_opno;

static void oplog(const char* fmt, ...) __attribute__((format(printf, 1, 2)));
static void oplog(const char* fmt, ...) {
    va_list ap; va_start(ap, fmt);
    char* dst = g_oplog[g_opno % OPLOG_N];
    int n = snprintf(dst, 160, "#%" PRIu64 " ", g_opno);
    vsnprintf(dst + n, (size_t)(160 - n), fmt, ap);
    va_end(ap);
    if (g_trace) { printf("%s\n", dst); fflush(stdout); }
    g_opno++;
}

static void die(const char* fmt, ...) __attribute__((format(printf, 1, 2), noreturn));
static void die(const char* fmt, ...) {
    va_list ap; va_start(ap, fmt);
    printf("\nFUZZ FAILURE cfg=%d seed=%" PRIu64 " ops=%" PRIu64 " fault=%u readers=%d l3=%d op#%" PRIu64 ": ",
           G.cfg_id, G.seed, G.n_ops, G.fault_pct, G.readers, G.every, g_opno);
    vprintf(fmt, ap); printf("\n");
    va_end(ap);
    printf("--- last ops ---\n");
    uint64_t start = g_opno > OPLOG_N ? g_opno - OPLOG_N : 0;
    for (uint64_t i = start; i < g_opno; i++) printf("  %s\n", g_oplog[i % OPLOG_N]);
    fflush(stdout);
    exit(1);
}

/*---------------------------------------------------------------------------*/
/* Allocator: balance accounting + fault injection                            */
/*---------------------------------------------------------------------------*/
static int64_t g_outstanding;          /* atomic */
static int g_fail_countdown;           /* atomic; >0: fail the Nth allocation from now, on whichever thread */
static bool g_fault_fired;             /* atomic */
static uint64_t n_injected;            /* atomic */

static bool should_fail(void) {
    if (__atomic_load_n(&g_fail_countdown, __ATOMIC_RELAXED) <= 0 ||
        __atomic_sub_fetch(&g_fail_countdown, 1, __ATOMIC_RELAXED) != 0)
        return false;   /* two threads may pass the load: only the one that reaches 0 fails */
    __atomic_store_n(&g_fault_fired, true, __ATOMIC_RELAXED);
    __atomic_add_fetch(&n_injected, 1, __ATOMIC_RELAXED);
    return true;
}
static void* f_malloc(void* c, size_t n) {
    (void)c; if (should_fail()) return NULL;
    void* p = malloc(n); if (p) __atomic_add_fetch(&g_outstanding, 1, __ATOMIC_RELAXED); return p;
}
static void* f_calloc(void* c, size_t k, size_t n) {
    (void)c; if (should_fail()) return NULL;
    void* p = calloc(k, n); if (p) __atomic_add_fetch(&g_outstanding, 1, __ATOMIC_RELAXED); return p;
}
static void* f_realloc(void* c, void* old, size_t n) {
    (void)c; if (should_fail()) return NULL;
    void* p = realloc(old, n);
    if (p && !old) __atomic_add_fetch(&g_outstanding, 1, __ATOMIC_RELAXED);
    return p;
}
static void f_free(void* c, void* p) {
    (void)c; if (p) __atomic_sub_fetch(&g_outstanding, 1, __ATOMIC_RELAXED); free(p);
}
static void arm(void) {
    __atomic_store_n(&g_fault_fired, false, __ATOMIC_RELAXED);
    if (G.fault_pct && chance(G.fault_pct))
        __atomic_store_n(&g_fail_countdown, 1 + (int)rndn(chance(50) ? 6 : 60), __ATOMIC_RELAXED);
}
static bool fault_fired(void) { return __atomic_load_n(&g_fault_fired, __ATOMIC_RELAXED); }
static void disarm(void) { __atomic_store_n(&g_fail_countdown, 0, __ATOMIC_RELAXED); }

/* A read under an armed fault: TL_ENOMEM is allowed when the fault fired, and then the same call must succeed.
 * `call` is evaluated twice, so it must reset what it fills. */
static uint64_t n_read_enomem;
#define READ(rc, call) do { arm(); (rc) = (call); bool f_ = fault_fired(); disarm(); \
                            if ((rc) == TL_ENOMEM && f_) { n_read_enomem++; (rc) = (call); } } while (0)

/*---------------------------------------------------------------------------*/
/* Oracle                                                                     */
/*---------------------------------------------------------------------------*/
static tl_record_t* live; static size_t live_n, live_cap;
static tl_record_t* srt;  static size_t srt_cap; static bool srt_valid;

/* handle bookkeeping (drop-callback contract) */
enum { H_NONE = 0, H_LIVE = 1, H_DELETED = 2, H_DROPPED = 3 };
#define UNIQ_BASE 1000u
static uint8_t* hstate; static tl_ts_t* hts; static size_t h_cap; static uint64_t h_next = UNIQ_BASE;
#define DUP_N 16
static int64_t dup_pending[DUP_N];
static uint64_t n_drops, n_deleted;

/* Drop callbacks are queued and validated on the main thread after the oracle
 * has been updated for the operation that triggered them. */
static pthread_mutex_t pend_mu = PTHREAD_MUTEX_INITIALIZER;
static tl_record_t* pend; static size_t pend_n, pend_cap;

/* cfg 14: the worker stands still in hold_point while the application thread fills the sealed queue. In the drop
 * callback of a compaction it holds no engine lock (they fire after the publish, in tl_compact_one), so the
 * application thread can still write and wait. */
static pthread_mutex_t hold_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t hold_cv = PTHREAD_COND_INITIALIZER;
static int g_hold;   /* under hold_mu: 0 none, 1 asked for, 2 the worker waits in hold_point */
static pthread_t g_main;

static void hold_point(void) {
    pthread_mutex_lock(&hold_mu);
    if (g_hold == 1) {
        g_hold = 2;
        pthread_cond_broadcast(&hold_cv);
        while (g_hold == 2) pthread_cond_wait(&hold_cv, &hold_mu);
    }
    pthread_mutex_unlock(&hold_mu);
}

static void on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    pthread_mutex_lock(&pend_mu);
    if (pend_n == pend_cap) { pend_cap = pend_cap ? pend_cap * 2 : 4096; pend = realloc(pend, pend_cap * sizeof(*pend)); if (!pend) abort(); }
    pend[pend_n].ts = ts; pend[pend_n].handle = h; pend_n++;
    pthread_mutex_unlock(&pend_mu);
    if (G.hold_worker && !pthread_equal(pthread_self(), g_main)) hold_point();
}

static void process_drops(void) {
    pthread_mutex_lock(&pend_mu);
    for (size_t i = 0; i < pend_n; i++) {
        tl_ts_t ts = pend[i].ts; tl_handle_t h = pend[i].handle;
        n_drops++;
        if (h < UNIQ_BASE) {
            if (h == 0 || h >= DUP_N || --dup_pending[h] < 0) {
                pthread_mutex_unlock(&pend_mu);
                die("DROP CONTRACT: on_drop for shared handle %" PRIu64 " ts=%" PRId64 " with no pending delete", h, ts);
            }
        } else {
            size_t idx = (size_t)(h - UNIQ_BASE);
            if (idx >= h_cap || hstate[idx] != H_DELETED || hts[idx] != ts) {
                pthread_mutex_unlock(&pend_mu);
                die("DROP CONTRACT: on_drop(ts=%" PRId64 ", h=%" PRIu64 ") but handle state=%d "
                    "(0=never inserted,1=LIVE,2=DELETED,3=already DROPPED) recorded ts=%" PRId64,
                    ts, h, idx < h_cap ? hstate[idx] : -1, idx < h_cap ? hts[idx] : 0);
            }
            hstate[idx] = H_DROPPED;
        }
    }
    pend_n = 0;
    pthread_mutex_unlock(&pend_mu);
}

static int cmp_rec(const void* a, const void* b) {
    const tl_record_t* x = a; const tl_record_t* y = b;
    if (x->ts != y->ts) return x->ts < y->ts ? -1 : 1;
    if (x->handle != y->handle) return x->handle < y->handle ? -1 : 1;
    return 0;
}

/* The model's multiset hash: the sum of mix() over the live records (an addition keeps equal pairs apart). */
static uint64_t g_hash;
static uint64_t mix(tl_ts_t ts, tl_handle_t h) {
    uint64_t z = (uint64_t)ts * 0x9E3779B97F4A7C15ULL ^ (h + 0x632BE59BD9B4E019ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void live_push(tl_ts_t ts, tl_handle_t h) {
    g_hash += mix(ts, h);
    if (live_n == live_cap) {
        live_cap = live_cap ? live_cap * 2 : 4096;
        live = realloc(live, live_cap * sizeof(*live));
        if (!live) abort();
    }
    live[live_n].ts = ts; live[live_n].handle = h; live_n++;
    srt_valid = false;
}

static tl_handle_t new_handle(tl_ts_t ts) {
    if (chance(3)) return 1 + rndn(DUP_N - 1);  /* shared small handle: identical (ts,h) duplicates */
    uint64_t id = h_next++;
    size_t idx = (size_t)(id - UNIQ_BASE);
    if (idx >= h_cap) {
        size_t nc = h_cap ? h_cap * 2 : 1 << 16;
        hstate = realloc(hstate, nc); hts = realloc(hts, nc * sizeof(tl_ts_t));
        if (!hstate || !hts) abort();
        memset(hstate + h_cap, 0, nc - h_cap);
        h_cap = nc;
    }
    hstate[idx] = H_LIVE; hts[idx] = ts;
    return (tl_handle_t)id;
}
static void forget_handle(tl_handle_t h) { if (h >= UNIQ_BASE) hstate[h - UNIQ_BASE] = H_NONE; }

/* Oracle delete of [t1, t2). Marks handles DELETED. */
static size_t oracle_delete(tl_ts_t t1, tl_ts_t t2) {
    size_t removed = 0;
    for (size_t i = 0; i < live_n; ) {
        if (live[i].ts >= t1 && live[i].ts < t2) {
            tl_handle_t h = live[i].handle;
            if (h < UNIQ_BASE) dup_pending[h]++;
            else hstate[h - UNIQ_BASE] = H_DELETED;
            g_hash -= mix(live[i].ts, h);
            live[i] = live[--live_n];
            removed++;
        } else i++;
    }
    n_deleted += removed;
    if (removed) srt_valid = false;
    return removed;
}

static const tl_record_t* oracle_sorted(void) {
    if (!srt_valid) {
        if (srt_cap < live_n + 1) {
            srt_cap = (live_n + 1) * 2;
            srt = realloc(srt, srt_cap * sizeof(*srt));
            if (!srt) abort();
        }
        if (live_n) {
            memcpy(srt, live, live_n * sizeof(*live));
            qsort(srt, live_n, sizeof(*srt), cmp_rec);
        }
        srt_valid = true;
    }
    return srt;
}

/* first index with ts >= t in sorted array */
static size_t lb(const tl_record_t* a, size_t n, tl_ts_t t) {
    size_t lo = 0, hi = n;
    while (lo < hi) { size_t m = lo + (hi - lo) / 2; if (a[m].ts < t) lo = m + 1; else hi = m; }
    return lo;
}

/*---------------------------------------------------------------------------*/
/* Engine result collection                                                   */
/*---------------------------------------------------------------------------*/
static tl_record_t* eb; static size_t eb_cap;

static size_t drain_iter(tl_iter_t* it, const char* what) {
    size_t n = 0; tl_record_t r; tl_status_t st;
    tl_ts_t prev = TL_TS_MIN;
    while ((st = tl_iter_next(it, &r)) == TL_OK) {
        if (n == eb_cap) { eb_cap = eb_cap ? eb_cap * 2 : 8192; eb = realloc(eb, eb_cap * sizeof(*eb)); if (!eb) abort(); }
        if (n > 0 && r.ts < prev) die("%s: iterator output not sorted: %" PRId64 " after %" PRId64, what, r.ts, prev);
        prev = r.ts;
        eb[n++] = r;
    }
    if (st != TL_EOF) die("%s: iterator returned %s", what, tl_strerror(st));
    /* EOF must be sticky */
    if (tl_iter_next(it, &r) != TL_EOF || tl_iter_next(it, &r) != TL_EOF) die("%s: iterator EOF not sticky", what);
    tl_iter_destroy(it);
    if (n) qsort(eb, n, sizeof(*eb), cmp_rec);
    return n;
}

static void expect_set(const char* what, size_t got_n, const tl_record_t* exp, size_t exp_n,
                       tl_ts_t a, tl_ts_t b) {
    if (got_n != exp_n || (exp_n && memcmp(eb, exp, exp_n * sizeof(*exp)) != 0)) {
        size_t i = 0;
        while (i < got_n && i < exp_n && cmp_rec(&eb[i], &exp[i]) == 0) i++;
        char gbuf[80] = "-", ebuf[80] = "-";
        if (i < got_n) snprintf(gbuf, sizeof gbuf, "(ts=%" PRId64 ",h=%" PRIu64 ")", eb[i].ts, eb[i].handle);
        if (i < exp_n) snprintf(ebuf, sizeof ebuf, "(ts=%" PRId64 ",h=%" PRIu64 ")", exp[i].ts, exp[i].handle);
        die("%s [%" PRId64 ", %" PRId64 "): engine returned %zu records, oracle expects %zu; first diff at sorted idx %zu: engine=%s oracle=%s",
            what, a, b, got_n, exp_n, i, gbuf, ebuf);
    }
}

static void expect_count(const char* what, uint64_t got, uint64_t want, const tl_stats_t* st,
                         tl_ts_t a, tl_ts_t b) {
    if (got == want) return;
    die("%s [%" PRId64 ", %" PRId64 "): engine count=%" PRIu64 " oracle=%" PRIu64
        " (sealed_runs=%" PRIu64 " l0=%" PRIu64 " l1=%" PRIu64 " ooo=%" PRIu64 " active=%" PRIu64 ")",
        what, a, b, got, want,
        st ? st->memtable_sealed_runs : 0, st ? st->segments_l0 : 0, st ? st->segments_l1 : 0,
        st ? st->memtable_ooo_records : 0, st ? st->memtable_active_records : 0);
}

/* Scan callback: keeps the records (not only their number and order), so a corrupted handle is seen. */
typedef struct { uint64_t n; uint64_t stop_at; tl_ts_t prev; int bad; } scan_ctx_t;
static tl_scan_decision_t scan_cb(void* c, const tl_record_t* r) {
    scan_ctx_t* s = c;
    if (s->n > 0 && r->ts < s->prev) s->bad = 1;
    if (s->n == eb_cap) { eb_cap = eb_cap ? eb_cap * 2 : 8192; eb = realloc(eb, eb_cap * sizeof(*eb)); if (!eb) abort(); }
    eb[s->n] = *r;
    s->prev = r->ts; s->n++;
    return (s->stop_at && s->n >= s->stop_at) ? TL_SCAN_STOP : TL_SCAN_CONTINUE;
}

/*---------------------------------------------------------------------------*/
/* Timestamp generation                                                       */
/*---------------------------------------------------------------------------*/
static tl_ts_t g_now, g_dense_base; static uint64_t g_dense_span;

/* D5: no record may be stored at TL_TS_MAX; the generators' TL_TS_MAX becomes
 * TL_TS_MAX - 1, the largest stamp. op_append and op_batch try TL_TS_MAX on
 * their own and expect TL_EINVAL. */
static tl_ts_t clamp_rec(tl_ts_t ts) {
    return ts == TL_TS_MAX ? TL_TS_MAX - 1 : ts;
}

static tl_ts_t sat_add(tl_ts_t a, tl_ts_t b) {
    if (b > 0 && a > TL_TS_MAX - b) return TL_TS_MAX;
    if (b < 0 && a < TL_TS_MIN - b) return TL_TS_MIN;
    return a + b;
}

static tl_ts_t gen_extreme(void) {
    switch (rndn(12)) {
    case 0: return TL_TS_MIN;
    case 1: return TL_TS_MIN + 1;
    case 2: return TL_TS_MAX;
    case 3: return TL_TS_MAX - 1;
    case 4: return 0;
    case 5: return -1;
    case 6: return 1;
    case 7: return TL_TS_MIN + 1 + (tl_ts_t)rndn(G.win > 0 ? (uint64_t)G.win : 3600000); /* the lowest window */
    case 8: return TL_TS_MAX - (tl_ts_t)rndn(1000);
    case 9: return G.origin;
    case 10: return sat_add(G.origin, -1);
    default: { /* window edge; in a grid of several epochs, one epoch's: its start or its alignment + k windows */
        tl_ts_t o = G.origin, w = G.win > 0 ? G.win : 1;
        if (G.epochs > 1) {
            uint32_t i = (uint32_t)rndn(G.epochs);
            o = i == 0 ? G.grid_origin : G.ep_start[i];
            w = G.ep_size[i];
        }
        tl_ts_t k = (tl_ts_t)rndn(40) - 20;
        tl_ts_t edge = sat_add(o, (w < (TL_TS_MAX / 64)) ? k * w : (k > 0 ? w : (k < 0 ? -w : 0)));
        return sat_add(edge, (tl_ts_t)rndn(3) - 1);
    }
    }
}

static tl_ts_t gen_ts_mode(int mode) {
    switch (mode) {
    case 0: /* dense */
        return sat_add(g_dense_base, (tl_ts_t)rndn(g_dense_span));
    case 1: { /* drift */
        if (chance(G.ooo_pct)) return sat_add(g_now, -(tl_ts_t)rndn(chance(20) ? 5000 : 200));
        if (chance(2)) g_now = sat_add(g_now, (tl_ts_t)rndn(20000));
        g_now = sat_add(g_now, (tl_ts_t)rndn(4));
        return g_now;
    }
    case 2: /* wide */
        if (chance(25)) return gen_extreme();
        return (tl_ts_t)rnd();
    default:
        return 0;
    }
}

static tl_ts_t gen_ts(void) {
    int mode = G.domain;
    if (mode == 3) { unsigned p = (unsigned)rndn(100); mode = p < 45 ? 0 : (p < 85 ? 1 : 2); }
    tl_ts_t ts = gen_ts_mode(mode);
    if (chance(2)) ts = gen_extreme();
    return clamp_rec(ts);
}

/* A timestamp useful for queries: existing ts, neighbour, extreme or random. */
static tl_ts_t gen_query_ts(const tl_record_t* s, size_t n) {
    unsigned p = (unsigned)rndn(100);
    if (n > 0 && p < 55) { tl_ts_t t = s[rndn(n)].ts; return sat_add(t, (tl_ts_t)rndn(5) - 2); }
    if (p < 70) return gen_extreme();
    if (p < 75) return (tl_ts_t)rnd();
    return gen_ts();
}

/*---------------------------------------------------------------------------*/
/* Snapshot verification                                                      */
/*---------------------------------------------------------------------------*/
static uint64_t n_checks, n_queries;

static void verify_snapshot(tl_snapshot_t* snap, const tl_record_t* s, size_t n,
                            bool current, int nq, const char* tag) {
    char what[96];
    tl_stats_t st;
    tl_status_t rc;

    READ(rc, tl_validate(snap));
    if (rc != TL_OK) die("%s: tl_validate -> %s", tag, tl_strerror(rc));
    READ(rc, tl_stats(snap, &st));
    if (rc != TL_OK) die("%s: tl_stats -> %s", tag, tl_strerror(rc));
    /* window edges follow the engine's grid: the picked window, whose grid gains epochs during the warm-up (F-104,
     * CP6d) */
    if (current && st.adaptive_window > 0) G.win = st.adaptive_window;
    if (current) G.epochs = tl_test_grid(g_tl, &G.grid_origin, G.ep_start, G.ep_size, TL_GRID_MAX);

    /* full scan */
    tl_iter_t* it = NULL;
    READ(rc, tl_iter_since(snap, TL_TS_MIN, &it));
    if (rc != TL_OK) die("%s: iter_since(MIN) -> %s", tag, tl_strerror(rc));
    snprintf(what, sizeof what, "%s full-scan", tag);
    size_t got = drain_iter(it, what);
    expect_set(what, got, s, n, TL_TS_MIN, TL_TS_MAX);

    /* counts */
    uint64_t c = 0;
    READ(rc, tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c));
    if (rc != TL_OK) die("%s: count(all) -> %s", tag, tl_strerror(rc));
    snprintf(what, sizeof what, "%s snapshot_count_range(all)", tag);
    expect_count(what, c, n, &st, TL_TS_MIN, TL_TS_MAX);
    snprintf(what, sizeof what, "%s stats.records_estimate", tag);
    expect_count(what, st.records_estimate, n, &st, TL_TS_MIN, TL_TS_MAX);

    /* stats bounds: those of the stored records (F-039); must at least enclose live data */
    if (n > 0) {
        if (st.min_ts > s[0].ts || st.max_ts < s[n - 1].ts)
            die("%s: stats bounds [%" PRId64 ", %" PRId64 "] do not enclose live data [%" PRId64 ", %" PRId64 "]",
                tag, st.min_ts, st.max_ts, s[0].ts, s[n - 1].ts);
    }

    /* min / max */
    tl_ts_t t = 0;
    READ(rc, tl_min_ts(snap, &t));
    if (n == 0) { if (rc != TL_EOF) die("%s: min_ts on empty -> %s", tag, tl_strerror(rc)); }
    else if (rc != TL_OK || t != s[0].ts) die("%s: min_ts -> %s %" PRId64 ", oracle %" PRId64, tag, tl_strerror(rc), t, s[0].ts);
    READ(rc, tl_max_ts(snap, &t));
    if (n == 0) { if (rc != TL_EOF) die("%s: max_ts on empty -> %s", tag, tl_strerror(rc)); }
    else if (rc != TL_OK || t != s[n - 1].ts) die("%s: max_ts -> %s %" PRId64 ", oracle %" PRId64, tag, tl_strerror(rc), t, s[n - 1].ts);

    for (int q = 0; q < nq; q++) {
        n_queries++;
        tl_ts_t a = gen_query_ts(s, n), b = gen_query_ts(s, n);
        if (chance(85) && a > b) { tl_ts_t x = a; a = b; b = x; }
        if (chance(10)) a = TL_TS_MIN;
        if (chance(10)) b = TL_TS_MAX;
        size_t i0 = lb(s, n, a), i1 = (a < b) ? lb(s, n, b) : i0;
        if (i1 < i0) i1 = i0;
        size_t want = (a < b) ? i1 - i0 : 0;

        /* range iter */
        READ(rc, tl_iter_range(snap, a, b, &it));
        if (rc != TL_OK) die("%s: iter_range -> %s", tag, tl_strerror(rc));
        snprintf(what, sizeof what, "%s iter_range", tag);
        got = drain_iter(it, what);
        expect_set(what, got, s + i0, want, a, b);

        /* count range */
        READ(rc, tl_snapshot_count_range(snap, a, b, 0, &c));
        if (rc != TL_OK) die("%s: count_range -> %s", tag, tl_strerror(rc));
        snprintf(what, sizeof what, "%s snapshot_count_range", tag);
        expect_count(what, c, want, &st, a, b);
        if (current) { /* one application thread: the worker never changes the visible set */
            READ(rc, tl_count_range(g_tl, a, b, &c));
            if (rc != TL_OK) die("%s: tl_count_range -> %s", tag, tl_strerror(rc));
            snprintf(what, sizeof what, "%s tl_count_range", tag);
            expect_count(what, c, want, &st, a, b);
        }

        /* scan range: the records themselves, or the count and order with an early stop */
        scan_ctx_t sc = {0, chance(30) ? 1 + rndn(5) : 0, 0, 0};
        READ(rc, (sc.n = 0, sc.bad = 0, tl_scan_range(snap, a, b, scan_cb, &sc)));
        if (rc != TL_OK) die("%s: scan_range -> %s", tag, tl_strerror(rc));
        uint64_t want_scan = (sc.stop_at && sc.stop_at < want) ? sc.stop_at : want;
        if (sc.n != want_scan || sc.bad) die("%s: scan_range [%" PRId64 ",%" PRId64 ") visited %" PRIu64 " want %" PRIu64 " bad=%d", tag, a, b, sc.n, want_scan, sc.bad);
        if (!sc.stop_at) {
            if (sc.n) qsort(eb, sc.n, sizeof(*eb), cmp_rec);
            snprintf(what, sizeof what, "%s scan_range", tag);
            expect_set(what, sc.n, s + i0, want, a, b);
        }

        /* since(a) */
        if (chance(35)) {
            READ(rc, tl_iter_since(snap, a, &it));
            if (rc != TL_OK) die("%s: iter_since -> %s", tag, tl_strerror(rc));
            snprintf(what, sizeof what, "%s iter_since", tag);
            got = drain_iter(it, what);
            expect_set(what, got, s + i0, n - i0, a, TL_TS_MAX);
            READ(rc, tl_snapshot_count_range(snap, a, 12345, 1, &c));
            if (rc != TL_OK) die("%s: count since -> %s", tag, tl_strerror(rc));
            snprintf(what, sizeof what, "%s snapshot_count_range(since)", tag);
            expect_count(what, c, n - i0, &st, a, TL_TS_MAX);
        }
        /* until(b) */
        if (chance(35)) {
            size_t j1 = lb(s, n, b);
            READ(rc, tl_iter_until(snap, b, &it));
            if (rc != TL_OK) die("%s: iter_until -> %s", tag, tl_strerror(rc));
            snprintf(what, sizeof what, "%s iter_until", tag);
            got = drain_iter(it, what);
            expect_set(what, got, s, j1, TL_TS_MIN, b);
        }

        /* point + equal at a */
        size_t p0 = i0, p1 = i0;
        while (p1 < n && s[p1].ts == a) p1++;
        READ(rc, tl_iter_point(snap, a, &it));
        if (rc != TL_OK) die("%s: iter_point -> %s", tag, tl_strerror(rc));
        snprintf(what, sizeof what, "%s iter_point", tag);
        got = drain_iter(it, what);
        expect_set(what, got, s + p0, p1 - p0, a, a);
        READ(rc, tl_iter_equal(snap, a, &it));
        if (rc != TL_OK) die("%s: iter_equal -> %s", tag, tl_strerror(rc));
        snprintf(what, sizeof what, "%s iter_equal", tag);
        got = drain_iter(it, what);
        expect_set(what, got, s + p0, p1 - p0, a, a);

        /* next / prev */
        tl_ts_t nx = 0;
        READ(rc, tl_next_ts(snap, a, &nx));
        if (p1 < n) { if (rc != TL_OK || nx != s[p1].ts) die("%s: next_ts(%" PRId64 ") -> %s %" PRId64 ", oracle %" PRId64, tag, a, tl_strerror(rc), nx, s[p1].ts); }
        else if (rc != TL_EOF) die("%s: next_ts(%" PRId64 ") -> %s %" PRId64 ", oracle EOF", tag, a, tl_strerror(rc), nx);
        READ(rc, tl_prev_ts(snap, a, &nx));
        if (i0 > 0) { if (rc != TL_OK || nx != s[i0 - 1].ts) die("%s: prev_ts(%" PRId64 ") -> %s %" PRId64 ", oracle %" PRId64, tag, a, tl_strerror(rc), nx, s[i0 - 1].ts); }
        else if (rc != TL_EOF) die("%s: prev_ts(%" PRId64 ") -> %s %" PRId64 ", oracle EOF", tag, a, tl_strerror(rc), nx);
    }

    if (current) {
        READ(rc, tl_count(g_tl, &c));
        if (rc != TL_OK) die("%s: tl_count -> %s", tag, tl_strerror(rc));
        snprintf(what, sizeof what, "%s tl_count", tag);
        expect_count(what, c, n, &st, TL_TS_MIN, TL_TS_MAX);
    }
    n_checks++;
}

/* One pagespan pass over [a, b), or over [a, +inf) (TL_PAGESPAN_T2_UNBOUNDED, F-010), where b is passed as t2 but
 * must not be read. */
static void pagespan_pass(const tl_record_t* s, size_t n, tl_ts_t a, tl_ts_t b, bool unb, uint64_t tombstones) {
    const char* what = unb ? "pagespan [a, +inf), t2 unread" : "pagespan [a, b)";
    tl_pagespan_iter_t* pit = NULL;
    tl_status_t rc;
    /* READ draws from the RNG when faults are on: only the bounded pass arms one, so every seeded run's operations
     * stay what they were before the unbounded pass existed */
    if (unb) rc = tl_pagespan_iter_open(g_tl, a, b, TL_PAGESPAN_DEFAULT | TL_PAGESPAN_T2_UNBOUNDED, NULL, &pit);
    else READ(rc, tl_pagespan_iter_open(g_tl, a, b, 0, NULL, &pit));
    if (rc != TL_OK) die("%s open -> %s", what, tl_strerror(rc));
    size_t got = 0; tl_pagespan_view_t v;
    while ((rc = tl_pagespan_iter_next(pit, &v)) == TL_OK) {
        if (v.len == 0 || v.first_ts != v.ts[0] || v.last_ts != v.ts[v.len - 1]) die("%s view invariants broken", what);
        for (uint32_t i = 0; i < v.len; i++) {
            if (v.ts[i] < a || (!unb && v.ts[i] >= b)) die("%s row ts %" PRId64 " outside [%" PRId64 ",%" PRId64 ")", what, v.ts[i], a, b);
            if (i > 0 && v.ts[i] < v.ts[i - 1]) die("%s rows not sorted", what);
            if (got == eb_cap) { eb_cap = eb_cap ? eb_cap * 2 : 8192; eb = realloc(eb, eb_cap * sizeof(*eb)); if (!eb) abort(); }
            eb[got].ts = v.ts[i]; eb[got].handle = v.h[i]; got++;
        }
        tl_pagespan_view_release(&v);
    }
    if (rc != TL_EOF) die("%s next -> %s", what, tl_strerror(rc));
    tl_pagespan_iter_close(pit);
    if (got) qsort(eb, got, sizeof(*eb), cmp_rec);
    size_t i0 = lb(s, n, a), i1 = unb ? n : (a < b) ? lb(s, n, b) : i0;
    size_t want = i1 - i0;
    if (tombstones == 0) {
        /* no tombstones anywhere => every physical row is visible */
        expect_set(unb ? "pagespan [a, +inf), t2 unread (segment rows, no tombstones)" : "pagespan(segment rows, no tombstones)",
                   got, s + i0, want, a, b);
    } else {
        /* physical rows must be a superset of visible rows */
        size_t j = 0;
        for (size_t i = i0; i < i1; i++) {
            while (j < got && cmp_rec(&eb[j], &s[i]) < 0) j++;
            if (j >= got || cmp_rec(&eb[j], &s[i]) != 0)
                die("%s [%" PRId64 ",%" PRId64 "): visible record (ts=%" PRId64 ",h=%" PRIu64 ") missing from physical rows", what, a, b, s[i].ts, s[i].handle);
            j++;
        }
    }
}

/* Pagespan check: only meaningful when all data is in segments. The unbounded pass must also yield the records at
 * TL_TS_MAX, which no bounded pass can; it passes t2 = a, so a read of t2 the flag should stop empties its range. */
static void verify_pagespans(const tl_record_t* s, size_t n) {
    tl_snapshot_t* snap = NULL; tl_stats_t st;
    if (tl_snapshot_acquire(g_tl, &snap) != TL_OK) die("snapshot acquire failed");
    tl_stats(snap, &st);
    tl_snapshot_release(snap);
    if (st.memtable_active_records || st.memtable_ooo_records || st.memtable_sealed_runs) return;

    tl_ts_t a = gen_query_ts(s, n), b = gen_query_ts(s, n);
    if (a > b) { tl_ts_t x = a; a = b; b = x; }
    if (chance(30)) { a = TL_TS_MIN; b = TL_TS_MAX; }
    pagespan_pass(s, n, a, b, false, st.tombstone_count);
    pagespan_pass(s, n, a, a, true, st.tombstone_count);
}

/*---------------------------------------------------------------------------*/
/* Long-lived snapshots (isolation)                                           */
/*---------------------------------------------------------------------------*/
#define HELD_N 3
static struct { tl_snapshot_t* snap; tl_record_t* copy; size_t n; uint64_t at; } held[HELD_N];

static void hold_snapshot(void) {
    int slot = (int)rndn(HELD_N);
    if (held[slot].snap) return;
    const tl_record_t* s = oracle_sorted();
    tl_snapshot_t* snap = NULL;
    tl_status_t rc;
    READ(rc, tl_snapshot_acquire(g_tl, &snap));
    if (rc != TL_OK) die("snapshot acquire -> %s", tl_strerror(rc));
    held[slot].snap = snap;
    held[slot].n = live_n;
    held[slot].copy = malloc((live_n + 1) * sizeof(tl_record_t));
    if (live_n) memcpy(held[slot].copy, s, live_n * sizeof(tl_record_t));
    held[slot].at = g_opno;
    oplog("hold snapshot slot=%d n=%zu", slot, live_n);
}

static void check_held(int slot, bool release) {
    if (!held[slot].snap) return;
    char tag[48]; snprintf(tag, sizeof tag, "held@%" PRIu64, held[slot].at);
    oplog("verify held snapshot slot=%d taken@%" PRIu64 " release=%d", slot, held[slot].at, release);
    verify_snapshot(held[slot].snap, held[slot].copy, held[slot].n, false, 3, tag);
    if (release) {
        tl_snapshot_release(held[slot].snap);
        free(held[slot].copy);
        held[slot].snap = NULL; held[slot].copy = NULL;
    }
}

static void full_check(int nq) {
    process_drops();
    const tl_record_t* s = oracle_sorted();
    tl_snapshot_t* snap = NULL;
    tl_status_t rc;
    READ(rc, tl_snapshot_acquire(g_tl, &snap));
    if (rc != TL_OK) die("snapshot acquire -> %s", tl_strerror(rc));
    oplog("check n=%zu", live_n);
    verify_snapshot(snap, s, live_n, true, nq, "cur");
    tl_snapshot_release(snap);
    if (!G.background && chance(40)) verify_pagespans(s, live_n);
    process_drops();
}

/*---------------------------------------------------------------------------*/
/* F-261: the model at each op_seq, reader threads, the every-op check, held  */
/* iterators, worker stops. None draws from the writer's generator unless l3  */
/* or cfg 15 and 16 put them in the mix.                                     */
/*---------------------------------------------------------------------------*/
static struct { uint64_t n, h; }* g_state;   /* the model after each op_seq the engine gave out */
static uint64_t g_state_seq, g_state_cap;

/* After each write call: every op_seq it took maps to the model now (a failed one keeps the state before it). */
static void note_seq(void) {
    while (g_state_seq < g_tl->op_seq) {
        if (++g_state_seq >= g_state_cap) {
            g_state_cap = g_state_cap ? 2 * g_state_cap : 4096;
            g_state = realloc(g_state, g_state_cap * sizeof *g_state);
            if (!g_state) abort();
        }
        g_state[g_state_seq].n = live_n;
        g_state[g_state_seq].h = g_hash;
    }
}

typedef struct { uint64_t seq, n, h; bool full; } rres_t;   /* seq UINT64_MAX: an error, n its status */
static pthread_mutex_t rq_mu = PTHREAD_MUTEX_INITIALIZER;
static rres_t* rq; static size_t rq_n, rq_cap;
static pthread_t g_rthreads[4];
static bool g_rstop;                                         /* atomic */
static bool g_rfaults;                                       /* set before the readers start: faults may fail a read */
static uint64_t g_wops;                                      /* atomic: the writer's operations, for a paused scan */
static uint64_t n_rcount, n_rscan, n_rpaused, n_rspan_flush, n_rspan_compact;   /* atomic */

static size_t rpush(rres_t x) {   /* returns the queue's length */
    pthread_mutex_lock(&rq_mu);
    if (rq_n == rq_cap) { rq_cap = rq_cap ? 2 * rq_cap : 4096; rq = realloc(rq, rq_cap * sizeof *rq); if (!rq) abort(); }
    rq[rq_n++] = x;
    size_t n = rq_n;
    pthread_mutex_unlock(&rq_mu);
    return n;
}
static void* reader(void* arg) {
    uint64_t r = (uintptr_t)arg * 0x9E3779B97F4A7C15ULL + 1;
    tl_timelog_t* tl = g_tl;   /* set before the readers start */
    while (tl && !__atomic_load_n(&g_rstop, __ATOMIC_ACQUIRE)) {
        r ^= r << 13, r ^= r >> 7, r ^= r << 17;
        tl_snapshot_t* snap = NULL;
        tl_status_t st = tl_snapshot_acquire(tl, &snap);
        rres_t x = {snap ? tl_snapshot_seq(snap) : 0, 0, 0, r % 8 == 0};
        uint64_t f0 = tl_atomic_load_u64(&tl->flushes_total, TL_MO_SEQ_CST);
        uint64_t c0 = tl_atomic_load_u64(&tl->compactions_total, TL_MO_SEQ_CST);
        if (st == TL_OK && !x.full) st = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &x.n);
        else if (st == TL_OK) {   /* a full scan; one in 4 pauses at a random row until the writer has moved on */
            tl_iter_t* it = NULL;
            tl_record_t rec;
            uint64_t at = (r >> 24) % 4 ? UINT64_MAX : (r >> 8) % 64;
            if ((st = tl_iter_since(snap, TL_TS_MIN, &it)) == TL_OK) {
                while ((st = tl_iter_next(it, &rec)) == TL_OK) {
                    x.h += mix(rec.ts, rec.handle);
                    if (x.n++ != at) continue;
                    uint64_t until = __atomic_load_n(&g_wops, __ATOMIC_ACQUIRE) + 1 + (r >> 16) % 200;
                    while (__atomic_load_n(&g_wops, __ATOMIC_ACQUIRE) < until && !__atomic_load_n(&g_rstop, __ATOMIC_ACQUIRE))
                        nanosleep(&(struct timespec){0, 50000}, NULL);
                    __atomic_add_fetch(&n_rpaused, 1, __ATOMIC_RELAXED);
                }
                st = st == TL_EOF ? TL_OK : st;
                tl_iter_destroy(it);
            }
            __atomic_add_fetch(&n_rspan_flush, tl_atomic_load_u64(&tl->flushes_total, TL_MO_SEQ_CST) != f0, __ATOMIC_RELAXED);
            __atomic_add_fetch(&n_rspan_compact, tl_atomic_load_u64(&tl->compactions_total, TL_MO_SEQ_CST) != c0, __ATOMIC_RELAXED);
        }
        if (snap) tl_snapshot_release(snap);
        if (st == TL_ENOMEM && g_rfaults) continue;   /* an injected fault: this read says nothing */
        if (st != TL_OK) x = (rres_t){UINT64_MAX, (uint64_t)st, 0, false};
        __atomic_add_fetch(x.full ? &n_rscan : &n_rcount, 1, __ATOMIC_RELAXED);
        if (rpush(x) > 200000) nanosleep(&(struct timespec){0, 1000000}, NULL);   /* the writer is in a long call */
    }
    return NULL;
}
/* Each queued reader result against the model at its snapshot's op_seq; all: the readers have stopped. */
static void check_readers(bool all) {
    pthread_mutex_lock(&rq_mu);
    size_t w = 0;
    for (size_t i = 0; i < rq_n; i++) {
        rres_t x = rq[i];
        if (x.seq == UINT64_MAX) die("reader: a read failed: %s", tl_strerror((tl_status_t)x.n));
        if (x.seq > g_state_seq && !all) { rq[w++] = x; continue; }
        if (x.seq > g_state_seq) die("reader: a snapshot at op_seq %" PRIu64 ", past every write", x.seq);
        if (x.n != g_state[x.seq].n || (x.full && x.h != g_state[x.seq].h))
            die("reader: the snapshot at op_seq %" PRIu64 " %s %" PRIu64 " records, the model then %" PRIu64 "%s", x.seq,
                x.full ? "scanned" : "counted", x.n, g_state[x.seq].n,
                x.full && x.n == g_state[x.seq].n ? " (equal counts, the records differ)" : "");
    }
    rq_n = w;
    pthread_mutex_unlock(&rq_mu);
}
static void readers_start(void) {
    g_rfaults = G.fault_pct > 0;
    for (int i = 0; i < G.readers; i++)
        if (pthread_create(&g_rthreads[i], NULL, reader, (void*)(uintptr_t)(G.seed * 8 + (uint64_t)i))) die("pthread_create");
}
static void readers_stop(void) {
    __atomic_store_n(&g_rstop, true, __ATOMIC_RELEASE);
    for (int i = 0; i < G.readers; i++) pthread_join(g_rthreads[i], NULL);
    check_readers(true);
}

/* l3: the whole log after each operation, by hash, and tl_count; a miss runs full_check for the first difference. */
static uint64_t n_every;
static void every_op(void) {
    tl_snapshot_t* snap = NULL; tl_iter_t* it = NULL; tl_record_t r;
    uint64_t h = 0, n = 0, c = 0;
    n_every++;
    if (tl_snapshot_acquire(g_tl, &snap) != TL_OK || tl_iter_since(snap, TL_TS_MIN, &it) != TL_OK) die("every_op: no read");
    while (tl_iter_next(it, &r) == TL_OK) h += mix(r.ts, r.handle), n++;
    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_status_t st = tl_count(g_tl, &c);
    if (n != live_n || h != g_hash || st != TL_OK || c != live_n) {
        full_check(0);
        die("every_op: a full scan holds %" PRIu64 " records, tl_count %" PRIu64 ", the model %zu", n, c, live_n);
    }
}

/* l3: two held iterators read a prefix of their snapshot, then the rest 1 to 500 operations later: every row, in order,
 * the model of their capture, across writes, flushes, compactions and rebases. */
#define HIT_N 2
static struct { tl_snapshot_t* snap; tl_iter_t* it; tl_record_t* copy; tl_record_t* rows; size_t n, got; uint64_t due; } hit[HIT_N];
static uint64_t n_hit;
static void hit_read(int k, size_t m) {   /* m more rows, or to the end */
    tl_record_t r;
    tl_status_t st = TL_OK;
    while (m-- > 0 && (st = tl_iter_next(hit[k].it, &r)) == TL_OK) {
        if (hit[k].got > hit[k].n) die("held iterator: more rows than its capture's %zu", hit[k].n);
        if (hit[k].got && r.ts < hit[k].rows[hit[k].got - 1].ts) die("held iterator: %" PRId64 " after %" PRId64, r.ts, hit[k].rows[hit[k].got - 1].ts);
        hit[k].rows[hit[k].got++] = r;
    }
    if (st != TL_OK && st != TL_EOF) die("held iterator: tl_iter_next -> %s", tl_strerror(st));
}
static void held_iter_open(void) {
    int k = (int)rndn(HIT_N);
    if (hit[k].snap) return;
    const tl_record_t* s = oracle_sorted();
    hit[k].n = live_n, hit[k].got = 0, hit[k].due = g_opno + 1 + rndn(500);
    hit[k].copy = malloc((live_n + 1) * sizeof *s), hit[k].rows = malloc((live_n + 2) * sizeof *s);
    if (!hit[k].copy || !hit[k].rows) abort();
    if (live_n) memcpy(hit[k].copy, s, live_n * sizeof *s);
    if (tl_snapshot_acquire(g_tl, &hit[k].snap) != TL_OK || tl_iter_since(hit[k].snap, TL_TS_MIN, &hit[k].it) != TL_OK)
        die("held iterator: no snapshot or iterator");
    oplog("held iterator %d opens on %zu records", k, live_n);
    hit_read(k, rndn(live_n + 1));
}
static void held_iter_finish(bool all) {
    for (int k = 0; k < HIT_N; k++) {
        if (!hit[k].snap || (!all && g_opno < hit[k].due)) continue;
        oplog("held iterator %d finishes after %zu rows", k, hit[k].got);
        hit_read(k, SIZE_MAX);
        if (hit[k].got > eb_cap) { eb_cap = hit[k].got; eb = realloc(eb, eb_cap * sizeof(*eb)); if (!eb) abort(); }
        if (hit[k].got) memcpy(eb, hit[k].rows, hit[k].got * sizeof(*eb)), qsort(eb, hit[k].got, sizeof(*eb), cmp_rec);
        expect_set("held iterator", hit[k].got, hit[k].copy, hit[k].n, TL_TS_MIN, TL_TS_MAX);
        tl_iter_destroy(hit[k].it);
        tl_snapshot_release(hit[k].snap);
        free(hit[k].copy), free(hit[k].rows);
        hit[k].snap = NULL, n_hit++;
    }
}

/* l3, background: stop the worker; it starts again 1 to 200 operations later. Sealed rows stay readable meanwhile.
 * Half the starts in the loop stop it again, after its first flush or a random spin, so the stop lands in its drain
 * with rows still queued, as f087's cyclers do: a stop that dropped the memrun it would flush next or the oldest one
 * queued loses rows the next read sees (F-087). n_stops_sealed: the stops that found sealed rows. */
static uint64_t n_stops, n_stops_sealed, restart_at;   /* restart_at: the worker is stopped until then */
static tl_stats_t stats_or_zero(void) {   /* zero when an injected fault fails the read */
    tl_snapshot_t* snap = NULL; tl_stats_t stt = {0};
    if (tl_snapshot_acquire(g_tl, &snap) == TL_OK) { (void)tl_stats(snap, &stt); tl_snapshot_release(snap); }
    return stt;
}
static void worker_toggle(void) {
    if (!G.background || G.hold_worker || restart_at) return;
    oplog("worker stop");
    n_stops_sealed += stats_or_zero().memtable_sealed_runs > 0;
    if (tl_maint_stop(g_tl) != TL_OK) die("tl_maint_stop failed");
    restart_at = g_opno + 1 + rndn(200), n_stops++;
}
static void worker_restart(bool bounce) {
    if (!restart_at) return;
    oplog("worker start");
    uint64_t flushes = stats_or_zero().flushes_total;
    if (tl_maint_start(g_tl) != TL_OK) die("tl_maint_start failed");
    restart_at = 0;
    if (bounce && chance(50)) {
        if (chance(50))
            for (int w = 0; w < 50 && stats_or_zero().flushes_total == flushes; w++) nanosleep(&(struct timespec){0, 100000}, NULL);
        else
            for (volatile uint64_t spin = rndn(200000); spin > 0; spin--) {}
        worker_toggle();
    }
}

/*---------------------------------------------------------------------------*/
/* Engine operations                                                          */
/*---------------------------------------------------------------------------*/
static uint64_t n_ebusy, n_append, n_batch, n_del, n_flush, n_step, n_enomem;

/* Returns the status; dies on anything the contract does not allow. */
static tl_status_t do_maint_step(void) {
    arm();
    tl_status_t st = tl_maint_step(g_tl);
    bool fired = fault_fired(); disarm();
    n_step++;
    if (st == TL_ENOMEM && fired) n_enomem++;
    else if (st != TL_OK && st != TL_EOF) die("tl_maint_step -> %s (fault injected=%d)", tl_strerror(st), fired);
    process_drops();
    return st;
}

static tl_status_t do_flush(void) {
    arm();
    tl_status_t st = tl_flush(g_tl);
    bool fired = fault_fired(); disarm();
    n_flush++;
    if (st == TL_ENOMEM && fired) n_enomem++;
    else if (st != TL_OK)
        die("tl_flush -> %s (fault injected=%d)", tl_strerror(st), fired);
    process_drops();
    return st;
}

static uint64_t n_bpwait_ok, n_bpwait_busy;

static void relieve(void) {
    if (G.background) {   /* F-003: wait outside the write, as a binding does; no oplog: g_opno must not hang on timing */
        arm();
        tl_status_t st = tl_wait_backpressure(g_tl, 5);
        disarm();
        if (st == TL_OK) n_bpwait_ok++;
        else if (st == TL_EBUSY) n_bpwait_busy++;   /* a timeout, or a seal that failed: the records stay stored */
        else die("tl_wait_backpressure -> %s, want TL_OK or TL_EBUSY", tl_strerror(st));
        process_drops();
        return;
    }
    /* sealed queue full in manual mode: flush one way or the other */
    if (G.use_maint_step_flush || chance(50)) {
        for (int i = 0; i < 16; i++) { if (do_maint_step() != TL_OK) break; }
    } else {
        do_flush();
    }
}

/* After a write that stored its records: count a TL_EBUSY and relieve it 70 % of the time. A background run draws on
 * every write, so its operation stream does not depend on when the worker made room (cp0-c-13: a printed seed replays
 * it); a manual run, where TL_EBUSY is deterministic, keeps its stream. */
static void after_write(tl_status_t st) {
    bool r = G.background && chance(70);
    if (st != TL_EBUSY) return;
    n_ebusy++;
    if (G.background ? r : chance(70)) relieve();
}

static void op_append(void) {
    tl_ts_t ts = chance(2) ? TL_TS_MAX : gen_ts();
    tl_handle_t h = new_handle(ts);
    oplog("append ts=%" PRId64 " h=%" PRIu64, ts, h);
    arm();
    tl_status_t st = tl_append(g_tl, ts, h);
    bool fired = fault_fired(); disarm();
    n_append++;
    if (ts == TL_TS_MAX) {                     /* D5: refused, nothing stored */
        if (st != TL_EINVAL) die("tl_append at TL_TS_MAX -> %s, want TL_EINVAL (D5)", tl_strerror(st));
        forget_handle(h);
    } else if (st == TL_OK || st == TL_EBUSY) {
        live_push(ts, h);
        process_drops();
        after_write(st);
    } else if (st == TL_ENOMEM && fired) {
        n_enomem++; forget_handle(h);          /* contract: nothing inserted */
        process_drops();
    } else die("tl_append -> %s (fault injected=%d)", tl_strerror(st), fired);
    note_seq();
}

static tl_record_t batch_buf[4096];
static void op_batch(void) {
    size_t n = 1 + (size_t)rndn(chance(10) ? 2500 : 120);
    bool sorted = chance(50);
    int mode = G.domain == 3 ? (int)rndn(2) : G.domain;
    for (size_t i = 0; i < n; i++) {
        batch_buf[i].ts = clamp_rec(chance(3) ? gen_extreme() : gen_ts_mode(mode));
    }
    bool tsmax = chance(2);                    /* D5: one record at TL_TS_MAX refuses the whole batch */
    if (tsmax) batch_buf[rndn(n)].ts = TL_TS_MAX;
    if (sorted) qsort(batch_buf, n, sizeof(batch_buf[0]), cmp_rec);
    for (size_t i = 0; i < n; i++) batch_buf[i].handle = new_handle(batch_buf[i].ts);
    oplog("append_batch n=%zu sorted=%d first=%" PRId64 " last=%" PRId64, n, sorted, batch_buf[0].ts, batch_buf[n - 1].ts);
    arm();
    tl_status_t st = tl_append_batch(g_tl, batch_buf, n, chance(50) ? TL_APPEND_HINT_MOSTLY_IN_ORDER : 0);
    bool fired = fault_fired(); disarm();
    n_batch++;
    if (tsmax) {
        if (st != TL_EINVAL) die("tl_append_batch with a record at TL_TS_MAX -> %s, want TL_EINVAL (D5)", tl_strerror(st));
        for (size_t i = 0; i < n; i++) forget_handle(batch_buf[i].handle);
    } else if (st == TL_OK || st == TL_EBUSY) {
        for (size_t i = 0; i < n; i++) live_push(batch_buf[i].ts, batch_buf[i].handle);
        process_drops();
        after_write(st);
    } else if (st == TL_ENOMEM && fired) {
        n_enomem++;                            /* contract: all-or-nothing */
        for (size_t i = 0; i < n; i++) forget_handle(batch_buf[i].handle);
        process_drops();
    } else die("tl_append_batch -> %s (fault injected=%d)", tl_strerror(st), fired);
    note_seq();
}

static void engine_delete(tl_ts_t t1, tl_ts_t t2, bool before) {
    bool use_before = before && t1 == TL_TS_MIN;
    if (use_before) oplog("delete_before cutoff=%" PRId64, t2);
    else oplog("delete_range [%" PRId64 ", %" PRId64 ")", t1, t2);
    arm();
    tl_status_t st = use_before ? tl_delete_before(g_tl, t2) : tl_delete_range(g_tl, t1, t2);
    bool fired = fault_fired(); disarm();
    if (!use_before && t1 > t2) {
        if (st != TL_EINVAL) die("delete_range(t1>t2) -> %s, expected EINVAL", tl_strerror(st));
        note_seq();
        return;
    }
    n_del++;
    if (st == TL_OK || st == TL_EBUSY) {
        if (t1 < t2) oracle_delete(t1, t2);
        process_drops();
        after_write(st);
    } else if (st == TL_ENOMEM && fired) {  /* contract: nothing applied (F-022) */
        n_enomem++;
        note_seq();
        oplog("delete failed with ENOMEM: verifying nothing was applied");
        full_check(2);
    } else die("tl_delete -> %s (fault injected=%d)", tl_strerror(st), fired);
    note_seq();
}

static void op_delete(void) {
    unsigned p = (unsigned)rndn(100);
    tl_ts_t t1, t2;
    if (live_n > 0 && p < 35) {            /* point delete of an existing ts */
        t1 = live[rndn(live_n)].ts;
        if (t1 == TL_TS_MAX) { t1 = TL_TS_MAX - 1; }
        t2 = t1 + 1;
        engine_delete(t1, t2, false);
    } else if (live_n > 0 && p < 65) {     /* small range around an existing ts */
        if (chance(50)) {                  /* ts-based: exercises boundary alignment */
            tl_ts_t c = live[rndn(live_n)].ts;
            t1 = sat_add(c, -(tl_ts_t)rndn(chance(5) ? 3000 : 40));
            t2 = sat_add(c, 1 + (tl_ts_t)rndn(chance(5) ? 3000 : 40));
        } else {                           /* index-based: bounded number of victims */
            const tl_record_t* s = oracle_sorted();
            size_t i = rndn(live_n), j = i + rndn(chance(10) ? 400 : 30);
            if (j >= live_n) j = live_n - 1;
            t1 = s[i].ts; t2 = s[j].ts;
            if (chance(50) && t2 < TL_TS_MAX) t2++;
        }
        engine_delete(t1, t2, false);
    } else if (p < 75) {                   /* delete_before: retention-style, usually a thin slice */
        tl_ts_t cut = gen_ts();
        if (live_n > 0) {
            const tl_record_t* s = oracle_sorted();
            cut = chance(97) ? s[rndn(live_n / G.wide_div + 1)].ts : s[rndn(live_n)].ts;
        }
        if (chance(3)) cut = TL_TS_MIN;
        if (chance(1)) cut = TL_TS_MAX;
        engine_delete(TL_TS_MIN, cut, true);
    } else if (p < 83) {                   /* arbitrary range (maybe inverted / empty) */
        t1 = gen_ts(); t2 = gen_ts();
        if (chance(90) && t1 > t2) { tl_ts_t x = t1; t1 = t2; t2 = x; }
        if (live_n > 200 && !chance(3)) {  /* limit damage of huge random ranges */
            const tl_record_t* s = oracle_sorted();
            size_t i = rndn(live_n), j = i + rndn(live_n / G.wide_div + 1);
            if (j >= live_n) j = live_n - 1;
            t1 = s[i].ts; t2 = s[j].ts;
        }
        engine_delete(t1, t2, false);
    } else if (p < 88) {                   /* [x, TL_TS_MAX) */
        tl_ts_t x = (live_n > 0) ? live[rndn(live_n)].ts : gen_ts();
        if (live_n > 100) { const tl_record_t* s = oracle_sorted(); x = s[live_n - 1 - rndn(live_n / G.wide_div + 1)].ts; }
        engine_delete(x, TL_TS_MAX, false);
    } else if (p < 94) {                   /* adjacent pair [a,b) [b,c) */
        tl_ts_t a = gen_ts();
        tl_ts_t b = sat_add(a, (tl_ts_t)rndn(50)), c = sat_add(b, (tl_ts_t)rndn(50));
        engine_delete(a, b, false);
        engine_delete(b, c, false);
    } else {                               /* empty */
        t1 = gen_ts();
        engine_delete(t1, t1, false);
    }
}

static void op_flush(void) {
    if (G.use_maint_step_flush && !G.background) {
        /* drain the sealed queue through maint_step; only sometimes follow up with tl_flush */
        oplog("maint_step drain");
        for (int i = 0; i < 16; i++) { if (do_maint_step() != TL_OK) break; }
        if (!chance(30)) return;
    }
    oplog("flush");
    do_flush();
}

static void op_maint(void) {
    if (G.background) { tl_compact(g_tl); return; }
    unsigned p = (unsigned)rndn(100);
    if (p < 40) {
        oplog("maint_step x1");
        do_maint_step();
    } else if (p < 75) {
        oplog("maint_step until EOF");
        tl_status_t st = TL_OK;
        for (int i = 0; i < 400 && st == TL_OK; i++) st = do_maint_step();
        if (st == TL_EOF && G.cfg.delete_debt_threshold == 0.0) {
            /* maint_step said "no work": the L0 trigger must be satisfied */
            tl_snapshot_t* snap = NULL; tl_stats_t stt;
            if (tl_snapshot_acquire(g_tl, &snap) != TL_OK) die("snapshot acquire failed");
            tl_stats(snap, &stt); tl_snapshot_release(snap);
            size_t lim = G.cfg.max_delta_segments ? G.cfg.max_delta_segments : 8;
            if (stt.memtable_sealed_runs != 0 || stt.segments_l0 >= lim)
                die("maint_step returned EOF with sealed_runs=%" PRIu64 " l0=%" PRIu64 " (max_delta_segments=%zu)",
                    stt.memtable_sealed_runs, stt.segments_l0, lim);
        }
    } else {
        oplog("compact + maint_step until EOF");
        tl_compact(g_tl);
        for (int i = 0; i < 400; i++) { if (do_maint_step() != TL_OK) break; }
    }
}

static tl_stats_t cur_stats(void) {
    tl_snapshot_t* snap = NULL; tl_stats_t stt;
    if (tl_snapshot_acquire(g_tl, &snap) != TL_OK || tl_stats(snap, &stt) != TL_OK) die("snapshot acquire / stats failed");
    tl_snapshot_release(snap);
    return stt;
}

static size_t undropped(void) { /* deleted records whose drop callback has not been seen yet */
    process_drops();
    size_t k = 0;
    for (size_t i = 0; i < (size_t)(h_next - UNIQ_BASE); i++) k += hstate[i] == H_DELETED;
    for (int i = 1; i < DUP_N; i++) k += (size_t)dup_pending[i];
    return k;
}

static void msleep(long ms) { struct timespec t = {ms / 1000, (ms % 1000) * 1000000L}; nanosleep(&t, NULL); }

/* Background mode: one synchronous flush while the memtable holds data, compaction requests, and the worker must
 * converge and report every drop. */
static void converge_background(void) {
    uint64_t prev = UINT64_MAX; int idle = 0;
    for (;;) {
        tl_stats_t stt = cur_stats();
        uint64_t in_mem = stt.memtable_active_records + stt.memtable_ooo_records + stt.memtable_sealed_runs;
        if (in_mem == 0 && stt.segments_l0 == 0 && stt.tombstone_count == 0) break;
        if (in_mem > 0 || (stt.tombstone_count > 0 && stt.segments_l0 == 0)) {
            tl_status_t st = tl_flush(g_tl);
            if (st != TL_OK) die("quiesce tl_flush -> %s", tl_strerror(st));
        }
        if (tl_compact(g_tl) != TL_OK) die("quiesce tl_compact failed");
        uint64_t left = in_mem + stt.segments_l0 + stt.tombstone_count;
        if (left < prev) { prev = left; idle = 0; }
        else if (++idle > 8000)
            die("quiesce: the worker made no progress for 8 s: in_mem=%" PRIu64 " l0=%" PRIu64 " tombstones=%" PRIu64,
                in_mem, stt.segments_l0, stt.tombstone_count);
        msleep(1);
    }
    for (int i = 0; undropped(); i++) { /* the callbacks follow the publish on the worker thread */
        if (i > 5000) die("quiesce: %zu deleted records never reported via on_drop_handle", undropped());
        msleep(1);
    }
}

static char g_alarm_msg[200];
static void on_alarm(int sig) { (void)sig; ssize_t w = write(1, g_alarm_msg, strlen(g_alarm_msg)); (void)w; _exit(1); }

/* cfg 14, after a quiesce (the worker idle, every record in L1): a point delete of the first record, flushed, then
 * the compaction that drops it holds the worker in hold_point; the application thread fills the one sealed slot, and
 * tl_wait_backpressure(2 ms) must time out with TL_EBUSY (its timeout arm, F-188). A wait that never times out hangs
 * there, and the alarm ends the run. The delete and the fill come from the oracle, never from timing. */
static bool held_worker_wait(void) {
    const tl_record_t* s = oracle_sorted();
    if (live_n == 0 || s[0].ts == TL_TS_MAX) return false;
    tl_ts_t t1 = s[0].ts;
    oplog("held worker: delete [%" PRId64 ", +1), flush, compact; fill the sealed slot; wait 2 ms", t1);
    pthread_mutex_lock(&hold_mu); g_hold = 1; pthread_mutex_unlock(&hold_mu);
    tl_status_t st = tl_delete_range(g_tl, t1, t1 + 1);
    if (st != TL_OK && st != TL_EBUSY) die("held worker: delete_range -> %s", tl_strerror(st));
    oracle_delete(t1, t1 + 1);
    note_seq();
    if ((st = tl_flush(g_tl)) != TL_OK) die("held worker: tl_flush -> %s", tl_strerror(st));
    process_drops();
    tl_compact(g_tl);
    struct timespec dl; clock_gettime(CLOCK_REALTIME, &dl); dl.tv_sec += 30;
    pthread_mutex_lock(&hold_mu);
    while (g_hold == 1 && pthread_cond_timedwait(&hold_cv, &hold_mu, &dl) == 0) {}
    bool held = g_hold == 2;
    pthread_mutex_unlock(&hold_mu);
    if (!held) die("held worker: no drop callback on the worker within 30 s of tl_compact");
    snprintf(g_alarm_msg, sizeof g_alarm_msg, "\nFUZZ FAILURE cfg=%d seed=%" PRIu64 ": tl_wait_backpressure(2 ms) "
             "has not returned in 30 s while the worker is held: it never times out\n", G.cfg_id, G.seed);
    alarm(30);
    for (size_t i = 0, n = 16 * G.cfg.memtable_max_bytes / sizeof(tl_record_t); i < n; i++) {   /* fills the slot */
        tl_ts_t ts = gen_ts();
        tl_handle_t h = new_handle(ts);
        if ((st = tl_append(g_tl, ts, h)) != TL_OK && st != TL_EBUSY) die("held worker: tl_append -> %s", tl_strerror(st));
        live_push(ts, h);
        note_seq();
    }
    st = tl_wait_backpressure(g_tl, 2);
    alarm(0);
    if (st != TL_EBUSY) die("held worker: tl_wait_backpressure(2 ms) -> %s with the sealed slot full, want TL_EBUSY", tl_strerror(st));
    n_bpwait_busy++;
    pthread_mutex_lock(&hold_mu); g_hold = 0; pthread_cond_broadcast(&hold_cv); pthread_mutex_unlock(&hold_mu);
    process_drops();
    return true;
}

/* Flush and compact all of L0, no faults armed. */
static void compact_all(const char* tag) {
    tl_status_t st = tl_flush(g_tl); n_flush++;
    if (st != TL_OK) die("%s: tl_flush -> %s", tag, tl_strerror(st));
    process_drops();
    tl_stats_t stt = cur_stats();
    for (int round = 0; round < 100000 && stt.segments_l0 > 0; round++) {
        tl_compact(g_tl);
        st = do_maint_step();
        if (st != TL_OK) die("%s: maint_step -> %s with l0=%" PRIu64, tag, tl_strerror(st), stt.segments_l0);
        stt = cur_stats();
    }
}

static void append_at(tl_ts_t ts) {
    tl_handle_t h = new_handle(ts);
    tl_status_t st = tl_append(g_tl, ts, h);
    if (st != TL_OK && st != TL_EBUSY) die("tl_append -> %s", tl_strerror(st));
    live_push(ts, h);
    note_seq();
    n_append++;
}

/* F-103 (cp6b-a-4): the compaction that keeps a window's segment as it is. op_keep_window's setup, no fault armed:
 * with all of L0 compacted, the records of a live record's window are topped up to full pages past its newest
 * record and compacted; then 3 records past them are flushed and deleted. False when the window has no room past
 * its newest record (the newest window often holds TL_TS_MAX - 1). */
static bool keep_window_setup(size_t cap) {
    compact_all("keep window");
    const tl_record_t* s = oracle_sorted();
    tl_grid_t g;   /* a live record's window, from the engine's grid: an adaptive log's has epochs (CP6d) */
    tl_ts_t start[TL_GRID_MAX], size[TL_GRID_MAX], ws, we;
    bool unb;
    g.n = tl_test_grid(g_tl, &g.origin, start, size, TL_GRID_MAX);
    for (uint32_t i = 0; i < g.n; i++) g.e[i] = (tl_epoch_t){start[i], size[i]};
    tl_grid_window(&g, s[rndn(live_n)].ts, &ws, &we, &unb);
    size_t i0 = lb(s, live_n, ws), i1 = unb ? live_n : lb(s, live_n, we);
    tl_ts_t top = s[i1 - 1].ts;
    size_t pad = (cap - (i1 - i0) % cap) % cap;   /* then the window's records fill its pages */
    if ((uint64_t)(unb ? TL_TS_MAX : we) - (uint64_t)top <= pad + 4) return false;
    oplog("keep window: [%" PRId64 ", %" PRId64 ") top=%" PRId64 " pad=%zu", ws, we, top, pad);
    for (size_t i = 0; i < pad; i++) append_at(++top);
    compact_all("keep window");
    tl_ts_t a = top + 1;
    for (int i = 0; i < 3; i++) append_at(++top);
    tl_status_t st = tl_flush(g_tl); n_flush++;
    if (st != TL_OK) die("keep window: tl_flush -> %s", tl_strerror(st));
    engine_delete(a, top + 1, false);
    return true;
}

/* The compaction after keep_window_setup keeps every page of the window's segment and emits nothing for the
 * window, so the segment stays in the manifest. It runs under the fault plan, with any held snapshot still pinning
 * the segment. Manual mode only (the worker would compact between the steps); skipped for pages over 256 records. */
static uint64_t n_keep_window;
static void op_keep_window(void) {
    size_t cap = tl_page_builder_compute_capacity(G.cfg.target_page_bytes);
    if (live_n == 0 || cap > 256) return;
    unsigned saved_fault = G.fault_pct;
    G.fault_pct = 0;
    bool ready = keep_window_setup(cap);
    G.fault_pct = saved_fault;
    if (!ready) return;
    tl_compact(g_tl);
    for (int i = 0; i < 400; i++) { if (do_maint_step() != TL_OK) break; }
    n_keep_window++;
}

/* Flush + compact everything, then check the strong quiescent invariants. */
static void quiesce_check(void) {
    worker_restart(false);
    oplog("quiesce: flush + full compaction");
    if (G.background) {
        converge_background();
        if (G.hold_worker && held_worker_wait()) converge_background();
        full_check(4);
        return;
    }
    unsigned saved_fault = G.fault_pct; G.fault_pct = 0;
    tl_status_t st = tl_flush(g_tl); n_flush++;
    if (st != TL_OK) die("quiesce tl_flush -> %s", tl_strerror(st));
    process_drops();
    tl_stats_t stt = cur_stats();
    for (int round = 0; round < 100000 && stt.segments_l0 > 0; round++) {
        tl_compact(g_tl);
        st = do_maint_step();
        if (st != TL_OK) die("quiesce: maint_step -> %s with l0=%" PRIu64, tl_strerror(st), stt.segments_l0);
        stt = cur_stats();
    }
    full_check(4);
    G.fault_pct = saved_fault;
    stt = cur_stats();
    if (stt.segments_l0 != 0) die("quiesce: l0 still %" PRIu64 " after full compaction", stt.segments_l0);
    if (stt.tombstone_count != 0) die("quiesce: %" PRIu64 " tombstones remain after full compaction", stt.tombstone_count);
    /* physical rows == visible rows now */
    verify_pagespans(oracle_sorted(), live_n);
    /* every deleted record must have been reported exactly once */
    if (undropped()) die("quiesce: %zu deleted records never reported via on_drop_handle (handle leak)", undropped());
}

/*---------------------------------------------------------------------------*/
/* Config table                                                               */
/*---------------------------------------------------------------------------*/
static void setup(int cfg_id, uint64_t seed) {
    memset(&G, 0, sizeof G);
    G.cfg_id = cfg_id; G.seed = seed;
    /* How many draws seed s is from seed s + 1 (the inverse of the golden ratio divides their distance): no run may
     * reach the other's stream (F-215). */
    uint64_t draws = (seed_state(cfg_id, seed + 1) - seed_state(cfg_id, seed)) * 0xF1DE83E19937733DULL;
    if (draws < (1ULL << 32) || -draws < (1ULL << 32)) die("seeds %" PRIu64 " and +1 are %" PRIu64 " draws apart", seed, draws);
    g_rng = seed_state(cfg_id, seed);
    tl_config_t* c = &G.cfg;
    tl_config_init_defaults(c);
    c->maintenance_mode = TL_MAINT_DISABLED;
    c->log_level = TL_LOG_NONE;
    c->on_drop_handle = on_drop;
    c->allocator.malloc_fn = f_malloc; c->allocator.calloc_fn = f_calloc;
    c->allocator.realloc_fn = f_realloc; c->allocator.free_fn = f_free;
    G.domain = 3; G.max_live = 12000; G.ooo_pct = 15;
    G.p_flush = 50; G.p_maint = 80; G.wide_div = 16;

    switch (cfg_id) {
    case 0: /* tiny everything, pow2 window: seal/flush/compact constantly, extremes legal */
        c->memtable_max_bytes = 2048; c->target_page_bytes = 256; c->sealed_max_runs = 2;
        c->max_delta_segments = 3; c->window_size = 64; G.max_live = 6000;
        break;
    case 1: /* OOO runs: head reaches 1024 records -> immutable runs; sealed memruns linger */
        c->memtable_max_bytes = 160 * 1024; c->ooo_budget_bytes = 120 * 1024; c->target_page_bytes = 512;
        c->sealed_max_runs = 3; c->max_delta_segments = 4; c->window_size = 1024;
        G.ooo_pct = 60; G.domain = (int)(seed % 2) ? 1 : 3; G.max_live = 30000; G.wide_div = 48;
        G.p_flush = 3; G.p_maint = 12;
        break;
    case 2: /* non-pow2 window, positive origin, all compaction caps (F-023 with open-ended deletes) */
        c->memtable_max_bytes = 8 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 4;
        c->window_size = 1000; c->window_origin = 137;
        c->max_compaction_inputs = 2; c->max_compaction_windows = 3; c->compaction_target_bytes = 4096;
        break;
    case 3: /* negative origin, delete-debt trigger (F-023 at the top of the domain) */
        c->memtable_max_bytes = 6 * 1024; c->target_page_bytes = 300; c->max_delta_segments = 5;
        c->window_size = 3600; c->window_origin = -5000; c->delete_debt_threshold = 0.2;
        break;
    case 4: /* adaptive segmentation (parameters vary with the seed) */
        c->memtable_max_bytes = 4 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 3;
        c->window_size = 4096;
        c->adaptive.target_records = (uint64_t[]){16, 64, 1000}[seed % 3];
        c->adaptive.min_window = 16; c->adaptive.max_window = 1 << 20;
        c->adaptive.window_quantum = (tl_ts_t[]){0, 16, 1000}[(seed / 3) % 3];
        c->adaptive.alpha = (seed % 2) ? 0.5 : 0.1; c->adaptive.warmup_flushes = 1 + (uint32_t)(seed % 3);
        c->adaptive.hysteresis_pct = (seed % 2) ? 10 : 0; c->adaptive.stale_flushes = (seed % 4 == 3) ? 2 : 0;
        c->adaptive.failure_backoff_threshold = 2; c->adaptive.failure_backoff_pct = 50;
        G.use_maint_step_flush = true; G.domain = (int)(seed % 3) == 0 ? 0 : 1;
        G.warmup_records = 1200;
        break;
    case 5: /* background maintenance */
        c->maintenance_mode = TL_MAINT_BACKGROUND; G.background = true;
        c->memtable_max_bytes = 16 * 1024; c->target_page_bytes = 512; c->max_delta_segments = 4;
        c->window_size = 256; c->sealed_wait_ms = (seed % 2) ? 20 : 0; c->maintenance_wakeup_ms = 2;
        c->delete_debt_threshold = (seed % 2) ? 0.1 : 0.0;
        break;
    case 6: /* shipped defaults (1 MiB memtable, 64 KiB pages, the window from the data: an hour in ms until the
             * first estimate), manual */
        G.domain = 1; G.ooo_pct = 20; G.max_live = 60000; G.wide_div = 64;
        G.p_flush = 2; G.p_maint = 10;
        break;
    case 7: /* enormous pow2 window: everything lands in <= 4 windows */
        c->memtable_max_bytes = 4 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 2;
        c->window_size = (tl_ts_t)1 << 62; G.domain = (int)(seed % 2) ? 2 : 3;
        break;
    case 8: /* window_size = 1: one L1 segment per distinct timestamp; the top window a record reaches is
             * [TL_TS_MAX - 1, TL_TS_MAX) (F-027, D5) */
        c->memtable_max_bytes = 3 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 3;
        c->window_size = 1; G.domain = 0; G.max_live = 3000;
        break;
    case 9: /* delete heavy, tiny L0 bound, delete debt, single sealed slot */
        c->memtable_max_bytes = 3 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 2;
        c->window_size = 128; c->delete_debt_threshold = 0.05; c->sealed_max_runs = 1;
        break;
    case 10: /* OOO runs + background, the default window: the picker beside the worker (cp6d-c-4) */
        c->maintenance_mode = TL_MAINT_BACKGROUND; G.background = true;
        c->memtable_max_bytes = 160 * 1024; c->ooo_budget_bytes = 120 * 1024; c->target_page_bytes = 1024;
        c->max_delta_segments = 3; c->maintenance_wakeup_ms = 1;
        G.ooo_pct = 60; G.domain = 1; G.max_live = 30000;
        G.p_flush = 3; G.p_maint = 10;
        break;
    case 11: /* minimum pages, wide sealed queue, second unit: the window from the data, an hour in s until the first
              * estimate */
        c->time_unit = TL_TIME_S;
        c->memtable_max_bytes = 1024; c->target_page_bytes = 256; c->sealed_max_runs = 8;
        c->max_delta_segments = 6; G.domain = 3; G.max_live = 4000;
        G.p_flush = 15; G.p_maint = 60;
        break;
    case 12: /* window 1, origin -1, delete debt: the debt scan reaches window id INT64_MAX (F-025) */
        c->memtable_max_bytes = 3 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 3;
        c->window_size = 1; c->window_origin = -1; c->delete_debt_threshold = 0.05;
        G.domain = 0; G.max_live = 3000;
        break;
    case 13: /* window 1 with a window cap: window-id spans wider than int64 (F-110) */
        c->memtable_max_bytes = 3 * 1024; c->target_page_bytes = 256; c->max_delta_segments = 3;
        c->window_size = 1; c->max_compaction_windows = 4;
        G.domain = 0; G.max_live = 3000;
        break;
    case 14: /* background, one sealed slot, writes that never wait: a held worker (held_worker_wait) */
        c->maintenance_mode = TL_MAINT_BACKGROUND; G.background = true; G.hold_worker = true;
        c->memtable_max_bytes = 4 * 1024; c->target_page_bytes = 256; c->sealed_max_runs = 1; c->sealed_wait_ms = 0;
        c->max_delta_segments = 4; c->window_size = 256; c->maintenance_wakeup_ms = 2;
        break;
    case 15: /* F-261, the flush storm: tl_flush in 15 % of the operations while the worker merges long windows, so a
              * flush publishes during a merge and the compaction's publish rebases over it (F-044) */
        c->maintenance_mode = TL_MAINT_BACKGROUND; G.background = true;
        c->memtable_max_bytes = (seed % 2) ? 2048 : 4096; c->target_page_bytes = 256; c->max_delta_segments = 2;
        c->window_size = (tl_ts_t)1 << 30; c->maintenance_wakeup_ms = 1; c->sealed_wait_ms = (seed % 4 < 2) ? 20 : 0;
        G.domain = (seed % 3) ? 1 : 0; G.p_flush = 150; G.p_maint = 10;
        break;
    case 16: { /* F-261: every option drawn from the seed: diff_model's draws, the mode, the waits, the unit, the six
                * adaptive fields 1.5 ignores, and the run's own mix */
        static const tl_ts_t WIN[8] = {1, 7, 64, 100, 1000, 1024, 0, (tl_ts_t)1 << 40};
        static const tl_ts_t ORG[8] = {0, 0, 0, 0, 1000, -1000, -1, 1023};
        static const size_t MEM[4] = {1024, 4096, 16384, 65536}, PAGE[4] = {256, 512, 4096, 0}, SL[4] = {1, 2, 4, 8};
        static const uint32_t WAIT[4] = {0, 1, 20, 100};
        static const double DEBT[4] = {0.0, 0.05, 0.2, 0.5};
        c->maintenance_mode = rndn(2) ? TL_MAINT_BACKGROUND : TL_MAINT_DISABLED;
        G.background = c->maintenance_mode == TL_MAINT_BACKGROUND;
        c->time_unit = (tl_time_unit_t)rndn(4);
        c->window_size = WIN[rndn(8)]; c->window_origin = ORG[rndn(8)];
        c->memtable_max_bytes = MEM[rndn(4)];
        if (rndn(2)) c->ooo_budget_bytes = c->memtable_max_bytes / 4 * (2 + rndn(2));
        c->target_page_bytes = PAGE[rndn(4)]; c->sealed_max_runs = SL[rndn(4)]; c->max_delta_segments = SL[rndn(4)];
        c->delete_debt_threshold = DEBT[rndn(4)];
        if (rndn(4) == 0) c->max_compaction_windows = 1 + (uint32_t)rndn(4);
        if (rndn(6) == 0) c->max_compaction_inputs = 2;
        if (rndn(8) == 0) c->compaction_target_bytes = 4096;
        c->sealed_wait_ms = WAIT[rndn(4)]; c->maintenance_wakeup_ms = WAIT[1 + rndn(3)];
        if (rndn(3) == 0) {
            c->adaptive.target_records = 16u << rndn(7); c->adaptive.window_quantum = (tl_ts_t[]){0, 16, 1000}[rndn(3)];
            c->adaptive.min_window = rndn(2) ? 0 : 8; c->adaptive.max_window = rndn(2) ? 0 : (tl_ts_t)1 << 40;
        }
        c->adaptive.alpha = rndn(2) ? 0.5 : 0.1; c->adaptive.hysteresis_pct = (uint32_t)rndn(101);
        c->adaptive.warmup_flushes = (uint32_t)rndn(4); c->adaptive.stale_flushes = (uint32_t)rndn(4);
        c->adaptive.failure_backoff_threshold = (uint32_t)rndn(4); c->adaptive.failure_backoff_pct = (uint32_t)rndn(101);
        G.domain = (int)rndn(4); G.ooo_pct = (unsigned)rndn(70); G.max_live = 2000 + rndn(20000);
        G.p_flush = 1 + (unsigned)rndn(60); G.p_maint = 1 + (unsigned)rndn(80); G.wide_div = 8 + rndn(56);
        break;
    }
    default:
        fprintf(stderr, "unknown cfg id\n"); exit(2);
    }
    G.win = c->window_size ? c->window_size : (tl_ts_t[]){3600, 3600000, 3600000000LL, 3600000000000LL}[c->time_unit];
    G.origin = c->window_origin;

    /* domain parameters */
    g_dense_span = (uint64_t[]){64, 500, 4000, 40000}[rndn(4)];
    switch (rndn(4)) {
    case 0: g_dense_base = 0; break;
    case 1: g_dense_base = -(tl_ts_t)(g_dense_span / 2); break;
    case 2: g_dense_base = -(tl_ts_t)rndn(1000000); break;
    default: g_dense_base = (tl_ts_t)rndn(1000000000ULL); break;
    }
    g_now = (tl_ts_t)rndn(2) ? -(tl_ts_t)rndn(100000) : (tl_ts_t)rndn(1000000000000ULL);
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s <cfg_id> <seed> <n_ops> [fault_pct [readers [l3]]]\n", argv[0]); return 2; }
    g_main = pthread_self();
    signal(SIGALRM, on_alarm);
    setup(atoi(argv[1]), strtoull(argv[2], NULL, 10));
    G.n_ops = strtoull(argv[3], NULL, 10);
    if (argc > 4) G.fault_pct = (unsigned)atoi(argv[4]);
    if (argc > 5) G.readers = atoi(argv[5]);
    if (argc > 6) G.every = atoi(argv[6]) != 0;
    if (G.readers < 0 || G.readers > 4) { fprintf(stderr, "readers: 0 to 4\n"); return 2; }
    G.ext = G.every || G.cfg_id >= 15;
    g_trace = getenv("FUZZ_TRACE") != NULL;
    setvbuf(stdout, NULL, _IOLBF, 0);

    printf("fuzz_ops cfg=%d seed=%" PRIu64 " ops=%" PRIu64 " | memtable=%zu ooo_budget=%zu page=%zu sealed_max=%zu "
           "max_delta=%zu window=%" PRId64 " origin=%" PRId64 " debt=%.2f caps(in=%u,win=%u,bytes=%zu) adaptive=%" PRIu64
           "/q%" PRId64 " bg=%d fault=%u%% domain=%d dense=[%" PRId64 ",+%" PRIu64 ") readers=%d l3=%d\n",
           G.cfg_id, G.seed, G.n_ops, G.cfg.memtable_max_bytes, G.cfg.ooo_budget_bytes, G.cfg.target_page_bytes,
           G.cfg.sealed_max_runs, G.cfg.max_delta_segments, G.cfg.window_size, G.cfg.window_origin,
           G.cfg.delete_debt_threshold, G.cfg.max_compaction_inputs, G.cfg.max_compaction_windows,
           G.cfg.compaction_target_bytes, G.cfg.adaptive.target_records, G.cfg.adaptive.window_quantum,
           G.background, G.fault_pct, G.domain, g_dense_base, g_dense_span, G.readers, G.every);

    tl_status_t st = tl_open(&G.cfg, &g_tl);
    if (st != TL_OK) { printf("tl_open -> %s\n", tl_strerror(st)); return 2; }
    g_state = calloc(g_state_cap = 4096, sizeof *g_state);   /* op_seq 0: the empty log */
    if (!g_state) abort();
    readers_start();

    /* empty-log sentinels */
    {
        tl_snapshot_t* snap = NULL; tl_stats_t stt; tl_ts_t t;
        if (tl_snapshot_acquire(g_tl, &snap) != TL_OK) die("snapshot acquire failed");
        tl_stats(snap, &stt);
        if (stt.min_ts != TL_TS_MAX || stt.max_ts != TL_TS_MIN || stt.records_estimate != 0)
            die("empty log: stats sentinels wrong (min=%" PRId64 " max=%" PRId64 " n=%" PRIu64 ")", stt.min_ts, stt.max_ts, stt.records_estimate);
        if (tl_min_ts(snap, &t) != TL_EOF || tl_max_ts(snap, &t) != TL_EOF ||
            tl_next_ts(snap, TL_TS_MIN, &t) != TL_EOF || tl_prev_ts(snap, TL_TS_MAX, &t) != TL_EOF)
            die("empty log: navigation did not return EOF");
        tl_snapshot_release(snap);
        full_check(2);
    }

    /* adaptive warm-up: natural seals and maint_step flushes put records in
     * L0 before the main loop, and the compactions they trigger pick the
     * window from them */
    if (G.warmup_records) {
        unsigned saved = G.fault_pct; G.fault_pct = 0;
        for (unsigned i = 0; i < G.warmup_records; i++) op_append();
        for (int i = 0; i < 64; i++) { if (do_maint_step() != TL_OK) break; }
        G.fault_pct = saved;
        full_check(3);
    }

    struct timespec t0; clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t next_quiesce = g_opno + 20000 + rndn(20000);
    uint64_t shrink_backoff_until = 0, n_shrinks = 0, next_progress = 100000;
    unsigned p_check = 7;   /* a full check every ~150 iterations */
    for (uint64_t i = 0; i < G.n_ops; i++) {
        unsigned p = (unsigned)rndn(1000);
        unsigned a0 = 640, a1 = a0 + 160, a2 = a1 + G.p_flush, a3 = a2 + G.p_maint, a4 = a3 + 6, a5 = a4 + 8, a6 = a5 + p_check;
        if (live_n > G.max_live && g_opno >= shrink_backoff_until) {
            /* shrink: retention-style cut of the oldest ~60% or a big middle range */
            const tl_record_t* s = oracle_sorted();
            if (chance(70)) engine_delete(TL_TS_MIN, s[live_n * 6 / 10].ts, true);
            else engine_delete(s[live_n / 5].ts, s[live_n * 4 / 5].ts, false);
            n_shrinks++;
            if (live_n > G.max_live) shrink_backoff_until = g_opno + 300;   /* never spin on a no-op shrink */
        } else if (p < 520) op_append();
        else if (p < a0) op_batch();
        else if (p < a1) op_delete();
        else if (p < a2) op_flush();
        else if (p < a3) op_maint();
        else if (p < a4) hold_snapshot();
        else if (p < a5) check_held((int)rndn(HELD_N), chance(60));
        else if (p < a6) full_check(3);
        else if (p < a6 + 2 && !G.background) op_keep_window();
        else if (G.ext && p < a6 + 8) held_iter_open();
        else if (G.ext && p < a6 + 10) worker_toggle();
        else op_append();
        __atomic_add_fetch(&g_wops, 1, __ATOMIC_RELEASE);
        if (G.ext) {
            held_iter_finish(false);
            if (restart_at && g_opno >= restart_at) worker_restart(true);
        }
        if (G.every) every_op();
        check_readers(false);

        if (i + 1 >= next_progress) {
            printf("  .. %" PRIu64 " loop iterations: append=%" PRIu64 " batch=%" PRIu64 " del=%" PRIu64 " checks=%" PRIu64
                   " live=%zu shrinks=%" PRIu64 "\n", i + 1, n_append, n_batch, n_del, n_checks, live_n, n_shrinks);
            next_progress += 100000;
        }
        if (g_opno >= next_quiesce) {
            for (int s2 = 0; s2 < HELD_N; s2++) check_held(s2, true);
            quiesce_check();
            next_quiesce = g_opno + 20000 + rndn(40000);
        }
    }
    for (int s2 = 0; s2 < HELD_N; s2++) check_held(s2, true);
    held_iter_finish(true);
    full_check(8);
    quiesce_check();
    readers_stop();

    tl_snapshot_t* snap = NULL; tl_stats_t stt;
    tl_snapshot_acquire(g_tl, &snap); tl_stats(snap, &stt); tl_snapshot_release(snap);
    tl_close(g_tl);
    process_drops();
    int64_t out = __atomic_load_n(&g_outstanding, __ATOMIC_RELAXED);
    if (out != 0) die("allocation imbalance after tl_close: %" PRId64 " blocks still outstanding (leak)", out);
    struct timespec t1; clock_gettime(CLOCK_MONOTONIC, &t1);
    double secs = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) / 1e9;
    printf("OK cfg=%d seed=%" PRIu64 " ops=%" PRIu64 " (append=%" PRIu64 " batch=%" PRIu64 " del=%" PRIu64
           " flush=%" PRIu64 " step=%" PRIu64 " ebusy=%" PRIu64 ") checks=%" PRIu64 " queries=%" PRIu64
           " live=%zu deleted=%" PRIu64 " drops=%" PRIu64 " | seals=%" PRIu64 " flushes=%" PRIu64
           " compactions=%" PRIu64 " l0=%" PRIu64 " l1=%" PRIu64 " win=%" PRId64
           " injected=%" PRIu64 " enomem=%" PRIu64 " (reads %" PRIu64 ") maint_failures=%" PRIu64
           " bpwait=%" PRIu64 "/%" PRIu64 " shrinks=%" PRIu64 " keep_window=%" PRIu64 " | readers=%d counts=%" PRIu64
           " scans=%" PRIu64 " paused=%" PRIu64 " spanning a flush=%" PRIu64 " a compaction=%" PRIu64 " every_op=%" PRIu64
           " held_iters=%" PRIu64 " worker_stops=%" PRIu64 " (sealed %" PRIu64 ") rebases=%" PRIu64 " | %.1fs\n",
           G.cfg_id, G.seed, g_opno, n_append, n_batch, n_del, n_flush, n_step, n_ebusy, n_checks, n_queries,
           live_n, n_deleted, n_drops, stt.seals_total, stt.flushes_total, stt.compactions_total,
           stt.segments_l0, stt.segments_l1, stt.adaptive_window,
           __atomic_load_n(&n_injected, __ATOMIC_RELAXED), n_enomem, n_read_enomem, stt.maint_failures,
           n_bpwait_ok, n_bpwait_busy, n_shrinks, n_keep_window, G.readers, n_rcount, n_rscan, n_rpaused, n_rspan_flush,
           n_rspan_compact, n_every, n_hit, n_stops, n_stops_sealed, stt.compaction_publish_ebusy, secs);
    return 0;
}
