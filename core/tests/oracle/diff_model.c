/* diff_model: random logs against a brute-force model (port of the October 2026 review's protodiff.c).
 *
 *   diff_model <first_seed> <n_logs> [every_op]
 *
 * Each seed builds one log in manual maintenance. The seed draws its configuration (window size and origin,
 * compaction caps, delete debt, memtable, out-of-order budget, page and sealed-queue sizes) and its operations:
 * in-order, late and random appends with duplicates, bounded / open-ended / covering deletes, flushes, compactions
 * and maintenance steps, records and tombstones at TL_TS_MIN and TL_TS_MAX. At random points and at the end a
 * snapshot is compared with the model (the live records; a delete removes what it covers at that moment):
 * iteration and scan of [t1, t2), [t1, +inf) and [TL_TS_MIN, t2), every count API, point lookups, next / prev /
 * min / max. Every log but one with an explicit window and no target_records picks its window from its data through
 * a warm-up; a third of the logs set target_records, with a quantum (the snap of F-026 and F-032), and in those with
 * a target of at most 256 a phase first drives the picker's switches and cut (CP6d). Then the log is flushed and
 * compacted to the end: every maintenance call must succeed, compaction must converge (no L0 segment, no tombstone
 * left) and the result must still match the model. Before that, a phase drives the page-sharing paths of compaction
 * (F-103). Prints the first mismatch of each failing log with its seed (a crash or hang prints its seed too), and
 * the provisional phase's reach; exit 1 on any mismatch. `diff_model <seed> 1` replays one log.
 * every_op 1 (F-261): after every operation of the main loop, a full scan's multiset hash and tl_count against the
 * model's, so a record missing for a while and back later is seen; a miss runs a check for its first difference. The
 * operations stay those of the seed.
 * ponytail: the model is a flat array sorted on demand; fine for the <= ~10k records of one log. */
#include <inttypes.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "timelog/timelog.h"
#include "internal/tl_defs.h"     /* TL_DEFAULT_TARGET_PAGE_BYTES */
#include "storage/tl_page.h"      /* tl_page_builder_compute_capacity */
#include "query/tl_snapshot.h"    /* tl_snapshot_manifest: the anchor's own L1 window */
#include "storage/tl_window.h"    /* TL_GRID_MAX */
#include "internal/tl_timelog_internal.h"   /* window_grid_frozen */

uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap);

static uint64_t R;
static uint64_t rn(uint64_t n) { R ^= R << 13; R ^= R >> 7; R ^= R << 17; return n ? R % n : 0; }
static tl_ts_t sat(tl_ts_t a, int64_t d) {
    return (d > 0 && a > TL_TS_MAX - d) ? TL_TS_MAX : (d < 0 && a < TL_TS_MIN - d) ? TL_TS_MIN : a + d;
}
static const tl_ts_t EXT[4] = {TL_TS_MIN, TL_TS_MIN + 1, TL_TS_MAX - 1, TL_TS_MAX};

/* Model: live records, sorted by (ts, handle) on demand. */
static tl_record_t *M, *E; /* model, engine output */
static size_t mn, mcap, en, ecap;
static bool msorted;
static tl_ts_t m_lo, m_hi; /* bounds of every record stored in this log, deleted ones included */
static uint64_t mhash;      /* the model's multiset hash: the sum of mix() over its records */
static uint64_t mix(tl_ts_t ts, tl_handle_t h) {
    uint64_t z = (uint64_t)ts * 0x9E3779B97F4A7C15ull ^ (h + 0x632BE59BD9B4E019ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}
static int cmp(const void* a, const void* b) {
    const tl_record_t *x = a, *y = b;
    if (x->ts != y->ts) return x->ts < y->ts ? -1 : 1;
    return (x->handle > y->handle) - (x->handle < y->handle);
}
static void push(tl_record_t** v, size_t* n, size_t* cap, tl_ts_t ts, tl_handle_t h) {
    if (*n == *cap) { *cap = *cap ? 2 * *cap : 4096; *v = realloc(*v, *cap * sizeof **v); if (!*v) abort(); }
    (*v)[*n].ts = ts; (*v)[*n].handle = h; (*n)++;
}
static void m_add(tl_ts_t ts, tl_handle_t h) {
    push(&M, &mn, &mcap, ts, h);
    mhash += mix(ts, h);
    msorted = false;
    if (ts < m_lo) m_lo = ts;
    if (ts > m_hi) m_hi = ts;
}
static void m_del(tl_ts_t a, tl_ts_t b) { /* [a, b); keeps the order */
    size_t w = 0;
    for (size_t i = 0; i < mn; i++) {
        if (M[i].ts < a || M[i].ts >= b) M[w++] = M[i];
        else mhash -= mix(M[i].ts, M[i].handle);
    }
    mn = w;
}
static void m_sort(void) { if (!msorted) qsort(M, mn, sizeof *M, cmp); msorted = true; }
static size_t lb(tl_ts_t t) { /* first model index with ts >= t (model sorted) */
    size_t lo = 0, hi = mn;
    while (lo < hi) { size_t m = lo + (hi - lo) / 2; if (M[m].ts < t) lo = m + 1; else hi = m; }
    return lo;
}
static size_t ub(tl_ts_t t) { return t == TL_TS_MAX ? mn : lb(t + 1); } /* first index with ts > t */

/* Per-log state and mismatch reporting. */
static uint64_t g_seed, n_badlogs, n_checks, n_sealed_checks, n_queries, n_compactions;
static unsigned g_bad;
static int every_op;
static char g_cfg[320];
static tl_timelog_t* tl;
static tl_ts_t base, span;

static void bad(const char* fmt, ...) __attribute__((format(printf, 1, 2)));
static void bad(const char* fmt, ...) {
    if (g_bad++) return; /* the first mismatch of each failing log */
    va_list ap;
    va_start(ap, fmt);
    printf("MISMATCH seed=%" PRIu64 " %s: ", g_seed, g_cfg);
    vprintf(fmt, ap);
    printf("\n");
    fflush(stdout);
    va_end(ap);
}
static void on_signal(int sig) { /* ponytail: snprintf is not async-signal-safe; good enough for a dying test */
    char b[400];
    int n = snprintf(b, sizeof b, "MISMATCH seed=%" PRIu64 " %s: %s\n", g_seed, g_cfg,
                     sig == SIGALRM ? "no progress for 300 s (hang)" : "abort (assertion or sanitizer report above)");
    if (n > 0) { ssize_t w = write(1, b, (size_t)n); (void)w; }
    signal(sig, SIG_DFL);
    raise(sig);
}

/* Maintenance: in a single-threaded manual log every call must succeed. */
static void flush_all(void) { tl_status_t st = tl_flush(tl); if (st != TL_OK) bad("tl_flush -> %s", tl_strerror(st)); }
static void step(void) {
    tl_status_t st = tl_maint_step(tl);
    if (st != TL_OK && st != TL_EOF) bad("tl_maint_step -> %s", tl_strerror(st));
}
static tl_stats_t stats(void) {
    tl_snapshot_t* sn = NULL;
    tl_stats_t s;
    memset(&s, 0, sizeof s);
    if (tl_snapshot_acquire(tl, &sn) != TL_OK || tl_stats(sn, &s) != TL_OK) bad("tl_snapshot_acquire / tl_stats failed");
    tl_snapshot_release(sn);
    return s;
}
/* One compact() request covers all L0 work, over several steps with caps: EOF leaves no L0 and no sealed run (F-155). */
static void compact_all(void) {
    tl_status_t st = tl_compact(tl);
    if (st != TL_OK) { bad("tl_compact -> %s", tl_strerror(st)); return; }
    for (int i = 0; i < 100000; i++) {
        if ((st = tl_maint_step(tl)) == TL_EOF) {
            tl_stats_t s = stats();
            if (s.segments_l0 || s.memtable_sealed_runs)
                bad("tl_compact + tl_maint_step until EOF left l0=%" PRIu64 " sealed=%" PRIu64, s.segments_l0,
                    s.memtable_sealed_runs);
            return;
        }
        if (st != TL_OK) { bad("tl_maint_step after tl_compact -> %s", tl_strerror(st)); return; }
    }
    bad("tl_maint_step after tl_compact never returned EOF");
}
/* Writes: OK and EBUSY both mean "stored"; on EBUSY relieve the sealed queue as the docs say. */
static bool stored(tl_status_t st, const char* what) {
    if (st == TL_EBUSY) flush_all();
    else if (st != TL_OK) { bad("%s -> %s", what, tl_strerror(st)); return false; }
    return true;
}
static void del(tl_ts_t a, tl_ts_t b) { /* [a, b); a == TL_TS_MIN goes through either entry point */
    if (a >= b) return;
    if (stored(a == TL_TS_MIN && rn(2) ? tl_delete_before(tl, b) : tl_delete_range(tl, a, b), "delete")) m_del(a, b);
}
static tl_ts_t sample(bool low) { /* min (max) of 8 random live timestamps: a thin slice at the low (high) end */
    tl_ts_t t = low ? TL_TS_MAX : TL_TS_MIN;
    for (int i = 0; i < 8; i++) { tl_ts_t x = M[rn(mn)].ts; t = (low ? x < t : x > t) ? x : t; }
    return t;
}
/* D5: a write at TL_TS_MAX is refused and stores nothing; TL_TS_MAX - 1, the largest stamp, takes its place, so
 * the top window keeps its records. */
static void append(tl_ts_t ts, tl_handle_t h) {
    if (ts == TL_TS_MAX) {
        tl_status_t st = tl_append(tl, ts, h);
        if (st != TL_EINVAL) bad("tl_append at TL_TS_MAX -> %s, want TL_EINVAL (D5)", tl_strerror(st));
        ts = TL_TS_MAX - 1;
    }
    if (stored(tl_append(tl, ts, h), "tl_append")) m_add(ts, h);
}

/* Comparison of the engine's records E[0..en) with the model slice M[i0..i1). */
static void expect(const char* what, tl_ts_t a, tl_ts_t b, size_t i0, size_t i1) {
    if (en) qsort(E, en, sizeof *E, cmp); /* F-442: E stays NULL until a check first reads a record */
    size_t k = 0, want = i1 - i0;
    while (k < en && k < want && cmp(&E[k], &M[i0 + k]) == 0) k++;
    if (k == en && k == want) return;
    char eng[64] = "-", mod[64] = "-";
    if (k < en) snprintf(eng, sizeof eng, "(%" PRId64 ", %" PRIu64 ")", E[k].ts, E[k].handle);
    if (k < want) snprintf(mod, sizeof mod, "(%" PRId64 ", %" PRIu64 ")", M[i0 + k].ts, M[i0 + k].handle);
    bad("%s [%" PRId64 ", %" PRId64 "): engine %zu records, model %zu; first difference at %zu: engine %s, model %s",
        what, a, b, en, want, k, eng, mod);
}
static void drain(tl_status_t st, tl_iter_t* it, const char* what) {
    tl_record_t r;
    en = 0;
    if (st != TL_OK) { bad("%s: open -> %s", what, tl_strerror(st)); return; }
    while ((st = tl_iter_next(it, &r)) == TL_OK) {
        if (en && r.ts < E[en - 1].ts) bad("%s: %" PRId64 " after %" PRId64 " (not sorted)", what, r.ts, E[en - 1].ts);
        push(&E, &en, &ecap, r.ts, r.handle);
    }
    if (st != TL_EOF) bad("%s: next -> %s", what, tl_strerror(st));
    tl_iter_destroy(it);
}
static tl_scan_decision_t scan_cb(void* ctx, const tl_record_t* r) {
    (void)ctx;
    push(&E, &en, &ecap, r->ts, r->handle);
    return TL_SCAN_CONTINUE;
}
static void expect_count(const char* what, tl_status_t st, uint64_t got, uint64_t want, const tl_stats_t* s) {
    if (st != TL_OK) bad("%s -> %s", what, tl_strerror(st));
    else if (got != want)
        bad("%s: %" PRIu64 ", model %" PRIu64 " (sealed_runs=%" PRIu64 " ooo=%" PRIu64 " l0=%" PRIu64 " l1=%" PRIu64 ")",
            what, got, want, s->memtable_sealed_runs, s->memtable_ooo_records, s->segments_l0, s->segments_l1);
}
static void expect_ts(const char* what, tl_ts_t q, tl_status_t st, tl_ts_t got, size_t idx) { /* idx == mn: EOF */
    if (idx == mn ? st == TL_EOF : (st == TL_OK && got == M[idx].ts)) return;
    if (idx == mn) bad("%s(%" PRId64 ") -> %s %" PRId64 ", model EOF", what, q, tl_strerror(st), got);
    else bad("%s(%" PRId64 ") -> %s %" PRId64 ", model %" PRId64, what, q, tl_strerror(st), got, M[idx].ts);
}

/* A query bound: half the time an existing timestamp (+-1), so boundaries land on records (V-CRITIC-2). */
static tl_ts_t qts(void) {
    unsigned v = (unsigned)rn(10);
    if (v < 5 && mn) return sat(M[rn(mn)].ts, (int64_t)rn(3) - 1);
    if (v == 5) return EXT[rn(4)];
    return sat(sat(base, -20), (int64_t)rn((uint64_t)span + 40));
}

static void check(int nq) {
    tl_snapshot_t* sn = NULL;
    tl_iter_t* it = NULL;
    tl_stats_t s;
    uint64_t c = 0;
    tl_ts_t t = 0;
    n_checks++;
    m_sort();
    if (tl_snapshot_acquire(tl, &sn) != TL_OK) { bad("tl_snapshot_acquire failed"); return; }
    if (tl_stats(sn, &s) != TL_OK) bad("tl_stats failed");
    n_sealed_checks += s.memtable_sealed_runs > 0;
    tl_status_t st = tl_validate(sn);
    if (st != TL_OK) bad("tl_validate -> %s", tl_strerror(st));
    st = tl_iter_since(sn, TL_TS_MIN, &it);
    drain(st, it, "iter_since(TL_TS_MIN)");
    expect("all", TL_TS_MIN, TL_TS_MAX, 0, mn);
    st = tl_count(tl, &c);
    expect_count("tl_count", st, c, mn, &s);
    st = tl_snapshot_count_range(sn, TL_TS_MIN, 0, 1, &c);
    expect_count("tl_snapshot_count_range(all)", st, c, mn, &s);
    expect_count("stats.records_estimate", TL_OK, s.records_estimate, mn, &s);
    /* stats bounds are the stored records' (F-039): they enclose the live records, and tombstones never widen them
     * past the records stored so far; no stored record leaves the empty sentinels */
    if (mn && (s.min_ts > M[0].ts || s.max_ts < M[mn - 1].ts))
        bad("stats bounds [%" PRId64 ", %" PRId64 "] do not enclose the live records [%" PRId64 ", %" PRId64 "]",
            s.min_ts, s.max_ts, M[0].ts, M[mn - 1].ts);
    if (!(s.min_ts == TL_TS_MAX && s.max_ts == TL_TS_MIN) && (s.min_ts < m_lo || s.max_ts > m_hi))
        bad("stats bounds [%" PRId64 ", %" PRId64 "] exceed the records stored [%" PRId64 ", %" PRId64 "]",
            s.min_ts, s.max_ts, m_lo, m_hi);
    st = tl_min_ts(sn, &t);
    expect_ts("tl_min_ts", 0, st, t, 0);
    st = tl_max_ts(sn, &t);
    expect_ts("tl_max_ts", 0, st, t, mn ? mn - 1 : mn);
    for (int q = 0; q < nq; q++) {
        n_queries++;
        tl_ts_t a = qts(), b = qts();
        unsigned kind = (unsigned)rn(8); /* 0-3 [a, b), 4 [a, +inf), 5 [MIN, b), 6 [MIN, MAX), 7 [a, a+1) */
        if (kind < 3 && a > b) { tl_ts_t x = a; a = b; b = x; } /* kind 3 keeps inverted / empty ranges */
        if (kind == 5 || kind == 6) a = TL_TS_MIN;
        if (kind == 6) b = TL_TS_MAX;
        if (kind == 7) b = sat(a, 1);
        bool unb = kind == 4;
        size_t i0 = lb(a), i1 = unb ? mn : (a < b ? lb(b) : i0);
        st = unb ? tl_iter_since(sn, a, &it) : kind == 5 ? tl_iter_until(sn, b, &it) : tl_iter_range(sn, a, b, &it);
        drain(st, it, unb ? "iter_since" : kind == 5 ? "iter_until" : "iter_range");
        expect(unb ? "iter_since" : kind == 5 ? "iter_until" : "iter_range", a, unb ? TL_TS_MAX : b, i0, i1);
        st = tl_snapshot_count_range(sn, a, b, unb, &c);
        expect_count("tl_snapshot_count_range", st, c, i1 - i0, &s);
        if (!unb) {
            st = tl_count_range(tl, a, b, &c);
            expect_count("tl_count_range", st, c, i1 - i0, &s);
            en = 0;
            st = tl_scan_range(sn, a, b, scan_cb, NULL);
            if (st != TL_OK) bad("tl_scan_range -> %s", tl_strerror(st));
            expect("scan_range", a, b, i0, i1);
        }
        size_t p1 = ub(a);
        st = tl_iter_point(sn, a, &it);
        drain(st, it, "iter_point");
        expect("iter_point", a, a, i0, p1);
        st = tl_iter_equal(sn, a, &it);
        drain(st, it, "iter_equal");
        expect("iter_equal", a, a, i0, p1);
        st = tl_next_ts(sn, a, &t);
        expect_ts("tl_next_ts", a, st, t, p1);
        st = tl_prev_ts(sn, a, &t);
        expect_ts("tl_prev_ts", a, st, t, i0 ? i0 - 1 : mn);
    }
    tl_snapshot_release(sn);
}

/* Counts only, often: the count path has its own per-source watermark logic (F-021). */
static void count_check(void) {
    uint64_t c = 0, want = 0;
    tl_ts_t a = qts(), b = qts();
    tl_stats_t s = stats();
    tl_status_t st = tl_count(tl, &c);
    expect_count("tl_count", st, c, mn, &s);
    for (size_t i = 0; i < mn; i++) want += M[i].ts >= a && M[i].ts < b;
    st = tl_count_range(tl, a, b, &c);
    expect_count("tl_count_range", st, c, want, &s);
}

/* every_op: the whole log after each operation, by hash; a miss runs check(0), which draws nothing. */
static uint64_t n_every;
static void every(void) {
    tl_snapshot_t* sn = NULL;
    tl_iter_t* it = NULL;
    tl_record_t r;
    uint64_t h = 0, n = 0, c = 0;
    n_every++;
    if (tl_snapshot_acquire(tl, &sn) != TL_OK || tl_iter_since(sn, TL_TS_MIN, &it) != TL_OK) {
        bad("every_op: tl_snapshot_acquire or tl_iter_since failed");
        tl_snapshot_release(sn);
        return;
    }
    while (tl_iter_next(it, &r) == TL_OK) h += mix(r.ts, r.handle), n++;
    tl_iter_destroy(it);
    tl_snapshot_release(sn);
    tl_status_t st = tl_count(tl, &c);
    if (n != mn || h != mhash || st != TL_OK || c != mn) {
        check(0);
        bad("every_op: the full scan holds %" PRIu64 " records, tl_count %" PRIu64 ", the model %zu (hash %s)", n, c, mn,
            h == mhash ? "equal" : "differs");
    }
}

/* Flush and compact to the end; caps can make one explicit compaction stop early, so re-request it. */
static void quiesce(void) {
    flush_all();
    tl_stats_t s = stats();
    for (int round = 0; round < 20000 && s.segments_l0 > 0 && !g_bad; round++) {
        tl_status_t st = tl_compact(tl);
        if (st == TL_OK) st = tl_maint_step(tl);
        if (st == TL_EOF) bad("tl_maint_step -> EOF after tl_compact with l0=%" PRIu64, s.segments_l0);
        else if (st != TL_OK) bad("full compaction: tl_maint_step -> %s (l0=%" PRIu64 ")", tl_strerror(st), s.segments_l0);
        s = stats();
    }
    if (s.segments_l0 || s.tombstone_count || s.memtable_sealed_runs || s.memtable_active_records || s.memtable_ooo_records)
        bad("full compaction did not converge: l0=%" PRIu64 " tombstones=%" PRIu64 " sealed=%" PRIu64 " memtable=%" PRIu64,
            s.segments_l0, s.tombstone_count, s.memtable_sealed_runs, s.memtable_active_records + s.memtable_ooo_records);
    n_compactions += s.compactions_total;
}

/* Adaptive sizing with a quantum in a third of the logs (F-188); the window it picks must keep every answer right.
 * Its own generator, so the operations of every seed stay what they were before adaptive sizing joined. */
static void adaptive(tl_config_t* cfg, uint64_t seed) {
    static const tl_ts_t Q[4] = {0, 16, 1000, TL_TS_MAX};   /* TL_TS_MAX: the half-up threshold of F-026 */
    uint64_t r = seed * 0xD1B54A32D192ED03ull | 1;
#define RA(n) (r ^= r << 13, r ^= r >> 7, r ^= r << 17, r % (n))
    if (RA(3) != 0) return;
    cfg->adaptive.target_records = 16u << RA(7);
    cfg->adaptive.window_quantum = Q[RA(4)];
    cfg->adaptive.min_window = RA(2) ? 0 : 8;
    cfg->adaptive.max_window = RA(2) ? 0 : (tl_ts_t)1 << 40;
    cfg->adaptive.alpha = 0.5;
    cfg->adaptive.warmup_flushes = (uint32_t)RA(3);
    cfg->adaptive.hysteresis_pct = RA(2) ? 0 : 10;
    cfg->adaptive.stale_flushes = RA(2) ? 0 : 2;
#undef RA
}

/* F-102: compaction is due once the L0 segments hold TL_COMPACT_TOMBSTONE_TRIGGER tombstone intervals, however few
 * segments hold them. The oracle builds set the trigger to 64 (a library default of 4,096 is out of a log's reach), and
 * this tail phase reaches it: twice as many point deletes, flushed, then maintenance to the end must leave fewer
 * intervals than that. After a flush every tombstone is in L0. The main loop's operations stay what they were: the
 * phase runs after them, with its own generator. */
static void delete_burst(uint64_t seed) {
#ifdef TL_COMPACT_TOMBSTONE_TRIGGER
    uint64_t r = seed * 0x2545F4914F6CDD1Dull | 1;
    for (int i = 0; i < 2 * TL_COMPACT_TOMBSTONE_TRIGGER; i++) {
        r ^= r << 13, r ^= r >> 7, r ^= r << 17;
        tl_ts_t a = mn ? M[r % mn].ts : sat(base, (int64_t)(r % (uint64_t)span));
        del(a, sat(a, 1));
    }
    flush_all();
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    if (st != TL_EOF) bad("tl_maint_step after a delete burst -> %s", tl_strerror(st));
    tl_stats_t s = stats();
    if (s.tombstone_count >= TL_COMPACT_TOMBSTONE_TRIGGER)
        bad("maintenance left %" PRIu64 " tombstone intervals after a delete burst (trigger %d, l0=%" PRIu64 ")",
            s.tombstone_count, TL_COMPACT_TOMBSTONE_TRIGGER, s.segments_l0);
#else
    (void)seed;
#endif
}

/* F-103: the page-sharing paths of compaction, in logs whose pages hold at most 253 records (4,093-record pages rarely
 * fill one of these logs' windows). After the main loop is folded and one record past the stored ones (else before
 * them, else at base) has frozen the grid, in that record's window W, records spread over W: a segment of two and a
 * half pages, built by as many compactions as the caps make (each keeps the full pages before its records), then
 * (1) records past it in order (its full pages kept, the short one rewritten), (2) a late twin of a record of its
 * second page (the first page kept; the twin ties), (3) its live records topped up to full pages, then records past
 * them flushed and deleted before their compaction (every page kept: the segment stays as it is), (4) a delete of its
 * first record, then a record past it (a newer delete: nothing kept). Each step compacts and is checked. A window
 * narrower than the records repeats timestamps, so the paths shift (ties at page edges). Draws nothing from the log's
 * generator. A fixed grid only: in a log that picks its window (target_records, or the default window) a switch
 * would cut the phase's segment and move its later records to a new epoch, so its steps would miss their paths,
 * unless its grid is frozen, as the provisional phase leaves it when its estimates commit (CP6d; read from the log,
 * since an estimate that finds no spacing commits nothing, F-235). */
static void fold(void) { flush_all(); compact_all(); }
static uint64_t n_shared_logs;
static bool grid_frozen(void) {
    tl_mutex_lock(&tl->maint_mu);
    bool f = tl->window_grid_frozen;
    tl_mutex_unlock(&tl->maint_mu);
    return f;
}
static void shared_pages(const tl_config_t* cfg) {
    size_t cap = tl_page_builder_compute_capacity(cfg->target_page_bytes ? cfg->target_page_bytes
                                                                         : TL_DEFAULT_TARGET_PAGE_BYTES);
    bool picks = cfg->adaptive.target_records > 0 || cfg->window_size == 0;
    if (cap > 256 || g_bad || (picks && !grid_frozen())) return;
    n_shared_logs++;
    tl_ts_t gap = (tl_ts_t)1 << 42, ws = 0, we = 0; /* gap: wider than any window here */
    tl_ts_t anchor = m_hi == TL_TS_MIN ? base : m_hi < TL_TS_MAX - 2 * gap ? m_hi + gap
                   : m_lo > TL_TS_MIN + 2 * gap ? m_lo - gap : base;
    tl_handle_t h = (tl_handle_t)1 << 30;
    quiesce();
    append(anchor, h++);
    fold();
    bool unb = false, found = false;
    tl_snapshot_t* sn = NULL;
    if (!g_bad && tl_snapshot_acquire(tl, &sn) == TL_OK) { /* W: the anchor's own L1 window, not one from the origin */
        const tl_manifest_t* lm = tl_snapshot_manifest(sn);
        size_t k = tl_manifest_l1_find_window(lm, anchor);
        if ((found = k < tl_manifest_l1_count(lm))) {
            const tl_segment_t* seg = tl_manifest_l1_get(lm, k);
            ws = seg->window_start, we = seg->window_end, unb = seg->window_end_unbounded;
        }
        tl_snapshot_release(sn);
    }
    if (g_bad) return;
    if (!found) { bad("shared_pages: the anchor %" PRId64 " is in no L1 window after its fold", anchor); return; }
    uint64_t len = (uint64_t)(unb ? TL_TS_MAX - ws : we - ws), total = 5 * cap;
    if (len > (uint64_t)1 << 40) len = (uint64_t)1 << 40;
#define AT(k) (ws + (tl_ts_t)((uint64_t)(k) * len / total)) /* record k of the phase, k < total: inside W */
    size_t i = 0;
    for (; i < 2 * cap + cap / 2; i++) append(AT(i), h++);
    fold();
    check(4);
    for (size_t k = 0; k < cap / 2; k++, i++) append(AT(i), h++);   /* (1) */
    fold();
    check(4);
    append(AT(cap + cap / 2), h++);                                    /* (2) */
    fold();
    check(4);
    size_t n = 0;                                                      /* (3) */
    for (size_t k = 0; k < mn; k++) n += M[k].ts >= ws && (unb || M[k].ts < we);
    for (size_t pad = (cap - n % cap) % cap; pad > 0; pad--, i++) append(AT(i), h++);
    fold();
    tl_ts_t a = AT(i);
    for (int k = 0; k < 3; k++, i++) append(AT(i), h++);
    flush_all();
    del(a, sat(AT(i - 1), 1));
    fold();
    check(4);
    del(AT(0), sat(AT(0), 1));                                         /* (4) */
    append(AT(i), h++);
    fold();
    check(4);
#undef AT
}

/* CP6d: the picker's warm-up, its switches and its cut, in logs with target_records R of at most 256 (5 in 7 of the
 * adaptive third; at most 31.5R + 1 records). Each block is folded and checked; every record but block D's lies at or
 * above window_origin o.
 *   A: 3.5R records 32,000 ticks apart. The first estimate, R x 32,000, is one epoch: three windows and a half.
 *   D: 4R records 1 tick apart just below o, below every L1 segment. The total doubles and the median lies below L1:
 *      the switch has no lo, cuts nothing, and A's epoch resumes at A's first window, o. Then one late record at
 *      o + 5, folded alone, on the resumed grid.
 *   B: 8R records 2,000 ticks apart past A, flushed, then a delete of two of A's records in its fourth window, flushed
 *      alone. The total doubles; the estimate from L0, R x 2,000, switches, cutting the fourth window's segment past
 *      A's last record. The delete is newer than the cut segment, so the compaction selects and applies it.
 *   C: 12R records 3,000 ticks apart past B. The total passes W = 16R without doubling: the warm-up's last estimate,
 *      within 2x of B's epoch, keeps the grid and freezes it.
 * Then the phase's records are deleted, and the log's generator, which check() draws from, is restored: the main
 * loop's operations stay what they were. Counts the logs whose block D switched
 * (an epoch starts at o), those whose block B switched (one starts inside A's fourth window), and the most epochs. A
 * TL_TS_MAX quantum makes every window TL_TS_MAX, so that log switches nowhere. */
static uint64_t n_prov_logs, n_prov_d, n_prov_b, n_epochs_max;
static bool epoch_starts_in(tl_ts_t lo, tl_ts_t hi) {   /* some epoch of the engine's grid starts in [lo, hi) */
    tl_ts_t origin, start[TL_GRID_MAX], size[TL_GRID_MAX];
    uint32_t n = tl_test_grid(tl, &origin, start, size, TL_GRID_MAX), i = 0;
    if (n > n_epochs_max) n_epochs_max = n;
    while (i < n && !(start[i] >= lo && start[i] < hi)) i++;
    return i < n;
}
static void provisional(const tl_config_t* cfg) {
    uint64_t r = cfg->adaptive.target_records;
    if (r == 0 || r > 256 || g_bad) return;
    n_prov_logs++;
    uint64_t saved = R;
    tl_ts_t o = cfg->window_origin, w = (tl_ts_t)r * 32000;
    tl_handle_t h = (tl_handle_t)1 << 40;
    size_t na = (size_t)(r * 7 / 2), nd = (size_t)(4 * r);
    for (size_t i = 0; i < na; i++) append(o + (tl_ts_t)i * 32000, h++);
    fold();
    check(4);
    for (size_t i = 0; i < nd; i++) append(o - (tl_ts_t)nd + (tl_ts_t)i, h++);
    fold();
    check(4);
    append(o + 5, h++);
    fold();
    check(4);
    n_prov_d += epoch_starts_in(o, o + 1);
    tl_ts_t bs = o + (tl_ts_t)na * 32000;
    for (size_t i = 0; i < 8 * r; i++) append(bs + (tl_ts_t)i * 2000, h++);
    flush_all();
    del(o + 3 * w, o + 3 * w + 2 * 32000);
    flush_all();
    fold();
    check(4);
    n_prov_b += epoch_starts_in(o + 3 * w + 1, o + 4 * w);
    tl_ts_t cs = bs + (tl_ts_t)(8 * r) * 2000;
    for (size_t i = 0; i < 12 * r; i++) append(cs + (tl_ts_t)i * 3000, h++);
    fold();
    check(4);
    del(o - (tl_ts_t)nd, cs + (tl_ts_t)(12 * r) * 3000);
    R = saved;
}

static void one_log(uint64_t seed) {
    static const tl_ts_t WIN[8] = {1, 7, 64, 100, 1000, 1024, 0, (tl_ts_t)1 << 40};
    static const tl_ts_t ORIGIN[8] = {0, 0, 0, 0, 1000, -1000, -1, 1023};
    static const size_t MEM[4] = {4096, 16384, 65536, 262144}, PAGE[3] = {256, 4096, 0};
    static const size_t SEALED[4] = {1, 2, 4, 8}, MDS[3] = {2, 4, 8};
    static const tl_ts_t SPAN[3] = {2000, 20000, 2000000000};
    static const double DEBT[4] = {0.0, 0.05, 0.2, 0.5};
    static const unsigned MP[4][3] = {{40, 30, 30}, {5, 3, 3}, {1, 1, 1}, {0, 0, 0}}; /* per mille: flush / compact / step */
    g_seed = seed;
    g_bad = 0;
    g_cfg[0] = 0;
    mn = 0;
    msorted = true;
    mhash = 0;
    m_lo = TL_TS_MAX;
    m_hi = TL_TS_MIN;
    R = seed * 0x9E3779B97F4A7C15ull + 1;
    for (int i = 0; i < 8; i++) rn(1);

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.log_level = TL_LOG_NONE;
    cfg.window_size = WIN[rn(8)];
    cfg.window_origin = ORIGIN[rn(8)];
    cfg.memtable_max_bytes = MEM[rn(4)];
    if (rn(2)) cfg.ooo_budget_bytes = cfg.memtable_max_bytes / 4 * (2 + rn(2)); /* out-of-order runs form (F-021) */
    cfg.target_page_bytes = PAGE[rn(3)];
    cfg.sealed_max_runs = SEALED[rn(4)];
    cfg.max_delta_segments = MDS[rn(3)];
    cfg.delete_debt_threshold = DEBT[rn(4)];
    if (rn(4) == 0) cfg.max_compaction_windows = 1 + (uint32_t)rn(4);
    if (rn(6) == 0) cfg.max_compaction_inputs = 2;
    if (rn(8) == 0) cfg.compaction_target_bytes = 4096;
    adaptive(&cfg, seed);
    span = cfg.window_size == 1 ? 2000 : SPAN[rn(3)];
    switch (rn(6)) {
    case 0: base = -span / 2; break;
    case 1: base = 1700000000000000ll; break;
    case 2: base = TL_TS_MIN + 1 + (tl_ts_t)rn(1000); break;          /* the lowest window */
    case 3: base = TL_TS_MAX - span - (tl_ts_t)rn(1000); break;       /* the top window */
    default: base = 0; break;
    }
    int mode = (int)rn(4); /* 0 in order, 1 20 % late, 2 random, 3 50 % late over half the span */
    bool ext = rn(4) == 0;
    size_t nops = 300 + (size_t)rn(8000);
    const unsigned* mp = MP[rn(4)]; /* {0, 0, 0}: sealed memruns stay until the queue is full */
    size_t covering_at = rn(3) == 0 ? (size_t)rn(nops) : SIZE_MAX;
    snprintf(g_cfg, sizeof g_cfg,
             "win=%" PRId64 " origin=%" PRId64 " mem=%zu ooo=%zu page=%zu sealed=%zu mds=%zu debt=%.2f caps=%u/%u/%zu "
             "base=%" PRId64 " span=%" PRId64 " mode=%d ext=%d ops=%zu adaptive=%" PRIu64 "/q%" PRId64,
             cfg.window_size, cfg.window_origin, cfg.memtable_max_bytes, cfg.ooo_budget_bytes, cfg.target_page_bytes,
             cfg.sealed_max_runs, cfg.max_delta_segments, cfg.delete_debt_threshold, cfg.max_compaction_windows,
             cfg.max_compaction_inputs, cfg.compaction_target_bytes, base, span, mode, (int)ext, nops,
             cfg.adaptive.target_records, cfg.adaptive.window_quantum);
    alarm(300);
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) { bad("tl_open -> %s", tl_strerror(st)); n_badlogs++; return; }
    provisional(&cfg);

    tl_ts_t cursor = base, last = base;
    unsigned p_app = 1000 - 83 - mp[0] - mp[1] - mp[2];
    bool quiet = false; /* delete-free phases: an out-of-order run forms only while no tombstone overlaps the head */
    size_t phase_end = (size_t)rn(1500);
    for (size_t op = 0; op < nops; op++) {
        unsigned k = (unsigned)rn(1000);
        if (op == phase_end) { quiet = !quiet; phase_end = op + 300 + (size_t)rn(2500); }
        if (quiet && k >= p_app && k < p_app + 58) k = 0;
        if (op == covering_at) del(TL_TS_MIN, TL_TS_MAX);   /* everything: no record is at TL_TS_MAX (D5) */
        if (k < p_app) {
            tl_ts_t t;
            if (rn(20) == 0) t = last;                     /* duplicate timestamp */
            else if (mode == 2) t = base + (tl_ts_t)rn((uint64_t)span);
            else {
                cursor += (tl_ts_t)rn(3) * (span / (tl_ts_t)nops + 1) / 2;
                if (cursor >= base + span) cursor = base + span - 1;
                t = cursor;
                if ((mode == 1 && rn(5) == 0) || (mode == 3 && rn(2))) {
                    t = sat(t, -(int64_t)rn((uint64_t)(mode == 1 ? span / 10 : span / 2) + 1));
                    if (t < base) t = base;
                }
            }
            if (ext && rn(100) == 0) t = EXT[rn(4)];
            append(t, rn(33) == 0 ? 7 : (tl_handle_t)(op + 1000)); /* handle 7: identical (ts, h) duplicates */
            last = t;
        } else if (k < p_app + 50) { /* bounded delete; most bounds on or next to existing records */
            unsigned p = (unsigned)rn(100);
            tl_ts_t a = mn ? M[rn(mn)].ts : base, b = sat(a, 1);              /* point delete */
            if (p >= 35 && p < 75) { a = sat(a, -(int64_t)rn(40)); b = sat(b, (int64_t)rn(40)); } /* small range */
            else if (p >= 75 && p < 95) { a = base + (tl_ts_t)rn((uint64_t)span); b = sat(a, 1 + (int64_t)rn((uint64_t)span / 200 + 1)); }
            else if (p >= 95 && mn) { b = sat(M[rn(mn)].ts, 1); if (b < a) { tl_ts_t x = a; a = sat(b, -1); b = sat(x, 1); } } /* wide */
            if (ext && rn(20) == 0) { a = rn(2) ? TL_TS_MIN + 1 : TL_TS_MAX - 1; b = rn(2) ? sat(a, 1) : TL_TS_MAX; }
            del(a, b);
        } else if (k < p_app + 55) { /* open-ended low: [TL_TS_MIN, c), usually a thin slice */
            del(TL_TS_MIN, mn && rn(2) ? sample(true) : base + (tl_ts_t)rn((uint64_t)span / 10 + 1));
        } else if (k < p_app + 58) { /* open-ended high: [x, TL_TS_MAX) */
            del(mn && rn(2) ? sample(false) : base + span - (tl_ts_t)rn((uint64_t)span / 10 + 1), TL_TS_MAX);
        } else if (k < p_app + 63) {
            check(16);
        } else if (k < p_app + 83) {
            count_check();
        } else if (k < p_app + 83 + mp[0]) {
            flush_all();
        } else if (k < p_app + 83 + mp[0] + mp[1]) {
            compact_all();
        } else {
            step();
        }
        if (every_op) every();
    }
    check(48);
    shared_pages(&cfg);
    delete_burst(seed);
    quiesce();
    check(24);
    tl_close(tl);
    tl = NULL;
    alarm(0);
    if (g_bad) n_badlogs++;
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) { fprintf(stderr, "usage: %s <first_seed> <n_logs> [every_op]\n", argv[0]); return 2; }
    uint64_t first = strtoull(argv[1], NULL, 10), n = strtoull(argv[2], NULL, 10);
    every_op = argc == 4 && atoi(argv[3]);
    signal(SIGALRM, on_signal);
    signal(SIGABRT, on_signal);
    for (uint64_t seed = first; seed < first + n; seed++) one_log(seed);
    printf("diff_model: the provisional phase ran in %" PRIu64 " logs; block D switched in %" PRIu64 ", block B in %"
           PRIu64 "; the most epochs %" PRIu64 "; the page-sharing phase ran in %" PRIu64 " logs\n", n_prov_logs,
           n_prov_d, n_prov_b, n_epochs_max, n_shared_logs);
    printf("diff_model: seeds [%" PRIu64 ", %" PRIu64 ") logs=%" PRIu64 " mismatching=%" PRIu64 " checks=%" PRIu64
           " (with a sealed memrun: %" PRIu64 ") queries=%" PRIu64 " compactions=%" PRIu64 " every_op_checks=%" PRIu64 "\n",
           first, first + n, n, n_badlogs, n_checks, n_sealed_checks, n_queries, n_compactions, n_every);
    free(M);
    free(E);
    return n_badlogs ? 1 : 0;
}
