/* lf_ops: coverage-guided differential fuzz target for the timelog C core (public API only;
 * port of the October 2026 review's lf_harness3.c).
 *
 * libFuzzer drives a byte stream that is decoded into one configuration, then a sequence of
 * appends, batches, deletes, flushes, worker start / stop, compaction requests, snapshot holds and
 * checks. Every check compares the engine with an exact oracle (the list of live records; a delete
 * removes the records it covers at that moment): full scan, ranges, since / until, point / equal,
 * scan with and without an early stop, next / prev / min / max, every count API (exact, also with
 * a sealed memrun), statistics bounds, held snapshots, drop callbacks exactly once per deleted
 * record, and the PageSpan iterator (physical rows: every row an appended record not yet dropped,
 * no row twice, inside the range, sorted; all live records when the memtable is empty; exactly
 * the live records after full compaction).
 *
 * The BACKGROUND maintenance worker runs (the library's default mode): one application thread, so
 * the oracle stays exact; the worker flushes and compacts concurrently, drop callbacks arrive on the
 * worker thread (the state they touch is under a mutex), a full sealed queue makes a write wait,
 * and a write's TL_EBUSY is followed by tl_wait_backpressure (TL_OK or TL_EBUSY; TL_EBUSY at once
 * with the worker stopped).
 * Each input ends with a flush and the worker's compaction to quiescence (no L0, no tombstone),
 * which must converge. Window origins, window sizes 1 and 7 (the top window), records at
 * TL_TS_MIN and TL_TS_MAX - 1, writes at TL_TS_MAX (refused, D5, then stored one lower) and open-ended deletes are all in
 * the input domain (the review's fences
 * around F-023, F-024, F-025, F-027, F-110 are gone). Runs are not deterministic (worker timing):
 * an artifact may need several replays. Build with ASan+UBSan or with TSan (matrix leg `fuzz`).
 * lf_seeds/ keeps the inputs that failed on v1.4.0 and on one-fix knock-outs; the leg reads them
 * next to its shared corpus.
 */
#include "timelog/timelog.h"
#include "query/tl_pagespan_iter.h"
#include "storage/tl_window.h"   /* TL_GRID_MAX */

#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define BASE 1000
#define DOM 4096
#define FAR ((tl_ts_t)1 << 30)
#define MAXH 40000 /* handles (= appended records) per input */
#define NHELD 2

typedef struct { tl_ts_t ts; uint64_t h; } rec_t;
enum { H_NONE = 0, H_LIVE = 1, H_DELETED = 2, H_DROPPED = 3 };

static const uint8_t* D;
static size_t N, P;
static rec_t live[MAXH];
static size_t nlive;
static uint8_t hst[MAXH + 1];
static tl_ts_t hts[MAXH + 1];
static uint64_t hnext, ndeleted, ndropped;
static tl_timelog_t* tl;
static bool trace;
static rec_t ebuf[MAXH], obuf[MAXH];
static struct { tl_snapshot_t* snap; rec_t* copy; size_t n; } held[NHELD];
static uint8_t seen[MAXH + 1];
static uint64_t owners_opened, owners_released;
/* Shared with on_drop (worker thread): hst, hts, hnext, ndeleted, ndropped, drop_clock, drop_at. */
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t drop_clock, drop_at[MAXH + 1];
static bool worker_on;
#define LOCK() pthread_mutex_lock(&mu)
#define UNLOCK() pthread_mutex_unlock(&mu)
static void msleep(int ms) { struct timespec t = { ms / 1000, (long)(ms % 1000) * 1000000L }; nanosleep(&t, NULL); }

#define TR(...) do { if (trace) { fprintf(stderr, "op: " __VA_ARGS__); fputc('\n', stderr); } } while (0)
#define FAIL(...) do { fprintf(stderr, "LF-FAIL: " __VA_ARGS__); fputc('\n', stderr); __builtin_trap(); } while (0)

static uint8_t u8(void) { return P < N ? D[P++] : 0; }
static uint16_t u16(void) { uint16_t a = u8(); return (uint16_t)(a | (uint16_t)(u8() << 8)); }
static tl_ts_t gen_ts(void) { return BASE + (tl_ts_t)(u16() % DOM); }

static int cmp_rec(const void* a, const void* b) {
    const rec_t* x = a; const rec_t* y = b;
    if (x->ts != y->ts) return x->ts < y->ts ? -1 : 1;
    return x->h < y->h ? -1 : x->h > y->h;
}

static void on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) { /* worker thread or application thread */
    (void)ctx;
    LOCK();
    if (h == 0 || h >= hnext) FAIL("drop of unknown handle %" PRIu64, (uint64_t)h);
    if (hst[h] != H_DELETED) FAIL("drop of handle %" PRIu64 " ts=%" PRId64 " in state %d (1=live, 3=dropped twice)", (uint64_t)h, ts, hst[h]);
    if (hts[h] != ts) FAIL("drop of handle %" PRIu64 " with ts %" PRId64 ", stored ts %" PRId64, (uint64_t)h, ts, hts[h]);
    hst[h] = H_DROPPED; drop_at[h] = ++drop_clock; ndropped++;
    UNLOCK();
}

static void oracle_delete(tl_ts_t t1, tl_ts_t t2) { /* [t1, t2) */
    LOCK();
    for (size_t i = 0; i < nlive;) {
        if (live[i].ts >= t1 && live[i].ts < t2) {
            hst[live[i].h] = H_DELETED; ndeleted++;
            live[i] = live[--nlive];
        } else i++;
    }
    UNLOCK();
}

static size_t lb(const rec_t* a, size_t n, tl_ts_t t) { /* first index with ts >= t */
    size_t lo = 0, hi = n;
    while (lo < hi) { size_t m = lo + (hi - lo) / 2; if (a[m].ts < t) lo = m + 1; else hi = m; }
    return lo;
}

static size_t drain(tl_iter_t* it, const char* what) {
    size_t n = 0; tl_record_t r; tl_ts_t prev = TL_TS_MIN; tl_status_t st;
    while ((st = tl_iter_next(it, &r)) == TL_OK) {
        if (n >= MAXH) FAIL("%s: more than %d records", what, MAXH);
        if (r.ts < prev) FAIL("%s: order violation %" PRId64 " after %" PRId64, what, r.ts, prev);
        prev = r.ts; ebuf[n].ts = r.ts; ebuf[n].h = r.handle; n++;
    }
    if (st != TL_EOF) FAIL("%s: iterator status %s", what, tl_strerror(st));
    if (tl_iter_next(it, &r) != TL_EOF) FAIL("%s: EOF is not sticky", what);
    tl_iter_destroy(it);
    return n;
}

static void expect(const char* what, size_t gn, const rec_t* exp, size_t en) {
    qsort(ebuf, gn, sizeof *ebuf, cmp_rec);
    if (gn != en) FAIL("%s: got %zu records, expected %zu", what, gn, en);
    for (size_t i = 0; i < gn; i++)
        if (ebuf[i].ts != exp[i].ts || ebuf[i].h != exp[i].h)
            FAIL("%s: record %zu is (%" PRId64 ", %" PRIu64 "), expected (%" PRId64 ", %" PRIu64 ")",
                 what, i, ebuf[i].ts, ebuf[i].h, exp[i].ts, exp[i].h);
}

static void expect_count(const char* what, uint64_t got, uint64_t want, const tl_stats_t* st) {
    if (got == want) return;
    FAIL("%s: count %" PRIu64 ", expected %" PRIu64 " (sealed_runs=%" PRIu64 ")", what, got, want, st->memtable_sealed_runs);
}

typedef struct { size_t n, stop_at; } scan_ctx_t;
static tl_scan_decision_t scan_cb(void* ctx, const tl_record_t* r) {
    scan_ctx_t* c = ctx;
    if (c->n >= MAXH) FAIL("scan: more than %d records", MAXH);
    ebuf[c->n].ts = r->ts; ebuf[c->n].h = r->handle; c->n++;
    return c->n == c->stop_at ? TL_SCAN_STOP : TL_SCAN_CONTINUE;
}

/* s[0..n) = expected content of the snapshot, sorted by (ts, handle). */
static void verify(tl_snapshot_t* snap, const rec_t* s, size_t n, int nq) {
    tl_iter_t* it = NULL; tl_status_t st; tl_stats_t stats; uint64_t c; tl_ts_t t;
    if ((st = tl_validate(snap)) != TL_OK) FAIL("tl_validate -> %s", tl_strerror(st));
    if ((st = tl_stats(snap, &stats)) != TL_OK) FAIL("tl_stats -> %s", tl_strerror(st));
    if ((st = tl_iter_since(snap, TL_TS_MIN, &it)) != TL_OK) FAIL("iter_since -> %s", tl_strerror(st));
    expect("full scan", drain(it, "full scan"), s, n);
    if ((st = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c)) != TL_OK) FAIL("count -> %s", tl_strerror(st));
    expect_count("count(all)", c, n, &stats);
    expect_count("records_estimate", stats.records_estimate, n, &stats);
    if (n > 0 && (stats.min_ts > s[0].ts || stats.max_ts < s[n - 1].ts))
        FAIL("stats bounds [%" PRId64 ", %" PRId64 "] do not enclose the data", stats.min_ts, stats.max_ts);
    st = tl_min_ts(snap, &t);
    if (n == 0 ? st != TL_EOF : (st != TL_OK || t != s[0].ts)) FAIL("min_ts -> %s %" PRId64, tl_strerror(st), t);
    st = tl_max_ts(snap, &t);
    if (n == 0 ? st != TL_EOF : (st != TL_OK || t != s[n - 1].ts)) FAIL("max_ts -> %s %" PRId64, tl_strerror(st), t);
    for (int q = 0; q < nq; q++) {
        tl_ts_t a = gen_ts() - 2 + (u8() & 3), b = a + (tl_ts_t)(u8() % 97);
        if (u8() & 1) b += FAR;
        size_t i = lb(s, n, a), j = lb(s, n, b);
        if ((st = tl_iter_range(snap, a, b, &it)) != TL_OK) FAIL("iter_range -> %s", tl_strerror(st));
        expect("range", drain(it, "range"), s + i, j - i);
        if ((st = tl_snapshot_count_range(snap, a, b, 0, &c)) != TL_OK) FAIL("count_range -> %s", tl_strerror(st));
        expect_count("count_range", c, j - i, &stats);
        scan_ctx_t sc = { 0, 0 };
        if ((st = tl_scan_range(snap, a, b, scan_cb, &sc)) != TL_OK) FAIL("scan_range -> %s", tl_strerror(st));
        expect("scan_range", sc.n, s + i, j - i);
        if (j - i >= 2) { /* early stop: exactly stop_at callbacks */
            scan_ctx_t se = { 0, 1 + (size_t)u8() % (j - i - 1) };
            if ((st = tl_scan_range(snap, a, b, scan_cb, &se)) != TL_OK) FAIL("scan_range(stop) -> %s", tl_strerror(st));
            if (se.n != se.stop_at) FAIL("scan_range: asked to stop after %zu records, got %zu", se.stop_at, se.n);
        }
        if ((st = tl_iter_until(snap, b, &it)) != TL_OK) FAIL("iter_until -> %s", tl_strerror(st));
        expect("until", drain(it, "until"), s, j);
        if ((st = tl_iter_since(snap, a, &it)) != TL_OK) FAIL("iter_since -> %s", tl_strerror(st));
        expect("since", drain(it, "since"), s + i, n - i);
        size_t k = lb(s, n, a + 1);
        if ((st = tl_iter_point(snap, a, &it)) != TL_OK) FAIL("iter_point -> %s", tl_strerror(st));
        expect("point", drain(it, "point"), s + i, k - i);
        if ((st = tl_iter_equal(snap, a, &it)) != TL_OK) FAIL("iter_equal -> %s", tl_strerror(st));
        expect("equal", drain(it, "equal"), s + i, k - i);
        st = tl_next_ts(snap, a, &t);
        if (k == n ? st != TL_EOF : (st != TL_OK || t != s[k].ts)) FAIL("next_ts(%" PRId64 ") -> %s %" PRId64, a, tl_strerror(st), t);
        st = tl_prev_ts(snap, a, &t);
        if (i == 0 ? st != TL_EOF : (st != TL_OK || t != s[i - 1].ts)) FAIL("prev_ts(%" PRId64 ") -> %s %" PRId64, a, tl_strerror(st), t);
    }
}

static void on_owner_release(void* user) { (void)user; owners_released++; }

/* One pass over the spans of [a, b) with the given level flags. Marks rows in seen[]. */
static void span_pass(tl_ts_t a, tl_ts_t b, uint32_t flags, size_t* rows, size_t* live_rows) {
    tl_pagespan_iter_t* it = NULL; tl_pagespan_view_t v, keep; tl_status_t st; bool have_keep = false;
    tl_pagespan_owner_hooks_t hooks = { NULL, on_owner_release };
    LOCK(); uint64_t clock0 = drop_clock; UNLOCK(); /* drops up to here precede the snapshot below */
    if ((st = tl_pagespan_iter_open(tl, a, b, flags, &hooks, &it)) != TL_OK) FAIL("pagespan_iter_open -> %s", tl_strerror(st));
    owners_opened++;
    while ((st = tl_pagespan_iter_next(it, &v)) == TL_OK) {
        if (v.len == 0 || v.owner == NULL) FAIL("pagespan: empty span or no owner");
        if (v.first_ts != v.ts[0] || v.last_ts != v.ts[v.len - 1]) FAIL("pagespan: first_ts / last_ts do not match the rows");
        for (uint32_t i = 0; i < v.len; i++) {
            tl_ts_t ts = v.ts[i]; uint64_t h = v.h[i];
            if (i && ts < v.ts[i - 1]) FAIL("pagespan: span not sorted at row %u", i);
            if (ts < a || ts >= b) FAIL("pagespan: row ts %" PRId64 " outside [%" PRId64 ", %" PRId64 ")", ts, a, b);
            LOCK();
            bool known = h != 0 && h < hnext && hts[h] == ts;
            uint8_t state = known ? hst[h] : 0; uint64_t da = known ? drop_at[h] : 0;
            UNLOCK();
            if (!known) FAIL("pagespan: unknown row (%" PRId64 ", %" PRIu64 ")", ts, h);
            if (state == H_DROPPED && da <= clock0) FAIL("pagespan: row (%" PRId64 ", %" PRIu64 ") was reported as dropped before the snapshot of this iterator", ts, h);
            if (seen[h]) FAIL("pagespan: row (%" PRId64 ", %" PRIu64 ") appears twice", ts, h);
            seen[h] = 1; (*rows)++; if (state == H_LIVE) (*live_rows)++;
        }
        if (!have_keep) { keep = v; have_keep = true; } /* keep the first view beyond the close */
        else tl_pagespan_view_release(&v);
    }
    if (st != TL_EOF) FAIL("pagespan_iter_next -> %s", tl_strerror(st));
    if (tl_pagespan_iter_next(it, &v) != TL_EOF) FAIL("pagespan: EOF is not sticky");
    tl_pagespan_iter_close(it);
    if (have_keep) {
        if (owners_released == owners_opened) FAIL("pagespan: owner released while a view is alive");
        if (keep.ts[0] != keep.first_ts || keep.ts[keep.len - 1] != keep.last_ts) FAIL("pagespan: view changed after the iterator was closed");
        tl_pagespan_view_release(&keep);
    }
    if (owners_released != owners_opened) FAIL("pagespan: %" PRIu64 " owners opened, %" PRIu64 " released", owners_opened, owners_released);
}

static void pagespans(tl_ts_t a, tl_ts_t b, bool split, bool exact) {
    tl_snapshot_t* snap = NULL; tl_stats_t stats; size_t rows = 0, live_rows = 0, want = 0;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK || tl_stats(snap, &stats) != TL_OK) FAIL("stats for pagespans");
    tl_snapshot_release(snap);
    memset(seen, 0, sizeof seen);
    /* The two passes of the split mode are two snapshots. With the worker running, a record can
     * move from L0 to L1 between them and be missing from both, so split only while it is stopped. */
    if (worker_on) split = false;
    if (split) { /* L1 only, then L0 only: the union must behave like the default */
        span_pass(a, b, TL_PAGESPAN_SEGMENTS_ONLY | TL_PAGESPAN_INCLUDE_L1, &rows, &live_rows);
        span_pass(a, b, TL_PAGESPAN_SEGMENTS_ONLY | TL_PAGESPAN_INCLUDE_L0, &rows, &live_rows);
    } else span_pass(a, b, 0, &rows, &live_rows);
    for (size_t i = 0; i < nlive; i++) if (live[i].ts >= a && live[i].ts < b) want++;
    if (live_rows > want) FAIL("pagespan: %zu live rows in the spans, %zu live records in the range", live_rows, want);
    if (stats.memtable_active_records == 0 && stats.memtable_ooo_records == 0 && stats.memtable_sealed_runs == 0 && live_rows != want)
        FAIL("pagespan: memtable empty, but only %zu of %zu live records are in the spans of [%" PRId64 ", %" PRId64 ") "
             "(rows=%zu split=%d; stats before the iterator: l0=%" PRIu64 " l1=%" PRIu64 " pages=%" PRIu64 " estimate=%" PRIu64 " tombs=%" PRIu64
             " flushes=%" PRIu64 " compactions=%" PRIu64 " seals=%" PRIu64 ")", live_rows, want, a, b, rows, (int)split,
             stats.segments_l0, stats.segments_l1, stats.pages_total, stats.records_estimate, stats.tombstone_count,
             stats.flushes_total, stats.compactions_total, stats.seals_total);
    if (exact && rows != want) FAIL("pagespan: after full compaction %zu rows for %zu live records", rows, want);
}

static const rec_t* oracle_sorted(void) {
    memcpy(obuf, live, nlive * sizeof *live);
    qsort(obuf, nlive, sizeof *obuf, cmp_rec);
    return obuf;
}

static void check(int nq) {
    tl_snapshot_t* snap = NULL; tl_status_t st; uint64_t c; tl_stats_t stats;
    if ((st = tl_snapshot_acquire(tl, &snap)) != TL_OK) FAIL("snapshot_acquire -> %s", tl_strerror(st));
    const rec_t* s = oracle_sorted();
    verify(snap, s, nlive, nq);
    tl_stats(snap, &stats);
    if ((st = tl_count(tl, &c)) != TL_OK) FAIL("tl_count -> %s", tl_strerror(st));
    expect_count("tl_count", c, nlive, &stats);
    tl_snapshot_release(snap);
    uint8_t k = u8();
    tl_ts_t a = gen_ts() - 2, b = a + 1 + (tl_ts_t)(u16() % DOM);
    size_t i = lb(s, nlive, a), j = lb(s, nlive, b);
    if ((st = tl_count_range(tl, a, b, &c)) != TL_OK) FAIL("tl_count_range -> %s", tl_strerror(st));
    expect_count("tl_count_range", c, j - i, &stats);
    pagespans(TL_TS_MIN, TL_TS_MAX, k & 1, false);
    if (k & 2) pagespans(a, b, k & 4, false);
}

static void release_held(int slot, bool do_verify) {
    if (!held[slot].snap) return;
    if (do_verify) verify(held[slot].snap, held[slot].copy, held[slot].n, 1);
    tl_snapshot_release(held[slot].snap); free(held[slot].copy);
    held[slot].snap = NULL; held[slot].copy = NULL;
}

static void hold(int slot) {
    release_held(slot, true);
    tl_status_t st = tl_snapshot_acquire(tl, &held[slot].snap);
    if (st != TL_OK) FAIL("snapshot_acquire (hold) -> %s", tl_strerror(st));
    held[slot].n = nlive;
    held[slot].copy = malloc((nlive + 1) * sizeof(rec_t));
    if (!held[slot].copy) abort();
    memcpy(held[slot].copy, oracle_sorted(), nlive * sizeof(rec_t));
}

static void flush(void) {
    tl_status_t st = tl_flush(tl);
    if (st != TL_OK && st != TL_EOF && st != TL_EBUSY) FAIL("tl_flush -> %s", tl_strerror(st));
}

static void worker(bool on) { /* start or stop the background worker */
    tl_status_t st = TL_EBUSY;
    for (int i = 0; st == TL_EBUSY && i < 5000; i++) { st = on ? tl_maint_start(tl) : tl_maint_stop(tl); if (st == TL_EBUSY) msleep(1); }
    if (st != TL_OK) FAIL("%s -> %s", on ? "tl_maint_start" : "tl_maint_stop", tl_strerror(st));
    worker_on = on;
}

static void accepted(const char* what, tl_status_t st) { /* OK and EBUSY both mean "stored" */
    if (st == TL_EBUSY) {
        /* F-003: TL_OK when relieved, TL_EBUSY on timeout, and at once with the worker stopped */
        tl_status_t w = tl_wait_backpressure(tl, 1);
        if (w != TL_OK && w != TL_EBUSY) FAIL("tl_wait_backpressure -> %s", tl_strerror(w));
        if (!worker_on && w != TL_EBUSY) FAIL("tl_wait_backpressure -> TL_OK with the worker stopped");
        if (!worker_on || (u8() & 1)) flush(); /* with the worker running, leave half of the events to it */
        return;
    }
    if (st != TL_OK) FAIL("%s -> %s", what, tl_strerror(st));
}

static void append1(tl_ts_t ts) {
    if (hnext >= MAXH) return;
    if (ts == TL_TS_MAX) { /* D5: refused, nothing stored; TL_TS_MAX - 1, the largest stamp, takes its place */
        tl_status_t st = tl_append(tl, ts, 0);
        if (st != TL_EINVAL) FAIL("tl_append at TL_TS_MAX -> %s, want TL_EINVAL (D5)", tl_strerror(st));
        ts = TL_TS_MAX - 1;
    }
    LOCK();
    uint64_t h = hnext++;
    hst[h] = H_LIVE; hts[h] = ts; live[nlive].ts = ts; live[nlive].h = h; nlive++;
    UNLOCK();
    TR("append ts=%" PRId64 " h=%" PRIu64, ts, h);
    accepted("tl_append", tl_append(tl, ts, h));
}

static void batch(void) {
    static tl_record_t recs[512];
    uint8_t kind = u8();
    size_t n = 1 + ((kind & 0x80) ? (size_t)u16() % 512 : (size_t)(u8() % 24));
    tl_ts_t start = gen_ts(); uint32_t lcg = (uint32_t)u16() * 2654435761u + 1; int stp = u8() % 8;
    if (hnext + n >= MAXH) return;
    LOCK();
    for (size_t i = 0; i < n; i++) {
        tl_ts_t ts;
        switch (kind & 3) {
        case 0: ts = start + (tl_ts_t)i * stp; break;                                     /* ascending, duplicates when stp == 0 */
        case 1: ts = start - (tl_ts_t)i * stp; if (ts < BASE - 600) ts = BASE - 600; break; /* descending */
        case 2: lcg = lcg * 1664525u + 1013904223u; ts = BASE + (tl_ts_t)((lcg >> 8) % DOM); break; /* scattered */
        default: ts = gen_ts(); break;                                                    /* explicit */
        }
        uint64_t h = hnext++;
        hst[h] = H_LIVE; hts[h] = ts; live[nlive].ts = ts; live[nlive].h = h; nlive++;
        recs[i].ts = ts; recs[i].handle = h;
    }
    UNLOCK();
    TR("batch n=%zu kind=%d start=%" PRId64 " step=%d hint=%d", n, kind & 3, start, stp, (kind >> 2) & 1);
    accepted("tl_append_batch", tl_append_batch(tl, recs, n, (kind & 4) ? TL_APPEND_HINT_MOSTLY_IN_ORDER : 0));
}

static void del(tl_ts_t t1, tl_ts_t t2, bool before) {
    if (!before && t1 >= t2) return;
    TR("%s [%" PRId64 ", %" PRId64 ")", before ? "delete_before" : "delete_range", before ? TL_TS_MIN : t1, t2);
    oracle_delete(before ? TL_TS_MIN : t1, t2); /* before the call: drops may fire inside it */
    accepted("tl_delete", before ? tl_delete_before(tl, t2) : tl_delete_range(tl, t1, t2));
}

static void quiesce(void) { /* background mode: one synchronous flush, then let the worker compact */
    tl_stats_t stats; tl_snapshot_t* snap = NULL; tl_status_t st; uint64_t prev = UINT64_MAX; int idle = 0;
    if (!worker_on) worker(true);
    for (;;) {
        if (tl_snapshot_acquire(tl, &snap) != TL_OK || tl_stats(snap, &stats) != TL_OK) FAIL("stats in quiesce");
        tl_snapshot_release(snap);
        uint64_t in_mem = stats.memtable_active_records + stats.memtable_ooo_records + stats.memtable_sealed_runs;
        if (in_mem == 0 && stats.segments_l0 == 0 && stats.tombstone_count == 0) break;
        /* Flush only while something is left in the memtable. Tombstones without any L0 segment
         * can only sit in the active memtable. */
        if (in_mem > 0 || (stats.tombstone_count > 0 && stats.segments_l0 == 0)) flush();
        if ((st = tl_compact(tl)) != TL_OK) FAIL("tl_compact -> %s", tl_strerror(st));
        uint64_t left = in_mem + stats.segments_l0 + stats.tombstone_count;
        if (left < prev) { prev = left; idle = 0; }
        else if (++idle > 8000)
            FAIL("no convergence with the worker running: 8 s without progress, in_mem=%" PRIu64 " l0=%" PRIu64 " tombstones=%" PRIu64,
                 in_mem, stats.segments_l0, stats.tombstone_count);
        msleep(1);
    }
    for (int i = 0; ; i++) { /* the callbacks follow the publish on the worker thread */
        LOCK(); uint64_t a = ndropped, b = ndeleted; UNLOCK();
        if (a == b) break;
        if (i > 5000) FAIL("after full compaction %" PRIu64 " of %" PRIu64 " deleted records were reported as dropped", a, b);
        msleep(1);
    }
}

uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap);
extern _Atomic uint64_t tl_test_cuts;   /* tl_compaction.h's seam: the cuts published */
static uint64_t n_logs, n_epoch_logs, n_cut_logs;   /* the picker's reach under the worker (CP6d), printed at exit */
static void print_reach(void) {
    fprintf(stderr, "lf_ops: %" PRIu64 " logs, %" PRIu64 " whose grid gained an epoch, %" PRIu64 " with a cut\n",
            n_logs, n_epoch_logs, n_cut_logs);
}

int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
    static const size_t MEMT[4] = {480, 2400, 24000, 0}, PAGE[4] = {256, 512, 4096, 0}, SEALED[4] = {1, 2, 4, 0}, MDS[4] = {1, 2, 3, 8};
    static const tl_ts_t WIN[8] = {16, 64, 100, 1000, 4096, (tl_ts_t)1 << 20, (tl_ts_t)1 << 40, 0};
    static const size_t OOO[4] = {0, 256, 2400, 384}; /* 0 or >= 256 bytes (F-153) */
    static const double DEBT[4] = {0.0, 0.0, 0.1, 0.5};
    static const uint32_t WAIT[4] = {0, 1, 2, 5};
    static const tl_ts_t ORIGIN[8] = {0, 0, 0, 0, 137, -1, -5000, 1023};
    if (size < 5) return 0;
    if (n_logs++ == 0) atexit(print_reach);
    D = data; N = size; P = 0;
    trace = getenv("LF_TRACE") != NULL;
    nlive = 0; hnext = 1; ndeleted = ndropped = 0; owners_opened = owners_released = 0; drop_clock = 0;
    memset(hst, 0, sizeof hst);

    tl_config_t cfg; tl_config_init_defaults(&cfg);
    uint8_t c0 = u8(), c1 = u8(), c2 = u8(), c3 = u8();
    cfg.memtable_max_bytes = MEMT[c0 & 3]; cfg.target_page_bytes = PAGE[(c0 >> 2) & 3];
    cfg.sealed_max_runs = SEALED[(c0 >> 4) & 3]; cfg.max_delta_segments = MDS[(c0 >> 6) & 3];
    cfg.window_size = WIN[c1 & 7]; cfg.ooo_budget_bytes = OOO[(c1 >> 3) & 3];
    cfg.window_origin = ORIGIN[c3 & 7];
    if ((c3 >> 3) & 1) cfg.window_size = ((c3 >> 4) & 1) ? 7 : 1; /* (TL_TS_MAX - origin) % 7 == 0 for origin 0: the top window's end is TL_TS_MAX, bounded */
    cfg.delete_debt_threshold = DEBT[(c1 >> 5) & 3];
    if (c1 & 0x80) { cfg.max_compaction_inputs = 2; cfg.max_compaction_windows = 3; cfg.compaction_target_bytes = 4096; }
    if (c2 & 3) {
        cfg.adaptive.target_records = (c2 & 2) ? 64 : 16; cfg.adaptive.min_window = 4;
        cfg.adaptive.max_window = (tl_ts_t)1 << 20; cfg.adaptive.hysteresis_pct = 10;
        cfg.adaptive.window_quantum = (c2 & 4) ? 8 : 0; cfg.adaptive.alpha = 0.5; cfg.adaptive.warmup_flushes = 1;
        cfg.adaptive.failure_backoff_threshold = 2; cfg.adaptive.failure_backoff_pct = 50;
    }
    cfg.maintenance_mode = TL_MAINT_BACKGROUND; cfg.log_level = TL_LOG_NONE;
    cfg.sealed_wait_ms = WAIT[(c2 >> 3) & 3]; cfg.maintenance_wakeup_ms = 1 + ((c2 >> 5) & 3);
    cfg.on_drop_handle = on_drop;
    uint64_t cuts0 = tl_test_cuts;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) FAIL("tl_open -> %s (c0=%u c1=%u c2=%u c3=%u)", tl_strerror(st), c0, c1, c2, c3);
    worker_on = true; /* tl_open starts the worker in background mode */
    TR("open c0=%u c1=%u c2=%u c3=%u", c0, c1, c2, c3);

    while (P < N) {
        uint8_t op = u8() % 32;
        if (op < 12) append1(gen_ts());
        else if (op < 15) batch();
        else if (op < 17) { tl_ts_t a = gen_ts(); del(a, a + 1 + (u8() % 40), false); }
        else if (op == 17) { tl_ts_t a = gen_ts(); del(a, a + 1 + (tl_ts_t)(u16() % DOM), false); }
        else if (op == 18) { if (nlive) { tl_ts_t a = live[u16() % nlive].ts; del(a, a + 1, false); } }
        else if (op == 19) del(0, gen_ts(), true);
        else if (op == 20) del(gen_ts(), TL_TS_MAX, false);
        else if (op == 21) { static const tl_ts_t EXT[4] = {TL_TS_MIN, TL_TS_MIN + 1, TL_TS_MAX - 1, TL_TS_MAX};
                             uint8_t k = u8(); append1(k & 4 ? EXT[k & 3] : gen_ts() + FAR); }
        else if (op < 24) { TR("flush"); flush(); }
        else if (op == 24) { TR("worker %s", worker_on ? "stop" : "start"); worker(!worker_on); }
        else if (op == 25) { TR("compact request"); if ((st = tl_compact(tl)) != TL_OK) FAIL("tl_compact -> %s", tl_strerror(st)); }
        else if (op < 29) { TR("check"); check(u8() % 4); }
        else if (op == 29) { TR("hold"); hold(u8() % NHELD); }
        else if (op == 30) { TR("verify held"); release_held(u8() % NHELD, true); }
        else { tl_ts_t a = gen_ts(); del(a, a, false); /* empty: no-op */ check(0); }
    }
    N = 0; /* no more input: the final checks use zero bytes */
    check(2);
    for (int i = 0; i < NHELD; i++) release_held(i, true);
    quiesce();
    check(2);
    pagespans(TL_TS_MIN, TL_TS_MAX, false, true);
    tl_ts_t eo, es[TL_GRID_MAX], ez[TL_GRID_MAX];
    n_epoch_logs += tl_test_grid(tl, &eo, es, ez, TL_GRID_MAX) > 1;
    tl_close(tl); tl = NULL;   /* the worker has stopped: the count is final */
    n_cut_logs += tl_test_cuts > cuts0;
    return 0;
}
