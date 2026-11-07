/* Engine micro-benchmarks for interleaved A/B runs (benchmarks/ab.py), which builds this one source against every
 * tag from v1.4.0 on. So: v1.4.0's public API only. A benchmark of a newer function declares it weak
 * (`extern tl_status_t tl_new_fn(...) __attribute__((weak));`) and returns NAN when it is NULL: main prints
 * "SKIP absent" and ab.py reports the benchmark as new. A struct field added after v1.4.0 cannot be detected: never
 * read one.
 *
 *   micro --list      one line per benchmark: <name> <findings> <unit>
 *   micro <name>      run it and print one number; lower is better
 *
 * Each benchmark is tagged with the review finding(s) it measures (findings.md; the perf plan's bench lists) and
 * is sized to run well under a second on the fixed code. Shapes come from the review's harnesses (review-scratch):
 * perf/manyseg.c, algo/perf_*.c, verify-codex-core-b/c13*.c, perf/snapcopy.c, perf/rwblock.c, perf/memfoot.c,
 * perf/tomb_native.c, mem/head_retention.c, coord/f161/stale.c, verify-perf/manifest_quad.c (public-API form). */
#define _GNU_SOURCE
#include <malloc.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "timelog/timelog.h"

#define CHECK(x) do { tl_status_t s_ = (x); if (s_ != TL_OK && s_ != TL_EBUSY) { \
    fprintf(stderr, "%s:%d: %s -> %s\n", __FILE__, __LINE__, #x, tl_strerror(s_)); exit(2); } } while (0)

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec + (double)t.tv_nsec / 1e9; }
static uint64_t rng = 88172645463325252ull;
static uint64_t xs(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* Counting allocator: live and peak bytes through tl_config_t.allocator. */
static atomic_llong g_live, g_peak;
static void acct(void* p, int sign) {
    if (p == NULL) return;
    long long v = atomic_fetch_add(&g_live, sign * (long long)malloc_usable_size(p)) + sign * (long long)malloc_usable_size(p);
    long long pk = atomic_load(&g_peak);
    while (v > pk && !atomic_compare_exchange_weak(&g_peak, &pk, v)) {}
}
static void* c_malloc(void* c, size_t n) { (void)c; void* p = malloc(n); acct(p, 1); return p; }
static void* c_calloc(void* c, size_t a, size_t b) { (void)c; void* p = calloc(a, b); acct(p, 1); return p; }
static void* c_realloc(void* c, void* o, size_t n) { (void)c; acct(o, -1); void* p = realloc(o, n); acct(p ? p : o, 1); return p; }
static void c_free(void* c, void* p) { (void)c; acct(p, -1); free(p); }

static tl_config_t manual(void) {
    tl_config_t cfg; CHECK(tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_DISABLED; cfg.log_level = TL_LOG_NONE;
    return cfg;
}
static void counting(tl_config_t* cfg) {
    cfg->allocator.malloc_fn = c_malloc; cfg->allocator.calloc_fn = c_calloc;
    cfg->allocator.realloc_fn = c_realloc; cfg->allocator.free_fn = c_free;
}
static tl_timelog_t* open_log(const tl_config_t* cfg) { tl_timelog_t* tl = NULL; CHECK(tl_open(cfg, &tl)); return tl; }
static void drain(tl_timelog_t* tl) { tl_status_t st; while ((st = tl_maint_step(tl)) == TL_OK) {} if (st != TL_EOF) CHECK(st); }
static void flush_all(tl_timelog_t* tl) { tl_status_t st; do { st = tl_flush(tl); } while (st == TL_EBUSY); CHECK(st); }
static void compact_all(tl_timelog_t* tl) { flush_all(tl); CHECK(tl_compact(tl)); drain(tl); }
static void append(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t h) { if (tl_append(tl, ts, h) == TL_EBUSY) flush_all(tl); }
static void stats(tl_timelog_t* tl, tl_stats_t* s) { tl_snapshot_t* sn = NULL; CHECK(tl_snapshot_acquire(tl, &sn)); CHECK(tl_stats(sn, s)); tl_snapshot_release(sn); }

/*---------------------------------------------------------------------------- many L1 segments (F-089) */
#define NSEG 20000
static tl_timelog_t* g_tl;
static tl_snapshot_t* g_snap;
static void l1_setup(void) {   /* NSEG one-record windows, all compacted into L1 */
    tl_config_t cfg = manual(); cfg.window_size = 1; cfg.memtable_max_bytes = (size_t)64 << 20;
    g_tl = open_log(&cfg);
    tl_record_t* r = malloc(NSEG * sizeof *r);
    for (size_t i = 0; i < NSEG; i++) { r[i].ts = (tl_ts_t)i; r[i].handle = i + 1; }
    CHECK(tl_append_batch(g_tl, r, NSEG, 0)); free(r);
    compact_all(g_tl);
    CHECK(tl_snapshot_acquire(g_tl, &g_snap));
    tl_stats_t s; CHECK(tl_stats(g_snap, &s));
    if (s.segments_l1 != NSEG) { fprintf(stderr, "l1 setup: %llu segments\n", (unsigned long long)s.segments_l1); exit(2); }
}
static tl_ts_t rnd_ts(void) { return (tl_ts_t)(xs() % (NSEG - 16)); }
#define L1_LOOP(q, body) do { l1_setup(); double t0 = now(); for (int i = 0; i < (q); i++) { tl_ts_t k = rnd_ts(); (void)k; body; } \
    return (now() - t0) / (q) * 1e9; } while (0)
static double l1_point(void) { tl_iter_t* it; tl_record_t r; L1_LOOP(4000, { CHECK(tl_iter_point(g_snap, k, &it)); CHECK(tl_iter_next(it, &r)); tl_iter_destroy(it); }); }
static double l1_count_point(void) { uint64_t c; L1_LOOP(4000, { CHECK(tl_snapshot_count_range(g_snap, k, k + 1, 0, &c)); }); }
static double l1_count_10(void) { uint64_t c; L1_LOOP(4000, { CHECK(tl_snapshot_count_range(g_snap, k, k + 10, 0, &c)); }); }
static double l1_range_10(void) { tl_iter_t* it; tl_record_t r; L1_LOOP(2000, { CHECK(tl_iter_range(g_snap, k, k + 10, &it)); while (tl_iter_next(it, &r) == TL_OK) {} tl_iter_destroy(it); }); }
static double l1_next_ts(void) { tl_ts_t o; L1_LOOP(500, { CHECK(tl_next_ts(g_snap, k, &o)); }); }
static double l1_stats(void) { tl_stats_t s; L1_LOOP(200, { CHECK(tl_stats(g_snap, &s)); }); }
static double l1_since_first(void) { tl_iter_t* it; tl_record_t r; L1_LOOP(200, { CHECK(tl_iter_since(g_snap, TL_TS_MIN, &it)); CHECK(tl_iter_next(it, &r)); tl_iter_destroy(it); }); }
static double l1_scan(void) {   /* ns per record of a full scan after creation */
    l1_setup(); double best = 1e30;
    for (int rep = 0; rep < 5; rep++) {
        tl_iter_t* it; tl_record_t r; size_t n = 0;
        CHECK(tl_iter_since(g_snap, TL_TS_MIN, &it));
        double t0 = now(); while (tl_iter_next(it, &r) == TL_OK) n++; double dt = now() - t0;
        tl_iter_destroy(it);
        if (n != NSEG) exit(2);
        if (dt < best) best = dt;
    }
    return best / NSEG * 1e9;
}

/*---------------------------------------------------------------------------- counts and point lookups */
static double count_sealed_ooo(void) {   /* F-021: counts over sealed memruns that hold out-of-order runs and tombstones */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = 256 << 10; cfg.sealed_max_runs = 128;
    tl_timelog_t* tl = open_log(&cfg);
    tl_ts_t t = 1000000;
    for (int i = 0; i < 400000; i++) {
        tl_ts_t ts = (xs() % 10 == 0) ? t - 1 - (tl_ts_t)(xs() % 2000) : (t += 3);
        if (tl_append(tl, ts, (tl_handle_t)(i + 1)) == TL_EBUSY) { fprintf(stderr, "sealed queue full\n"); exit(2); }
        if (i % 20000 == 10000) CHECK(tl_delete_range(tl, t - 1500, t - 1400));
    }
    tl_stats_t s; stats(tl, &s);
    if (s.memtable_sealed_runs < 8) { fprintf(stderr, "only %llu sealed runs\n", (unsigned long long)s.memtable_sealed_runs); exit(2); }
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn));
    uint64_t c; double t0 = now();
    for (int i = 0; i < 20000; i++) { tl_ts_t a = 1000000 + (tl_ts_t)(xs() % 1200000); CHECK(tl_snapshot_count_range(sn, a, a + 3000, 0, &c)); }
    return (now() - t0) / 20000 * 1e9;
}
static double point_small(void) {   /* F-109: point lookup on a small log, per-call allocation and setup */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg);
    for (int i = 0; i < 1000; i++) append(tl, i, (tl_handle_t)(i + 1));
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn));
    tl_iter_t* it; tl_record_t r; double t0 = now();
    for (int i = 0; i < 200000; i++) { CHECK(tl_iter_point(sn, (tl_ts_t)(xs() % 1000), &it)); CHECK(tl_iter_next(it, &r)); tl_iter_destroy(it); }
    return (now() - t0) / 200000 * 1e9;
}
static double point_dups(void) {   /* F-049: 100k records at one timestamp, time to the first record */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; tl_timelog_t* tl = open_log(&cfg);
    for (int i = 0; i < 100000; i++) append(tl, 5, (tl_handle_t)(i + 1));
    compact_all(tl);
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn));
    tl_iter_t* it; tl_record_t r; double t0 = now();
    for (int i = 0; i < 50; i++) { CHECK(tl_iter_point(sn, 5, &it)); CHECK(tl_iter_next(it, &r)); tl_iter_destroy(it); }
    return (now() - t0) / 50 * 1e6;
}
static tl_snapshot_t* million_in_l1(tl_timelog_t** out) {
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; tl_timelog_t* tl = open_log(&cfg);
    tl_record_t* r = malloc(1000000 * sizeof *r);
    for (size_t i = 0; i < 1000000; i++) { r[i].ts = (tl_ts_t)i; r[i].handle = i + 1; }
    CHECK(tl_append_batch(tl, r, 1000000, TL_APPEND_HINT_MOSTLY_IN_ORDER)); free(r);
    compact_all(tl);
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); *out = tl; return sn;
}
/* F-106: blocks of 20 calls until 50 ms or 200,000 calls. A v1.4.0 walk stops after one block of milliseconds-long
 * calls; a search, a count or a few per call, runs long enough to measure. */
static double max_ts(void) {
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_ts_t o; int n = 0; double t0 = now();
    do { for (int i = 0; i < 20; i++, n++) CHECK(tl_max_ts(sn, &o)); } while (n < 200000 && now() - t0 < 0.05);
    return (now() - t0) / n * 1e6;
}
static double prev_ts_walk(void) {   /* walking back from the end, one record a step */
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_ts_t t = 1000000; int n = 0; double t0 = now();
    do { for (int i = 0; i < 20; i++, n++) CHECK(tl_prev_ts(sn, t, &t)); } while (n < 200000 && now() - t0 < 0.05);
    return (now() - t0) / n * 1e6;
}

/*---------------------------------------------------------------------------- deletes and tombstones */
static double delete_points(void) {   /* F-048 (and the F-022 reserve): disjoint 1-tick deletes, append order */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg); double t0 = now();
    for (int i = 0; i < 20000; i++) CHECK(tl_delete_range(tl, 10 * i, 10 * i + 1));
    return (now() - t0) / 20000 * 1e9;
}
static double delete_wide(void) {   /* F-048: one delete over 20000 fragments */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg);
    for (int i = 0; i < 20000; i++) CHECK(tl_delete_range(tl, 10 * i, 10 * i + 1));
    double t0 = now(); CHECK(tl_delete_before(tl, 10 * 20000)); return (now() - t0) * 1e3;
}
static double tomb_count_10(void) {   /* F-102: narrow count with 20000 pending point tombstones over L1 data */
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_snapshot_release(sn);
    for (int k = 0; k < 20000; k++) { tl_ts_t ts = (tl_ts_t)(50 * k + 7); CHECK(tl_delete_range(tl, ts, ts + 1)); }
    CHECK(tl_snapshot_acquire(tl, &sn)); uint64_t c; double t0 = now();
    for (int i = 0; i < 2000; i++) { tl_ts_t a = (tl_ts_t)(xs() % 999000); CHECK(tl_snapshot_count_range(sn, a, a + 10, 0, &c)); }
    return (now() - t0) / 2000 * 1e9;
}
static double tomb_iter_10(void) {   /* F-102: narrow iterator creation with 20000 pending point tombstones */
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_snapshot_release(sn);
    for (int k = 0; k < 20000; k++) { tl_ts_t ts = (tl_ts_t)(50 * k + 7); CHECK(tl_delete_range(tl, ts, ts + 1)); }
    CHECK(tl_snapshot_acquire(tl, &sn)); tl_iter_t* it; tl_record_t r; double t0 = now();
    for (int i = 0; i < 2000; i++) { tl_ts_t a = (tl_ts_t)(xs() % 999000); CHECK(tl_iter_range(sn, a, a + 10, &it)); (void)tl_iter_next(it, &r); tl_iter_destroy(it); }
    return (now() - t0) / 2000 * 1e9;
}
static double tomb_next_ts(void) {   /* F-102: next_ts with 20000 pending point deletes over L1 data */
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_snapshot_release(sn);
    for (int k = 0; k < 20000; k++) { tl_ts_t ts = (tl_ts_t)(50 * k + 7); CHECK(tl_delete_range(tl, ts, ts + 1)); }
    CHECK(tl_snapshot_acquire(tl, &sn)); tl_ts_t o; double t0 = now();
    for (int i = 0; i < 2000; i++) CHECK(tl_next_ts(sn, (tl_ts_t)(xs() % 999000), &o));
    return (now() - t0) / 2000 * 1e9;
}
static double tomb_count_runs(void) {   /* F-102: full count over narrow runs with 20000 pending point deletes around them */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; cfg.ooo_budget_bytes = 256;
    tl_timelog_t* tl = open_log(&cfg);
    for (int i = 0; i < 10; i++) append(tl, 100 + i, (tl_handle_t)(i + 1));   /* an L0 segment */
    flush_all(tl);
    append(tl, 1000000000000LL, 1);
    for (int i = 0; i < 11; i++) append(tl, 200 + i, (tl_handle_t)(i + 1));   /* late: a sealed memrun */
    for (int k = 0; k < 20000; k++) CHECK(tl_delete_range(tl, 2 * k + 1, 2 * k + 2));
    for (int i = 0; i < 10; i++) append(tl, 300 + i, (tl_handle_t)(i + 1));   /* the memtable */
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); uint64_t c = 0; double t0 = now();
    for (int i = 0; i < 2000; i++) CHECK(tl_snapshot_count_range(sn, TL_TS_MIN, 0, 1, &c));
    double dt = now() - t0;
    if (c != 22) { fprintf(stderr, "tomb_count_runs: %llu records, want 22\n", (unsigned long long)c); exit(2); }
    return dt / 2000 * 1e9;
}

/*---------------------------------------------------------------------------- write path and memory */
static double ooo_head_rescan(void) {   /* F-046: OOO appends with a tombstone inside the OOO head range */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg); tl_ts_t t = 1000000000; double t0 = now();
    for (int i = 0; i < 300000; i++) {
        tl_ts_t ts = (xs() % 100 < 7) ? t - 1 - (tl_ts_t)(xs() % 60000) : (t += 1 + (tl_ts_t)(xs() % 3));
        append(tl, ts, (tl_handle_t)(i + 1));
        if (i % 20000 == 10000 && tl_delete_range(tl, t - 30000, t - 29999) == TL_EBUSY) flush_all(tl);
    }
    return (now() - t0) / 300000 * 1e9;
}
static double ooo_sort(void) {   /* F-166: OOO head sorts at flush and seal, uniformly shuffled timestamps */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg); double t0 = now();
    for (int i = 0; i < 1000000; i++) append(tl, (tl_ts_t)(xs() % 1000000), (tl_handle_t)(i + 1));
    flush_all(tl);
    return (now() - t0) / 1000000 * 1e9;
}
static double snapshot_after_write(void) {   /* F-043: snapshot acquire right after a write, 500k active records */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; tl_timelog_t* tl = open_log(&cfg);
    tl_ts_t t = 0;
    for (; t < 500000; t++) CHECK(tl_append(tl, t, (tl_handle_t)(t + 1)));
    double t0 = now();
    for (int i = 0; i < 200; i++) { CHECK(tl_append(tl, t, (tl_handle_t)(t + 1))); t++; tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); tl_snapshot_release(sn); }
    return (now() - t0) / 200 * 1e6;
}
static double snapshot_after_write_tombs(void) {   /* F-043: the same over 20000 pending point deletes, shared too */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; tl_timelog_t* tl = open_log(&cfg);
    for (int k = 0; k < 20000; k++) CHECK(tl_delete_range(tl, 10 * k, 10 * k + 1));
    tl_ts_t t = 1000000; double t0 = now();
    for (int i = 0; i < 200; i++) { CHECK(tl_append(tl, t, (tl_handle_t)(t + 1))); t++; tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); tl_snapshot_release(sn); }
    return (now() - t0) / 200 * 1e6;
}
static double snapshot_after_delete(void) {   /* F-043: snapshot acquire right after a delete, 20000 pending, shared now */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; tl_timelog_t* tl = open_log(&cfg);
    for (int k = 0; k < 20000; k++) CHECK(tl_delete_range(tl, 10 * k, 10 * k + 1));
    tl_ts_t t = 10 * 20000; double t0 = now();
    for (int i = 0; i < 200; i++) { CHECK(tl_delete_range(tl, t, t + 1)); t += 10; tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); tl_snapshot_release(sn); }
    return (now() - t0) / 200 * 1e6;
}
static atomic_int g_stop;
static atomic_llong g_last;
static void* reader_main(void* arg) {
    (void)arg;
    while (!atomic_load(&g_stop)) {
        tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(g_tl, &sn));
        tl_iter_t* it; tl_record_t r; CHECK(tl_iter_point(sn, (tl_ts_t)atomic_load(&g_last), &it)); (void)tl_iter_next(it, &r);
        tl_iter_destroy(it); tl_snapshot_release(sn);
    }
    return NULL;
}
static int cmp_d(const void* a, const void* b) { double x = *(const double*)a, y = *(const double*)b; return (x > y) - (x < y); }
static double rw_append_p99(void) {   /* F-043: writer p99 append latency next to a snapshot+point reader */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)16 << 20; g_tl = open_log(&cfg);
    for (tl_ts_t t = 0; t < 200000; t++) CHECK(tl_append(g_tl, t, 1));
    pthread_t th; pthread_create(&th, NULL, reader_main, NULL);
    enum { N = 30000 }; static double lat[N];
    for (int i = 0; i < N; i++) {
        double a = now(); append(g_tl, 200000 + i, 1); lat[i] = now() - a;
        atomic_store(&g_last, 200000 + i);
    }
    atomic_store(&g_stop, 1); pthread_join(th, NULL);
    qsort(lat, N, sizeof lat[0], cmp_d);
    return lat[N * 99 / 100] * 1e9;
}
static double memfoot_unflushed(void) {   /* F-108: live bytes per record after 1M appends, before any flush */
    tl_config_t cfg = manual(); cfg.sealed_max_runs = 64; counting(&cfg);
    tl_timelog_t* tl = open_log(&cfg); long long base = atomic_load(&g_live);
    for (tl_ts_t t = 0; t < 1000000; t++) CHECK(tl_append(tl, t, (tl_handle_t)(t + 1)));
    return (double)(atomic_load(&g_live) - base) / 1e6;
}
static double memfoot_compact_peak(void) {   /* F-108: peak bytes per record while compacting one dense random window */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; counting(&cfg);
    tl_timelog_t* tl = open_log(&cfg);
    tl_record_t* r = malloc(1000000 * sizeof *r);
    for (size_t i = 0; i < 1000000; i++) { r[i].ts = (tl_ts_t)(xs() % 1000000); r[i].handle = i + 1; }
    CHECK(tl_append_batch(tl, r, 1000000, 0)); free(r);
    flush_all(tl);
    atomic_store(&g_peak, atomic_load(&g_live));
    CHECK(tl_compact(tl)); drain(tl);
    return (double)atomic_load(&g_peak) / 1e6;
}
static double head_retention(void) {   /* F-157: bytes per record still held after a descending batch is flushed */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)256 << 20; counting(&cfg);
    tl_timelog_t* tl = open_log(&cfg); long long base = atomic_load(&g_live);
    enum { N = 500000 };
    tl_record_t* r = malloc(N * sizeof *r);
    for (size_t i = 0; i < N; i++) { r[i].ts = (tl_ts_t)(N - i); r[i].handle = i + 1; }
    CHECK(tl_append_batch(tl, r, N, 0)); free(r);
    flush_all(tl); CHECK(tl_compact(tl)); drain(tl);
    tl_record_t one = { 8 * N, 1 }; CHECK(tl_append_batch(tl, &one, 1, 0)); flush_all(tl);
    return (double)(atomic_load(&g_live) - base) / N;
}
static double stale_cache(void) {   /* F-161: bytes per record held after a flush by the memview cached before it */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)64 << 20; counting(&cfg);
    tl_timelog_t* tl = open_log(&cfg); long long base = atomic_load(&g_live);
    for (tl_ts_t t = 0; t < 500000; t++) CHECK(tl_append(tl, t, (tl_handle_t)(t + 1)));
    tl_snapshot_t* sn; CHECK(tl_snapshot_acquire(tl, &sn)); tl_snapshot_release(sn);   /* caches a memview */
    flush_all(tl);
    long long l0_bytes = atomic_load(&g_live) - base;
    return (double)l0_bytes / 500000;
}

/*---------------------------------------------------------------------------- maintenance */
static double l1_rewrite_all(void) {   /* F-047, F-045: a delete over 20000 L1 windows, then the compaction that rewrites them */
    l1_setup(); tl_snapshot_release(g_snap);
    CHECK(tl_delete_range(g_tl, 0, NSEG / 2));
    flush_all(g_tl);
    double t0 = now(); CHECK(tl_compact(g_tl)); drain(g_tl); return (now() - t0) * 1e3;
}
static double retention_compaction(void) {   /* F-045: each delete_before makes the next compaction rewrite every L1 */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = 256 << 10; cfg.max_delta_segments = 2;
    tl_timelog_t* tl = open_log(&cfg);
    tl_ts_t t = 1700000000000LL; double maint = 0;
    for (int i = 0; i < 600000; i++) {
        t += 1000;   /* 3600 records per one-hour window; keep the last 400k records */
        append(tl, t, (tl_handle_t)(i + 1));
        if (i % 50000 == 49999) CHECK(tl_delete_before(tl, t - 400000000));
        if (i % 10000 == 9999) { double a = now(); drain(tl); maint += now() - a; }
    }
    return maint * 1e3;
}
static double straggler_compaction(void) {   /* F-045: one late record in the oldest of 20000 L1 windows, one new one */
    l1_setup(); tl_snapshot_release(g_snap);
    append(g_tl, 0, 1); append(g_tl, NSEG + 5, 2);
    flush_all(g_tl);
    double t0 = now(); CHECK(tl_compact(g_tl)); drain(g_tl); return (now() - t0) * 1e3;
}
static double sparse_ingest_at(tl_ts_t hour) {   /* 100,000 hourly records, the picked window, loaded and compacted */
    tl_config_t cfg = manual(); cfg.memtable_max_bytes = (size_t)16 << 20;
    tl_timelog_t* tl = open_log(&cfg); double t0 = now();
    for (int i = 0; i < 100000; i++) append(tl, (tl_ts_t)i * hour, (tl_handle_t)(i + 1));
    compact_all(tl);
    return (now() - t0) / 100000 * 1e9;
}
static double sparse_ingest(void) { return sparse_ingest_at(3600000); }   /* F-104: as ms */
static double sparse_ingest_ns(void) { return sparse_ingest_at((tl_ts_t)3600000 * 1000000); }   /* F-216: as ns */
static double tomb_folded_count(void) {   /* F-102: full count after 20000 flushed point deletes and maintenance */
    tl_timelog_t* tl; tl_snapshot_t* sn = million_in_l1(&tl); tl_snapshot_release(sn);
    for (int k = 0; k < 20000; k++) { tl_ts_t ts = (tl_ts_t)(50 * k + 7); CHECK(tl_delete_range(tl, ts, ts + 1)); }
    flush_all(tl); drain(tl);   /* 1.4.0: 1 L0 segment is not due, the 20000 tombstones stay */
    CHECK(tl_snapshot_acquire(tl, &sn)); uint64_t c; double t0 = now();
    for (int i = 0; i < 200; i++) CHECK(tl_snapshot_count_range(sn, TL_TS_MIN, 0, 1, &c));
    return (now() - t0) / 200 * 1e6;
}
static double compaction_starvation(void) {   /* F-044: worst L0 while an app thread flushes every 10 ms (background) */
    tl_config_t cfg; CHECK(tl_config_init_defaults(&cfg)); cfg.log_level = TL_LOG_NONE;
    cfg.window_size = (tl_ts_t)1 << 40;   /* one window: each compaction merges everything, longer than 10 ms */
    tl_timelog_t* tl = open_log(&cfg); tl_ts_t t = 1700000000000LL; uint64_t worst = 0; double t0 = now();
    for (int i = 0; i < 500000; i++) {
        t += 100;
        if (tl_append(tl, t, (tl_handle_t)(i + 1)) == TL_EBUSY) (void)tl_flush(tl);
        if (i % 5000 == 4999) {
            (void)tl_flush(tl);
            tl_stats_t s; stats(tl, &s); if (s.segments_l0 > worst) worst = s.segments_l0;
            double d = t0 + (i + 1) / 500000.0 - now();   /* pace the writer at 500k appends per second */
            if (d > 0) { struct timespec ts = {0, (long)(d * 1e9)}; nanosleep(&ts, NULL); }
        }
    }
    tl_close(tl);
    return (double)worst;
}
static double flush_loop_l0_peak(void) {   /* F-214: worst L0 while an app thread appends and flushes, unpaced (background) */
    tl_config_t cfg; CHECK(tl_config_init_defaults(&cfg)); cfg.log_level = TL_LOG_NONE; cfg.window_size = 1000;
    tl_timelog_t* tl = open_log(&cfg); tl_record_t pre[200];
    for (int i = 0; i < 200; i++) { pre[i].ts = (tl_ts_t)i * 1000; pre[i].handle = 1; }   /* the review's starve.c */
    CHECK(tl_append_batch(tl, pre, 200, 0)); flush_all(tl); CHECK(tl_compact(tl)); tl_stats_t s; stats(tl, &s);
    for (int i = 0; i < 1000 && (s.segments_l0 != 0 || s.segments_l1 != 200); i++) {
        struct timespec d = {0, 10000000}; nanosleep(&d, NULL); stats(tl, &s);
    }
    uint64_t worst = 0;
    for (int i = 0; i < 20000; i++) {
        CHECK(tl_append(tl, 200000 + i, 1)); (void)tl_flush(tl);
        if (i % 64 == 0) { stats(tl, &s); if (s.segments_l0 > worst) worst = s.segments_l0; }
    }
    tl_close(tl);
    return (double)worst;
}
static double write_amp(void) {   /* F-103: in-order ingest into one window, compacting every 250k records */
    tl_config_t cfg = manual(); cfg.window_size = (tl_ts_t)1 << 40; cfg.memtable_max_bytes = (size_t)16 << 20;
    tl_timelog_t* tl = open_log(&cfg); double maint = 0;
    for (int i = 0; i < 1500000; i++) {
        append(tl, i, (tl_handle_t)(i + 1));
        if (i % 250000 == 249999) { double a = now(); compact_all(tl); maint += now() - a; }
    }
    return maint / 1500000 * 1e9;
}
static double backfill_dense(void) {   /* F-206, F-103: 5000 hourly records, then 26 h in order at 20/s, the picked window */
    tl_config_t cfg = manual(); tl_timelog_t* tl = open_log(&cfg); double maint = 0;
    for (int i = 0; i < 5000; i++) append(tl, (tl_ts_t)i * 3600000, (tl_handle_t)(i + 1));
    compact_all(tl);
    tl_ts_t t = (tl_ts_t)5000 * 3600000;
    for (int i = 0; i < 26 * 3600 * 20; i++, t += 50) {
        append(tl, t, (tl_handle_t)(i + 5001));
        if (i % 20000 == 19999) { double a = now(); drain(tl); maint += now() - a; }
    }
    return maint / (26 * 3600 * 20) * 1e9;
}
static double late_rewrite(void) {   /* F-103: one late record per compaction lands anywhere in a 1M-record window */
    tl_config_t cfg = manual(); cfg.window_size = (tl_ts_t)1 << 40; cfg.memtable_max_bytes = (size_t)16 << 20;
    tl_timelog_t* tl = open_log(&cfg); tl_ts_t t = 0;
    for (; t < 1000000; t++) append(tl, t, (tl_handle_t)(t + 1));
    compact_all(tl); double maint = 0;
    for (int r = 0; r < 20; r++) {
        for (int i = 0; i < 50000; i++, t++) append(tl, t, (tl_handle_t)(t + 1));
        append(tl, (tl_ts_t)(xs() % (uint64_t)t), 1);
        double a = now(); compact_all(tl); maint += now() - a;
    }
    return maint / (20 * 50001) * 1e9;
}

typedef struct { const char* name; const char* tags; const char* unit; double (*fn)(void); } bench_t;
static const bench_t BENCH[] = {
    {"l1_point", "F-089,F-049", "ns/op", l1_point},
    {"l1_count_point", "F-089", "ns/op", l1_count_point},
    {"l1_count_10", "F-089", "ns/op", l1_count_10},
    {"l1_range_10", "F-089", "ns/op", l1_range_10},
    {"l1_next_ts", "F-089", "ns/op", l1_next_ts},
    {"l1_stats", "F-089", "ns/op", l1_stats},
    {"l1_since_first", "F-089", "ns/op", l1_since_first},
    {"l1_scan", "F-089", "ns/record", l1_scan},
    {"count_sealed_ooo", "F-021", "ns/op", count_sealed_ooo},
    {"point_small", "F-109", "ns/op", point_small},
    {"point_dups", "F-049", "us/op", point_dups},
    {"max_ts", "F-106", "us/op", max_ts},
    {"prev_ts_walk", "F-106", "us/op", prev_ts_walk},
    {"delete_points", "F-048,F-022", "ns/op", delete_points},
    {"delete_wide", "F-048", "ms", delete_wide},
    {"tomb_count_10", "F-102", "ns/op", tomb_count_10},
    {"tomb_iter_10", "F-102", "ns/op", tomb_iter_10},
    {"tomb_next_ts", "F-102", "ns/op", tomb_next_ts},
    {"tomb_count_runs", "F-102", "ns/op", tomb_count_runs},
    {"ooo_head_rescan", "F-046", "ns/append", ooo_head_rescan},
    {"ooo_sort", "F-166", "ns/append", ooo_sort},
    {"snapshot_after_write", "F-043", "us/op", snapshot_after_write},
    {"snapshot_after_write_tombs", "F-043", "us/op", snapshot_after_write_tombs},
    {"snapshot_after_delete", "F-043", "us/op", snapshot_after_delete},
    {"rw_append_p99", "F-043", "ns", rw_append_p99},
    {"memfoot_unflushed", "F-108", "B/record", memfoot_unflushed},
    {"memfoot_compact_peak", "F-108", "B/record", memfoot_compact_peak},
    {"head_retention", "F-157", "B/record", head_retention},
    {"stale_cache", "F-161", "B/record", stale_cache},
    {"l1_rewrite_all", "F-047,F-045", "ms", l1_rewrite_all},
    {"retention_compaction", "F-045", "ms", retention_compaction},
    {"straggler_compaction", "F-045,F-047", "ms", straggler_compaction},
    {"sparse_ingest", "F-104", "ns/record", sparse_ingest},
    {"sparse_ingest_ns", "F-216", "ns/record", sparse_ingest_ns},
    {"tomb_folded_count", "F-102", "us/op", tomb_folded_count},
    {"compaction_starvation", "F-044", "L0_segments", compaction_starvation},
    {"flush_loop_l0_peak", "F-214", "L0_segments", flush_loop_l0_peak},
    {"write_amp", "F-103", "ns/record", write_amp},
    {"backfill_dense", "F-206,F-103", "ns/record", backfill_dense},
    {"late_rewrite", "F-103", "ns/record", late_rewrite},
};

int main(int argc, char** argv) {
    size_t n = sizeof BENCH / sizeof BENCH[0];
    if (argc == 2 && strcmp(argv[1], "--list") == 0) {
        for (size_t i = 0; i < n; i++) printf("%s %s %s\n", BENCH[i].name, BENCH[i].tags, BENCH[i].unit);
        return 0;
    }
    for (size_t i = 0; argc == 2 && i < n; i++) {
        if (strcmp(argv[1], BENCH[i].name) != 0) continue;
        double v = BENCH[i].fn();
        if (v != v) puts("SKIP absent"); else printf("%.6g\n", v);   /* NAN: the library lacks the API */
        return 0;
    }
    fprintf(stderr, "usage: micro --list | micro <name>\n");
    return 1;
}
