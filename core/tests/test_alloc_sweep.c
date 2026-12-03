/*===========================================================================
 * test_alloc_sweep.c - The public API under allocation failure (F-087, F-022,
 * F-347)
 *
 * Each script runs once per allocation its calls make: run k fails the k-th
 * allocation, or, sticky, that one and the rest of its call. A call under
 * failure either returns its usual status or TL_ENOMEM, and the records stay
 * those an oracle of the accepted writes holds: all or nothing, checked after
 * every call. At the end of each run a flush and a compaction succeed with
 * the allocator back, each deleted handle has dropped exactly once and every
 * block is freed (no ASan needed). Single-threaded, manual maintenance.
 *===========================================================================*/

#include "test_harness.h"
#include "internal/tl_atomic.h"
#include "internal/tl_timelog_internal.h"   /* snapshot_count, for F-347 */

#include <inttypes.h>

/*---------------------------------------------------------------------------
 * The failing allocator
 *---------------------------------------------------------------------------*/

static struct {
    uint64_t calls;      /* allocations counted while armed */
    uint64_t fail_at;    /* 1-based */
    uint64_t injected;   /* failures, in this run */
    int64_t  live;       /* blocks outstanding */
    bool     sticky;     /* fail the rest of the call, too */
    bool     armed;      /* inside a call under test */
    bool     failing;    /* sticky, after the first failure */
    bool     hit;        /* a failure in this call */
    bool     setup;      /* a script's setup: no failures, no checks */
} g_fi;

static bool fi_fails(void) {
    if (!g_fi.armed) {
        return false;
    }
    g_fi.calls++;
    if (!g_fi.failing && g_fi.calls != g_fi.fail_at) {
        return false;
    }
    g_fi.failing = g_fi.sticky;
    g_fi.hit = true;
    g_fi.injected++;
    return true;
}

static void* fi_malloc(void* ctx, size_t n) {
    (void)ctx;
    void* p = fi_fails() ? NULL : malloc(n);
    g_fi.live += p != NULL;
    return p;
}

static void* fi_calloc(void* ctx, size_t k, size_t n) {
    (void)ctx;
    void* p = fi_fails() ? NULL : calloc(k, n);
    g_fi.live += p != NULL;
    return p;
}

static void* fi_realloc(void* ctx, void* old, size_t n) {
    (void)ctx;
    void* p = fi_fails() ? NULL : realloc(old, n);
    g_fi.live += (p != NULL && old == NULL);
    return p;
}

static void fi_free(void* ctx, void* p) {
    (void)ctx;
    g_fi.live -= p != NULL;
    free(p);
}

static void fi_arm(void) {
    g_fi.armed = !g_fi.setup;
    g_fi.failing = false;
    g_fi.hit = false;
}

/* Ends the call under test: true if it took a failure. */
static bool fi_disarm(void) {
    g_fi.armed = false;
    g_fi.failing = false;
    return g_fi.hit;
}

/*---------------------------------------------------------------------------
 * A run: the log and its oracle
 *---------------------------------------------------------------------------*/

#define SWEEP_MAX 400
#define SWEEP_MEMTABLE_BYTES 1024   /* about 60 records: the scripts seal */

typedef struct {
    tl_timelog_t* tl;
    test_model_t  model;                  /* the records stored and not deleted */
    tl_record_t   recs[SWEEP_MAX];
    uint8_t       dead[SWEEP_MAX + 1];    /* by handle: stored, then deleted */
    uint8_t       drops[SWEEP_MAX + 1];   /* by handle */
    tl_ts_t       ts_of[SWEEP_MAX + 1];   /* by handle: its record's timestamp */
    tl_handle_t   next_handle;
    uint64_t      enomem;                 /* calls that returned TL_ENOMEM */
    uint64_t      bad_drops;              /* drops of a handle never written, or with another timestamp */
} sweep_t;

static sweep_t g_s;
static char g_why[256];

#define SWEEP_CHECK(cond, ...) \
    do { \
        if (!(cond)) { \
            snprintf(g_why, sizeof(g_why), __VA_ARGS__); \
            return false; \
        } \
    } while (0)

/* A drop names a written handle with its record's timestamp (F-343). */
static void sweep_on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    sweep_t* s = (sweep_t*)ctx;
    if (h == 0 || h > s->next_handle || ts != s->ts_of[h]) {
        s->bad_drops++;
        return;
    }
    if (s->drops[h] < UINT8_MAX) {
        s->drops[h]++;
    }
}

/* The small shapes that make every path allocate: pages, seals, out-of-order
 * runs, and windows the scripts' timestamps span. */
static void sweep_config(tl_config_t* cfg, size_t memtable_max_bytes) {
    tl_config_init_defaults(cfg);
    cfg->maintenance_mode = TL_MAINT_DISABLED;
    cfg->target_page_bytes = 256;
    cfg->memtable_max_bytes = memtable_max_bytes;
    cfg->ooo_budget_bytes = 480;
    cfg->sealed_max_runs = 2;
    cfg->sealed_wait_ms = 0;
    cfg->max_delta_segments = 3;
    cfg->window_size = 64;
    cfg->on_drop_handle = sweep_on_drop;
    cfg->on_drop_ctx = &g_s;
    cfg->allocator.malloc_fn = fi_malloc;
    cfg->allocator.calloc_fn = fi_calloc;
    cfg->allocator.realloc_fn = fi_realloc;
    cfg->allocator.free_fn = fi_free;
}

/* TL_ENOMEM needs a failure behind it; anything else, ok. */
static bool sweep_status(sweep_t* s, const char* what, tl_status_t st, bool hit, bool ok) {
    if (st == TL_ENOMEM && hit) {
        s->enomem++;
        return true;
    }
    SWEEP_CHECK(ok, "%s returned %s%s", what, tl_strerror(st), hit ? " under the failure" : "");
    return true;
}

/* With the allocator back, the visible records are the oracle's. */
static bool sweep_check(sweep_t* s, const char* after) {
    if (g_fi.setup) {
        return true;
    }
    tl_snapshot_t* snap = NULL;
    SWEEP_CHECK(tl_snapshot_acquire(s->tl, &snap) == TL_OK, "after %s: no snapshot", after);
    bool same = test_model_matches(&s->model, snap);
    uint64_t count = 0;
    tl_status_t count_st = tl_snapshot_count_range(snap, TL_TS_MIN, 0, true, &count);
    tl_status_t valid_st = tl_validate(snap);
    tl_snapshot_release(snap);
    SWEEP_CHECK(same, "after %s: the visible records are not the %zu accepted ones", after, s->model.len);
    SWEEP_CHECK(count_st == TL_OK && count == s->model.len, "after %s: count %s, %" PRIu64 " of %zu",
                after, tl_strerror(count_st), count, s->model.len);
    SWEEP_CHECK(valid_st == TL_OK, "after %s: tl_validate returned %s", after, tl_strerror(valid_st));
    SWEEP_CHECK(s->bad_drops == 0, "after %s: %" PRIu64 " drop(s) of a handle never written or with another "
                "timestamp", after, s->bad_drops);
    for (tl_handle_t h = 1; h <= s->next_handle; h++) {
        SWEEP_CHECK(s->drops[h] <= s->dead[h], "after %s: handle %" PRIu64 " dropped %d times, deleted %d",
                    after, h, s->drops[h], s->dead[h]);
    }
    return true;
}

static void sweep_delete_from_model(sweep_t* s, tl_ts_t t1, tl_ts_t t2) {
    for (size_t i = 0; i < s->model.len; i++) {
        if (s->model.recs[i].ts >= t1 && s->model.recs[i].ts < t2) {
            s->dead[s->model.recs[i].handle] = 1;
        }
    }
    test_model_delete(&s->model, t1, t2);
}

/*---------------------------------------------------------------------------
 * The calls under test
 *---------------------------------------------------------------------------*/

static bool sweep_flush(sweep_t* s) {
    fi_arm();
    tl_status_t st = tl_flush(s->tl);
    bool hit = fi_disarm();
    return sweep_status(s, "tl_flush", st, hit, st == TL_OK) && sweep_check(s, "tl_flush");
}

static bool sweep_append(sweep_t* s, tl_ts_t ts) {
    tl_record_t r = { ts, ++s->next_handle };
    s->ts_of[r.handle] = ts;
    fi_arm();
    tl_status_t st = tl_append(s->tl, ts, r.handle);
    bool hit = fi_disarm();
    bool stored = st == TL_OK || st == TL_EBUSY;
    if (stored) {
        s->model.recs[s->model.len++] = r;
    }
    return sweep_status(s, "tl_append", st, hit, stored) && sweep_check(s, "tl_append") &&
           (st != TL_EBUSY || sweep_flush(s));
}

/* All of a batch or none of it. */
static bool sweep_batch(sweep_t* s, tl_ts_t first, tl_ts_t step, size_t n, uint32_t flags) {
    tl_record_t batch[64];
    for (size_t i = 0; i < n; i++) {
        batch[i] = (tl_record_t){ first + (tl_ts_t)i * step, ++s->next_handle };
        s->ts_of[batch[i].handle] = batch[i].ts;
    }
    fi_arm();
    tl_status_t st = tl_append_batch(s->tl, batch, n, flags);
    bool hit = fi_disarm();
    bool stored = st == TL_OK || st == TL_EBUSY;
    if (stored) {
        memcpy(&s->model.recs[s->model.len], batch, n * sizeof(batch[0]));
        s->model.len += n;
    }
    return sweep_status(s, "tl_append_batch", st, hit, stored) && sweep_check(s, "tl_append_batch") &&
           (st != TL_EBUSY || sweep_flush(s));
}

/* All of a delete or none of it (F-022: half applied, and every later flush failed). */
static bool sweep_delete(sweep_t* s, tl_ts_t t1, tl_ts_t t2) {
    fi_arm();
    tl_status_t st = tl_delete_range(s->tl, t1, t2);
    bool hit = fi_disarm();
    bool applied = st == TL_OK || st == TL_EBUSY;
    if (applied) {
        sweep_delete_from_model(s, t1, t2);
    }
    return sweep_status(s, "tl_delete_range", st, hit, applied) && sweep_check(s, "tl_delete_range") &&
           (st != TL_EBUSY || sweep_flush(s));
}

/* tl_compact, then tl_maint_step until no work is due; a failed step leaves
 * its inputs and its request, so the loop ends. */
static bool sweep_compact(sweep_t* s) {
    SWEEP_CHECK(tl_compact(s->tl) == TL_OK, "tl_compact failed");
    for (int i = 0; i < 256; i++) {
        fi_arm();
        tl_status_t st = tl_maint_step(s->tl);
        bool hit = fi_disarm();
        if (!sweep_status(s, "tl_maint_step", st, hit, st == TL_OK || st == TL_EOF) ||
            !sweep_check(s, "tl_maint_step")) {
            return false;
        }
        if (st == TL_EOF) {
            return true;
        }
    }
    snprintf(g_why, sizeof(g_why), "tl_maint_step never reached TL_EOF");
    return false;
}

/* Snapshot, iterator (tl_iter_range, or tl_iter_point at t1 with t2 == t1 + 1)
 * to its end: the oracle's records in [t1, t2), or TL_ENOMEM. */
static bool sweep_iter(sweep_t* s, tl_ts_t t1, tl_ts_t t2, bool point) {
    tl_record_t got[SWEEP_MAX + 1];
    size_t n = 0;
    tl_snapshot_t* snap = NULL;
    tl_iter_t* it = NULL;
    fi_arm();
    tl_status_t st = tl_snapshot_acquire(s->tl, &snap);
    tl_status_t next_st = TL_EOF;
    if (st == TL_OK) {
        st = point ? tl_iter_point(snap, t1, &it) : tl_iter_range(snap, t1, t2, &it);
        if (st == TL_OK) {
            while (n <= SWEEP_MAX && (next_st = tl_iter_next(it, &got[n])) == TL_OK) {
                n++;
            }
            tl_iter_destroy(it);
        }
        tl_snapshot_release(snap);
    }
    bool hit = fi_disarm();
    if (!sweep_status(s, "the iterator's creation", st, hit, st == TL_OK) ||
        !sweep_status(s, "tl_iter_next", next_st, hit, next_st == TL_EOF)) {
        return false;
    }
    if (st == TL_OK && next_st == TL_EOF) {
        size_t want = 0;
        for (size_t i = 0; i < s->model.len; i++) {
            want += s->model.recs[i].ts >= t1 && s->model.recs[i].ts < t2;
        }
        SWEEP_CHECK(n == want, "[%" PRId64 ", %" PRId64 "): %zu records of %zu", t1, t2, n, want);
        for (size_t i = 1; i < n; i++) {
            SWEEP_CHECK(got[i - 1].ts <= got[i].ts, "[%" PRId64 ", %" PRId64 "): records out of time order", t1, t2);
        }
        qsort(got, n, sizeof(got[0]), test_record_cmp);
        qsort(s->model.recs, s->model.len, sizeof(s->model.recs[0]), test_record_cmp);
        size_t k = 0;
        for (size_t i = 0; i < s->model.len; i++) {
            if (s->model.recs[i].ts >= t1 && s->model.recs[i].ts < t2) {
                SWEEP_CHECK(got[k].ts == s->model.recs[i].ts && got[k].handle == s->model.recs[i].handle,
                            "[%" PRId64 ", %" PRId64 "): a wrong record", t1, t2);
                k++;
            }
        }
    }
    return sweep_check(s, "an iterator");
}

/* tl_count_range and tl_snapshot_count_range: right, or TL_ENOMEM. Each call
 * is armed on its own, so a failure in one excuses no TL_ENOMEM of another
 * (F-343). */
static bool sweep_count(sweep_t* s, tl_ts_t t1, tl_ts_t t2) {
    uint64_t by_log = 0, by_snap = 0;
    tl_snapshot_t* snap = NULL;
    fi_arm();
    tl_status_t log_st = tl_count_range(s->tl, t1, t2, &by_log);
    bool log_hit = fi_disarm();
    fi_arm();
    tl_status_t acq_st = tl_snapshot_acquire(s->tl, &snap);
    bool acq_hit = fi_disarm();
    tl_status_t snap_st = TL_OK;
    bool snap_hit = false;
    if (acq_st == TL_OK) {
        fi_arm();
        snap_st = tl_snapshot_count_range(snap, t1, t2, false, &by_snap);
        snap_hit = fi_disarm();
        tl_snapshot_release(snap);
    }
    uint64_t want = 0;
    for (size_t i = 0; i < s->model.len; i++) {
        want += s->model.recs[i].ts >= t1 && s->model.recs[i].ts < t2;
    }
    if (!sweep_status(s, "tl_count_range", log_st, log_hit, log_st == TL_OK) ||
        !sweep_status(s, "tl_snapshot_acquire", acq_st, acq_hit, acq_st == TL_OK) ||
        !sweep_status(s, "tl_snapshot_count_range", snap_st, snap_hit, snap_st == TL_OK)) {
        return false;
    }
    SWEEP_CHECK(log_st != TL_OK || by_log == want, "tl_count_range: %" PRIu64 " of %" PRIu64, by_log, want);
    SWEEP_CHECK(acq_st != TL_OK || snap_st != TL_OK || by_snap == want,
                "tl_snapshot_count_range: %" PRIu64 " of %" PRIu64, by_snap, want);
    return sweep_check(s, "a count");
}

/* The navigation calls: the oracle's neighbours of ts; TL_ENOMEM, never a false TL_EOF. Each call is armed on
 * its own, as in sweep_count. */
static bool sweep_nav(sweep_t* s, tl_ts_t ts) {
    bool has_next = false, has_prev = false;
    tl_ts_t want_next = TL_TS_MAX, want_prev = TL_TS_MIN;
    for (size_t i = 0; i < s->model.len; i++) {
        tl_ts_t t = s->model.recs[i].ts;
        if (t > ts && t <= want_next) { has_next = true; want_next = t; }
        if (t < ts && t >= want_prev) { has_prev = true; want_prev = t; }
    }
    tl_snapshot_t* snap = NULL;
    tl_ts_t next = 0, prev = 0;
    fi_arm();
    tl_status_t st = tl_snapshot_acquire(s->tl, &snap);
    bool hit = fi_disarm();
    tl_status_t next_st = TL_ENOMEM, prev_st = TL_ENOMEM;
    bool next_hit = false, prev_hit = false;
    if (st == TL_OK) {
        fi_arm();
        next_st = tl_next_ts(snap, ts, &next);
        next_hit = fi_disarm();
        fi_arm();
        prev_st = tl_prev_ts(snap, ts, &prev);
        prev_hit = fi_disarm();
        tl_snapshot_release(snap);
    }
    if (!sweep_status(s, "tl_snapshot_acquire", st, hit, st == TL_OK)) {
        return false;
    }
    if (st == TL_OK) {
        if (!sweep_status(s, "tl_next_ts", next_st, next_hit, next_st == (has_next ? TL_OK : TL_EOF)) ||
            !sweep_status(s, "tl_prev_ts", prev_st, prev_hit, prev_st == (has_prev ? TL_OK : TL_EOF))) {
            return false;
        }
        SWEEP_CHECK(next_st != TL_OK || next == want_next, "tl_next_ts(%" PRId64 ") = %" PRId64, ts, next);
        SWEEP_CHECK(prev_st != TL_OK || prev == want_prev, "tl_prev_ts(%" PRId64 ") = %" PRId64, ts, prev);
    }
    return sweep_check(s, "a navigation");
}

/*---------------------------------------------------------------------------
 * The scripts
 *---------------------------------------------------------------------------*/

/* Records in order, out of order past the budget (an out-of-order run), and
 * batches with and without the order hint, through seals. */
static bool script_append(sweep_t* s) {
    for (tl_ts_t i = 0; i < 40; i++) {
        if (!sweep_append(s, 1000 + i * 3)) {
            return false;
        }
    }
    for (tl_ts_t i = 0; i < 40; i++) {
        if (!sweep_append(s, (i * 37) % 900)) {
            return false;
        }
    }
    return sweep_batch(s, 2000, 2, 40, TL_APPEND_HINT_MOSTLY_IN_ORDER) && sweep_batch(s, 3000, -3, 40, 0);
}

/* Over records in a segment and in the memtable, the two shapes of F-022's
 * splice under growth: disjoint deletes and a newer one over them (v1.4.0 lost
 * records here), then a newer delete inside each of a dozen wide ones, which
 * splits it in three: the set grows from 16 and from 32 intervals (the memtable
 * must not seal them away) in the splice that rewrites a wide one. */
static bool script_delete(sweep_t* s) {
    g_fi.setup = true;
    bool ok = true;
    for (tl_ts_t i = 0; ok && i < 150; i++) {
        ok = sweep_append(s, i * 5);
    }
    ok = ok && sweep_flush(s);
    for (tl_ts_t i = 150; ok && i < 170; i++) {
        ok = sweep_append(s, i * 5);
    }
    g_fi.setup = false;
    if (!ok) {
        return false;
    }
    for (tl_ts_t i = 0; i < 12; i++) {
        if (!sweep_delete(s, i * 20, i * 20 + 3)) {
            return false;
        }
    }
    if (!sweep_delete(s, 7, 190)) {
        return false;
    }
    for (tl_ts_t i = 10; i < 22; i++) {
        if (!sweep_delete(s, i * 20, i * 20 + 10)) {
            return false;
        }
    }
    for (tl_ts_t i = 10; i < 22; i++) {
        if (!sweep_delete(s, i * 20 + 3, i * 20 + 6)) {
            return false;
        }
    }
    return true;
}

/* A sealed run under a newer delete (drops at the flush), a delete inside the
 * active run (drops at the seal), and an out-of-order run. */
static bool script_flush(sweep_t* s) {
    g_fi.setup = true;
    bool ok = true;
    for (tl_ts_t i = 0; ok && i < 70; i++) {
        ok = sweep_append(s, i);
    }
    ok = ok && sweep_delete(s, 10, 20) && sweep_delete(s, 66, 68);
    g_fi.setup = false;
    if (!ok || !sweep_flush(s)) {
        return false;
    }
    g_fi.setup = true;
    for (tl_ts_t i = 0; ok && i < 40; i++) {
        ok = sweep_append(s, 1000 - i);
    }
    g_fi.setup = false;
    return ok && sweep_flush(s);
}

/* Overlapping L0 segments compact into L1 with a delete, then a second round
 * merges into that L1. */
static bool script_compact(sweep_t* s) {
    g_fi.setup = true;
    bool ok = true;
    for (int round = 0; ok && round < 3; round++) {
        for (tl_ts_t i = 0; ok && i < 30; i++) {
            ok = sweep_append(s, i * 7 + round);
        }
        ok = ok && sweep_flush(s);
    }
    ok = ok && sweep_delete(s, 20, 50) && sweep_flush(s);
    g_fi.setup = false;
    if (!ok || !sweep_compact(s)) {
        return false;
    }
    g_fi.setup = true;
    for (tl_ts_t i = 0; ok && i < 30; i++) {
        ok = sweep_append(s, i * 7 + 3);
    }
    ok = ok && sweep_delete(s, 100, 120) && sweep_flush(s);
    g_fi.setup = false;
    if (!ok || !sweep_compact(s)) {
        return false;
    }
    tl_snapshot_t* snap = NULL;
    SWEEP_CHECK(tl_snapshot_acquire(s->tl, &snap) == TL_OK, "no snapshot");
    tl_stats_t st;
    tl_status_t stats_st = tl_stats(snap, &st);
    tl_snapshot_release(snap);
    SWEEP_CHECK(stats_st == TL_OK && st.segments_l1 >= 1 && st.segments_l0 == 0,
                "trigger not reached: %" PRIu64 " L0 and %" PRIu64 " L1 segments", st.segments_l0, st.segments_l1);
    return true;
}

/* L1, L0, a sealed run, the active run, out-of-order records and tombstones
 * at once, written with the allocator whole. */
static bool sweep_setup_reads(sweep_t* s) {
    g_fi.setup = true;
    bool ok = true;
    for (tl_ts_t i = 0; ok && i < 40; i++) {
        ok = sweep_append(s, i * 5);
    }
    ok = ok && sweep_flush(s) && sweep_compact(s);
    for (tl_ts_t i = 40; ok && i < 60; i++) {
        ok = sweep_append(s, i * 5);
    }
    ok = ok && sweep_flush(s);
    for (tl_ts_t i = 60; ok && i < 130; i++) {     /* past one memtable: a sealed run */
        ok = sweep_append(s, i * 5);
    }
    for (tl_ts_t i = 0; ok && i < 10; i++) {       /* out of order, in the head */
        ok = sweep_append(s, i * 5 + 1);
    }
    ok = ok && sweep_delete(s, 40, 60) && sweep_delete(s, 240, 260);
    g_fi.setup = false;
    return ok;
}

/* Every read over them. */
static bool script_reads(sweep_t* s) {
    return sweep_setup_reads(s) &&
           sweep_iter(s, TL_TS_MIN, TL_TS_MAX, false) && sweep_iter(s, 30, 400, false) &&
           sweep_iter(s, 11, 12, true) && sweep_iter(s, 205, 206, true) && sweep_iter(s, 500, 501, true) &&
           sweep_count(s, 0, 700) && sweep_count(s, 45, 245) &&
           sweep_nav(s, 50) && sweep_nav(s, 250) && sweep_nav(s, 0) && sweep_nav(s, 1000);
}

/* tl_snapshot_acquire() under failure (F-347): a snapshot that counts once
 * until its release, or TL_ENOMEM and nothing counted. A count left up would
 * make every later tl_close() refuse; the one that ends the run frees every
 * block. Twice: the first builds the memview, the second finds it cached. */
static bool script_snapshots(sweep_t* s) {
    if (!sweep_setup_reads(s)) {
        return false;
    }
    for (int i = 0; i < 2; i++) {
        tl_snapshot_t* snap = NULL;
        fi_arm();
        tl_status_t st = tl_snapshot_acquire(s->tl, &snap);
        bool hit = fi_disarm();
        if (!sweep_status(s, "tl_snapshot_acquire", st, hit, st == TL_OK)) {
            return false;
        }
        uint32_t counted = tl_atomic_load_relaxed_u32(&s->tl->snapshot_count);
        SWEEP_CHECK(counted == (st == TL_OK ? 1u : 0u), "tl_snapshot_acquire returned %s with %u snapshot(s) counted",
                    tl_strerror(st), (unsigned)counted);
        tl_snapshot_release(snap);   /* NULL after a failure: a no-op */
        counted = tl_atomic_load_relaxed_u32(&s->tl->snapshot_count);
        SWEEP_CHECK(counted == 0, "%u snapshot(s) counted after the release", (unsigned)counted);
    }
    return true;
}

/* A reader holds a snapshot across the writes, so the active run and the
 * tombstones are shared with it: deletes copy the interval set, and the seal
 * that runs into them builds a buffer of what it keeps. Failed or not, no
 * record is lost, and the held view does not change: its count, and its
 * records by timestamp and handle (F-343: a seal that filtered the shared run
 * in place kept the count). The snapshot is released on every path. */
static bool script_held_reader(sweep_t* s) {
    g_fi.setup = true;
    bool ok = true;
    for (tl_ts_t i = 0; ok && i < 30; i++) {
        ok = sweep_append(s, i * 5);
    }
    ok = ok && sweep_delete(s, 1000, 1010);
    g_fi.setup = false;
    tl_record_t held_recs[SWEEP_MAX];
    test_model_t held_model = { held_recs, s->model.len };   /* the records at the hold */
    memcpy(held_recs, s->model.recs, s->model.len * sizeof(held_recs[0]));
    tl_snapshot_t* held = NULL;
    uint64_t seen = 0, later = 0;
    SWEEP_CHECK(ok && tl_snapshot_acquire(s->tl, &held) == TL_OK, "no snapshot to hold");
    tl_status_t seen_st = tl_snapshot_count_range(held, TL_TS_MIN, 0, true, &seen);
    ok = seen_st == TL_OK && sweep_delete(s, 10, 30) && sweep_delete(s, 40, 45) &&
         sweep_flush(s);                            /* a shared run, part of it deleted */
    for (tl_ts_t i = 30; ok && i < 70; i++) {       /* then through a seal */
        ok = sweep_append(s, i * 5);
    }
    ok = ok && sweep_flush(s);
    tl_status_t later_st = tl_snapshot_count_range(held, TL_TS_MIN, 0, true, &later);
    bool same = test_model_matches(&held_model, held);
    tl_snapshot_release(held);
    SWEEP_CHECK(seen_st == TL_OK, "no count of the held snapshot: %s", tl_strerror(seen_st));
    SWEEP_CHECK(!ok || (later_st == TL_OK && later == seen), "the held snapshot saw %" PRIu64 " records, then %" PRIu64, seen, later);
    SWEEP_CHECK(!ok || same, "the held snapshot's records changed");
    return ok;
}

/*---------------------------------------------------------------------------
 * The sweep
 *---------------------------------------------------------------------------*/

/* After the script, with the allocator back: flush and compact succeed, the
 * records stay, each deleted handle has dropped exactly once. */
static bool sweep_finish(sweep_t* s) {
    SWEEP_CHECK(tl_flush(s->tl) == TL_OK, "the flush after the script failed");
    if (!sweep_check(s, "the flush after the script")) {
        return false;
    }
    SWEEP_CHECK(tl_compact(s->tl) == TL_OK, "the compaction after the script failed");
    tl_status_t st = TL_OK;
    int steps = 0;   /* one in every sweep measured: a step that says it did work for ever fails, not hangs (F-343) */
    while (steps < 100 && (st = tl_maint_step(s->tl)) == TL_OK) {
        steps++;
    }
    SWEEP_CHECK(st == TL_EOF, "the compaction after the script returned %s after %d steps", tl_strerror(st), steps);
    if (!sweep_check(s, "the compaction after the script")) {
        return false;
    }
    for (tl_handle_t h = 1; h <= s->next_handle; h++) {
        SWEEP_CHECK(s->drops[h] == s->dead[h], "handle %" PRIu64 " dropped %d times, deleted %d",
                    h, s->drops[h], s->dead[h]);
    }
    return true;
}

static bool sweep_run(bool (*script)(sweep_t*), size_t memtable_max_bytes) {
    tl_config_t cfg;
    sweep_config(&cfg, memtable_max_bytes);
    memset(&g_s, 0, sizeof(g_s));
    g_s.model.recs = g_s.recs;
    SWEEP_CHECK(tl_open(&cfg, &g_s.tl) == TL_OK, "tl_open failed with the allocator on");
    bool ok = script(&g_s) && sweep_finish(&g_s);
    g_fi.setup = false;
    tl_close(g_s.tl);
    SWEEP_CHECK(!ok || g_fi.live == 0, "%" PRId64 " blocks still live after tl_close", g_fi.live);
    return ok;
}

/* tl_open's ladder: TL_ENOMEM, no log and no block left; or a log that closes clean. */
static bool sweep_run_open(void) {
    tl_config_t cfg;
    sweep_config(&cfg, SWEEP_MEMTABLE_BYTES);
    memset(&g_s, 0, sizeof(g_s));
    tl_timelog_t* tl = (tl_timelog_t*)&g_s;      /* tl_open must clear it on failure */
    fi_arm();
    tl_status_t st = tl_open(&cfg, &tl);
    bool hit = fi_disarm();
    if (!sweep_status(&g_s, "tl_open", st, hit, st == TL_OK)) {
        return false;
    }
    if (st != TL_OK) {
        SWEEP_CHECK(tl == NULL, "a failed tl_open left *out set");
    } else {
        tl_close(tl);
    }
    SWEEP_CHECK(g_fi.live == 0, "%" PRId64 " blocks live after tl_open returned %s", g_fi.live, tl_strerror(st));
    return true;
}

/* Runs the script once per allocation, plain and sticky; a final run with no
 * failure ends each. One failed run fails the test with its k. */
static void sweep(const char* name, bool (*script)(sweep_t*), size_t memtable_max_bytes, uint64_t min_allocs) {
    for (int sticky = 0; sticky < 2; sticky++) {
        uint64_t enomem = 0;
        uint64_t k = 1;
        for (;; k++) {
            memset(&g_fi, 0, sizeof(g_fi));
            g_fi.fail_at = k;
            g_fi.sticky = sticky != 0;
            g_why[0] = '\0';
            bool ok = script != NULL ? sweep_run(script, memtable_max_bytes) : sweep_run_open();
            enomem += g_s.enomem;
            if (!ok) {
                char msg[400];
                snprintf(msg, sizeof(msg), "%s, %s allocation %" PRIu64 ": %s", name,
                         sticky ? "sticky from" : "only", k, g_why);
                test_fail(__FILE__, __LINE__, msg);
                return;
            }
            if (g_fi.injected == 0) {
                break;
            }
        }
        if (k - 1 < min_allocs || enomem == 0) {
            char msg[200];
            snprintf(msg, sizeof(msg), "trigger not reached: %s made %" PRIu64 " allocations under test, "
                     "%" PRIu64 " calls returned TL_ENOMEM", name, k - 1, enomem);
            test_fail(__FILE__, __LINE__, msg);
            return;
        }
    }
}

TEST_DECLARE(f087_sweep_open) {
    sweep("tl_open", NULL, SWEEP_MEMTABLE_BYTES, 3);
}

TEST_DECLARE(f087_sweep_append) {
    sweep("tl_append and tl_append_batch", script_append, SWEEP_MEMTABLE_BYTES, 10);
}

TEST_DECLARE(f022_sweep_delete) {
    sweep("tl_delete_range", script_delete, 64 * 1024, 3);
}

TEST_DECLARE(f087_sweep_flush) {
    sweep("tl_flush", script_flush, SWEEP_MEMTABLE_BYTES, 10);
}

TEST_DECLARE(f087_sweep_compact) {
    sweep("tl_compact and tl_maint_step", script_compact, SWEEP_MEMTABLE_BYTES, 10);
}

TEST_DECLARE(f087_sweep_reads) {
    sweep("the reads", script_reads, SWEEP_MEMTABLE_BYTES, 10);
}

TEST_DECLARE(f087_sweep_held_reader) {
    sweep("writes under a held reader", script_held_reader, SWEEP_MEMTABLE_BYTES, 10);
}

TEST_DECLARE(f347_sweep_snapshot_acquire) {
    sweep("tl_snapshot_acquire", script_snapshots, SWEEP_MEMTABLE_BYTES, 3);
}

void run_alloc_sweep_tests(void) {
    RUN_TEST(f087_sweep_open);
    RUN_TEST(f087_sweep_append);
    RUN_TEST(f022_sweep_delete);
    RUN_TEST(f087_sweep_flush);
    RUN_TEST(f087_sweep_compact);
    RUN_TEST(f087_sweep_reads);
    RUN_TEST(f087_sweep_held_reader);
    RUN_TEST(f347_sweep_snapshot_acquire);
}
