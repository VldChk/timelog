/* enum_ops: every sequence of up to K operations, each replayed from a fresh log and checked against a flat model
 * after its last operation (F-261: the exhaustive layer of the no-data-loss campaign).
 *
 *   enum_ops <cfg 0-5> <K> [fault_depth [shard nshards [prefix]]]
 *   enum_ops <cfg 0-5> replay "<op> <op> ..." [k | ks | k@p | ks@p]
 *
 * The alphabet, 14 operations: a0..a3 append at TS[0..3] with a fresh handle (in order or to the out-of-order head, as
 * the state has it); bs a sorted batch (the fast path), bm an unsorted one; d13 deletes [1, 3), across the window edge
 * at 2; db2 is delete_before(2); dall deletes [TL_TS_MIN, TL_TS_MAX); F tl_flush; M tl_maint_step; C tl_compact; S holds
 * one more snapshot while fewer than two are held, else releases both; X is the worker's compaction in two halves: its
 * first use selects and merges into a held context, its second publishes and fires the drops, so writes, deletes,
 * flushes and reads run between them as beside the worker (the rebase over a flush or a delete).
 * Pruned, each soundly: M while X holds a context (two compactors are out of contract), X's first half when selection
 * finds no work, C right after C (idempotent); a pruned sequence prunes every sequence it starts. Iterative deepening,
 * depth 1 to K, so the first mismatch printed is a shortest one. A shard i of n runs the sequences whose first two
 * operations are i modulo n (shard 0 also the depth-1 ones). A prefix ("a0,F,M": one L1 segment) runs first in every
 * sequence, so a short run reaches a deep state: the ratchet's runs start from one where depth 7 is depth 4.
 * The model: the live records; a delete removes what it covers at that moment. After the last operation every read
 * API is compared with it over a grid of bounds (TL_TS_MIN, each TS and TS + 1, the open end): ranges, since, until,
 * scan, point, equal, every count, min, max, next, prev, stats, tl_validate; the PageSpan rows (each a stored record,
 * never one handed to on_drop, none twice; with the memtable empty, every live record); every held snapshot against
 * the model of its capture. on_drop: a stored record, at most once, deleted by the next check. Status: a write or delete takes effect on
 * TL_OK or TL_EBUSY; anything else must leave the log unchanged, and is legal only under an injected fault.
 * Faults: at depth <= fault_depth the last operation, then the one before it, runs again once per allocation it makes,
 * the k-th failing, then from the k-th on (sticky); the log after it must match the model, and after a failure the
 * operation runs again without one and the log is checked once more. A fault before the last operation leaves the last
 * to run on what the fault left: a call that failed inside, or stored and failed later, and broke the next call. The
 * `replay` form runs one sequence with a trace, k or ks its fault on the last operation, k@p or ks@p on the p-th.
 * Configurations: E0 memtable 96 B, out-of-order budget 72 B, pages of 2, one sealed slot, 2 L0 segments, window 2
 * (backpressure, the head flush, the run limit); E1 E0 with 1 L0 segment (every flush makes compaction due: L1 reuse,
 * page sharing); E2 memtable 48 B, pages of 1, two sealed slots (full pages, the queue's wrap); E3 the window from the
 * data, target 1, minimum 1, timestamps 0, 1, 2, 64, a 5-record batch of 0 to 3 and 64, 1 L0 segment (the picker, epoch
 * switches, the cut, the freeze, 5 L1 segments); E4 E0 with delete debt 0.05 and caps of 1 input and 1 window; E5 the
 * shipped constants with 256-byte memtable and pages, 12-record batches. E0-E4 need the small build (ENUM_CFLAGS:
 * TL_MIN_PAGE_ROWS=1 TL_OOO_CHUNK_MIN_RECORDS=2 TL_DEFAULT_OOO_RUN_LIMIT=2 TL_COMPACT_TOMBSTONE_TRIGGER=2
 * TL_POINT_EAGER_MAX=2 TL_POINT_INIT_CAP=1), E5 a build without them (the matrix: the oracle build, ORACLE_CFLAGS).
 * Single-threaded and manual: what needs two threads at once is fuzz_ops' readers and the TLA+ models.
 * ponytail: replay from scratch per sequence, no state hashing: slower, but a wrong digest would prune real states. */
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
#include "internal/tl_timelog_internal.h"   /* the split compaction's window and grid; TL_MIN_PAGE_ROWS */
#include "maint/tl_compaction.h"
#include "query/tl_pagespan_iter.h"

uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap);   /* hooks */
extern tl_atomic_u64 tl_test_cuts;

#define MAXK 12
#define MAXR (12 * MAXK)   /* records per log: MAXK operations of at most 12 */
enum { A0, A1, A2, A3, BS, BM, D13, DB2, DALL, OF, OM, OC, OS, OX, NOPS };
static const char* NAME[NOPS] = {"a0", "a1", "a2", "a3", "bs", "bm", "d13", "db2", "dall", "F", "M", "C", "S", "X"};
enum { RAN, PRUNED, FAILED };

static int CFG, K, FD, SHARD, NSHARD = 1, SEQ[MAXK], depth, npre, prune_at = -1, fault_op;   /* SEQ[0..npre): the prefix */
static tl_ts_t TS[4], GRID[12];
static tl_record_t BSR[12], BMR[12];
static size_t nbs, nbm, ngrid;
static tl_timelog_t* tl;
static tl_record_t M[MAXR], HM[2][MAXR], S[MAXR], E[4 * MAXR];   /* model, held copies, sorted model, engine output */
static size_t mn, hn[2], en;
static tl_snapshot_t* HS[2];
static int nheld;
static tl_ts_t hts[MAXR + 1];
static uint8_t deleted[MAXR + 1], dropped[MAXR + 1];
static tl_handle_t next_h;
static tl_compact_ctx_t CTX;
static bool ctx_held, trace;
static uint64_t n_seq, n_pruned, n_fault_runs, n_faults, n_checks, n_reads, n_bad, fault_at, calls[MAXK];
static bool fault_sticky;

/* The failing allocator: while armed it counts allocations and fails the at-th, or from the at-th on when sticky. */
static struct { bool armed, failing, fired; uint64_t calls; } F;
static bool fails(void) {
    if (!F.armed || (++F.calls != fault_at && !F.failing)) return false;
    F.failing = fault_sticky;
    F.fired = true;
    return true;
}
static void* e_malloc(void* c, size_t n) { (void)c; return fails() ? NULL : malloc(n); }
static void* e_calloc(void* c, size_t k, size_t n) { (void)c; return fails() ? NULL : calloc(k, n); }
static void* e_realloc(void* c, void* p, size_t n) { (void)c; return fails() ? NULL : realloc(p, n); }
static void e_free(void* c, void* p) { (void)c; free(p); }

static void seq_str(char* b, size_t n) {
    int w = snprintf(b, n, "cfg=E%d seq=", CFG);
    for (int i = 0; i < depth && w > 0 && (size_t)w < n; i++) w += snprintf(b + w, n - (size_t)w, "%s%s", i ? " " : "", NAME[SEQ[i]]);
    if (fault_at && w > 0 && (size_t)w < n)
        snprintf(b + w, n - (size_t)w, " fault=%" PRIu64 "%s@%d", fault_at, fault_sticky ? "s" : "", fault_op + 1);
}
static void bad(const char* fmt, ...) __attribute__((format(printf, 1, 2)));
static void bad(const char* fmt, ...) {
    if (n_bad++) return;   /* the first mismatch of the run */
    char b[160];
    seq_str(b, sizeof b);
    printf("MISMATCH %s: ", b);
    va_list ap;
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    printf("\n");
    fflush(stdout);
}
static void on_signal(int sig) {   /* ponytail: snprintf is not async-signal-safe; good enough for a dying run */
    char b[160], m[240];
    seq_str(b, sizeof b);
    int n = snprintf(m, sizeof m, "MISMATCH %s: signal %d (a crash, a sanitizer report above, or the harness's timeout)\n", b, sig);
    if (n > 0) { ssize_t w = write(1, m, (size_t)n); (void)w; }
    signal(sig, SIG_DFL);
    raise(sig);
}

static void on_drop(void* c, tl_ts_t ts, tl_handle_t h) {
    (void)c;
    if (h == 0 || h > next_h || hts[h] != ts) bad("on_drop(%" PRId64 ", %" PRIu64 "): no record an earlier call stored", ts, h);
    else if (dropped[h]++) bad("on_drop(%" PRId64 ", %" PRIu64 ") twice", ts, h);
}   /* deleted: at the next check, since a delete's own seal drops what it covers before the delete returns */
static void m_add(tl_ts_t ts) { next_h++; hts[next_h] = ts; M[mn++] = (tl_record_t){ts, next_h}; }
static void m_del(tl_ts_t a, tl_ts_t b) {   /* [a, b) */
    size_t w = 0;
    for (size_t i = 0; i < mn; i++) {
        if (M[i].ts >= a && M[i].ts < b) deleted[M[i].handle] = 1;
        else M[w++] = M[i];
    }
    mn = w;
}
static int cmp(const void* x, const void* y) {
    const tl_record_t *a = x, *b = y;
    if (a->ts != b->ts) return a->ts < b->ts ? -1 : 1;
    return (a->handle > b->handle) - (a->handle < b->handle);
}

/* true: the call took effect (TL_OK or `also`); false: it failed, which must leave the log as it was and is legal
 * only by an injected fault (a TL_EBUSY reported as a failure shows here, and as a record the model lacks) */
static bool took(tl_status_t st, tl_status_t also, const char* what) {
    if (trace) printf("  %s -> %s\n", what, tl_strerror(st));
    if (st == TL_OK || st == also) return true;
    if (!(st == TL_ENOMEM && F.fired)) bad("%s -> %s", what, tl_strerror(st));
    return false;
}

static int op_run(int op, int prev) {
    tl_status_t st;
    bool ok = true;
    switch (op) {
    case A0: case A1: case A2: case A3:
        if ((ok = took(tl_append(tl, TS[op], next_h + 1), TL_EBUSY, "tl_append"))) m_add(TS[op]);
        break;
    case BS: case BM: {
        size_t n = op == BS ? nbs : nbm;
        tl_record_t b[12] = {{0, 0}};
        for (size_t i = 0; i < n; i++) b[i] = (tl_record_t){(op == BS ? BSR : BMR)[i].ts, next_h + 1 + i};
        if ((ok = took(tl_append_batch(tl, b, n, 0), TL_EBUSY, "tl_append_batch")))
            for (size_t i = 0; i < n; i++) m_add(b[i].ts);
        break;
    }
    case D13: if ((ok = took(tl_delete_range(tl, 1, 3), TL_EBUSY, "tl_delete_range"))) m_del(1, 3); break;
    case DB2: if ((ok = took(tl_delete_before(tl, 2), TL_EBUSY, "tl_delete_before"))) m_del(TL_TS_MIN, 2); break;
    case DALL:
        if ((ok = took(tl_delete_range(tl, TL_TS_MIN, TL_TS_MAX), TL_EBUSY, "tl_delete_range"))) m_del(TL_TS_MIN, TL_TS_MAX);
        break;
    case OF: ok = took(tl_flush(tl), TL_OK, "tl_flush"); break;
    case OM:
        if (ctx_held) return PRUNED;
        ok = took(tl_maint_step(tl), TL_EOF, "tl_maint_step");
        break;
    case OC:
        if (prev == OC) return PRUNED;
        ok = took(tl_compact(tl), TL_OK, "tl_compact");
        break;
    case OS:
        if (nheld == 2) {
            tl_snapshot_release(HS[0]);
            tl_snapshot_release(HS[1]);
            nheld = 0;
        } else if ((ok = took(tl_snapshot_acquire(tl, &HS[nheld]), TL_OK, "tl_snapshot_acquire"))) {
            memcpy(HM[nheld], M, mn * sizeof *M);
            hn[nheld++] = mn;
        }
        break;
    case OX:
        if (!ctx_held) {   /* the first half: select and merge, as tl_compact_one does after its estimate */
            tl_compact_ctx_init(&CTX, tl, &tl->alloc, tl->effective_window_size);
            CTX.grid = tl->grid;
            st = tl_compact_select(&CTX);
            if (st == TL_EOF) { tl_compact_ctx_destroy(&CTX); return PRUNED; }
            ctx_held = (ok = took(st, TL_OK, "tl_compact_select") && took(tl_compact_merge(&CTX), TL_OK, "tl_compact_merge"));
            if (!ok) tl_compact_ctx_destroy(&CTX);
        } else {           /* the second: publish, then the drops, as tl_compact_one */
            ctx_held = false;
            if ((ok = took(tl_compact_publish(&CTX), TL_OK, "tl_compact_publish")) && CTX.on_drop_handle)
                for (size_t i = 0; i < CTX.dropped_len; i++)
                    CTX.on_drop_handle(CTX.on_drop_ctx, CTX.dropped_records[i].ts, CTX.dropped_records[i].handle);
            tl_compact_ctx_destroy(&CTX);
        }
        break;
    }
    return ok ? RAN : FAILED;
}

/* The engine's records E[0..en) against the model slice s[i0..i1) */
static void expect(const char* what, tl_ts_t a, const tl_record_t* s, size_t i0, size_t i1) {
    n_reads++;
    qsort(E, en, sizeof *E, cmp);
    if (en == i1 - i0 && (en == 0 || !memcmp(E, s + i0, en * sizeof *E))) return;
    size_t k = 0;
    while (k < en && k < i1 - i0 && !cmp(&E[k], &s[i0 + k])) k++;
    bad("%s from %" PRId64 ": engine %zu records, model %zu; first difference at %zu: engine (%" PRId64 ", %" PRIu64
        "), model (%" PRId64 ", %" PRIu64 ")", what, a, en, i1 - i0, k, k < en ? E[k].ts : 0, k < en ? E[k].handle : 0,
        i0 + k < i1 ? s[i0 + k].ts : 0, i0 + k < i1 ? s[i0 + k].handle : 0);
}
static void push(tl_ts_t ts, tl_handle_t h) { if (en < 4 * MAXR) E[en++] = (tl_record_t){ts, h}; else bad("more than %d records read", 4 * MAXR); }
static void drain(tl_status_t st, tl_iter_t** pit, const char* what) {   /* *pit: set by the call that gave st */
    tl_iter_t* it = *pit;
    tl_record_t r;
    en = 0;
    if (st != TL_OK) { bad("%s: open -> %s", what, tl_strerror(st)); return; }
    while ((st = tl_iter_next(it, &r)) == TL_OK) {
        if (en && r.ts < E[en - 1].ts) bad("%s: %" PRId64 " after %" PRId64, what, r.ts, E[en - 1].ts);
        push(r.ts, r.handle);
    }
    if (st != TL_EOF) bad("%s: next -> %s", what, tl_strerror(st));
    tl_iter_destroy(it);
}
static tl_scan_decision_t scan_cb(void* c, const tl_record_t* r) { (void)c; push(r->ts, r->handle); return TL_SCAN_CONTINUE; }
static void count(const char* what, tl_status_t st, uint64_t got, size_t want) {
    n_reads++;
    if (st != TL_OK || got != want) bad("%s -> %s %" PRIu64 ", model %zu", what, tl_strerror(st), got, want);
}
static void nav(const char* what, tl_ts_t q, tl_status_t st, tl_ts_t got, size_t idx) {   /* idx == mn: EOF */
    n_reads++;
    if (idx == mn ? st != TL_EOF : (st != TL_OK || got != S[idx].ts))
        bad("%s(%" PRId64 ") -> %s %" PRId64 ", model %s %" PRId64, what, q, tl_strerror(st), got, idx == mn ? "EOF" : "",
            idx == mn ? 0 : S[idx].ts);
}
static size_t lb(tl_ts_t t) { size_t i = 0; while (i < mn && S[i].ts < t) i++; return i; }
static size_t ub(tl_ts_t t) { size_t i = 0; while (i < mn && S[i].ts <= t) i++; return i; }

static void check(void) {
    tl_snapshot_t* sn = NULL;
    tl_iter_t* it = NULL;
    tl_stats_t s;
    uint64_t c = 0;
    tl_ts_t t = 0;
    tl_status_t st;
    n_checks++;
    for (tl_handle_t h = 1; h <= next_h; h++)
        if (dropped[h] && !deleted[h]) bad("on_drop(%" PRId64 ", %" PRIu64 ") for a live record", hts[h], h);
    memcpy(S, M, mn * sizeof *M);
    qsort(S, mn, sizeof *S, cmp);
    if (tl_snapshot_acquire(tl, &sn) != TL_OK) { bad("tl_snapshot_acquire failed"); return; }
    if (tl_validate(sn) != TL_OK) bad("tl_validate failed");
    if (tl_stats(sn, &s) != TL_OK) bad("tl_stats failed");
    count("stats.records_estimate", TL_OK, s.records_estimate, mn);
    st = tl_count(tl, &c);
    count("tl_count", st, c, mn);
    for (size_t i = 0; i < ngrid; i++) {   /* every range [GRID[i], GRID[j]) and [GRID[i], +inf) */
        tl_ts_t a = GRID[i];
        for (size_t j = i + 1; j <= ngrid; j++) {
            bool open = j == ngrid;
            tl_ts_t b = open ? 0 : GRID[j];
            size_t i1 = open ? mn : lb(b);
            drain(open ? tl_iter_since(sn, a, &it) : tl_iter_range(sn, a, b, &it), &it, open ? "tl_iter_since" : "tl_iter_range");
            expect(open ? "tl_iter_since" : "tl_iter_range", a, S, lb(a), i1);
            st = tl_snapshot_count_range(sn, a, b, open, &c);
            count("tl_snapshot_count_range", st, c, i1 - lb(a));
            if (open) continue;
            en = 0;
            if (tl_scan_range(sn, a, b, scan_cb, NULL) != TL_OK) bad("tl_scan_range failed");
            expect("tl_scan_range", a, S, lb(a), i1);
            st = tl_count_range(tl, a, b, &c);
            count("tl_count_range", st, c, i1 - lb(a));
        }
        drain(tl_iter_until(sn, a, &it), &it, "tl_iter_until");
        expect("tl_iter_until", a, S, 0, lb(a));
        drain(tl_iter_point(sn, a, &it), &it, "tl_iter_point");
        expect("tl_iter_point", a, S, lb(a), ub(a));
        drain(tl_iter_equal(sn, a, &it), &it, "tl_iter_equal");
        expect("tl_iter_equal", a, S, lb(a), ub(a));
        st = tl_next_ts(sn, a, &t);
        nav("tl_next_ts", a, st, t, ub(a));
        st = tl_prev_ts(sn, a, &t);
        nav("tl_prev_ts", a, st, t, lb(a) ? lb(a) - 1 : mn);
    }
    st = tl_min_ts(sn, &t);
    nav("tl_min_ts", 0, st, t, 0);
    st = tl_max_ts(sn, &t);
    nav("tl_max_ts", 0, st, t, mn ? mn - 1 : mn);
    tl_snapshot_release(sn);

    /* PageSpan rows are physical: deleted rows may show until a compaction removes them, an unknown, dropped or
     * repeated row may not; with nothing in the memtable every live record is among them, and with no tombstone
     * they are exactly the live records. */
    tl_pagespan_iter_t* pit = NULL;
    tl_pagespan_view_t v;
    uint8_t seen[MAXR + 1] = {0};
    size_t rows = 0;
    if (tl_pagespan_iter_open(tl, TL_TS_MIN, 0, TL_PAGESPAN_DEFAULT | TL_PAGESPAN_T2_UNBOUNDED, NULL, &pit) != TL_OK) {
        bad("tl_pagespan_iter_open failed");
        return;
    }
    while ((st = tl_pagespan_iter_next(pit, &v)) == TL_OK) {
        for (uint32_t i = 0; i < v.len; i++, rows++) {
            tl_handle_t h = v.h[i];
            if (h == 0 || h > next_h || hts[h] != v.ts[i] || dropped[h] || seen[h]++)
                bad("PageSpan row (%" PRId64 ", %" PRIu64 "): unknown, handed to on_drop, or repeated", v.ts[i], h);
        }
        tl_pagespan_view_release(&v);
    }
    if (st != TL_EOF) bad("tl_pagespan_iter_next -> %s", tl_strerror(st));
    tl_pagespan_iter_close(pit);
    n_reads++;
    if (!s.memtable_active_records && !s.memtable_ooo_records && !s.memtable_sealed_runs) {
        for (size_t i = 0; i < mn; i++)
            if (!seen[S[i].handle]) bad("live record (%" PRId64 ", %" PRIu64 ") in no PageSpan row", S[i].ts, S[i].handle);
        if (!s.tombstone_count && rows != mn) bad("PageSpan: %zu rows, %zu live records, no tombstone", rows, mn);
    }
    for (int k = 0; k < nheld; k++) {   /* a held snapshot reads the model of its capture */
        memcpy(S, HM[k], hn[k] * sizeof *S);
        qsort(S, hn[k], sizeof *S, cmp);
        drain(tl_iter_since(HS[k], TL_TS_MIN, &it), &it, "held tl_iter_since");
        expect("held snapshot", TL_TS_MIN, S, 0, hn[k]);
    }
}

static void open_log(void) {
    tl_config_t c;
    tl_config_init_defaults(&c);
    c.maintenance_mode = TL_MAINT_DISABLED;
    c.log_level = TL_LOG_NONE;
    c.on_drop_handle = on_drop;
    c.allocator = (tl_allocator_t){NULL, e_malloc, e_calloc, e_realloc, e_free};
    c.sealed_wait_ms = 0;
    c.memtable_max_bytes = 96, c.ooo_budget_bytes = 72, c.target_page_bytes = 80;
    c.sealed_max_runs = 1, c.max_delta_segments = 2, c.window_size = 2;
    if (CFG == 1 || CFG == 2 || CFG == 3) c.max_delta_segments = 1;
    if (CFG == 2) c.memtable_max_bytes = 48, c.target_page_bytes = 64, c.sealed_max_runs = 2;
    if (CFG == 3) c.window_size = 0, c.adaptive.target_records = 1, c.adaptive.min_window = 1;
    if (CFG == 4) c.delete_debt_threshold = 0.05, c.max_compaction_inputs = 1, c.max_compaction_windows = 1;
    if (CFG == 5) c.memtable_max_bytes = c.ooo_budget_bytes = c.target_page_bytes = 256;
    tl_status_t st = tl_open(&c, &tl);
    if (st != TL_OK) { printf("tl_open -> %s\n", tl_strerror(st)); exit(2); }
    mn = 0, nheld = 0, next_h = 0, ctx_held = false;
    memset(deleted, 0, sizeof deleted);
    memset(dropped, 0, sizeof dropped);
}

/* SEQ[0..depth) on a fresh log, then the check; under a fault plan operation fop fails that allocation, the log is
 * checked, a failed operation runs again without one, and the rest run. Returns the index of an operation that does not
 * apply (the prefix up to it is pruned), else -1; without a fault, calls[i]: the allocations operation i made. */
static int run_seq(int fop, uint64_t at, bool sticky) {
    int pruned = -1;
    fault_op = fop, fault_at = at, fault_sticky = sticky;
    open_log();
    for (int i = 0; i < depth && pruned < 0 && !n_bad; i++) {
        memset(&F, 0, sizeof F);
        F.armed = !at || i == fop;   /* without a fault it only counts */
        if (trace) printf("%s%s\n", NAME[SEQ[i]], i == fop && at ? " (under the fault)" : "");
        int r = op_run(SEQ[i], i ? SEQ[i - 1] : -1);
        F.armed = false;
        if (!at) calls[i] = F.calls;
        n_faults += F.fired;
        if (r == PRUNED) pruned = i;
        if (r == FAILED && !n_bad) {   /* the log as before; then the operation without a fault */
            check();
            if (op_run(SEQ[i], i ? SEQ[i - 1] : -1) != RAN) bad("%s fails again without a fault", NAME[SEQ[i]]);
        }
        if (trace) {   /* the engine's shape: where the records sit, and the window grid's epochs */
            tl_snapshot_t* sn = NULL;
            tl_stats_t st = {0};
            tl_ts_t o, start[4], size[4];
            uint32_t ne = tl_test_grid(tl, &o, start, size, 4);
            if (tl_snapshot_acquire(tl, &sn) == TL_OK) tl_stats(sn, &st), tl_snapshot_release(sn);
            printf("  model: %zu records; engine: active %" PRIu64 " ooo %" PRIu64 " sealed %" PRIu64 " l0 %" PRIu64 " l1 %"
                   PRIu64 " tombstones %" PRIu64 " cuts %" PRIu64 "; grid:", mn, st.memtable_active_records,
                   st.memtable_ooo_records, st.memtable_sealed_runs, st.segments_l0, st.segments_l1, st.tombstone_count,
                   tl_atomic_load_u64(&tl_test_cuts, TL_MO_RELAXED));
            for (uint32_t e = 0; e < ne && e < 4; e++) printf(" [%" PRId64 ": %" PRId64 "]", start[e], size[e]);
            printf("\n");
        }
    }
    if (pruned < 0) check();
    if (ctx_held) tl_compact_ctx_destroy(&CTX);
    for (int k = 0; k < nheld; k++) tl_snapshot_release(HS[k]);
    tl_close(tl);
    fault_at = 0;
    return pruned;
}

static void leaf(void) {
    if ((prune_at = run_seq(-1, 0, false)) >= 0) { n_pruned++; return; }
    n_seq++;
    for (int p = depth - 1; depth - npre <= FD && p >= npre && p >= depth - 2; p--)   /* the last, then the one before */
        for (uint64_t k = 1; k <= calls[p] && !n_bad; k++)
            for (int s = 0; s < 2 && !n_bad; s++, n_fault_runs++) run_seq(p, k, s);
}
static void dfs(int level) {
    for (int op = 0; op < NOPS && !n_bad; op++) {
        SEQ[level] = op;
        if (NSHARD > 1 && (depth == npre + 1 ? SHARD != 0 : level == npre + 1 && (SEQ[npre] * NOPS + op) % NSHARD != SHARD))
            continue;
        if (level + 1 < depth) dfs(level + 1);
        else leaf();
        if (prune_at >= 0) {
            if (prune_at < npre) { bad("the prefix does not apply"); return; }
            if (prune_at < level) return;   /* a shorter prefix does not apply: none of its sequences do */
            prune_at = -1;
        }
    }
}

static void setup(void) {
    static const tl_ts_t T3[4] = {0, 1, 2, 64};
    for (int i = 0; i < 4; i++) TS[i] = CFG == 3 ? T3[i] : i;
    if (CFG == 5) {   /* 12-record batches: 0, 0, 0, 1, 1, 1, ... sorted, and 3, 2, 1, 0, 3, ... */
        nbs = nbm = 12;
        for (int i = 0; i < 12; i++) BSR[i].ts = i / 3, BMR[i].ts = 3 - i % 4;
    } else if (CFG == 3) {   /* bs 0, 1, 2, 3, 64: windows of 1 give 5 L1 segments, a count's inner ones (dur-b-4) */
        nbs = 5, nbm = 2;
        for (int i = 0; i < 5; i++) BSR[i].ts = i < 4 ? i : 64;
        BMR[0].ts = 64, BMR[1].ts = 0;
    } else {
        nbs = nbm = 2;
        BSR[0].ts = 1, BSR[1].ts = 2, BMR[0].ts = 3, BMR[1].ts = 0;
    }
    GRID[ngrid++] = TL_TS_MIN;   /* then each TS and TS + 1, sorted, once */
    for (tl_ts_t t = 0; t <= 65; t++)
        for (int i = 0; i < 4; i++)
            if (t == TS[i] || t == TS[i] + 1) { GRID[ngrid++] = t; break; }
}

static int parse(char* ops) {   /* SEQ[depth..] from "op op" or "op,op" */
    for (char* tok = strtok(ops, " ,"); tok; tok = strtok(NULL, " ,")) {
        int op = 0;
        while (op < NOPS && strcmp(tok, NAME[op])) op++;
        if (op == NOPS || depth == MAXK) { fprintf(stderr, "unknown operation %s, or more than %d\n", tok, MAXK); return 1; }
        SEQ[depth++] = op;
    }
    return 0;
}

int main(int argc, char** argv) {
    bool replay = argc > 2 && !strcmp(argv[2], "replay");
    if (argc < 3 || (replay && argc < 4)) {
        fprintf(stderr, "usage: %s <cfg 0-5> <K> [fault_depth [shard nshards [prefix]]]\n       %s <cfg> replay \"<ops>\" [k|ks][@p]\n",
                argv[0], argv[0]);
        return 2;
    }
    CFG = atoi(argv[1]);
    if (CFG < 0 || CFG > 5 || (CFG == 5) != (TL_MIN_PAGE_ROWS != 1)) {
        fprintf(stderr, "E%d needs %s\n", CFG, CFG == 5 ? "a build without ENUM_CFLAGS" : "the build with ENUM_CFLAGS");
        return 2;
    }
    setup();
    for (int s = 0; s < 7; s++) signal((int[]){SIGABRT, SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTERM, SIGINT}[s], on_signal);
    if (replay) {
        trace = true;
        if (parse(argv[3])) return 2;
        uint64_t at = argc > 4 ? strtoull(argv[4], NULL, 10) : 0;
        char* on = argc > 4 ? strchr(argv[4], '@') : NULL;
        int p = run_seq(on ? atoi(on + 1) - 1 : depth - 1, at, argc > 4 && strchr(argv[4], 's'));
        printf("replay: %s, %" PRIu64 " mismatches", p >= 0 ? "pruned" : "ran", n_bad);
        for (int i = 0; i < depth && !at; i++) printf("%s%" PRIu64, i ? " " : "; allocations by operation: ", calls[i]);
        printf("\n");
        return n_bad ? 1 : 0;
    }
    K = atoi(argv[2]), FD = argc > 3 ? atoi(argv[3]) : 0;
    if (argc > 5) SHARD = atoi(argv[4]), NSHARD = atoi(argv[5]);
    if (argc > 6 && parse(argv[6])) return 2;
    npre = depth;
    if (K < 1 || npre + K > MAXK || NSHARD < 1 || SHARD < 0 || SHARD >= NSHARD) { fprintf(stderr, "bad K or shard\n"); return 2; }
    for (depth = npre + 1; depth <= npre + K && !n_bad; depth++) dfs(npre);
    depth = 0;
    printf("enum_ops cfg=E%d K=%d fault_depth=%d shard=%d/%d prefix=%d: sequences=%" PRIu64 " pruned=%" PRIu64
           " fault_runs=%" PRIu64 " faults=%" PRIu64 " checks=%" PRIu64 " reads=%" PRIu64 " mismatches=%" PRIu64 "\n", CFG, K,
           FD, SHARD, NSHARD, npre, n_seq, n_pruned, n_fault_runs, n_faults, n_checks, n_reads, n_bad);
    return n_bad ? 1 : 0;
}
