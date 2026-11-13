/* mem_harness.c: the memtable pipeline at 5476c3e, compiled unmodified.
 *
 * B1 head flush: memtable_flush_ooo_head (core/src/delta/tl_memtable.c:276-387),
 *    reached by tl_memtable_insert's opportunistic flush (:458-463) and by the seal.
 * B2 seal: tl_memtable_seal_ex (:670-896).
 * B3 flush build: tl_flush_build (core/src/delta/tl_flush.c:10-261).
 *
 * Input, every sequence of choices: up to NOPS operations, each an append at a
 * timestamp in 1..3, a two-record batch (2, 1), a delete [1, 3) or [2, 4), or
 * taking or letting go of a memview (it shares the run and the tombstones,
 * F-043); the head flushes at 2 records and at most 2 OOO runs sit before the
 * opportunistic flush stops. Any allocation may fail, once or for good, during
 * the operations and the seal. Then the seal; then up to NEXTRA more deletes,
 * and the flush build with every delete as its tombstones.
 *
 * Oracle, the contract: a stored record is visible iff no delete issued after it
 * covers its timestamp. An append or batch stored its records iff it returned
 * TL_OK or TL_EBUSY; a delete applied iff TL_OK. After every operation, after
 * the seal and after the flush build:
 *   - every stored record sits in exactly one place, and nothing else does;
 *   - in a source, the read rule (visible iff the largest delete seq at its
 *     timestamp is at most the source's watermark) agrees with the contract;
 *   - a record in the sink or the dropped list is deleted;
 *   - the tombstones are canonical and give, at every point, the largest seq
 *     of the deletes over it;
 *   - a failed seal leaves the memtable as it was; a held memview's run and
 *     tombstones never change under it.
 */
#include "choice.h"
#include <string.h>
#include "delta/tl_memtable.h"
#include "delta/tl_memrun.h"
#include "delta/tl_memview.h"
#include "delta/tl_flush.h"
#include "delta/tl_ooorun.h"
#include "storage/tl_segment.h"
#include "internal/tl_intervals.h"
#include "internal/tl_sync.h"

#ifndef NOPS
#define NOPS 5
#endif
#ifndef NEXTRA
#define NEXTRA 2
#endif

/* ---- the allocator: before its first failure, each allocation may succeed,
 * fail once, or fail with every one after it ---- */
static int faults_on, failed, sticky;
static int fault_now(void) {
    if (!faults_on) {
        return 0;
    }
    if (sticky) {
        return 1;
    }
    if (failed) {
        return 0;
    }
    unsigned c = choose(3);
    if (c == 0) {
        return 0;
    }
    failed = 1;
    sticky = (c == 2);
    return 1;
}
static void* h_malloc(void* c, size_t n) { (void)c; return fault_now() ? NULL : malloc(n); }
static void* h_calloc(void* c, size_t k, size_t n) { (void)c; return fault_now() ? NULL : calloc(k, n); }
static void* h_realloc(void* c, void* p, size_t n) { (void)c; return fault_now() ? NULL : realloc(p, n); }
static void h_free(void* c, void* p) { (void)c; free(p); }

/* ---- the contract ---- */
#define MAXR (2 * NOPS)
#define MAXD (NOPS + NEXTRA)
typedef struct { tl_ts_t ts; tl_seq_t seq; int stored; } mrec_t;
typedef struct { tl_ts_t lo, hi; tl_seq_t seq; } mdel_t;
static mrec_t R[MAXR];
static int nR;
static mdel_t D[MAXD];
static int nD;
static tl_seq_t op_seq;

static int deleted(int h) {
    for (int i = 0; i < nD; i++) {
        if (D[i].lo <= R[h - 1].ts && R[h - 1].ts < D[i].hi && D[i].seq > R[h - 1].seq) {
            return 1;
        }
    }
    return 0;
}

static tl_seq_t maxseq(const tl_interval_t* v, size_t n, tl_ts_t x) {
    tl_seq_t m = 0;
    for (size_t i = 0; i < n; i++) {
        if (v[i].start <= x && (v[i].end_unbounded || x < v[i].end) && v[i].max_seq > m) {
            m = v[i].max_seq;
        }
    }
    return m;
}

/* canonical, and the largest delete seq at every point of the domain */
static void check_tombs(const tl_interval_t* v, size_t n) {
    CHECK(tl_intervals_arr_validate(v, n));
    for (tl_ts_t x = 0; x <= 4; x++) {
        tl_seq_t want = 0;
        for (int i = 0; i < nD; i++) {
            if (D[i].lo <= x && x < D[i].hi && D[i].seq > want) {
                want = D[i].seq;
            }
        }
        CHECK(maxseq(v, n, x) == want);
    }
}

/* ---- places: where each record sits, with its source's watermark ---- */
enum { IN_SOURCE = 0, IN_DROPS = 1 };
typedef struct { tl_handle_t h; tl_ts_t ts; tl_seq_t wm; int where; } place_t;
static place_t P[4 * MAXR], P0[4 * MAXR];
static int nP, nP0;

static void add(tl_handle_t h, tl_ts_t ts, tl_seq_t wm, int where) {
    CHECK(nP < 4 * MAXR);
    if (nP < 4 * MAXR) {
        P[nP++] = (place_t){h, ts, wm, where};
    }
}

static void add_runset(const tl_ooorunset_t* set) {
    for (size_t j = 0; set != NULL && j < set->count; j++) {
        const tl_ooorun_t* run = set->runs[j];
        for (size_t i = 0; i < run->len; i++) {
            CHECK(i == 0 || run->records[i - 1].ts <= run->records[i].ts);
            add(run->records[i].handle, run->records[i].ts, run->applied_seq, IN_SOURCE);
        }
    }
}

/* a mutable source: each record's watermark is its own seq, which must be the one it was stored with */
static void add_mutable(const tl_record_t* r, const tl_seq_t* s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        CHECK(r[i].handle >= 1 && r[i].handle <= (tl_handle_t)nR);
        if (r[i].handle >= 1 && r[i].handle <= (tl_handle_t)nR) {
            CHECK(s[i] == R[r[i].handle - 1].seq);
        }
        add(r[i].handle, r[i].ts, s[i], IN_SOURCE);
    }
}

static void collect_memtable(const tl_memtable_t* mt) {
    nP = 0;
    if (mt->run_len > 0) {
        const tl_record_t* run = TL_RCBUF_DATA(mt->run, tl_record_t);
        for (size_t i = 1; i < mt->run_len; i++) {
            CHECK(run[i - 1].ts <= run[i].ts);
        }
        add_mutable(run, TL_RCBUF_DATA(mt->run_seqs, tl_seq_t), mt->run_len);
    }
    CHECK(mt->ooo_head.len == mt->ooo_head_seqs.len);
    add_mutable(mt->ooo_head.data, mt->ooo_head_seqs.data, mt->ooo_head.len);
    add_runset(mt->ooo_runs);
    for (size_t i = 0; i < mt->pending_drops.len; i++) {
        add(mt->pending_drops.data[i].handle, mt->pending_drops.data[i].ts, 0, IN_DROPS);
    }
}

/* every stored record in exactly one place, nothing else anywhere, and where it
 * sits the read rule with tombstones v agrees with the contract */
static void check_places(const tl_interval_t* v, size_t n) {
    for (int i = 0; i < nP; i++) {
        tl_handle_t h = P[i].h;
        CHECK(h >= 1 && h <= (tl_handle_t)nR);
        if (h >= 1 && h <= (tl_handle_t)nR) {
            CHECK(R[h - 1].stored);
            CHECK(R[h - 1].ts == P[i].ts);
        }
    }
    for (int h = 1; h <= nR; h++) {
        if (!R[h - 1].stored) {
            continue;
        }
        int phys = 0, vis = 0;
        for (int i = 0; i < nP; i++) {
            if (P[i].h != (tl_handle_t)h) {
                continue;
            }
            phys++;
            if (P[i].where == IN_DROPS) {
                CHECK(deleted(h));
            } else if (maxseq(v, n, P[i].ts) <= P[i].wm) {
                vis++;
            }
        }
        CHECK(phys == 1);
        CHECK(vis == (deleted(h) ? 0 : 1));
    }
}

static const tl_interval_t* mt_tombs(const tl_memtable_t* mt) {
    return mt->tombs_len > 0 ? TL_RCBUF_DATA(mt->tombs, tl_interval_t) : NULL;
}

static void check_memtable(const tl_memtable_t* mt) {
    check_tombs(mt_tombs(mt), mt->tombs_len);
    collect_memtable(mt);
    check_places(mt_tombs(mt), mt->tombs_len);
}

/* ---- a held memview: what it was given must not change under it ---- */
static tl_memview_t mv;
static int mv_held;
static tl_record_t mv_run[MAXR];
static tl_seq_t mv_seqs[MAXR];
static tl_interval_t mv_tombs[MAXD];

static void mv_check(void) {
    if (!mv_held) {
        return;
    }
    for (size_t i = 0; i < mv.active_run_len; i++) {
        CHECK(mv.active_run[i].ts == mv_run[i].ts && mv.active_run[i].handle == mv_run[i].handle);
        CHECK(mv.active_run_seqs[i] == mv_seqs[i]);
    }
    for (size_t i = 0; i < mv.active_tombs_len; i++) {
        CHECK(memcmp(&mv.active_tombs[i], &mv_tombs[i], sizeof mv_tombs[i]) == 0);
    }
}

static void mv_toggle(tl_memtable_t* mt, tl_mutex_t* mu, tl_alloc_ctx_t* A) {
    if (mv_held) {
        mv_check();
        tl_memview_destroy(&mv);
        mv_held = 0;
        return;
    }
    if (tl_memview_capture(&mv, mt, mu, A) != TL_OK) {
        return;   /* out of memory: no view */
    }
    mv_held = 1;
    CHECK(mv.active_run_len <= MAXR && mv.active_tombs_len <= MAXD);
    for (size_t i = 0; i < mv.active_run_len && i < MAXR; i++) {
        mv_run[i] = mv.active_run[i];
        mv_seqs[i] = mv.active_run_seqs[i];
    }
    for (size_t i = 0; i < mv.active_tombs_len && i < MAXD; i++) {
        mv_tombs[i] = mv.active_tombs[i];
    }
}

/* ---- operations ---- */
static void op_append(tl_memtable_t* mt, tl_ts_t ts) {
    tl_seq_t s = ++op_seq;
    int h = ++nR;
    R[h - 1] = (mrec_t){ts, s, 0};
    tl_status_t st = tl_memtable_insert(mt, ts, (tl_handle_t)h, s);
    CHECK(st == TL_OK || st == TL_EBUSY || st == TL_ENOMEM);
    R[h - 1].stored = (st == TL_OK || st == TL_EBUSY);
}

static void op_batch(tl_memtable_t* mt) {
    tl_seq_t s = ++op_seq;
    int h = nR;
    tl_record_t b[2] = {{.ts = 2, .handle = (tl_handle_t)(h + 1)}, {.ts = 1, .handle = (tl_handle_t)(h + 2)}};
    R[h] = (mrec_t){2, s, 0};
    R[h + 1] = (mrec_t){1, s, 0};
    nR += 2;
    tl_status_t st = tl_memtable_insert_batch(mt, b, 2, 0, s);
    CHECK(st == TL_OK || st == TL_EBUSY || st == TL_ENOMEM);
    R[h].stored = R[h + 1].stored = (st == TL_OK || st == TL_EBUSY);
}

static void op_delete(tl_memtable_t* mt, tl_ts_t lo, tl_ts_t hi) {
    tl_seq_t s = ++op_seq;
    tl_status_t st = tl_memtable_insert_tombstone(mt, lo, hi, s);
    CHECK(st == TL_OK || st == TL_ENOMEM);
    if (st == TL_OK) {
        D[nD++] = (mdel_t){lo, hi, s};
    }
}

/* ---- the seal's before and after ---- */
static tl_interval_t T0[MAXD];
static size_t nT0;

static void snapshot_memtable(const tl_memtable_t* mt) {
    collect_memtable(mt);
    memcpy(P0, P, sizeof(P[0]) * (size_t)nP);
    nP0 = nP;
    nT0 = mt->tombs_len;
    if (nT0 > 0) {
        memcpy(T0, mt_tombs(mt), sizeof(T0[0]) * nT0);
    }
}

static int same_place(const place_t* a, const place_t* b) {
    return a->h == b->h && a->ts == b->ts && a->wm == b->wm && a->where == b->where;
}

/* a failed seal changed nothing: the same records in the same places, the same tombstones */
static void check_unchanged(const tl_memtable_t* mt) {
    collect_memtable(mt);
    CHECK(nP == nP0);
    for (int i = 0; i < nP0; i++) {
        int found = 0;
        for (int j = 0; j < nP; j++) {
            found += same_place(&P0[i], &P[j]);
        }
        CHECK(found == 1);
    }
    CHECK(mt->tombs_len == nT0);
    if (mt->tombs_len == nT0 && nT0 > 0) {
        CHECK(memcmp(mt_tombs(mt), T0, sizeof(T0[0]) * nT0) == 0);
    }
}

static void check_flush(const tl_memrun_t* mr, const tl_flush_ctx_t* ctx, tl_status_t st,
                        tl_segment_t* seg, const tl_record_t* dropped, size_t dlen) {
    CHECK(st == TL_OK);
    if (st != TL_OK) {
        return;
    }
    nP = 0;
    size_t kept = 0;
    tl_ts_t last = 0;
    for (uint32_t p = 0; seg != NULL && p < seg->page_count; p++) {
        const tl_page_t* pg = seg->catalog.pages[p].page;
        for (uint32_t j = 0; j < pg->count; j++) {
            CHECK(kept == 0 || last <= pg->ts[j]);   /* sorted across pages */
            last = pg->ts[j];
            kept++;
            add(pg->h[j], pg->ts[j], ctx->applied_seq, IN_SOURCE);
        }
    }
    for (size_t i = 0; i < dlen; i++) {
        add(dropped[i].handle, dropped[i].ts, 0, IN_DROPS);
    }
    /* every record the memrun held is in the segment or dropped, once */
    CHECK((size_t)nP == mr->run_len + mr->ooo_total_len);
    for (int i = 0; i < nP; i++) {
        tl_handle_t h = P[i].h;
        if (h < 1 || h > (tl_handle_t)nR) {
            CHECK(0);
            continue;
        }
        CHECK(R[h - 1].stored && R[h - 1].ts == P[i].ts);
        CHECK(P[i].where == IN_DROPS ? deleted((int)h) : !deleted((int)h));
        for (int j = 0; j < i; j++) {
            CHECK(P[j].h != h);
        }
    }
    CHECK((seg == NULL) == (kept == 0 && mr->tombs_len == 0));
    if (seg != NULL) {
        CHECK(tl_segment_applied_seq(seg) == ctx->applied_seq);
        CHECK(seg->record_count == kept);
        uint32_t nt = seg->tombstones != NULL ? seg->tombstones->n : 0;
        CHECK(nt == mr->tombs_len);
        if (nt == mr->tombs_len && nt > 0) {
            CHECK(memcmp(seg->tombstones->v, mr->tombs, sizeof(tl_interval_t) * nt) == 0);
        }
    }
}

void harness(void) {
    nR = nD = 0;
    op_seq = 0;
    faults_on = failed = sticky = 0;
    mv_held = 0;

    tl_alloc_ctx_t A;
    tl_allocator_t user = {.ctx = NULL, .malloc_fn = h_malloc, .calloc_fn = h_calloc,
                           .realloc_fn = h_realloc, .free_fn = h_free};
    tl__alloc_init(&A, &user);
    tl_mutex_t mu;
    CHECK(tl_mutex_init(&mu) == TL_OK);
    tl_memtable_t mt;
    CHECK(tl_memtable_init(&mt, &A, 1u << 20, 1u << 20, 2) == TL_OK);
    mt.ooo_chunk_records = 2;   /* the head flushes at 2 records */
    mt.ooo_run_limit = 2;       /* and an opportunistic flush stops at 2 runs */

    faults_on = 1;
    unsigned nops = choose(NOPS + 1);
    for (unsigned k = 0; k < nops; k++) {
        switch (choose(7)) {
        case 0: op_append(&mt, 1); break;
        case 1: op_append(&mt, 2); break;
        case 2: op_append(&mt, 3); break;
        case 3: op_batch(&mt); break;
        case 4: op_delete(&mt, 1, 3); break;
        case 5: op_delete(&mt, 2, 4); break;
        default: mv_toggle(&mt, &mu, &A); break;
        }
        check_memtable(&mt);   /* B1 */
        mv_check();
    }

    /* B2: the seal, applied_seq = op_seq as every caller passes */
    snapshot_memtable(&mt);
    tl_record_t* sdrop = NULL;
    size_t sdlen = 0;
    int empty = tl_memtable_is_active_empty(&mt);
    tl_status_t st = TL_OK;
    if (!empty) {
        st = tl_memtable_seal_ex(&mt, &mu, NULL, op_seq, &sdrop, &sdlen);
    }
    faults_on = 0;
    mv_check();
    CHECK(st == TL_OK || st == TL_ENOMEM);
    if (empty) {
        CHECK(tl_memtable_sealed_len(&mt) == 0);
    } else if (st != TL_OK) {
        CHECK(sdrop == NULL && sdlen == 0);
        CHECK(tl_memtable_sealed_len(&mt) == 0);
        check_unchanged(&mt);
        check_memtable(&mt);
    } else {
        CHECK(tl_memtable_is_active_empty(&mt) && mt.pending_drops.len == 0);
        CHECK(tl_memtable_sealed_len(&mt) == 1);
        tl_memrun_t* mr = NULL;
        CHECK(tl_memtable_peek_oldest(&mt, &mr) == TL_OK && mr != NULL);
        CHECK(mr->applied_seq == op_seq);
        CHECK(mr->tombs_len == nT0 && (nT0 == 0 || memcmp(mr->tombs, T0, sizeof(T0[0]) * nT0) == 0));
        check_tombs(mr->tombs, mr->tombs_len);
        nP = 0;
        for (size_t i = 1; i < mr->run_len; i++) {
            CHECK(mr->run[i - 1].ts <= mr->run[i].ts);
        }
        for (size_t i = 0; i < mr->run_len; i++) {
            add(mr->run[i].handle, mr->run[i].ts, mr->applied_seq, IN_SOURCE);
        }
        add_runset(mr->ooo_runs);
        for (size_t i = 0; i < sdlen; i++) {
            add(sdrop[i].handle, sdrop[i].ts, 0, IN_DROPS);
        }
        check_places(mr->tombs, mr->tombs_len);

        /* B3: more deletes, then the flush build with every delete applied so far */
        unsigned nx = choose(NEXTRA + 1);
        tl_intervals_t tv;
        tl_intervals_init(&tv, &A);
        for (size_t i = 0; i < mr->tombs_len; i++) {
            CHECK(tl_intervals_insert(&tv, mr->tombs[i].start, mr->tombs[i].end, mr->tombs[i].max_seq) == TL_OK);
        }
        for (unsigned k = 0; k < nx; k++) {
            tl_ts_t lo = choose(2) ? 2 : 1;
            tl_seq_t s = ++op_seq;
            D[nD++] = (mdel_t){lo, lo + 2, s};
            CHECK(tl_intervals_insert(&tv, lo, lo + 2, s) == TL_OK);
        }
        check_tombs(tv.data, tv.len);
        tl_flush_ctx_t ctx = {.alloc = &A, .target_page_bytes = 0, .generation = 1,
                              .applied_seq = op_seq, .tombs = tl_intervals_as_imm(&tv),
                              .collect_drops = true};
        tl_segment_t* seg = NULL;
        tl_record_t* fdrop = NULL;
        size_t fdlen = 0;
        st = tl_flush_build(&ctx, mr, &seg, &fdrop, &fdlen);
        check_flush(mr, &ctx, st, seg, fdrop, fdlen);
        if (seg != NULL) {
            tl_segment_release(seg);
        }
        tl__free(&A, fdrop);
        tl_intervals_destroy(&tv);
        tl_memrun_release(mr);
    }
    tl__free(&A, sdrop);
    if (mv_held) {
        tl_memview_destroy(&mv);
    }
    tl_memtable_destroy(&mt);
    tl_mutex_destroy(&mu);
    tl__alloc_destroy(&A);
}
