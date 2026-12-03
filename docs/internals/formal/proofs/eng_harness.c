/* eng_harness.c: B5 page sharing and B6 the read filter's skip, at 5476c3e, in
 * the engine itself, compiled unmodified and driven through the public C API:
 *  B5 tl__keep_pages, tl__flush_window and the L1 input bookkeeping of
 *     tl_compact_merge (core/src/maint/tl_compaction.c:744-886, :970-982,
 *     :1104-1117);
 *  B6 tl_filter_iter_next (core/src/query/tl_filter.c:26-93) with its skip
 *     past a delete: tl_kmerge_iter_can_skip (core/src/query/tl_merge_iter.h:
 *     122-125). tl_kmerge_iter_l1_stop (tl_merge_iter.c:242-261) never
 *     enters its loop here: every compaction flushes first and merges all of
 *     L0, so a read never meets a live delete with an L1 segment at least as
 *     new as it. No check in this folder covers that loop.
 * Their inputs are segments and snapshots that only the engine builds, so the
 * enumeration is over the operations that build them: every sequence of up to
 * NOPS operations from a 16-record batch at 0..15 (one full page: pages hold 16
 * records at target_page_bytes 256), appends at 20 and 40, deletes [20, 21),
 * [0, 8) and [15, 16), tl_flush, and a compaction (tl_flush, tl_compact,
 * tl_maint_step), with L1 windows of 32 in manual maintenance. The batch fills
 * the memtable (memtable_max_bytes 256), so it seals in the write path and a
 * delete can land between that seal and the flush, which clips the deletes to
 * the memrun's range (tl_timelog.c:1023-1037). [15, 16) starts at the last
 * record of the batch's page and memrun: a keep or clip one short misses it.
 * Oracle, the contract: after every operation, iteration over each of NR
 * ranges yields exactly the stored records no later delete covers, each once,
 * with its timestamp and handle; on_drop gets only deleted records, each once.
 */
#include "choice.h"
#include <string.h>
#include "timelog/timelog.h"

#ifndef NOPS
#define NOPS 6
#endif

#define MAXR (16 * NOPS)
typedef struct { tl_ts_t ts; uint64_t seq; int dropped; } mrec_t;
typedef struct { tl_ts_t lo, hi; uint64_t seq; } mdel_t;
static mrec_t R[MAXR];
static int nR;
static mdel_t D[NOPS];
static int nD;
static uint64_t seq;

static int deleted(int h) {
    for (int i = 0; i < nD; i++) {
        if (D[i].lo <= R[h - 1].ts && R[h - 1].ts < D[i].hi && D[i].seq > R[h - 1].seq) {
            return 1;
        }
    }
    return 0;
}

static void on_drop(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx;
    CHECK(h >= 1 && h <= (tl_handle_t)nR);
    if (h < 1 || h > (tl_handle_t)nR) {
        return;
    }
    CHECK(R[h - 1].ts == ts);
    CHECK(deleted((int)h));
    CHECK(!R[h - 1].dropped);
    R[h - 1].dropped = 1;
}

/* a write that returned TL_OK or TL_EBUSY is stored; nothing else may come back */
static void wrote(tl_status_t st) {
    CHECK(st == TL_OK || st == TL_EBUSY);
}

static void append(tl_timelog_t* tl, tl_ts_t ts) {
    seq++;
    R[nR] = (mrec_t){ts, seq, 0};
    nR++;
    wrote(tl_append(tl, ts, (tl_handle_t)nR));
}

static void batch16(tl_timelog_t* tl) {
    tl_record_t b[16];
    seq++;
    for (int i = 0; i < 16; i++) {
        R[nR] = (mrec_t){i, seq, 0};
        nR++;
        b[i] = (tl_record_t){.ts = i, .handle = (tl_handle_t)nR};
    }
    wrote(tl_append_batch(tl, b, 16, 0));
}

static void del(tl_timelog_t* tl, tl_ts_t lo, tl_ts_t hi) {
    seq++;
    D[nD++] = (mdel_t){lo, hi, seq};
    wrote(tl_delete_range(tl, lo, hi));
}

/* every range read yields exactly the visible stored records in it */
static const tl_ts_t RANGES[][2] = {{TL_TS_MIN, TL_TS_MAX}, {0, 21}, {8, 41}, {20, 21}, {16, TL_TS_MAX}};
#define NR (sizeof RANGES / sizeof RANGES[0])

static void check_reads(tl_timelog_t* tl) {
    tl_snapshot_t* snap = NULL;
    CHECK(tl_snapshot_acquire(tl, &snap) == TL_OK);
    if (snap == NULL) {
        return;
    }
    static int seen[MAXR + 1];
    for (size_t k = 0; k < NR; k++) {
        tl_ts_t t1 = RANGES[k][0], t2 = RANGES[k][1];
        memset(seen, 0, sizeof(int) * (size_t)(nR + 1));
        tl_iter_t* it = NULL;
        CHECK(tl_iter_range(snap, t1, t2, &it) == TL_OK);
        if (it == NULL) {
            continue;
        }
        tl_record_t r;
        tl_status_t st;
        tl_ts_t last = TL_TS_MIN;
        while ((st = tl_iter_next(it, &r)) == TL_OK) {
            CHECK(r.ts >= t1 && r.ts < t2 && r.ts >= last);
            last = r.ts;
            CHECK(r.handle >= 1 && r.handle <= (tl_handle_t)nR);
            if (r.handle >= 1 && r.handle <= (tl_handle_t)nR) {
                CHECK(R[r.handle - 1].ts == r.ts);
                seen[r.handle]++;
            }
        }
        CHECK(st == TL_EOF);
        tl_iter_destroy(it);
        for (int h = 1; h <= nR; h++) {
            int want = R[h - 1].ts >= t1 && R[h - 1].ts < t2 && !deleted(h);
            CHECK(seen[h] == want);
        }
    }
    tl_snapshot_release(snap);
}

void harness(void) {
    nR = nD = 0;
    seq = 0;
    tl_config_t cfg;
    CHECK(tl_config_init_defaults(&cfg) == TL_OK);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.target_page_bytes = 256;      /* 16 records a page */
    cfg.memtable_max_bytes = 256;     /* the batch seals itself */
    cfg.ooo_budget_bytes = 1 << 16;
    cfg.window_size = 32;             /* explicit, and no adaptive target: one fixed grid */
    cfg.adaptive.target_records = 0;
    cfg.on_drop_handle = on_drop;
    cfg.on_drop_ctx = NULL;
    tl_timelog_t* tl = NULL;
    CHECK(tl_open(&cfg, &tl) == TL_OK);
    if (tl == NULL) {
        return;
    }
    unsigned nops = choose(NOPS + 1);
    for (unsigned k = 0; k < nops; k++) {
        tl_status_t st;
        switch (choose(8)) {
        case 0: batch16(tl); break;
        case 1: append(tl, 20); break;
        case 2: append(tl, 40); break;
        case 3: del(tl, 20, 21); break;
        case 4: del(tl, 0, 8); break;
        case 5: del(tl, 15, 16); break;
        case 6: CHECK(tl_flush(tl) == TL_OK); break;
        default:
            CHECK(tl_flush(tl) == TL_OK);
            CHECK(tl_compact(tl) == TL_OK);
            st = tl_maint_step(tl);
            CHECK(st == TL_OK || st == TL_EOF);
            break;
        }
        check_reads(tl);
    }
    tl_close(tl);
}
