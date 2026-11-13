/* filter_harness.c: B6 in isolation, the read filter's skip at 5476c3e:
 * tl_filter_iter_next (core/src/query/tl_filter.c:26-93) compiled unmodified,
 * with the real tl_kmerge_iter_can_skip (core/src/query/tl_merge_iter.h:122-125)
 * and the real interval cursor (core/src/internal/tl_intervals.c:510-566).
 * The merge iterator under it is a stub with the real one's contract: a sorted
 * stream of NREC records, each carrying its source's watermark; seek(target)
 * passes every remaining record below target; a record is from L1 or not, and
 * l1_stop(tomb_seq, ts, bounded, target) ends a skip at the first remaining L1
 * record of a segment as new as the delete that starts in the skip
 * (tl_merge_iter.h:127-138). The fields can_skip reads are set as
 * tl_kmerge_iter_init sets them (tl_merge_iter.c:128-138): max_watermark over
 * the sources but L1, has_variable_watermark when an active memtable source is
 * in the plan. Its own records then carry per-record seqs: any watermark.
 * Oracle: the filter yields exactly the records whose source watermark is at
 * least the largest delete seq at their timestamp, in order, then TL_EOF.
 * The engine enumeration (eng_harness.c) runs the real merge iterator.
 */
#include "choice.h"
#include <string.h>
#include "query/tl_filter.h"

#ifndef NREC
#define NREC 4
#endif
#ifndef NF
#define NF 2
#endif
#ifndef DOM
#define DOM 4
#endif

static tl_record_t g_rec[NREC];
static tl_seq_t g_wm[NREC];
static int g_l1[NREC];
static size_t g_pos;

tl_status_t tl_kmerge_iter_next(tl_kmerge_iter_t* it, tl_record_t* out, tl_seq_t* out_watermark) {
    (void)it;
    if (g_pos >= NREC) {
        return TL_EOF;
    }
    *out = g_rec[g_pos];
    *out_watermark = g_wm[g_pos];
    g_pos++;
    return TL_OK;
}

void tl_kmerge_iter_seek(tl_kmerge_iter_t* it, tl_ts_t target) {
    (void)it;
    while (g_pos < NREC && g_rec[g_pos].ts < target) {
        g_pos++;
    }
}

bool tl_kmerge_iter_l1_stop(const tl_kmerge_iter_t* it, tl_seq_t tomb_seq,
                            tl_ts_t ts, bool bounded, tl_ts_t* target) {
    (void)it;
    for (size_t i = g_pos; i < NREC; i++) {
        if (bounded && g_rec[i].ts >= *target) {
            return false;
        }
        if (g_l1[i] && g_wm[i] >= tomb_seq) {
            *target = g_rec[i].ts > ts ? g_rec[i].ts : ts;
            return true;
        }
    }
    return false;
}

static tl_seq_t cover(const tl_interval_t* f, size_t n, tl_ts_t ts) {
    tl_seq_t m = 0;
    for (size_t i = 0; i < n; i++) {
        if (f[i].start <= ts && (f[i].end_unbounded || ts < f[i].end) && f[i].max_seq > m) {
            m = f[i].max_seq;
        }
    }
    return m;
}

void harness(void) {
    /* sources: an active memtable (variable watermark) or two constant ones */
    bool variable = choose(2);
    tl_seq_t w[2] = {choose(4), choose(4)};
    tl_seq_t l1w[2] = {choose(4), choose(4)};   /* two L1 segments, in ts order */
    tl_ts_t prev = 0;
    int l1seen = 0;
    for (int i = 0; i < NREC; i++) {
        g_rec[i].ts = prev + (tl_ts_t)choose(2);   /* sorted, ties too */
        prev = g_rec[i].ts;
        g_rec[i].handle = (tl_handle_t)(i + 1);
        unsigned src = choose(3);                   /* 0, 1: the other sources; 2: L1 */
        g_l1[i] = (src == 2);
        if (g_l1[i]) {
            unsigned seg = l1seen ? (unsigned)(choose(2) ? 1 : l1seen - 1) : 0;
            if (seg + 1 > (unsigned)l1seen) {
                l1seen = (int)seg + 1;
            }
            g_wm[i] = l1w[seg];
        } else {
            g_wm[i] = variable && src == 0 ? (tl_seq_t)choose(4) : w[src];
        }
    }
    /* a canonical set of deletes */
    tl_interval_t sky[NF];
    size_t nf = choose(NF + 1);
    tl_ts_t at = 0;
    for (size_t i = 0; i < nf; i++) {
        sky[i].start = at + (tl_ts_t)choose(2);
        sky[i].end_unbounded = (i + 1 == nf) && choose(2);
        sky[i].end = sky[i].end_unbounded ? 0 : sky[i].start + 1 + (tl_ts_t)choose(DOM);
        sky[i].max_seq = 1 + choose(4);
        if (i > 0 && sky[i - 1].end == sky[i].start && sky[i - 1].max_seq == sky[i].max_seq) {
            sky[i].max_seq = sky[i].max_seq % 4 + 1;   /* touching pieces keep different seqs */
        }
        at = sky[i].end;
    }
    static tl_kmerge_iter_t merge;
    memset(&merge, 0, sizeof merge);
    merge.done = false;
    merge.error = TL_OK;
    merge.has_variable_watermark = variable;
    merge.max_watermark = w[0] > w[1] ? w[0] : w[1];   /* read only when !variable */
    g_pos = 0;

    tl_filter_iter_t it;
    tl_intervals_imm_t tombs = {sky, nf};
    tl_filter_iter_init(&it, &merge, tombs);
    size_t j = 0;
    for (int call = 0; call <= NREC; call++) {
        while (j < NREC && cover(sky, nf, g_rec[j].ts) > g_wm[j]) {
            j++;
        }
        tl_record_t out;
        tl_status_t st = tl_filter_iter_next(&it, &out);
        if (j == NREC) {
            CHECK(st == TL_EOF);
            break;
        }
        CHECK(st == TL_OK);
        CHECK(st != TL_OK || (out.ts == g_rec[j].ts && out.handle == g_rec[j].handle));
        j++;
    }
}
