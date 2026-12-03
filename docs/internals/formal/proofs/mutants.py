"""mutants.py TREE NAME: plant one row of the durability plan's planted-loss table, or one of the
formal layer review's seeds (the DC rows), in a copy of the repo.

TREE is a copy that holds core/; NAME is a row id. Each edit is one line of C (two for PL-03 and
PL-13, which the table plants at two lines), anchored on the exact source text at 5476c3e, so a
moved line fails loudly instead of planting nothing.
"""
import pathlib
import sys

M = {
    # tl_flush.c:217, the flush keeps one record fewer
    "PL-01": [("core/src/delta/tl_flush.c", "    size_t kept = i;\n",
               "    size_t kept = i > 0 ? i - 1 : 0;   /* PL-01 */\n", 1)],
    # tl_flush.c:123, an OOO run's end one short
    "PL-02": [("core/src/delta/tl_flush.c", "            srcs[src_idx].end = run->len;\n",
               "            srcs[src_idx].end = run->len - 1;   /* PL-02 */\n", 1)],
    # tl_memtable.c:256 and :791, the seal drops a record any delete covers
    "PL-03": [("core/src/delta/tl_memtable.c", "if (tomb_seq > seqs[i]) {",
               "if (tomb_seq > 0) {   /* PL-03 */", 2)],
    # tl_memtable.c:797, the seal's drop branch falls through: kept and dropped
    "PL-04": [("core/src/delta/tl_memtable.c",
               "                    goto cleanup;\n                }\n                continue;\n",
               "                    goto cleanup;\n                }\n                /* PL-04 */\n", 1)],
    # tl_memtable.c:369-372, a failed head flush resets the head
    "PL-05": [("core/src/delta/tl_memtable.c",
               "            mt->pending_drops.len = drops_len;   /* undo this flush's drops */\n            return st;\n",
               "            mt->pending_drops.len = drops_len;   /* undo this flush's drops */\n"
               "            memtable_reset_ooo_head(mt); return st;   /* PL-05 */\n", 1)],
    # tl_recvec.c:176, the head sort moves records without their seqs
    "PL-07": [("core/src/internal/tl_recvec.c", "                    s2[k++] = s[t];\n",
               "                    s2[k] = s[k]; k++;   /* PL-07 */\n", 1)],
    # tl_compaction.c:1086, an untouched L1 input is removed with the merged ones
    "PL-09": [("core/src/maint/tl_compaction.c", "        if (keep[i] == 0) {\n",
               "        if (1) {   /* PL-09 */\n", 1)],
    # tl_intervals.c:518 and :530 (dbdf813 :536 and :548), the interval end counts as covered
    "PL-13": [("core/src/internal/tl_intervals.c", "        if (ts < iv->end) {\n            break;\n",
               "        if (ts <= iv->end) {   /* PL-13 */\n            break;\n", 1),
              ("core/src/internal/tl_intervals.c",
               "    if (ts >= iv->start && (iv->end_unbounded || ts < iv->end)) {\n        return iv->max_seq;\n",
               "    if (ts >= iv->start && (iv->end_unbounded || ts <= iv->end)) {   /* PL-13 */\n        return iv->max_seq;\n", 1)],
    # tl_intervals.c:280, touching pieces join whatever their max_seq
    "PL-14": [("core/src/internal/tl_intervals.c", "        if (prev->max_seq == max_seq && prev->end == start) {\n",
               "        if (prev->end == start) {   /* PL-14 */\n", 1)],
    # tl_merge_iter.h:124, the filter may always skip past a delete
    "PL-16": [("core/src/query/tl_merge_iter.h",
               "    return !it->has_variable_watermark && tomb_seq > it->max_watermark;\n",
               "    (void)it; (void)tomb_seq; return true;   /* PL-16 */\n", 1)],
    # tl_compaction.c:737, page sharing misses a newer delete that starts at the segment's last record
    "DC-P1": [("core/src/maint/tl_compaction.c",
               "tl_intervals_get(tombs, j)->start <= s->max_ts; j++) {\n",
               "tl_intervals_get(tombs, j)->start < s->max_ts; j++) {   /* DC-P1 */\n", 1)],
    # tl_timelog.c:1025, the flush clips its deletes one short of the memrun's last timestamp
    "DC-X": [("core/src/tl_timelog.c",
              "    tl_ts_t t2 = max_ts + 1;   /* D5: no record, and no bounded delete, at TL_TS_MAX */\n",
              "    tl_ts_t t2 = max_ts;   /* DC-X */\n", 1)],
}


def main():
    tree, name = pathlib.Path(sys.argv[1]), sys.argv[2]
    for rel, old, new, count in M[name]:
        p = tree / rel
        s = p.read_text()
        if s.count(old) != count:
            sys.exit(f"{name}: anchor in {rel} found {s.count(old)} times, want {count}")
        p.write_text(s.replace(old, new))
    print("planted", name)


if __name__ == "__main__":
    main()
