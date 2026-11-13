# Formal models and bounded proofs

The formal half of timelog's no-data-loss checks (F-261). TLA+ models, checked by TLC, follow a record from its insert
to every later read and its payload to its release. Bounded proofs run the real C of six functions over every input
within a bound, by CBMC or by an exhaustive enumeration. Each model and each proof was first shown to fail on a planted
bug. Every action and every harness names the C lines it stands for at 5476c3e. CI builds and runs none of this.

## The guarantee checked

- A snapshot taken at op_seq s yields each stored record r with r <= s exactly once when no delete d with r < d <= s
  covers its timestamp. It yields such a record not at all when one does, and it yields nothing else.
- `on_drop` gets a record at most once, and only once it is deleted and held by no live source.
- The binding never releases a payload while a live reader's snapshot can still yield it.

## Tools

TLC 2.19, the `tla2tools.jar` of the TLA+ tools release v1.7.4
(https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4), on Java 21. CBMC 6.11. GCC with ASan and UBSan for the
enumerations.

## TLA+ models

Run one configuration from its folder. Set TLA2TOOLS to the jar's path and TLC_STATES to a folder on disk for TLC's
state files, and delete that folder after the run. Not a tmpfs /tmp: there the state queue sits in memory beside
the 3 GB heap.

    cd docs/internals/formal/tla
    java -XX:+UseParallelGC -Xmx3g -XX:MaxDirectMemorySize=640m -jar "$TLA2TOOLS" -workers 2 \
        -metadir "$TLC_STATES" -config RL_data.cfg RecordLife.tla

The binding models run the same way from `tla/binding`. Counts below are distinct states. With these flags and the
state files on disk, no run went above 3.4 GB of memory.

### RecordLife.tla

A record's life in the C core, under the real writer_mu holds: insert with the OOO head flush, delete, seal, the
flush's build and publish, the compaction's select, merge and rebasing publish, and snapshots with the memview cache.
One writer, one flusher that stands for `tl_flush` and the worker, one compactor, and the reader slots in `Slots`. It
joins three October models, TombWatermark, SnapshotConsistency and CompactionSafety. Invariants, in every state:

- LiveExact: the live sources yield every visible record exactly once and nothing else.
- PhysOnce: no record sits in two live sources.
- DropSafe: `on_drop` and the pending-drops sink hold only deleted records that no live source holds, each once.
- SnapExact: every snapshot a reader took, from the cache or fresh, was exact.
- NoLostRebase: a compaction publish keeps every L0 segment a flush added after its select.
- NoRefusal: no compaction publish is refused.

| Configuration | Bounds | Result |
|---|---|---|
| `RL_data.cfg` | 5 ops, 2 timestamps, 2 windows, 2 sealed memruns, no cached reader | no error, 28,766,278 states, depth 26 |
| `RL_conc.cfg` | 4 ops, 2 timestamps, 1 window, 1 sealed memrun, one cached reader | no error, 9,026,590 states, depth 24 |
| `RL_cache.cfg` | 3 ops, 2 timestamps, 2 windows, 2 sealed memruns, two cached readers | no error, 4,270,508 states, depth 21 |

L0 has no bound of its own: every L0 segment needs a seal, and every seal an op since the last, so the op count bounds
it.

Each `RLv_<variant>.cfg` plants one bug through the constant Variant, at the bounds of the configuration named.

| Variant | Planted bug | Bounds | Result |
|---|---|---|---|
| pop_after | PL-39: the flush publish swaps the manifest, then pops the memrun in a second hold | data | LiveExact fails, 5-state trace, 752 states |
| pop_before | PL-38: the pop, then the swap in a second hold | data | LiveExact fails, 5-state trace, 734 states |
| rebase_stale | PL-19: the compaction publishes the manifest built on its stale base | data | LiveExact fails, 11-state trace, 677,313 states; `RLv_rebase_stale_nlr.cfg` checks NoLostRebase alone: fails, 11-state trace, 660,577 states |
| seal_ignores_seq | PL-03: the seal drops every run record a delete covers | data | LiveExact fails, 4-state trace, 187 states |
| flush_skips_one | PL-01: the flush keeps one record fewer | data | LiveExact fails, 5-state trace, 532 states |
| publish_skips_window | PL-11: the last output window is not added | data | LiveExact fails, 7-state trace, 19,607 states |
| select_by_records | L1 inputs chosen by record range, not by window | conc | NoRefusal fails, 13-state trace, 1,347,873 states |
| pop_no_epoch | the pop leaves the memtable epoch alone | cache | SnapExact fails, 8-state trace, 49,162 states |
| install_no_check | the cache install skips its epoch recheck | cache | no error, 14,918,644 states: equivalent, below |
| drop_at_merge | `on_drop` fires at the merge, before the publish | data | DropSafe fails, 7-state trace, 17,264 states |
| wm_from_input | the L1 output takes the oldest input watermark, not the snapshot's op_seq | data | no error, 25,031,212 states: equivalent, below |
| keep_cache | PL-40: an append keeps the cached memview, and a cache is reused whatever its epoch | conc | SnapExact fails, 5-state trace, 2,959 states |
| phantom_del | a delete also stores its own seq as a record, a row never appended | data | LiveExact fails, 2-state trace, 7 states |

Two variants change no read, so no bound can catch them:

- install_no_check: the cache is keyed by the epoch its capture saw, and a snapshot uses it only while that epoch is
  current (`core/src/query/tl_snapshot.c:114`). Epochs only grow. A memview installed after its epoch moved is never
  used.
- wm_from_input: L0 is compacted as a prefix, oldest first, and memruns flush in order. A tombstone older than an
  output record sat in the same memrun or an older one, so this compaction or an earlier one folds it. A live
  tombstone newer than the record, with a seq up to the snapshot's op_seq, would have dropped it at the merge. So every
  live tombstone over an output record has a seq above the op_seq, and any output watermark at or below the op_seq
  hides the same records.

### Binding models: `tla/binding/`

- `DrainGate.tla`: the payload drain gate and the first-insert epoch, in plain TLA+. A writer; readers that stamp a
  pin and take a snapshot; the engine's removal and `on_drop`; and each drainer's guard, claim, insert epochs, gate,
  release and second pass. Invariants RecordSafe and PayloadSafe; NoStranded in `DG_strand.cfg`; the liveness property
  Released in `DG_live.cfg`.
- `Drain2.tla`: the drain in PlusCal, one payload per record. Invariants Safe, NoDouble and NoStrand.
- `Drain3.tla`: Drain2 with payload objects shared between records, the insert epoch kept per object, and a closer that
  force-drains at the last reference. It adds ForceClean. With WorkerK the remover is the background worker, which
  pushes and never drains; with NoSpecial the second reader exits as the first does, so the closer runs once every
  reader is gone. The model has no live table: in the C, `tl_py_live_release_all` then releases every payload
  reference still counted (`bindings/cpython/src/py_handle.c:594`), so a force drain that skips nodes leaks the
  nodes, not the payloads.
- `FlushPublish.tla`: the flush_mu hand-off between `tl_flush`, the worker's flushes and the compaction publish.
  Invariants TypeOK, HandOff and WaitGivesUp; liveness FFinishes and WaitEnds.

Drain2 and Drain3 keep their TLA+ translation under the PlusCal; `pcal.trans` regenerates it.

| Configuration | What it runs | Result |
|---|---|---|
| `DG_safe.cfg` | 3 records, 2 readers | no error, 22,236,249 states, depth 62 |
| `DG_large.cfg` | 3 records, 2 readers, writes that take their insert epoch before core_lock | no error, 24,381,426 states, depth 65 |
| `DG_strand.cfg` | NoStranded, 1 reader | no error, 241,075 states, depth 51 |
| `DG_live.cfg` | Released, 1 reader | no error, 241,075 states, depth 51 |
| `DGb_epoch_newest.cfg` | PL-24: the live entry keeps the newest insert epoch | RecordSafe fails, 19-state trace, 2,920 states |
| `DGb_ins_after_unlock.cfg` | the insert epoch sampled after the core_lock hold | PayloadSafe fails, 6-state trace, 51 states |
| `DGb_split_pin.cfg` | stamp and snapshot in two core_lock holds | RecordSafe fails, 16-state trace, 1,919 states |
| `DGb_stamp_before_publish.cfg` | `on_drop` stamps before the removal publishes | RecordSafe fails, 15-state trace, 1,126 states |
| `DGb_lt_not_le.cfg` | the gate takes pins with a stamp below the node's, not at or below | RecordSafe fails, 15-state trace, 918 states |
| `Drain2_landed.cfg` | the drain as landed, no batch limit | no error, 4,553,468 states, depth 77 |
| `Drain2_limited.cfg` | the drain as landed, with a batch limit | NoStrand fails by design: a limited drain leaves the rest for the next call, 32-state trace, 795,650 states |
| `Drain2_prefix.cfg` | one test-and-set and no second pass, the drain before F-252 | NoStrand fails, 31-state trace, 493,833 states |
| `Drain2_no_retry.cfg` | no second test-and-set | NoStrand fails, 32-state trace, 797,680 states |
| `Drain2_xchg_first.cfg` | drain_again exchanged before the guard is cleared | NoStrand fails, 32-state trace, 826,646 states |
| `Drain2_oldest.cfg` | the gate checks the oldest pin, not the youngest at or below the stamp | Safe fails, 20-state trace, 81,997 states |
| `Drain3_sep.cfg` | a payload object per record | no error, 9,106,936 states, depth 78 |
| `Drain3_one.cfg` | one object in every record | no error, 7,086,508 states, depth 79 |
| `Drain3_one_pre2.cfg` | one object, both records stored before the start | no error, 8,607,584 states, depth 78 |
| `Drain3_one3.cfg` | 3 records, two sharing an object | no error, 54,199,738 states, depth 97 |
| `Drain3_force_sep.cfg` | the closer's force drain, an object per record | no error, 4,553,735 states, depth 77 |
| `Drain3_force_one.cfg` | the closer's force drain, one object | no error, 3,543,488 states, depth 78 |
| `Drain3_fsl_noNS.cfg` | the force drain with limited drains; NoStrand is left out, it fails by design there | no error, 1,172,517 states, depth 60 |
| `Drain3_newest_ins.cfg` | the gate reads the object's newest insert epoch, not its oldest (F-170) | Safe fails, 19-state trace, 119,200 states |
| `Drain3_fnl_noNS.cfg` | the force drain skips the retired stack, with limited drains | ForceClean fails, 50-state trace, 1,172,316 states |
| `Drain3_force_noretired.cfg` | the same bug with unlimited drains | no error, 4,553,735 states: there the remover drains after its pushes, so the closer finds the stack empty |
| `Drain3_worker.cfg` | the closer's force drain after the worker's pushes, every reader gone | no error, 18,984,580 states, depth 69 |
| `Drain3_fnr_worker.cfg` | the force drain skips the retired stack, after the worker's pushes | ForceClean fails, 34-state trace, 4,473,744 states |
| `MC_FP.cfg` | 3 flush publishes, 3 compactions, 2 worker flushes | no error, 1,190 states, depth 38 |
| `FP_landed_big.cfg` | 5, 4 and 4, with spurious wakeups | no error, 3,902 states, depth 55 |
| `FP_landed_wf_nospur.cfg` | 5, 4 and 4 under weak fairness, no spurious wakeups | no error, 3,512 states, depth 55 |
| `FP_bug_dec.cfg` | publish_waiting lowered after the unlock: a lost wakeup | deadlock, 22-state trace, 550 states |
| `FP_bug_dec_spur.cfg` | the same, with spurious wakeups | liveness fails: `tl_flush` waits forever, 23-state trace, 718 states |
| `FP_bug_if.cfg` | the hand-off waits with `if`, not `while` | HandOff fails, 12-state trace, 146 states |
| `FP_bug_raise.cfg` | the publish raises publish_waiting only once it holds flush_mu, as in 1.4.0 | HandOff fails, 8-state trace, 50 states |

## Bounded proofs

Each harness in `proofs/` is one C file over the real code, compiled unmodified. Its inputs come from `choose(n)` in
`proofs/choice.h`. Under CBMC, `choose` is a nondeterministic value, so CBMC proves the checks for every choice. Built
with GCC instead, the same file becomes BEU, a bounded exhaustive enumeration: it replays every sequence of choices
depth first, under ASan, UBSan and `TL_DEBUG`, and stops at the first failed check with the choices that reach it.

`proofs/beu.sh TREE HARNESS [-DNAME=V ...]` builds the harness against `proofs/tree.sh`'s copy of this checkout's
`core/`, `OUT/src-TREE-KEY`, with the bug named by TREE planted by `proofs/mutants.py` unless TREE is `tip`, and runs
it. KEY hashes every file under `core/` and `mutants.py`, so an edited checkout gets a fresh copy: a proof never
runs on older code. OUT defaults to `/tmp/timelog-beu`. Set WRAP to a command prefix if sanitizers need one on your
machine.

    docs/internals/formal/proofs/beu.sh tip mem_harness -DNOPS=6 -DNEXTRA=2
    docs/internals/formal/proofs/beu.sh PL-01 mem_harness -DNOPS=6 -DNEXTRA=2

`proofs/cbmc.sh TREE HARNESS TIMEOUT [-DNAME=V ... cbmc args]` runs CBMC on `tree.sh`'s copy, the same one. Set CBMC
to the binary and CAP to a command prefix that caps memory.

    docs/internals/formal/proofs/cbmc.sh tip filter_harness 3600 -DNREC=4 --unwind 6

A PL row is a planted loss: a one-line bug in the C that loses, doubles or wrongly hides a record. A DC row is one
the formal layer's review planted. `proofs/mutants.py` plants each one by exact source text, so a moved line fails
loudly instead of planting nothing.

### The six functions

| Function | Harness and bound | At 5476c3e | Planted bug | On the bug |
|---|---|---|---|---|
| Head flush, `memtable_flush_ooo_head` (`core/src/delta/tl_memtable.c:276-387`) | `mem_harness.c -DNOPS=6 -DNEXTRA=2`, BEU: up to 6 operations with allocation faults, the seal, 2 more deletes, the flush build | 11,945,633 cases, every check held | PL-05: a failed head flush resets the head | fails: a failed seal changed the memtable |
| | | | PL-07: the head sort moves records without their seqs | fails: a live record in the drop sink |
| Seal, `tl_memtable_seal_ex` (`core/src/delta/tl_memtable.c:670-896`) | the same run | | PL-03: the seal drops a record any delete covers | fails: a live record in the drop sink |
| | | | PL-04: the drop branch falls through, kept and dropped | fails: a record in two places |
| Flush build, `tl_flush_build` (`core/src/delta/tl_flush.c:10-261`) | the same run | | PL-01: the flush keeps one record fewer | fails: a record neither kept nor dropped |
| | | | PL-02: an OOO run's end one short | fails: the same |
| Interval insert and union (`core/src/internal/tl_intervals.c:106-220`, `:306-443`) | `iv_harness.c -DNINS1=2 -DNINS2=2`, then `-DNINS1=3 -DNINS2=1`, then `-DNINS1=4 -DNINS2=0`, BEU: inserts into a shared set a reader may hold and into a plain set; endpoints at both ends of the int64 range, seqs 1 to 3, allocation faults, then the union. Only the last bound has an insert that touches more than 3 intervals, the splice's heap path (`:148-151`, `:174-176`) | 24,537,295 cases, then 40,122,397, then 42,279,133, every check held | PL-13: the interval end counts as covered | fails: the cursor's seq at a probe |
| | | | PL-14: touching pieces join whatever their seq | fails: the lookup's seq at a probe |
| Page sharing, `tl__keep_pages` and the L1 input bookkeeping (`core/src/maint/tl_compaction.c:744-886`, `:1104-1117`) | `eng_harness.c -DNOPS=6`, BEU: up to 6 operations through the public API, 16-record pages, a batch that seals in the write path, a delete at the page's last record, reads of 5 ranges after each | 299,593 cases, every check held | PL-09: an untouched L1 input is removed | fails: a read misses a record, 6 operations |
| | | | DC-P1: a newer delete that starts at the segment's last record is missed, and its page kept | fails: a read yields a deleted record, 5 operations |
| The flush's clip of its deletes to the memrun (`core/src/tl_timelog.c:985-999`) | the same run | | DC-X: the clip ends at the memrun's last record, not past it | fails: a read yields a deleted record, 3 operations |
| Read filter's skip, `tl_filter_iter_next` (`core/src/query/tl_filter.c:26-93`) | `filter_harness.c -DNREC=4 --unwind 6`, CBMC: 4 records | 0 of 1,973 properties fail | PL-16: `tl_kmerge_iter_can_skip` always true | 2 of 1,961 properties fail |
| | `filter_harness.c -DNREC=3`, BEU: 3 records | 730,460,160 cases, every check held | PL-16 | fails: the filter ends early |
| | `eng_harness.c`, the run above | | PL-16 | fails: a read misses a record, 3 operations |

CBMC did not finish on the other harnesses, so BEU stands for them. At one operation and at one insert per set, each
was still unwinding the code when its 20-minute cap stopped it:

    docs/internals/formal/proofs/cbmc.sh tip mem_harness 1200 -DNOPS=1 -DNEXTRA=0 --unwind 8
    docs/internals/formal/proofs/cbmc.sh tip iv_harness 1200 -DNINS1=1 -DNINS2=1 --unwind 10

The CP12 review's CBMC runs of interval insert and splice and of `tl__keep_pages` ran out of memory. CBMC was not
tried on `eng_harness.c`, which drives the whole engine through its public API.

### CBMC proofs: `proofs/cbmc/`

The CP12 review's CBMC proofs, written at e36001e and rerun at 5476c3e, with the bounds, pointer, signed and unsigned
overflow, conversion, division and unwinding checks. `proofs/cbmc/run.sh HARNESS FUNCTION [cbmc args]` runs one on
this checkout's `core/` itself; CBMC and CAP as above:

    docs/internals/formal/proofs/cbmc/run.sh lb_harness.c harness_lb --unwind 10

| Proof | Arguments | At 5476c3e |
|---|---|---|
| `tl_record_lower_bound` and `tl_ts_lower_bound`, branchless, n up to 9, any int64 | `lb_harness.c harness_lb --unwind 10` | 0 of 944 properties fail |
| the same with the branchy form forced | `lb_harness.c harness_lb -DGATE=0 --unwind 10` | 0 of 944 fail |
| `tl_page_catalog_find_first_ge` and `tl_page_catalog_find_start_ge` | `lb_harness.c harness_catalog --unwind 10` | 0 of 942 fail |
| `tl_tombstones_slice` | `iv_harness.c harness_slice --unwind 6` | 0 of 2,933 fail |
| the interval cursor | `iv_harness.c harness_cursor --unwind 6` | 0 of 2,934 fail |
| `tl_intervals_clip` and `tl_intervals_clip_lower` | `iv_harness.c harness_clip --unwind 6` | 0 of 2,977 fail |
| `tl_window_id_for_ts` with `tl_window_bounds`, any stamp and origin, size 1 | `win_harness.c harness_window -DWSIZE=1 --unwind 4` | 0 of 578 fail |
| the same at size 2^62 | `win_harness.c harness_window -DWSIZE=4611686018427387904 --unwind 4` | 0 of 578 fail |
| the same at size INT64_MAX | `win_harness.c harness_window -DWSIZE=INT64_MAX --unwind 4` | 0 of 578 fail |

The files' other entry points, interval insert, union and splice and the window grid and split, did not finish under
CBMC in the CP12 review and were not rerun. `proofs/iv_harness.c` covers insert and union by enumeration.

## What the models leave out

- Every result holds within its bound only: the operation counts, timestamps, windows and queue lengths each
  configuration and harness names.
- RecordLife abstracts pages and the order of records inside a source; the page sharing of compaction is in
  `proofs/eng_harness.c`. It keeps tombstones as a set of deletes; the canonical interval form is in
  `proofs/iv_harness.c`.
- RecordLife fixes one window grid and treats a cut as the identity: a cut republishes one L1 segment with the same
  records and watermark. The window arithmetic is in `proofs/cbmc/win_harness.c`.
- RecordLife has no allocation failure: every failure path it would take leaves the state as it was. The memtable and
  interval harnesses fail allocations in the real code.
- RecordLife folds a batch into inserts that share a seq, and the in-write wait, `tl_wait_backpressure` and `tl_flush`'s
  own seal into a standalone seal in a later hold. Each action's comment says which C lines it stands for.
- The flusher and the compactor read live state for their snapshots: their capture is one writer_mu hold, so it reads
  what a reader would read there.
- RecordLife's flush filters with every live delete, unclipped. The clip to the memrun's range is in
  `proofs/eng_harness.c`, where a delete can land between a seal and its flush.
- `proofs/filter_harness.c` runs the real filter over a stub merge iterator with the real one's contract;
  `proofs/eng_harness.c` runs the real merge iterator at smaller bounds. Neither runs the loop of
  `tl_kmerge_iter_l1_stop` (`core/src/query/tl_merge_iter.c:249-259`): no check here covers it.
- The binding models cover the payload drain and its gate only. The Python facade, `extend`, the exports and the
  iterators are outside these models.
