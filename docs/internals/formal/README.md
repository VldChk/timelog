# Formal models and bounded proofs

The formal half of timelog's no-data-loss checks, for the C engine, the payload drain, a Python write's outcome and
its waits, and the log's lifecycle, each within the bounds its section states; threads beside a loader, what an
iterator or an export hands a program, and the faults no model lists are outside them. TLA+ models, checked by TLC,
follow a record from the engine's acceptance, TL_OK or TL_EBUSY, to every later read, its payload to its release, a
Python write to the end of its waits and to what it tells its caller, and an engine from its open to the close,
reopen or interpreter exit that ends it. Bounded proofs run the real C of six functions over every input within a
bound, by CBMC or by an exhaustive enumeration. Each model and each proof was first shown to fail on a planted bug.
For Outcome, Lifecycle, WriterLock and Backpressure, CI keeps a configuration that fails each invariant and liveness
property their sections state.

Every result holds within its bound only: the operation counts, timestamps, windows, threads and queue lengths each
configuration and harness names. The binding's read path, what an iterator or an export hands a program, is outside
every model here: Lifecycle models a reader's snapshot, pin and release, not the rows it yields.

A rule for every claim made from these checks: a "no loss" sentence names its layer, its bound and what it leaves
out, in the same sentence. A summary that drops one of the three is wrong, however it travels.

## The guarantee as a chain

A row a program writes is kept when every link below holds. Each link names its layer, the checks behind it, their
bound and the gap they leave.

1. A call's outcome. A write tells its caller what it stored: a loader that follows
   `docs/errors-and-retry-semantics.md` on what a program sees counts each call's rows as the log holds them, no
   raised error carries another call's `extend()` note, and no write changes an error other code holds. Layer: the
   binding and the facade. Checks: `tla/binding/Outcome.tla`, and `demo/ci/durability.py`, the harness L1. Bound: one
   loader, one call with up to 4 failures or two calls with one each, inputs of up to 3 chunks; L1 checks the programs
   it draws, 40 in every py leg of the test matrix. Gap: threads beside the loader, CPython's internals beyond the
   failures the model lists, and a signal handler that lets out another write's `TimelogBusyError`, which the docs
   rule out: F-296, `OCp_*` below.
2. A write's waits. A write that waits for a lock or for room in the sealed queue ends, and then reports its rows as
   the docs say; a busy flush stores no row twice. Layer: the binding's locks, the engine's backpressure and
   `tl_flush`'s hand-off. Checks: `tla/binding/WriterLock.tla`, `tla/binding/Backpressure.tla` and
   `tla/binding/FlushPublish.tla`. Bound: one writer beside one long call and one read on free-threaded builds, and
   beside both without bound on GIL builds; a sealed queue of one memrun, waits of 2 ticks, 3 calls of up to 2
   chunks. Gap: real time, two timing assumptions of the free-threaded retry loop, and a row the flush itself
   drops, which link 3 checks with RecordLife's LiveExact, whose flusher stands for `tl_flush`, a busy flush's
   included.
3. Engine acceptance to every read. A snapshot taken at op_seq s yields each stored record r with r <= s exactly once
   when no delete d with r < d <= s covers its timestamp. It yields such a record not at all when one does, and it
   yields nothing else. `on_drop` gets a record at most once, and only once it is deleted and held by no live source.
   Layer: the C engine. Checks: `tla/RecordLife.tla` and the bounded proofs. Bound: up to 5 operations, 2 timestamps,
   2 windows and 2 sealed memruns; each proof's bound in its table. Gap: allocation failure in RecordLife, pages and
   the order inside a source, and the loop of `tl_kmerge_iter_l1_stop`; "What the models leave out" lists the rest.
4. Payload life. The binding never releases a payload while a live reader's snapshot can still yield it. Layer: the
   binding's payload drain. Checks: `tla/binding/DrainGate.tla`, `tla/binding/Drain2.tla` and
   `tla/binding/Drain3.tla`. Bound: 2 or 3 records, 1 or 2 readers. Gap: allocation failure and `tp_traverse`.
5. The log's lifecycle. Until the close or the interpreter exit that ends its engine, a stored row stays readable
   and a live reader's engine stays open; no payload is released while a live reader's snapshot can still yield its
   row; no call runs on a freed engine or handle context; the closer and the exiting interpreter finish, and a close
   that was asked for happens once the readers it waits for are released. Layer: the binding's `close()`,
   `reopen()`, `with`, finalizer, `tp_clear`, interpreter exit and `fork()`, and the readers' release. Checks:
   `tla/binding/Lifecycle.tla`. Bound: one or two rows and payload objects, up to four readers, three Python threads,
   two or three engines and one cycle object; `LC_broad.cfg` runs by hand. Gap: GIL builds, weak memory beyond
   F-177's planted reorder, the collector's own stop-the-world, allocation failures beyond the live table's growth,
   the drain's gate, which link 4 checks, and exports.
6. The docs' advice. The examples and the retry recipe a user copies run as written. Layer: the docs. Checks:
   `python/tests/test_docs_examples.py`. Bound: each example once. Gap: the recipe runs on a log no second writer
   changes.

## Tools

TLC 2.19, the `tla2tools.jar` of the TLA+ tools release v1.7.4
(https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4), on Java 21. CBMC 6.11. GCC with ASan and UBSan for the
enumerations.

## CI and the cited lines

`.github/workflows/formal-models.yml` runs two checks on every pull request that changes the code, a docs page a
model cites or these files, and on main. `cite_check.py` fails when the text under a citation has changed. A
citation is a file name, a colon and a line or a range, and a bare colon and range after it cites more lines of the
same file; a model may also cite by short names it declares as `NAME = PATH`, as Lifecycle.tla does.
`cited-lines.txt` holds one row per citation, in its file's order: the citing file, the range, a hash of the range's
text at the commit its first line names, and a hash of that text with the two lines on each side. A file's k-th
citation is checked against its k-th row, so two citations of one range keep their own texts: when code moves, one
citation's move never lends its text to another citation that names the same line, COORD-30. When a file gains or
loses a citation, only a range it cites once keeps its row; its other citations wait for `--update`. The check also
fails when a citation has no row, when it names no single file, when a range is reversed, starts at line 0 or ends
past its file's end, and when the workflow's paths leave out a cited file. `run_models.py` runs each configuration
of `ci-models.txt` and fails when one gives another result than its line: a pass with the listed number of distinct
states, or the property its planted bug must break. The list holds RL_cache and the other configurations of up to
1.4 million states; the larger ones run by hand. Run the list with TLA2TOOLS and TLC_STATES set as below,
`python3 docs/internals/formal/run_models.py`, or name configurations to run only those.

RecordLife and the proofs were mapped at 5476c3e, and every line they cite is the same at 6ce7dbb. The drain and
flush models' line numbers were moved to 6ce7dbb over unchanged code. Outcome was checked at 2e4d8dd, whose code
6ce7dbb shares. WriterLock, Backpressure and Lifecycle were written at 6ce7dbb. When the code under a citation moves
unchanged, `--remap` moves the citation with it, citation by citation, in its file and in its row. A range goes
where its own text sits at one place. A single line goes there only when its two lines on each side moved with it,
and a text at several places goes to the one place whose two lines on each side match. So `--remap` cannot choose a
line whose neighbours changed, or a text whose neighbours repeat too. It follows the lines it hashes, not the
code's meaning: a change further away, such as a lock taken earlier in the function, moves with no warning. Those
citations, and any whose text changed, still fail: move each to the code it stands for, rerun the models that cite
it, then record the new text:

    python3 docs/internals/formal/cite_check.py --remap
    python3 docs/internals/formal/cite_check.py --update COMMIT

## TLA+ models

Run one configuration from its folder. Set TLA2TOOLS to the jar's path and TLC_STATES to a folder on disk for TLC's
state files, and delete that folder after the run. Not a tmpfs /tmp: there the state queue sits in memory beside
the 3 GB heap.

    cd docs/internals/formal/tla
    java -XX:+UseParallelGC -Xmx3g -XX:MaxDirectMemorySize=640m -jar "$TLA2TOOLS" -workers 2 \
        -metadir "$TLC_STATES" -config RL_data.cfg RecordLife.tla

The binding models run the same way from `tla/binding`. Counts below are distinct states. With these flags and the
state files on disk, no run went above 3.4 GB of memory.

A run with no error finds the same count with any number of workers. A run that stops at an error does not: its count
and its trace depend on the workers. With 2 workers phantom_del's trace has 3 states, not 2. A liveness error's count
varies even with one worker, as TLC checks liveness at intervals: WL_ft_wide stopped at 9,103 states in one run and
7,345 in another. `ci-models.txt` lists the counts of one run of the whole list with two workers, as CI runs it; a table
below gives the count of one run that checked the configuration.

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
  reference still counted (`bindings/cpython/src/py_handle.c:648`), so a force drain that skips nodes leaks the
  nodes, not the payloads.
- `Outcome.tla`: what a write tells its caller, the error it raises and its `extend()` note, as a loader that follows
  the docs reads them. Invariants LoaderExact, NoForeignNote and HeldUnchanged; its own section follows the table.
- `FlushPublish.tla`: the flush_mu hand-off between `tl_flush`, the worker's flushes and the compaction publish.
  Invariants TypeOK, HandOff and WaitGivesUp; liveness FFinishes and WaitEnds.
- `WriterLock.tla`: the writer's lock waits, `core_lock`'s free-threaded retry loop and the op token, beside a long
  call, a reader, the GIL, stop-the-world and finalization. Invariants WaitsOnlyForWork and GcTraverseConsistent;
  liveness WriterFinishes. Its own section follows the outcome model's.
- `Backpressure.tla`: a write's wait for room in the sealed queue, the busy policies and the busy flush, the worker
  and its stop and start, on a tick clock. Invariants RowsAsDocs, BusyAsDocs and WaitEndsByRelief; liveness
  WriterCallEnds and WriterGetsRoom. Its own section follows WriterLock's.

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
| `FP_bug_dec_spur.cfg` | the same, with spurious wakeups, WaitEnds alone | WaitEnds fails: `tl_flush` waits forever, 23-state trace, 718 states; FFinishes alone fails too, 30-state trace |
| `FP_bug_if.cfg` | the hand-off waits with `if`, not `while` | HandOff fails, 12-state trace, 146 states |
| `FP_bug_raise.cfg` | the publish raises publish_waiting only once it holds flush_mu, as in 1.4.0 | HandOff fails, 8-state trace, 50 states |

### The outcome channel: `tla/binding/Outcome.tla`

What a write tells its caller at 2e4d8dd, with FO-2's change: whether it returned, the exception it raised, that
exception's type and `extend()` note, and whether it changed an error other code holds. RecordLife checks what the
engine stores; this model checks what the caller is told about it. Each operator names the lines of
`bindings/cpython/src/py_timelog.c`, `python/timelog/__init__.py` or `python/timelog/_api.py` it stands for at 2e4d8dd.

- Calls: `append`, `bulk_append`, `delete_range` and `delete_before` in C, the facade's deletes, and `extend()` by its
  three paths: a stream that stores chunks of 1,024 rows, a sized input checked whole before a row is stored, and the
  close path under `insert_on_error=True`. A call is one step.
- What the code a call runs raises, after `demo/ci/durability.py`'s `KINDS`: another write's `TimelogBusyError`, alone
  or in a group; another `extend()`'s note, alone or on a group member; errors other code holds, such as a failed
  `Future`'s, a copy a cache returns, CPython's shared `MemoryError` and a kept stop; errors that refuse a note or
  whose notes are not read; a task wrapper whose `__notes__` runs code. A nested write is the error it lets out.
- Failures, up to `MaxFaults` per call, at any line that can fail: an allocation, which raises a fresh `MemoryError`
  or CPython's shared one; CPython's own unwinding, which puts a `MemoryError` or `SystemError` in an error's place; the
  stack's end, which raises `RecursionError`, refuses the walk's recursion guard, or on 3.14t makes a unique error read
  as shared; a signal, whose handler raises `KeyboardInterrupt` or another error, at the binding's checks and in the
  facade's frames. Hook code is part of an error's class: its copy, its `__setattr__`, its `__notes__`.
- The loader acts as `docs/errors-and-retry-semantics.md` says, on what a program sees: the call, the error's class
  and its notes, never which failure struck. It may read a result after its later calls. A return, or a
  `TimelogBusyError` or a group that holds one, means every row is stored; an `extend()` note means its N; no note
  means nothing, unless the docs' observable rule sends it to count the window, which gives the true count: after a
  `MemoryError`, `SystemError`, `RecursionError`, `KeyboardInterrupt` or a signal handler's own exception from any
  write, and after any other error of `extend()`. A handler's own exception has a class of its own in the model, as
  a program knows the exceptions its handlers raise. The writes run under `busy_policy="raise"`: another policy only
  drops a write's own `TimelogBusyError`, so its outcomes are among these, and the rule names no policy.

Invariants, in every state:

- LoaderExact: the loader's count of each call's rows equals the rows stored, so none is lost and none stored twice.
- NoForeignNote: no raised error, nor a member of it, carries another call's `extend()` note.
- HeldUnchanged: no write changes the notes, cause or context of an error other code holds.

Each clause of that rule is a constant, so a run shows which ones the tip needs. The clauses split the errors by
class, so an outcome needs exactly one. `RelaxEdge`: a `MemoryError` or `SystemError` from any write does not prove
that nothing was stored, the docs' memory-exhaustion bullets. Until COORD-31 the docs named only a write under
`busy_policy="raise"` or one a Ctrl-C interrupted, so a write under another policy whose signal handler's exception
CPython replaced read as storing nothing; no program can see that replacement. `RelaxStack`: nor does a
`RecursionError`, the stack's-end bullet. `RelaxSig`: a `KeyboardInterrupt`, or a signal handler's own exception, can
follow a stored write, the Ctrl-C bullet. `RelaxD6`: any other `extend()` error without its note does not prove it
either, as a note can be missing near memory exhaustion or the stack's end, which the stack's-end bullet says too.
`HandlerBusy` lets a signal handler raise another write's `TimelogBusyError`; the docs rule it out, so the tip's
configurations leave it off, and `OCp_*` below show the loss when one does. `Variant` plants one historical bug, its
fix's diff reverted at the tip; the module's header lists each one's commit.

    cd docs/internals/formal/tla/binding
    java -XX:+UseParallelGC -Xmx3g -XX:MaxDirectMemorySize=640m -jar "$TLA2TOOLS" -workers 1 \
        -metadir "$TLC_STATES" -config OC_tip_f4.cfg Outcome.tla

A call is one step, and so is the loader's reading of one result. A `VIEW` leaves the call's log of steps, `last`, out
of the fingerprint; a trace prints it. At the tip no write changes a held error, which HeldUnchanged checks, so every
call starts from the same pool: one call with more failures stands for a run of calls, and the two-call runs confirm
it. One worker gives the shortest traces.

| Configuration | What it runs | Result |
|---|---|---|
| `OC_tip_f1.cfg` | 1 call, 1 failure, every call kind and input shape, GIL build | no error, 243 states, depth 3 |
| `OC_tip_f4.cfg` | 1 call, 4 failures | no error, 261 states, depth 3 |
| `OC_ft314_f4.cfg` | 1 call, 4 failures, 3.14t: a unique object can read as shared at the stack's end | no error, 261 states, depth 3 |
| `OC_ft313_f4.cfg` | 1 call, 4 failures, 3.13t: every object reads as shared | no error, 209 states, depth 3 |
| `OC_tip_c2_f1.cfg` | 2 calls, 1 failure each | no error, 58,807 states, depth 5 |
| `OC_cov_f2.cfg` | 1 call, 2 failures, HandlerBusy on, no VIEW and no invariant: the coverage dump | no error, 141,223 states |
| `OCr_noD6.cfg` | RelaxD6 off, 2 failures | LoaderExact fails, 3-state trace, 256 states: `extend()` of a source that fails after one chunk; the keep list's allocation fails, so the input's error comes with no note |
| `OCr_noSig.cfg` | RelaxSig off, 2 failures | LoaderExact fails, 3-state trace, 256 states: an `append` is stored, then a Ctrl-C's `KeyboardInterrupt` comes with no note |
| `OCr_noEdgeStack.cfg` | RelaxEdge and RelaxStack off, 2 failures | LoaderExact fails, 3-state trace, 256 states: CPython replaces an `append`'s own `TimelogBusyError` with a `MemoryError` as it unwinds |
| `OCr_noEdge_f4.cfg` | RelaxEdge off alone, 4 failures: the memory-exhaustion bullets | LoaderExact fails at depth 3, 263 states; TLC prints only the trace's first state |
| `OCr_noStack_f4.cfg` | RelaxStack off alone, 4 failures: the stack's-end bullet | LoaderExact fails at depth 3, 261 states; TLC prints only the trace's first state |
| `OCr_noStack_ft314_close.cfg` | RelaxStack off, 3.14t, the close path of a source that fails, 4 failures | LoaderExact fails, 3-state trace, 42 states: the facade's `_renote` call meets the stack's end; `RecursionError`, no note, a chunk stored |
| `OCr_noStack_ft313_close_f1.cfg` | RelaxStack off, 3.13t, the same close path, 1 failure | LoaderExact fails, 3-state trace, 34 states: the same |
| `OCr_noStack_ft313_noclose_f3.cfg` | RelaxStack off, 3.13t, every call kind but the close path, 3 failures | LoaderExact fails, 3-state trace, 166 states: the stream's `MemoryError` build meets the stack's end, and its `RecursionError` comes with no note |
| `OCr_noStack_ft314_noclose_f4.cfg` | RelaxStack off, 3.14t, every call kind but the close path, 4 failures | LoaderExact fails, 3-state trace, 199 states: the same, as the note's write fails |
| `OCp_handlerBusy.cfg` | HandlerBusy on: a signal handler lets out another write's TimelogBusyError, which the docs forbid | LoaderExact fails, 3-state trace, 255 states |
| `OCp_handlerBusy_ext.cfg` | the same, extend() only | LoaderExact fails, 3-state trace, 173 states |
| `OCv_F264.cfg` | F-264, 7b5f9a7 reverted: a plain MemoryError takes the note in place | NoForeignNote fails, 2-state trace, 165 states |
| `OCv_F265.cfg` | F-265, 6871d00: another write's TimelogBusyError passes as is | LoaderExact fails, 3-state trace, 17,219 states |
| `OCv_F266.cfg` | F-266, af02119: another extend()'s note stays | NoForeignNote fails, 2-state trace, 123 states |
| `OCv_F269.cfg` | F-269, 726be6b: the close path raises its error as it is | NoForeignNote fails, 2-state trace, 119 states |
| `OCv_F270.cfg` | F-270, 0ac570e: an error other code holds changes in place | HeldUnchanged fails, 2-state trace, 117 states |
| `OCv_F271.cfg` | F-271, 2faae34: the close path does not test for another call's outcome | NoForeignNote fails, 2-state trace, 143 states |
| `OCv_F272.cfg` | F-272, 2faae34: tl_py_noted does not read the notes back | NoForeignNote fails, 2-state trace, 123 states |
| `OCv_F273.cfg` | F-273, 2faae34: copy.copy's result need not be held only here | HeldUnchanged fails, 2-state trace, 193 states |
| `OCv_F275.cfg` | F-275, 2b25039: a held stop raised in the copy gets no copy and no TimelogError | NoForeignNote fails, 2-state trace, 193 states |
| `OCv_F276.cfg` | F-276, e98fae6: the walk does not test members for a busy error | LoaderExact fails, 3-state trace, 18,763 states |
| `OCv_F281.cfg` | F-281, 586191b: the walk does not test members' notes | NoForeignNote fails, 2-state trace, 137 states |
| `OCv_F283.cfg` | F-283, 790a94e: the facade's deletes only test for a busy error | NoForeignNote fails, 2-state trace, 119 states |
| `OCv_F287.cfg` | F-287, 823941c: with neither a copy nor TimelogError, the error as it is | NoForeignNote fails, 2-state trace, 221 states |
| `OCv_F288.cfg` | F-288, 2ee2073: notes read through the class's code, a failed read as none | NoForeignNote fails, 2-state trace, 109 states |
| `OCv_F294.cfg` | F-294, 2eea305: the same, a read failed by RecursionError or MemoryError as unknown | NoForeignNote fails, 2-state trace, 223 states |
| `OCv_VFDURO4.cfg` | VF-DUR-O-4, verify-dur-p's patch: 823941c's last fallback | NoForeignNote fails, 2-state trace, 221 states |
| `OCv_F264_shared.cfg` | F-264's loss: CPython's shared MemoryError keeps one call's note for the next, no failure | LoaderExact fails, 4-state trace, 28 states |
| `OCv_F270_future.cfg` | F-270's loss: a Future's error keeps a call's note for a later reader | LoaderExact fails, 4-state trace, 62 states |
| `OCv_F273_cached.cfg` | F-273's loss: a cached copy keeps a call's note | LoaderExact fails, 4-state trace, 39 states |
| `OCv_F269_skip.cfg` | F-269's loss: the skip warning replaces the noted error; RelaxD6 off, as no failure strikes in this run, so a missing note means nothing was stored. With the clause on, LoaderExact holds here, as the loader counts the window, though the note the docs promise on that warning is gone | LoaderExact fails, 3-state trace, 6 states |
| `OCv_F271_busy.cfg` | F-271's loss: a warning hook's busy error passes as the call's own on the close path | LoaderExact fails, 3-state trace, 10 states |
| `OCv_F288_proxy.cfg` | F-288's loss: a proxy's notes read through its code | LoaderExact fails, 3-state trace, 56 states |
| `OCv_F294_proxy.cfg` | F-294's loss, the same proxy | LoaderExact fails, 3-state trace, 60 states |
| `OCv_F287_fetch.cfg` | F-287's loss: an error copy.copy cannot rebuild, held with a foreign note | LoaderExact fails, 3-state trace, 50 states |
| `OCv_VFDURO4_copy.cfg` | VF-DUR-O-4's loss: what the copy raised takes the note | LoaderExact fails, 3-state trace, 59 states |

Every `OCr_` configuration fails, so the tip needs each clause of the rule, and on 3.13t and 3.14t the
`RecursionError` clause on the close path and off it.

What this model leaves out:

- The engine: a call stores its chunks or not, as RecordLife checks. An input holds at most 3 chunks of 1,024 rows.
- Threads: one loader writes the log, in order, so the window it counts holds only its own rows. The docs ask a loader
  to hold its writes' lock from one count to the next.
- CPython's internals beyond the failures above, such as an error lost while a generator's frame unwinds, which would
  end an input as if it had run out. The sweep below never saw one.
- CPython notes its own shared `MemoryError` when it fails to build an exception, "Normalization failed: ..."; the
  model keeps that error without notes. Such a note is never an `extend()` note.
- The walk's depth and visit bounds in `tl_py_foreign`: groups here are at most two deep.
- The warnings machinery: a warning raised as an error is an input shape.
- Reads, the exports and the iterators.

The model was checked against a real build of 2e4d8dd, with `-DTL_PY_MODULE_TEST_HOOKS`, on 3.13 and 3.14t. A sweep
ran 13 of the input shapes through `extend()` and `append()`, each with one allocation failing at the k-th allocation
after the input's raise, k from 0 to 299, with CPython's `MemoryError` free list as it was and emptied: 7,826 calls
per call and build. Every outcome is one the model allows for that shape and that failure, and none broke
NoForeignNote or HeldUnchanged. The sweep's loader skipped every outcome without a note, so where a note went missing
it did not judge LoaderExact; the model does.

### Liveness names the waiting party

October's model of the GIL build checked that an unrelated thread kept running, and it passed the F-001 fix that
later starved writers. Each liveness property here names the party that waits. WriterFinishes, WriterCallEnds and
WriterGetsRoom name the writer. FlushPublish's FFinishes and WaitEnds name the thread in `tl_flush`: the writer's own
`flush()` or its busy flush. DrainGate's Released names the payload whose release it claims. Lifecycle's MainEnds
names the main thread, the closer or the exiting interpreter, and CloseFinishes the engine whose close was asked for.

### The writer's lock waits: `tla/binding/WriterLock.tla`

The lock waits of a writer W in the binding at 6ce7dbb, after October's M1. On free-threaded builds `core_lock` is
taken by F-001's retry loop: try, else wait detached until the lock is free, re-attach and try again. A long call
holds the op token: `flush`, `compact`, `maint_step`, `stop_maintenance`, a backpressure wait or a busy flush. Beside
W run L, which makes long calls, and R, which reads. The runtime is in the model: the GIL on GIL builds, collections
that stop the world on free-threaded builds, `tp_traverse` read without a lock, and interpreter finalization, which
freezes a daemon thread when it next attaches. Each engine call is one step.

- WriterFinishes, liveness: a call of W's that starts ends.
- WaitsOnlyForWork: W never waits for a lock whose owner is itself waiting to attach, for the GIL, for a stop's end or
  after finalization froze it.
- GcTraverseConsistent: `tp_traverse` reports the log's payload edges the same way in both passes of one collection.

W's lock waits, its attaches and a stop's suspensions are strongly fair; the other steps of a call are weakly fair.
Starting a call, releasing a snapshot, a collection and finalization have no fairness: the program chooses them.

| Configuration | What it runs | Result |
|---|---|---|
| `WL_gil.cfg` | GIL build; L and R call without bound; finalization | no error, 342 states, depth 30 |
| `WL_ft.cfg` | free-threaded; one long call, one read, one collection; finalization | no error, 19,805 states, depth 39 |
| `WL_ft_wide.cfg` | `WL_ft.cfg` without InstantAtomic | WriterFinishes fails, 20-state lasso, 9,103 states |
| `WL_ft_unbounded.cfg` | free-threaded; R reads without bound | WriterFinishes fails, 15-state lasso, 103 states |

The two failures are the retry loop's limits. InstantAtomic says a try never lands inside another waiter's
back-to-back acquire and release; without it two waiters can trade the lock without end. A reader without bound can
take the lock in every gap between W's wait and W's next try. No queue orders the waiters, so only the scheduler ends
either run. No real build was run to show either one.

Each `WLv_<variant>.cfg` plants one ledger bug from its fix's diff; the module's header names each one.

| Configuration | Planted bug | Result |
|---|---|---|
| `WLv_fourline.cfg` | V-FIX-2: the 4-line change, the free-threaded waits on GIL builds too | WriterFinishes fails, 33-state lasso, 74 states |
| `WLv_aswritten_fin.cfg` | FIXSTACK-1: F-001's first fix re-attaches owning `core_lock`; finalization freezes it | WriterFinishes fails, 17-state lasso, 2,486 states |
| `WLv_aswritten_v140.cfg` | FIXSTACK-2: the same fix beside 1.4.0's long calls on a GIL build, a convoy | WaitsOnlyForWork fails, 15-state trace, 115 states |
| `WLv_opafter.cfg` | CP4-C-2: the op token given back after re-attaching | WriterFinishes fails, 17-state lasso, 33 states |
| `WLv_attachedwait_park.cfg` | F-001 as in 1.4.0: `core_lock` waited for attached, and `pin_lock` parks | WriterFinishes fails, 23-state lasso, 9,632 states |
| `WLv_park_fin.cfg` | F-167 and V-FIX-1: `pin_lock` parks under `core_lock`; finalization freezes its owner | WriterFinishes fails, 21-state lasso, 4,805 states |
| `WLv_trylocktrav.cfg` | F-001's traverse half: `tp_traverse` try-locks `core_lock` | GcTraverseConsistent fails, 16-state trace, 2,801 states |
| `WLv_attachedwait.cfg` | F-001's lock half alone | no error, 5,975 states: since F-167, `pin_lock` never parks, so either half alone breaks the cycle, as CP3-A-1 found |
| `WLv_v140.cfg` | F-002 alone: a long call holds `core_lock` detached, GIL build | no error, 132 states: W's own wait is the same; F-002's harm is the other threads' freeze |

What WriterLock leaves out: the engine, payloads and the drain's work beyond its `pin_lock` hold, close and reopen,
and time. F-003's harm, a wait that held the GIL and `core_lock`, fell on other threads; the writer waits the same.

### The write's backpressure wait: `tla/binding/Backpressure.tla`

A write's wait for room in the sealed queue at 6ce7dbb, after October's M6. The binding opens the engine with
`sealed_wait_ms` 0, so a write whose seal finds the queue full returns TL_EBUSY at once. The binding then waits in
`tl_wait_backpressure` up to the configured `sealed_wait_ms`, under the op token and detached, and applies its busy
policy: raise, silent, or flush by a busy flush, `tl_flush`. A call is an `append` or an `extend()` of 2 chunks. The
worker flushes and compacts with its backoff, wakes on a request or on its timer, and can be stopped and started; a
stop ends a wait at once. A flush or a compaction may fail for a while, an insert may be busy on its own, and Ctrl-C
may come during a wait or a busy flush. Time is a tick clock that moves only when every thread waits.

- RowsAsDocs: a finished call reports its rows as `docs/errors-and-retry-semantics.md` reads it. A return or a
  `TimelogBusyError` means every row is stored, so a busy path that writes a chunk again fails it, `BPv_retry.cfg`.
  A row the flush itself loses is RecordLife's to catch, with LiveExact: here a chunk counts as stored when its
  insert returns.
- BusyAsDocs: under `busy_policy="raise"` a call raises `TimelogBusyError` exactly when one of its chunks was busy.
- WaitEndsByRelief: a wait ends with room, with a stop at once, or at its deadline only when a flush failed during it
  or just before it.
- WriterCallEnds, liveness: a call ends.
- WriterGetsRoom, liveness: a writer that waits again and again gets room at one of its waits, once the worker runs
  for good and the worker's own transient flush failures have stopped. A busy flush that keeps failing is not
  excused, and needs no excuse: each flush that fails in it asks the worker to flush, `BPi_fw1_live.cfg`.

The writer's steps are strongly fair, so a stop that comes and goes still ends its wait. The worker's steps are weakly
fair. Time is strongly fair, so calls without end do not stop the clock. FlushHeals says a flush retried without end
succeeds in the end. Calls, signals, stops and starts have no fairness: the program chooses them. Every configuration
has a queue of one memrun, waits and wake-ups of 2 ticks and backoffs of 2.

| Configuration | What it runs | Result |
|---|---|---|
| `BP_raise.cfg` | raise; 3 calls; stops, failing flushes and compactions, busy inserts, Ctrl-C | no error, 144,614 states, depth 47 |
| `BP_silent.cfg` | the same under silent | no error, 143,571 states, depth 50 |
| `BP_flush.cfg` | the same under flush | no error, 184,966 states, depth 50 |
| `BP_live.cfg` | flush; calls without bound; flushes fail for a while | no error, 60,858 states, depth 53 |
| `BP_live_persist.cfg` | raise; calls without bound; flushes may fail for good | no error, 14,584 states, depth 47 |
| `BPi_fw1.cfg` | `BP_flush.cfg` with a busy flush that may fail: FW-1 | no error, 278,244 states, depth 51 |
| `BPi_fw1_live.cfg` | `BP_live.cfg` with a busy flush that may fail for good, WriterGetsRoom alone: FW-1 | no error, 91,847 states, depth 52 |

Each `BPv_<variant>.cfg` plants one ledger bug from its fix's diff; the module's header names each one.

| Configuration | Planted bug | Result |
|---|---|---|
| `BPv_cp2aa4.cfg` | CP2A-A-4: a stop neither signals the wait nor ends its loop | WaitEndsByRelief fails, 13-state trace, 5,279 states |
| `BPv_f031cp2aa4.cfg` | F-031 as found: 1.4.0's wait, with no worker and no stop check | WaitEndsByRelief fails, 13-state trace, 5,039 states |
| `BPv_f196.cfg` | F-196: a restart leaves queued memruns to the timed wake-up | WaitEndsByRelief fails, 19-state trace, 26,744 states |
| `BPv_f198.cfg` | F-198: a failed compaction sleeps the worker | WaitEndsByRelief fails, 21-state trace, 26,908 states |
| `BPv_f022.cfg` | F-022: a failed delete leaves a memrun whose flush fails for good | WriterGetsRoom fails, 27-state lasso, 78,422 states |
| `BPv_f209.cfg` | F-209: a write whose own insert was busy waits for nothing and reports success | BusyAsDocs fails, 6-state trace, 183 states |
| `BPv_cpv41.cfg` | CP4-V-1: after a relieved wait the insert's busy is dropped | BusyAsDocs fails, 12-state trace, 3,817 states |
| `BPv_cp4b3.cfg` | CP4-B-3's mutant: a timed-out wait reports success | BusyAsDocs fails, 16-state trace, 12,838 states |
| `BPv_f091.cfg` | F-091: a busy chunk under raise ends `extend()` with the message that every row is stored | RowsAsDocs fails, 5-state trace, 111 states |
| `BPv_retry.cfg` | a plant: the busy path writes the chunk again after the busy flush | RowsAsDocs fails, 9-state trace, 786 states |
| `BPv_f036.cfg` | F-036: on Windows `sealed_wait_ms` = UINT32_MAX waits without end | WriterCallEnds fails, 17-state lasso, 14,018 states |
| `BPv_fw1.cfg` | FW-1 on `BPi_fw1.cfg`: a failed busy flush asks the worker for nothing | WaitEndsByRelief fails, 14-state trace, 7,221 states |
| `BPv_fw1_live.cfg` | FW-1 on `BPi_fw1_live.cfg` | WriterGetsRoom fails, 68-state lasso, 208,121 states |
| `BPv_f031.cfg` | F-031's own diff alone | no error, 137,978 states: the stop check in the wait's loop, CP2A-A-4's fix, ends the same wait at once |

FW-1, fixed: at 0deec50 a `tl_flush` that failed after its own seal asked the worker for nothing, so its memrun
waited for the worker's timed wake-up. With `sealed_max_runs=1` the next sealing write found the queue full and its
wait timed out with TL_EBUSY, every row stored. Now a memrun's flush that fails in `tl_flush` asks the worker to
flush once `flush_mu` is released (`core/src/tl_timelog.c:1187-1196`). The core test
`f196_failed_flush_asks_the_worker` replays FW-1 with one allocation of `tl_flush` failing: at 0deec50 the wait
returns TL_EBUSY, with the fix TL_OK, and the log holds every row. The tip's configurations keep the busy flush from
failing, BFlushFails, so `BPi_fw1.cfg` and `BPi_fw1_live.cfg` let it fail and pass; `BPv_fw1.cfg` and
`BPv_fw1_live.cfg` plant FW-1 back and fail.

What Backpressure leaves out: rows, the engine's flush and seal, which RecordLife checks, the locks, which WriterLock
checks, and the length of a flush or a compaction, each of which takes no time. F-028's spin and F-199's header text
cost the worker, not the writer's wait. The engine's own in-call wait, `sealed_wait_ms` above 0 for C callers, is not
modelled.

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
| The flush's clip of its deletes to the memrun (`core/src/tl_timelog.c:1023-1037`) | the same run | | DC-X: the clip ends at the memrun's last record, not past it | fails: a read yields a deleted record, 3 operations |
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

Beyond the bounds and the chain's gaps at the top, and each section's own list:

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
- The payload models cover the payload drain and its gate. `Outcome.tla` covers what a write tells its caller and
  `Lifecycle.tla` the log's close, reopen and exit, each with its own list of what it leaves out. What an iterator or
  an export hands a program is outside these models.

## The lifecycle: `tla/binding/Lifecycle.tla`

A log's lifecycle in the binding and what can run beside it, in PlusCal, at 6ce7dbb. The translation sits under
the PlusCal; `pcal.trans` regenerates it. Each label's comment names the lines of `bindings/cpython/src/`,
`core/src/tl_timelog.c` or `python/timelog/__init__.py` it stands for.

- The log: `close()`, `reopen()` and `configure()`, `with` and its exit, the finalizer and dealloc of a log dropped
  open, its `tp_clear` when a cycle through a payload is collected, interpreter exit with daemon threads inside a call,
  a subinterpreter's end and `fork()`.
- Beside it: readers released by `close()`, by exhaustion or by their dealloc; page spans release in the iterator's
  order through the owner hook (`core/src/query/tl_pagespan_iter.c:134-156`). Writes, deletes, `flush()`,
  `stop_maintenance()`, `start_maintenance()`, a getter that takes a context reference, payload drains, the retired
  stack and the worker's drops.
- Threads as on free-threaded 3.14t: each Python thread runs a script and is attached, detached, frozen or gone. A
  stop-the-world waits for attached threads. A daemon that reaches a safe point or re-attaches after exit began hangs
  for ever. `core_lock` is a try-lock with a detached wait, a long call holds the op token, and `pin_lock` is the
  tip's attached spin.

Invariants:

- NoUAF: no call runs on an engine or a handle context after it is freed.
- NoCrash: no abort, no call on an open log whose handle context is NULL, no failed assertion of a debug CPython.
- PayloadSafe: no payload is released while a live reader's snapshot can still yield its row.
- RowsReadable: a stored row stays readable until the close or exit that ends its engine, and a live reader's
  engine stays open.
- NoOverRelease and ReleaseExact: the log gives back each payload reference it took and never one more, and a
  context torn down on its own interpreter has none left.
- EndClean: once every script has dropped its references, every payload, engine and context is released.

Liveness holds for the waiting party only. MainEnds: the main thread, the closer or the exiting interpreter,
finishes its script. CloseFinishes: an engine whose close was asked for closes once the readers it waits for are
released. Every `LC_` configuration checks all of them, but `LC_fork.cfg` leaves out CloseFinishes: there the
child's close leaves the engine to the child's exit. A configuration that must fail a liveness property checks that
property alone, as TLC does not name the one that failed.

Run it as the other binding models, from `tla/binding`:

    java -XX:+UseParallelGC -Xmx3g -XX:MaxDirectMemorySize=640m -jar "$TLA2TOOLS" -workers 2 \
        -metadir "$TLC_STATES" -config LC_close.cfg Lifecycle.tla

`LC_` configurations check the tip. Each `LCv_` configuration plants one
historical bug by reverting its fix in the model, and must fail. Each `LCp_` configuration plants a bug no release
had, through the same constant Variant, to show that PayloadSafe, RowsReadable or MainEnds can fail; `LCv_F098.cfg`
shows it for CloseFinishes. Each `LCw_` configuration checks the negation of a
witness for its scenario and must fail too, which shows the scenario reaches the path it is there for, such as a
refused `close()` or a daemon frozen inside a drain. A failing run's state count can differ between runs with two
workers; a passing run's does not.

| Configuration | What it runs | Result |
|---|---|---|
| `LC_close.cfg` | `close()` called again while it refuses, against a reader's release in another thread; a delete | no error, 13,727 states, depth 150 |
| `LC_with.cfg` | a `with` body that raised while another thread's reader is open | no error, 3,956 states, depth 99 |
| `LC_kept_close.cfg` | `close()` of a log its finalizer closed with a reader open, then resurrected; a getter beside it | no error, 1,252 states, depth 86 |
| `LC_kept_reopen.cfg` | `reopen()` of that log beside a getter | no error, 1,524 states, depth 140 |
| `LC_finreader.cfg` | `reopen()` and `close()` while the finalizer's reader, in another thread, still owns the engine | no error, 2,232 states, depth 177 |
| `LC_reopen.cfg` | two threads reopen a closed log; a write | no error, 1,460 states, depth 136 |
| `LC_faults.cfg` | a write whose live-table growth fails, then `close()` | no error, 177 states, depth 95 |
| `LC_writers.cfg` | a delete and `flush()` in one thread and a write in another, beyond the one-writer contract | no error, 4,983 states, depth 161 |
| `LC_exit.cfg` | interpreter exit while a daemon thread reads; the main thread's globals hold a reader | no error, 3,538 states, depth 167 |
| `LC_exit3.cfg` | the same with two daemon readers | no error, 73,975 states, depth 158 |
| `LC_exitdel.cfg` | interpreter exit while a daemon drains a payload whose release runs Python | no error, 3,613 states, depth 168 |
| `LC_sub.cfg` | a subinterpreter ends holding a reader; its other thread was joined | no error, 1,780 states, depth 170 |
| `LC_gcr.cfg` | a cycle from a payload through a reader to the log, collected | no error, 201 states, depth 136 |
| `LC_gcr_list.cfg` | the same, the payload a list with `tp_clear` | no error, 322 states, depth 136 |
| `LC_gcres.cfg` | the same, a finalizer resurrects the log, which is closed, reopened and left at exit | no error, 402 states, depth 169 |
| `LC_gcl.cfg` | a cycle from a payload to an open log of a subclass with `__del__`, collected | no error, 107 states, depth 107 |
| `LC_drop.cfg` | a log dropped open, on a debug CPython 3.14 | no error, 66 states, depth 66 |
| `LC_fork.cfg` | `fork()`, then `close()` in the child | no error, 60 states, depth 60 |
| `LC_broad.cfg` | a write, delete, `flush()` or `stop_maintenance()`; `close()` or a `with` exit; `reopen()`, `start_maintenance()` or a getter; against a thread that reads, gets and releases two readers | no error, 527,138 states, depth 255 |
| `LCv_F001.cfg` | F-001, a5e2349 and e29513c: `core_lock` waited for attached, with 1.4.0's `pin_lock`, which parks detached; in `LC_exit3` | deadlock, 51-state trace, 31,478 states: a daemon holding `core_lock` is handed `pin_lock` and cannot re-attach |
| `LCv_F001alone.cfg` | the attached wait alone, `pin_lock` as at the tip: a control; in `LC_exit3` | no error, 64,951 states, depth 158: F-167's spinlock alone also rules out F-001's deadlock |
| `LCv_F005.cfg` | F-005, a5c32f3: reopen with no initializing flag and no lock; in `LC_reopen` | NoCrash fails, 31-state trace, 830 states: a write reaches an open log whose handle context is NULL |
| `LCv_F006.cfg` | F-006, c3cd4e4: the finalizer drops the handle context of a pinned reader; in `LC_gcr` | EndClean fails, 66-state trace, 66 states: the cycle cannot be collected, and the engine and the payload leak |
| `LCv_F008.cfg` | F-008, efbca76: the scratch array of `tl_py_live_release_all` fails to allocate; in `LC_faults` | ReleaseExact fails, 64-state trace, 182 states: every payload reference leaks |
| `LCv_F030.cfg` | F-030, 2faf66f: `tl_close` in a fork child joins the worker; in `LC_fork` | deadlock, 24-state trace, 24 states: the child waits for a thread it does not have |
| `LCv_F092.cfg` | F-092, 6845295: a write registers its payload after the unlock; in `LC_writers` | NoOverRelease fails, 125-state trace, 5,846 states: a payload released twice |
| `LCv_F093.cfg` | F-093, e925ddb: dealloc untracks before it calls the finalizer; in `LC_drop` | NoCrash fails, 11-state trace, 11 states: a debug CPython aborts |
| `LCv_F097.cfg` | F-097, 486b1c5: `tp_clear` lets go only of a closed log; in `LC_gcl` | EndClean fails, 58-state trace, 58 states: the cycle is never freed, and the engine and the payload leak |
| `LCv_F098.cfg` | F-098, 1876474: `__exit__` swallows `close()`'s error, with no fallback; in `LC_with`, CloseFinishes alone | CloseFinishes fails, 65-state trace, 2,194 states: the log stays open after its reader is released |
| `LCv_F158.cfg` | F-158, 84a53eb: a failed live-table growth stores the row untracked; in `LC_faults` | ReleaseExact fails, 64-state trace, 149 states: the reference leaks at `close()` |
| `LCv_F167.cfg` | F-167, cee07a0: `pin_lock` a PyMutex that parks detached; in `LC_exit` | deadlock, 55-state trace, 2,281 states: a daemon frozen owning `pin_lock`; the exit's teardown waits for it for ever |
| `LCv_F174.cfg` | F-174, 3ae338c: `close()` of a closed log drops the kept context without `core_lock`; in `LC_kept_close` | NoUAF fails, 38-state trace, 1,028 states: a getter takes a freed context |
| `LCv_F177.cfg` | F-177, 321f302: `close()` reads the pin count relaxed, as the reorder that allows; in `LC_close` | NoUAF fails, 49-state trace, 3,365 states: a snapshot released after its engine was freed |
| `LCp_gate.cfg` | a plant: the drain releases every node it claims, gate or no gate; in `LC_close` | PayloadSafe fails, 21-state trace, 319 states: a payload released while the other thread's reader can still yield its row |
| `LCp_defer.cfg` | a plant: a close with live readers frees the engine at once; in `LC_with` | RowsReadable fails, 28-state trace, 398 states: the `with` exit's fallback close frees the engine under the other thread's reader |
| `LCp_spin.cfg` | a plant: `close()` refuses with no reader left too, and returns 1; in `LC_close`, MainEnds alone | MainEnds fails, 101-state lasso, 6,443 states: the main thread calls `close()` again for ever |
| `LCw_*.cfg` | the 19 witnesses, one per scenario | each fails, within 23 to 9,407 states |

What it leaves out:

- Its bounds: one or two rows and payload objects, up to four readers, three Python threads, two or three engines
  and one cycle object. Each configuration names its own.
- The drain's gate: a retired payload waits while a live reader's snapshot holds its row. DrainGate, Drain2 and
  Drain3 check the gate, limited drains and the pending and ready lists against the code.
- Weak memory: TLC runs each step whole and in one order. F-177's relaxed load is planted as the reorder it allows. A
  TSan run of the free-threaded build checks the code's memory orders.
- GIL builds. They have no stop-the-world: a thread that waits for `core_lock` keeps the GIL, and every holder lets
  `core_lock` go before it takes the GIL back.
- The collector's own stop-the-world. The exit's is modelled, and F-001's plant deadlocks there.
- `live_lock` contention, the backpressure wait and the engine's internals: each engine call is one step.
- CPython's import lock, signals and the stack's end. `Outcome.tla` covers what a write tells its caller there.
- Allocation failures other than the live table's growth and the scratch array of 1.4.0's
  `tl_py_live_release_all`.
- Exports: a page span's memoryview and the `BufferError` of closing it.
- A payload's `__del__` that calls the log, other than the cycle payload's release. Drain3 covers a reader that exits
  inside a drain.
- Daemon threads of a subinterpreter: isolated subinterpreters refuse them.
- When `Py_IsInitialized()` turns false at exit. CPython clears it while the world is stopped, the model as the world
  restarts. Either way a release after it skips the drain and leaves the payloads to the process's end.
