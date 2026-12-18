# Operations and Troubleshooting

## Lifecycle Safety

`Contract`
- `close()` is not a synchronization barrier for in-flight API calls; caller must ensure exclusive access for close.
- A `close()` that returns has discarded ALL data (the engine is in-memory; `reopen()`
  starts empty). A `close()` that raises, with a reader alive, leaves the log
  open with its data. `flush()` is about visibility while the instance is OPEN:
  it materializes pending writes into immutable segments so `views()` /
  zero-copy readers can see them — it does not make anything survive close.
- Explicit `close()` can raise while active iterators, `PageSpan` instances, memoryview exports, or other snapshot pins are still alive. Release readers and buffer exports before closing.
- Scope-style usage (`log = Timelog()`) is supported. If the object is collected without explicit close, finalization auto-closes as a best-effort cleanup path.

## Maintenance Modes

- Background mode: worker auto-starts at open.
- Each background instance owns one OS thread, which wakes every
  `maintenance_wakeup_ms` (default 100 ms, 10 times per second) even when the
  log is idle; 2,000 idle logs measured 21 % of one core (v1.5.0, CPython 3.13,
  a 2 GHz cap). For many logs use
  `maintenance="disabled"` with periodic `flush()` / `maint_step()`, or a
  larger `maintenance_wakeup_ms`. When the OS refuses the thread (a process or
  container thread limit), opening a background log, `start_maintenance()` or
  `with log:` raises `TimelogError` ("could not start the background
  maintenance thread ..."); C callers get `TL_EINTERNAL` and a `TL_LOG_ERROR`
  line on `log_fn`.
- Disabled mode: use `flush()` and `maint_step()` manually. `maint_step()`
  raises when its step fails (the data stays in place); `MemoryError` is
  transient, so call it again.
- A worker whose flush or compaction keeps failing retries with backoff (at
  most about 10 attempts per second), logs one `TL_LOG_WARN` per failure streak
  on `log_fn` (C) and counts the failures in
  `stats()["operational"]["maintenance_failures"]`. Alert on that counter
  growing. While a flush keeps failing the sealed queue fills and writes report
  busy; a failing compaction does not hold flushes back. An explicit
  `compact()` whose step fails with anything but busy or out-of-memory is
  counted once and dropped.
- `stop_maintenance()` and `close()` wait for the maintenance step in flight,
  not for the sealed queue. After `stop_maintenance()`, sealed data the worker
  did not flush stays readable, and `flush()` or the next
  `start_maintenance()` flushes it; a `compact()` the stop interrupted runs
  after that start. Only `stop_maintenance()` leaves it readable: `close()`
  discards it with every other record, and a `flush()` or
  `start_maintenance()` after `close()` raises `TimelogError` ("Timelog is
  closed"). In the C API,
  `tl_maint_stop()` ends a write's backpressure wait at once: the write
  reports busy, or, when a flush already in flight freed a slot, seals and
  returns as a relieved write does; it is stored either way. A
  `tl_maint_start()` that follows before the write wakes lets the wait go on.
  In Python, `stop_maintenance()` and `close()` called from another thread
  first wait for a write's backpressure wait to end, up to `sealed_wait_ms`,
  as for any long call (see `docs/python-api.md`, Threads).
- After `stop_maintenance()` nothing flushes in the background: a write that
  finds the sealed queue full reports busy at once (the write is stored) instead
  of waiting `sealed_wait_ms`. Call `flush()` or `start_maintenance()`.

## Snapshot and Iterator Hygiene

- Acquire snapshot/iterator for read isolation.
- Destroy iterators before releasing their snapshot.
- An open reader (an iterator, a `PageSpan` or a memoryview of one; in C, a
  snapshot) keeps alive what it can read: its segments, the sealed
  memtables, and the active memtable as it was: its in-order buffer and
  pending deletes at their buffers' capacity, its sorted out-of-order runs,
  and the reader's own copy of its out-of-order buffer. The in-order buffer is
  the large one: up to 1.5x `memtable_max_bytes` per reader at power-of-two
  sizes, every preset's among them, while seals succeed (1.5 MiB by default,
  24 MiB under `Timelog.for_bulk_ingest()`). At those sizes a batch write,
  `bulk_append()` or `extend()`, smaller than `memtable_max_bytes` can take it
  to 3x; at other sizes, or with a larger batch or a memtable that cannot
  seal, it can go further. Readers opened between two growths of that buffer
  share it, so K such readers hold one buffer, not K copies. While a reader is
  open the writer copies what it shares instead of changing it: a growth
  copies the buffer, and a delete that starts before the last pending delete
  ends copies the pending deletes, 32 bytes each. Close readers you no longer
  need.
- An open reader (a snapshot, an iterator, a `views()` span) also keeps the
  storage of its snapshot: the pages that later compactions replaced. The
  pages a compaction kept are shared with the live log, so they cost nothing
  extra: a snapshot taken after the first of ten compactions of 400,000
  in-order records into one window keeps 16.04 bytes per stored record at the
  end, against 16.02 once it is released (counted on v1.5.0; 17.62 on 1.4.0,
  which shares no pages). Close
  long-lived readers to free the replaced pages. The allocator keeps that
  memory for reuse, so RSS need not fall.

## Space Reclaim After Deletes (Retention Runbook)

- Deletes are logical tombstones. Query results respect them immediately. A flush
  drops the deleted records it would have stored in a segment, with no compaction.
  A record already in a segment goes, with its memory, only when compaction
  rewrites its window. Either way a drain then releases the payload
  (`docs/configuration.md`, "Releasing removed payloads").
- In background mode the worker re-evaluates compaction triggers on every
  wake-up (default 100 ms): new L0 segments — including ones you publish
  with explicit `flush()` — and the `delete_debt_threshold` knob both fire
  without further writes once the tombstones have reached L0 segments.
- Point deletes (`del log[ts]`, small `delete_range()` calls): once the
  flushed ones hold 4,096 tombstone intervals (about one per delete),
  compaction runs on its own, idle or not, and rewrites every window they
  touch (cost: `docs/configuration.md`, "Pending deletes trigger
  compaction"). `delete_debt_threshold` hardly sees them: it measures
  the share of a window's time span that deletes cover. A bounded
  `delete_range()` counts its share of each window it covers, a window
  being the time about 65,536 records take to arrive (the default picks it
  from the data), while `cutoff()` and `delete_before()` count in full, and
  pending deletes that span more than 1,001 windows, earliest to latest, count
  in full too.
- The standard retention pattern (background mode):
  `Timelog(delete_debt_threshold=0.2)`; on each retention tick call
  `cutoff(horizon)` then `flush()`. The flush lands the tombstone in L0;
  the worker then compacts and physically frees the dead records and their
  Python objects.
- Boundary: a tombstone that never reaches a segment (deletes issued with
  no flush and no further writes, on an idle instance) stays
  memtable-resident and reclaims nothing — call `flush()` after large
  deletes. In `maintenance="disabled"` mode run `flush()`, `compact()`,
  then `maint_step()` until it returns `False`; with `compaction` caps one
  `compact()` takes several steps.
- Released objects are freed via a deferred queue drained on engine
  entrypoints; `log.retired_queue_len` exposes the pending count. Monitor
  reclaim with `stats()["storage"]` (`tombstone_count`, `records_estimate`
  vs `pages_total`).
- The payload table (one 24-byte entry per distinct payload object the log
  holds, plus its index) gives memory back once the deletes have removed
  about seven in eight of its distinct payloads: the next write rebuilds it
  smaller, and `close()` frees it. Short of that it keeps its size, and new
  payloads fill it before a rebuild drops the deleted ones.
- By default (`drain_batch_limit=0`) a drain frees every payload it may, so
  the call after a large retention delete, or the `close()` of a reader that
  held many payloads back, pauses in proportion to the payloads it frees
  (their `__del__` included), and those include payloads that other threads
  queue while it runs. Latency-sensitive callers can set
  `drain_batch_limit=N`: each call then frees at most N and checks at most
  max(N, 4096) removed payloads against the open readers, which spreads the
  pause over later calls. Each tick must then make enough calls to free what
  it removed (about removed / N per tick), or the queue grows; watch
  `retired_queue_len`. `close()` frees everything. On free-threaded 3.14t the
  `__del__` can run on another thread, later, and on 3.14.3t it can be skipped
  with a `RecursionError` when other threads release many payloads at once: see
  `docs/configuration.md`.
- A `__del__` may call the log, and a drain it starts does nothing. During
  `close()` a write from it raises `TimelogError`. A `close()` from it closes
  the log under the caller: that call returns normally and the next raises.
  `reopen()` is the exception: it releases the payloads a closed log kept
  (`docs/python-api.md`, Lifecycle) before it opens the new engine, so their
  `__del__` finds the log closed: a write or read from it raises
  `TimelogError`, a `close()` does nothing, a `reopen()` raises
  `TimelogError` ("Timelog initialization already in progress"), and the
  outer `reopen()` then returns with the log open and empty. A `reopen()`
  from a `__del__` that `close()` runs does open the log: that `close()`
  returns with the log open and empty.
- An open reader (iterator, `PageSpan`, view) delays the release of
  payloads whose records were inserted before it opened and physically
  removed (by a flush or a compaction) after it opened, even when the
  delete itself came first. Readers opened after the removal delay nothing.
  Close readers you no longer need before large retention deletes.
- Limit: release is tracked per payload object, not per record. A payload
  object stored many times (a shared sentinel, an enum member, a large int
  or a string used as an event code) carries the time of its first insert,
  so its references are released only once no reader opened since that
  first insert is alive. While such a reader stays open, every removed record
  of that object keeps a pending entry of 32 bytes (64-bit glibc, measured on
  v1.5.0 by `benchmarks/micro.py py_retained_bytes`; `retired_queue_len`), without
  bound. Objects the interpreter made immortal (`None`, `True`, `False`,
  ints from -5 to 256, the empty string and tuple; on free-threaded 3.14t also
  interned strings and code constants) need no release and go at once.
  Store distinct objects, or close long-lived readers, if this matters.

## Process Exit Behavior

- Exiting the interpreter is always SILENT, also with live (un-closed) instances,
  a `PageSpan` or memoryview still exported, or deferred releases not yet drained:
  the process is terminating and the OS reclaims all memory.
- The stderr line `timelog: handle context destroyed outside interpreter
  finalization ...` has another cause: while the interpreter keeps running, a log's
  last internal reference went away on a thread not attached to the log's
  interpreter, or with a reader pin still held. Its payloads then leak. Call
  `close()` for deterministic release.

## fork()

- A log that a `fork()` child inherited is closed to the child: `closed` reads
  `True`, `close()` returns at once, and every method that reads or changes its
  records raises `TimelogError` and stores nothing. This holds when another
  thread was inside a call on the log at the fork: the child never waits for a
  lock that thread held. Dropping the log, its finalizer and interpreter exit
  free nothing there: the engine's memory and the log's objects are left to the
  child's exit. Open a new `Timelog` in the child.
- A row iterator, page span or memoryview that the child inherited reads on from
  the snapshot it holds, and closes or drops as usual; an iterator's `view()`
  raises `TimelogError`.
- With `multiprocessing`, prefer the `spawn` or `forkserver` start method
  (CPython already warns about `fork()` in a multi-threaded process).

## Known Limits

- Segment generations are 32-bit and wrap after 2^32 memtable flushes and
  compaction steps; steps that find nothing to compact and most failed
  attempts count too. L0 keeps the order in which flushes published, whatever
  the generation; only the order of records with equal timestamps (never
  promised) can change at the wrap.
- On macOS (no `pthread_condattr_setclock`) timed waits follow the wall
  clock: a clock change can stretch or shorten one wait (`sealed_wait_ms`,
  the worker's `maintenance_wakeup_ms`); signals still wake it.
- A log always has room for 2^31 distinct live payload objects: its payload
  table's index is 32-bit. Past that, a write that must grow the table raises
  `MemoryError`, "out of memory", and stores nothing; an `extend()` keeps the
  chunks it stored before, as `docs/python-api.md` says.

## Common Failure Patterns

1. Retrying writes after busy: can duplicate records.
2. Assuming flush makes data survive close: Timelog is in-memory; close
   discards all data.
3. Writing at `TL_TS_MAX` (`sys.maxsize`) as a far future sentinel raises
   `ValueError`, since no delete could reach such a record. Use `TL_TS_MAX - 1`,
   which the unit warning ignores. It is a record like any other: `del log[:]`
   and `cutoff(TL_TS_MAX)` remove it, and `cutoff(TL_TS_MAX - 1)` keeps it.
4. Treating physical `views()` output as tombstone-filtered logical results.
5. Expecting deletes alone to shrink memory: reclaim requires compaction over the
   deleted windows (see "Space Reclaim After Deletes").

## Operational Checklist

1. Pick maintenance mode for workload.
2. Tune memtable/page/compaction bounds.
3. Use preset constructor first, then tune.
4. Validate behavior under expected out-of-order and delete density.
