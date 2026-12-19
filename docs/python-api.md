# Python API

Source of truth for Python behavior: `python/timelog/__init__.py`.

## Core Class

- `Timelog`
- Exceptions: `TimelogError` and its subclass `TimelogBusyError`. Other engine errors raise `ValueError`,
  `MemoryError`, `OverflowError` or `SystemError`: `docs/errors-and-retry-semantics.md` has the mapping and a retry
  table per call
- Iterator/span types: `TimelogIter`, `PageSpan`, `PageSpanIter`, `PageSpanObjectsView`
- Constants: `TL_TS_MIN` and `TL_TS_MAX`, the int64 timestamp bounds
- Type aliases: `Record` is `tuple[int, object]`, `RecordIter` is `Iterator[Record]`, `RecordBatch` is `list[Record]`
- `timelog.__version__`: the version string the extension was built from
- Timestamps are integers in the log's `time_unit`; any object with `__index__` works. A `bool`, `float` or
  `datetime` timestamp argument raises `TypeError` (a `float`, `datetime.datetime` or `datetime.date` with a hint;
  a `datetime` subclass, such as `pandas.Timestamp`, without), one outside int64 `OverflowError`; every method gives
  the same text, and `extend()` raises the same for a row (see Write API). The text leaves out an int too large for a
  float, so one past `sys.get_int_max_str_digits()` digits raises it too.
- A log opened without `time_unit` warns once, with a `UserWarning` at the caller's line, when a timestamp looks
  like µs or ns since 1970: above 253,402,300,799,999, the ms value of 9999-12-31T23:59:59.999. If so, pass
  `time_unit`; passing any unit silences it. `TL_TS_MAX - 1`, the far future sentinel, is exempt. The warning changes
  nothing: the record is stored. A bound of a delete warns the same way when its range is not empty, but `TL_TS_MAX`
  as an end, and the delete is applied. The first such
  timestamp spends it, unless `min_ts` refuses it; an earlier row of a `bulk_append()` or of an iterator's `extend()`
  spends it even when a later row is refused and the call stores nothing. It stays armed until it fires, so a leading `append(0, obj)` or an
  `append(obj)` does not disarm it, and
  `reopen()` arms it again unless `time_unit` was passed. Integers from another origin can trip it once, such as
  `time.monotonic_ns()` after 70 hours of uptime. Under `-W error` it raises and that write stores nothing, or that
  delete deletes nothing; an `extend()` keeps the 1,024-record chunks it committed before, as for any error.

## Runtime Support

- Regular CPython 3.12-3.15 builds are supported.
- Isolated subinterpreters with a per-interpreter GIL are supported (Layer A complete).
- Free-threaded CPython 3.14t (Py_GIL_DISABLED=1) is supported (Layer B complete).
  The extension declares `Py_mod_gil = Py_MOD_GIL_NOT_USED` and synchronizes all
  mutable state with per-object critical sections, an explicit live_lock, and
  atomic refcounts on the engine/handle contexts and the core pagespan owner.
- The public buffer/analytics surface is intentionally narrow: `bulk_append()`
  consumes contiguous native-endian int64 timestamp buffers,
  `PageSpan.timestamps` exposes a read-only memoryview, and `to_numpy()` copies
  a range out as two arrays.

## Threads

- Writes (`append`, `extend`, `bulk_append`, deletes) and maintenance calls (`flush()`, `compact()`,
  `maint_step()`, `start_maintenance()`, `stop_maintenance()`) of one instance may come from several threads.
  Each engine call takes its turn. An `extend()` is many calls: another thread's write or delete can land between
  its chunks of 1,024 rows. Readers (iteration, slices, `len()`, `in`, `min_ts()` and the other navigation calls,
  `stats()`, `views()`, the properties) may run in any number of threads next to the writers. Lifecycle calls
  (`close()`, `reopen()`, `configure()`) are serialized against every other use of the instance, readers
  included. `append()`, `log[ts] = obj` and `bulk_append()` do not check this rule: when code they run, such as a
  hook of the time-unit warning, or another thread closes and reopens the log during the call, the row goes into
  the log open when it is stored, checked against the `min_ts` floor the call read: a reopen after that read, such
  as the warning hook's, does not change it; one before it, such as from a timestamp's `__index__` or
  `mostly_ordered`'s `__bool__`, has the row checked against the new floor.
  `extend()` checks this rule as it stores: when its log was closed and reopened after its first commit,
  or closed after its last, it raises `TimelogError` that names the rule and the count of rows that went with the
  closed log; the reopened log holds none of them. That error carries no note: one with
  an `extend()` note is another `extend()`'s that code the call ran let out, and the
  note is this call's. Any other error that stops it after such a reopen, before its
  next commit, such as one of its input, comes with no note, as the open log holds none of its rows; so does the
  plain `TimelogError` "Timelog is closed" when the log was closed once more before that commit, which finds it
  closed. A close with no reopen after its first commit and before its last, by its input or by another thread,
  raises the plain `TimelogError` "Timelog is closed", with the note of the rows committed: those rows went with
  the closed log; so does any other error after such a close. An `extend()` that raises checks once more after it
  closes its input: a reopen after the error took the note of the rows committed, or said "All records were
  committed" or "Timelog is closed", by a payload's `__del__` as the stream released the rows it had not stored, the
  code that close runs (such as a warning hook), a `sys.monitoring` callback, a signal handler or another thread,
  even one that reopens it right as a commit finds it closed, makes that false, so the error gives way to the rule's
  `TimelogError`, raised from it; that holds for "Timelog is closed" when code `extend()` ran before it stored a
  row, such as the input's `__iter__` or `len()` or `mostly_ordered`'s `__bool__`, closed the log too, and for any
  error the stream took before its first commit but a `MemoryError` of its own as it sets up, before it reads a row,
  which stands. A stop that is not an `Exception`, such as
  `KeyboardInterrupt` or `SystemExit`, comes itself, with no note, unless the input's close raises: the note
  `extend()` put on it while only `extend()` held it comes off in place, even when code took the stop since, such as
  a `sys.monitoring` callback; when the close raises, the stop keeps that note in the chain of what comes. On 3.13t,
  where every error counts as held, and for a held stop that cannot be copied (Write API, `extend()`, below), a stop
  that must take the call's note comes as `TimelogError` raised from it, which takes the note, and that error gives
  way as any other. An error that the input's close raises in place of the call's
  takes the call's note only when the log was not reopened since the first commit, and none when the call's own error
  took none. That check looks for a reopen and is the last; a close alone is last seen at the input's end, as is any
  change for a call that returns. A change after the last check, such as a signal handler's as the error leaves
  `extend()`, is not seen. Nor is a reopen before the stream takes the error, by the input's own
  code, such as a `finally` clause, or by another thread, as the error leaves the input: the error
  stands, with no note after a first commit. Code that raises as `extend()` handles its error, such as a
  `sys.monitoring` callback, a trace function or a signal handler, stops that check: what it raises comes, and when
  that is the call's own error, it keeps its note, even when that code closed and reopened the log; but what such
  code raises while the input closes is the close's error, as above. An error
  raised by code that `extend()` runs before the
  stream, such as `mostly_ordered`'s `__bool__`, a `len()` or a sized input's check, which `extend()` runs
  whole before the stream, stands too, even "Timelog is closed" or one that names the floor the call read. An
  `extend()` on a log closed before the call raises "Timelog is closed" before it reads a
  row, and that error stands, unless a reopen, such as another thread's or a callback's, lands before the
  binding reads the log: the call then goes on into the reopened log. A reopen with another `min_ts` before
  the first commit stores nothing and raises
  `TimelogError` too, when the call's check, which compares the `min_ts` values, or its first commit, which counts
  no `min_ts` as `TL_TS_MIN`, sees the new floor. A change that neither sees returns normally: one undone before
  then, or one the check missed to a floor the commit counts as equal or with no row left to commit. Each row
  `extend()` stores is at or above the floor of the log that holds it. `extend()` reads the
  floor after `mostly_ordered` and the `len()` of a one-argument input or of the
  timestamps: a reopen from one of those has every row checked against the new floor.
- A reader does not wait for the whole of another thread's long call, `flush()`, `compact()`, `maint_step()` or
  `stop_maintenance()`: those run with the thread state detached and the GIL released where there is one. A reader
  can wait for one step inside `flush()`: the seal of the memtable, which holds the lock a snapshot takes, as a
  write's seal does. It waits attached: on GIL builds no other thread runs meanwhile, and on 3.14t a collection waits
  for it.
- A Ctrl-C while `flush()`, `compact()`, `maint_step()` or `stop_maintenance()` runs in the engine raises
  `KeyboardInterrupt` from the call; the payloads it freed wait for the next call. So does one while a write waits
  for backpressure relief or runs the flush of `busy_policy="flush"`, and so does any other signal handler's
  exception there: the write's records are stored, as when it raises `TimelogBusyError`, and an `extend()` notes how
  many. Any other one that is still pending when a call runs a payload's `__del__` is taken there: it is printed
  and lost, as in any Python destructor. `extend()` takes a Ctrl-C after each chunk of 1,024 rows it stores and at
  the input's end, with that note. Like any Python call, a write can also raise `KeyboardInterrupt`, or any exception
  a signal handler raises, just after it finished, while it frees its input or returns: it is then stored, and no
  note says so. `append()`, `log[ts] = obj`, `bulk_append()` and the deletes raise one that is still pending before
  they free payloads the log retired, so no `__del__` takes it: the write is stored. After a `KeyboardInterrupt`,
  or any other exception a signal handler raises, with no note, check the
  log before a retry (`docs/errors-and-retry-semantics.md`, "Retry by Call"). Count the
  window before the call: the rows a failed call stored are the first ones of its input, the count now minus the
  count before. That holds only when no row was skipped and no other write or delete changed the window between the
  counts: hold what serializes your writes from the first count to the second.
- A reader waits at most for one write's engine insert and the registration of at most 4,096 of its payloads; a
  larger batch registers its payloads before it takes the log's lock. One `bulk_append()` is one insert, and it grows
  with the batch: its out-of-order records are sorted inside it, with the thread state attached, so on GIL builds no
  other Python thread runs until it returns. To keep readers moving, load in smaller batches. `extend()` inserts 1,024
  records at a time.
- On free-threaded 3.14t, short reads on one log take turns: each read takes the log's lock briefly to take its
  snapshot (`point()`, `ts in log`, `log[ts]`, a slice, `len(log)`, `min_ts()`), so threads that make many short
  reads on one instance run at about the speed of one thread. Iterating an iterator that already exists runs in
  parallel, and so does its `len(it)`: it counts in the iterator's own snapshot, without the log's lock. For parallel lookups, read ranges rather than single points, with one iterator per thread consumed by
  `next_batch()`, or give each thread its own log.
- A write that finds the sealed queue full (background maintenance) waits up to `sealed_wait_ms` for the worker the
  same way: detached, holding no lock that readers take. Other threads run and read meanwhile, and on 3.14t a
  collection does not wait for it. On macOS a wall-clock change can stretch that wait; see
  `docs/operations.md`, Known Limits.
- A write or maintenance call from another thread, or a lifecycle call not serialized externally as "Lifecycle"
  below asks, waits for the whole long call (or that wait): on GIL builds it waits holding the GIL, as in 1.4.0, so
  the interpreter pauses until the call ends; on free-threaded builds it waits detached.

## Lifecycle

- `Timelog(**kwargs)`
- `reopen(**changes)`
- `configure(**changes)` (alias for `reopen`)
- `close()` for deterministic explicit cleanup
- Context manager is supported, but optional.

`Contract`
- `reopen(**changes)` reopens a closed log, empty, with its previous options updated by `changes`: an option
  not passed keeps its value, `min_ts` and `mostly_ordered_default` included (`min_ts=None` clears the floor).
  The value kept is the one the open read: an option given as an object with `__index__` or `__float__` is
  converted once, by the open that was passed it, and a later `reopen()` does not run that code again.
  `adaptive` and `compaction` are each replaced as a whole, so pass the full dict; a deprecated flat keyword such
  as `adaptive_target_records` changes only its key of the stored dict. A `reopen()` warns once for the deprecated
  settings it passes, not for those the log was opened with. For a fresh default configuration, create a new
  `Timelog()`. A `reopen()` that raises opens nothing and saves nothing: the log keeps the options it had, and the
  next `reopen()` starts from them. One case is left: a signal handler's exception, such as the `KeyboardInterrupt`
  of a Ctrl-C, that Python raises after the open can make `reopen()` or `configure()` raise with the log open on the
  new engine, with the old options, the new ones or a mix; its `min_ts` floor is the new one, set with the engine.
  `close()` it and reopen it with the options you want. Two opens that overlap, which breaks the lifecycle rule
  (Threads), are another: the options of the one that finishes last stay, the log's `mostly_ordered_default` and
  those a later `reopen()` keeps, even on the other's engine. Pass every option to that `reopen()`.
- A second `reopen()` (or `__init__`) that reaches the binding's open while it opens the engine for another call,
  from another thread or from an argument's `__index__` / `__float__` that the binding converts, raises
  `TimelogError("Timelog initialization already in progress")`. The first call finishes when the second came from
  another thread; when it came from the first call's own conversion, the first goes on only if the conversion
  handles that error and returns a valid value, else it raises the error and opens nothing. A `reopen()` nested in
  a log's first open does not reach the guard: the log has no options to reopen yet, so the facade raises
  `TimelogError("Timelog is closed")`, which the conversion meets the same way. That guard covers only the
  binding's open, which publishes the engine with its `min_ts` floor. `min_ts` is converted by the facade before the
  binding starts: in a `reopen()`, if its `__index__` calls `reopen()`, that inner call opens the log, and the outer
  one raises `TypeError("Timelog already initialized")`; in a first open that inner `reopen()` raises
  `TimelogError("Timelog is closed")`, as above.
- `with log:` closes the log at exit. If the body succeeded, an error of that `close()`, such as a reader still
  open, propagates and the log stays open. If the body raised while a reader is open (an iterator, a `PageSpan`,
  an exported memoryview), the body's exception propagates and the log closes the way its finalizer does: it reads
  as closed at once, the open readers keep reading their snapshots, and the engine and its maintenance thread close
  when the last one ends. The payloads then stay alive until a second `close()`, a `reopen()` or the collection of
  the log. A `reopen()` releases them first, while the log still reads closed, and then opens the new engine, so
  nothing their `__del__` does reaches the new log. A `reopen()` that raises may have released them too.
- `close()` discards all data; Timelog is in-memory and nothing survives close.
  `flush()` matters while the log is open: it materializes pending writes into
  immutable segments so zero-copy `views()` readers can see them.
- `close()` can raise while active iterators, `PageSpan` objects, memoryview exports, or other snapshot pins are still alive. Release those readers first, then close again.
  There is no forced close: a reader you cannot reach (one held by a suspended generator or an uncollected reference
  cycle) keeps `close()` raising until the reader is closed or collected.
- After `close()` a call into the log raises `TimelogError` ("Timelog is closed") when its arguments are ones an
  open log takes. An argument that is wrong by itself can raise its own `TypeError`, `ValueError` or
  `OverflowError` first, as on an open log: `range(5, 1)` and `append("x", obj)` do, where `delete(5, 1)` raises
  `TimelogError`. The attributes still read (`closed`, `time_unit`, `maintenance_mode`, `busy_policy`,
  `retired_queue_len`, `alloc_failures`, `busy_events`, `min_ts_floor`, `extend_skipped`), `close()` again returns,
  `bool(log)` is `False` and `repr(log)` reads `<Timelog closed>`. A closed `TimelogIter` or `PageSpanIter` acts as exhausted (`len()` of a `TimelogIter` is 0);
  a closed `PageSpan` raises `ValueError` from its attributes, its timestamps and its objects view, while `len(span)`
  is 0.
- A `Timelog` and its readers (`TimelogIter`, `PageSpanIter`, `PageSpan`, `PageSpanObjectsView`) cannot be pickled
  or copied: `pickle.dumps()` at every protocol, `copy.copy()` and `copy.deepcopy()` raise
  `TypeError: cannot pickle '<type>' object`. Export the records instead (`to_dict()`, `to_numpy()`, `list(log)`).
- `reopen()` raises `TimelogError` ("Cannot reopen: N reader(s) of the previous engine are still open") while readers of the previous engine are alive. Since `close()` refuses while readers are open, two paths lead there: a `with` body that raised while a reader was open (above), and a finalizer that closed the log while readers were alive. Close or drop those readers first.
- Lifecycle calls (`close()`, `reopen()`, `configure()`) are not synchronization barriers. Serialize them externally against append/query users of the same instance.
- Non-context-manager usage (`log = Timelog()`) is supported. If explicit `close()` is omitted, the finalizer auto-closes on collection as a best-effort cleanup path.
- Live `Timelog` objects keep using their originating module state across manual reload/reimport of `timelog._timelog`.
  After a reimport that drops timelog from `sys.modules`, the two copies do not know each other's error classes: a
  `TimelogBusyError` of one passes through a write of the other as any other error of its input does.

## Write API

- `append(obj)`
- `append(obj, ts=...)`
- `append(ts, obj)`
- `extend([(ts, obj), ...], mostly_ordered=...)`
- `extend(timestamps, objects, mostly_ordered=...)`
- `bulk_append(timestamps, objects, *, mostly_ordered=None)`
- `log[ts] = obj`

`Contract`
- A record's timestamp is `TL_TS_MIN` to `TL_TS_MAX - 1`. Every write refuses `TL_TS_MAX` (`2**63 - 1`,
  `sys.maxsize` on 64-bit builds) with `ValueError`, because no half-open delete could reach such a record:
  `append()` and `log[ts] = obj` store nothing, `bulk_append()` stores no row of its batch, and `extend()` treats it
  as an invalid timestamp (a sized input stores nothing, any other keeps the chunks before that row, and the
  deprecated `insert_on_error=True` skips it). As a query or delete bound
  `TL_TS_MAX` stays valid.
- `append(ts, obj, ts=X)` raises `TypeError` (two timestamps); `ts=None` is accepted with every form.
- `append(obj)` stamps the record from the UTC wall clock (`clock_gettime(CLOCK_REALTIME)`, on Windows
  `timespec_get(TIME_UTC)`): time since the Unix epoch, in `time_unit`. The clock can step backwards, as in an NTP
  correction. The appends after it are then out of order, which the log handles but more slowly: it sorts them when
  it seals. Every `time_unit` raises `OverflowError` after 2262-04-11, because the value is first built in int64
  nanoseconds.
- On write-path backpressure, `TimelogBusyError` indicates data was accepted by the engine; do not blind-retry append/delete calls.
  When the error itself cannot be allocated, the write returns normally instead, and `busy_events` counts it.
  A write raises it only for its own backpressure. When code the write calls before it stores anything, or between
  `extend()`'s chunks (an `extend()` input, a sized input's `__iter__`, a `bulk_append()` objects sequence, a
  timestamp's `__index__`, the step of `del log[a:b:step]`, a warning or signal handler), lets another write's
  `TimelogBusyError` out, alone or in an exception group such as `asyncio.TaskGroup` raises, the write raises
  `TimelogError` from it: that write is stored, and this one stored nothing but the rows an `extend()` note names.
  A group nested more than 100 deep, one whose search would read more than a million of its members and their notes
  (the group's own notes do not count), or one met when the stack is nearly used up, is not searched to its end and
  comes as `TimelogError` too, as does a group with a member whose notes it does not read, below.
  A signal handler's `TimelogBusyError` in the backpressure wait of a stored `append`, `log[ts] = obj`,
  `bulk_append` or delete passes as is: that write is stored or applied too. Python runs a signal handler at almost
  any point of a program, so one that a handler lets out can also come out of a write that stored nothing, and reads
  as that write's own. A signal handler must not let a `TimelogBusyError` out: catch it in the handler.
- Under `busy_policy="raise"`, one `extend()` call stores its whole input and then raises `TimelogBusyError` once
  if any chunk met backpressure; `stats()["operational"]["busy_events"]` counts every busy signal it met.
- `extend()` takes its rows (or timestamps and objects) positionally and checks each row as `append()` checks its
  arguments: a `bool`, `float`, `str`, `None` or `datetime` timestamp raises `TypeError`, one outside int64
  `OverflowError`, a row that is not a `(ts, obj)` pair, a timestamp below the `min_ts` floor or one at `TL_TS_MAX`
  `ValueError`. A
  sized input (one whose `__len__` attribute `getattr()` finds and is not `None`, such as a list; in the
  two-argument form both containers) is checked whole
  before the first record is stored, so a bad row stores nothing, and one whose `len()` differs from the rows it
  yields raises `ValueError` with nothing stored. Two cases still keep the chunks stored before the error: the
  time-unit warning under `-W error`, and, in the two-argument form, an objects container whose `len()` differs from
  what it yields or that raises as it is read. Any other input is checked and stored chunk by chunk, so a bad row
  keeps the chunks before it. The engine commits every input in chunks of 1,024
  records (the memtable bound and backpressure apply per chunk), so a `MemoryError` during the insert can also
  leave earlier chunks stored. Whenever an error stops `extend()` part-way, after a commit, it carries a note
  (PEP 678): `extend(): N record(s) from this iterable were committed before this error; later records were not
  inserted`. The note is always the call's own: one that an `extend()` run by the input left on its error is
  dropped, and an exception group whose member carries one, at any depth, comes as `TimelogError` raised from it
  with the call's own note. An `except*` handler finds the note on the group it gets when `extend()` raised a group,
  else on the error in that group. An error other code can hold, such as the exception a failed
  `concurrent.futures.Future` raises to every caller, is never changed, but for the note `extend()` put on a stop
  while only `extend()` held it, which comes off after a reopen unless the input's close raises (Threads, above):
  a copy of its type that only
  `extend()` holds takes the note, with the error's other notes, raised from it. Making it runs the type's copy code once more, as
  `copy.copy()` runs it: `__copy__`, a `copyreg` reducer, or `__reduce_ex__` and whatever it calls, such as
  `__reduce__`, `__init__` or `__setstate__`. An error the input binds to a name before it raises it counts as
  held, as its traceback keeps the name: to keep its type, raise it unbound, or give its class an `__init__` that
  passes its arguments on to `Exception.__init__`. On a free-threaded build an
  error that another thread made counts as held by other code; before 3.14 every error and copy does, so one that
  must change comes as `TimelogError`, with no copy made. `TimelogError` takes the note instead, raised from
  the error, when no such copy can be made or the error refuses the note, as a frozen dataclass or a `__notes__`
  that is not exactly a list does. Any write reads an error's notes only from an exact list in its own `__dict__`,
  where none of its code runs, so an error whose class overrides attribute access, assignment or deletion or defines
  `__notes__`, or whose `__notes__` is not exactly a list, comes as `TimelogError` raised from it, alone or in a
  group, even with no note to add or drop. A stop
  that is not an `Exception` takes the same steps, so one that cannot be copied
  comes as `TimelogError`, which `except Exception` takes. An exception that is not an `Exception`, such as
  `KeyboardInterrupt` or `SystemExit`, raised while the copy is made comes in the error's place and takes the note by
  the same rules; an `Exception`
  raised there is the `__context__` of the `TimelogError` that comes. That error has a `__cause__` too, so a
  traceback or `logging.exception` does not print this `__context__`: read the attribute. A plain `MemoryError` gets
  its note on a fresh
  `MemoryError` raised from it, as CPython can hand one `MemoryError` object to many calls. Under memory exhaustion
  the note can be missing, never another `extend()`'s, and on 3.12 CPython can drop the input's error, or, when the
  input is not sized, that of timelog's check of a row, so that `extend()` returns as if the input ended; the check
  of a sized input then raises `MemoryError` before it stores a row. On 3.12 CPython's `copy.copy` can also keep a
  held error that `extend()` copied alive, with its traceback. Near the stack's end a write can end in
  `RecursionError`, with the note or
  without it, and any other `extend()` error can come without its note. There an error no other code holds can also
  come as a copy raised from it, as a held one does. So a `RecursionError` or `MemoryError` from a write, and any
  `extend()` error without its note, do not prove that nothing was stored:
  `docs/errors-and-retry-semantics.md`, "Retry by Call", says what to check before a retry. Count the window before
  the call: the rows a failed call stored are the first ones of its input, the count now minus the count before.
  That holds only when no row was skipped and no other write or delete changed the window between the counts: hold
  what serializes your writes from the first count to the second. For one all-or-nothing engine batch, use
  `bulk_append()`.
- Checking a sized input whole holds it for the call (Python heap per row, 64-bit CPython 3.13): a list of
  `(ts, obj)` pairs one reference, about 8 bytes, plus a new pair for each row that is not a tuple, such as a list
  from `json.loads`, about 64 bytes in all, or whose timestamp is not a plain `int` (such as `numpy.int64`), about
  96 bytes in all; `extend(timestamps, objects)` only the checked timestamps,
  about 8 bytes, or 40 for a converted one (with the deprecated `insert_on_error=True` a pair per row, about 65).
  The free-threaded 3.14t build holds up to twice as much. An iterator holds no row beyond the chunk being
  stored.
- `insert_on_error` is deprecated: passing it warns with `DeprecationWarning`, and timelog 2.0 removes it with
  `extend_skipped`. Until then `insert_on_error=True` keeps the 1.4 default: a row whose timestamp is not an integer,
  is a `bool`, lies outside int64 or is `TL_TS_MAX` is skipped, counted in `extend_skipped` and reported by one
  `RuntimeWarning` per call at the caller's line (a non-pair or a timestamp below `min_ts` still raises).
  When that warning is an error and replaces another error of the call, it carries that error's note, but none
  when the log was closed and reopened since the first commit (Threads, above).
  `insert_on_error=False` is the default behaviour.
- `extend(timestamps, objects)` rejects a `str` or `bytes` objects container with `TypeError`, as
  `bulk_append()` does.
- `mostly_ordered` (and the instance-level `mostly_ordered_default`) is
  accepted for compatibility and currently ignored: the engine always
  verifies sortedness itself, so the hint has no effect today.
- `bulk_append(timestamps, objects)` is the typed-buffer fast path for bulk ingest:
  `timestamps` must be a contiguous 1-D native-endian int64 buffer (a NumPy `int64`
  array, `array.array("q")`, or a memoryview of either); `objects` must be a concrete
  ordered sequence (list/tuple) of the same length. The whole batch is a single
  all-or-nothing append that respects `min_ts` (but for a reopen during the call, Threads above);
  `mostly_ordered=None` uses the
  instance's `mostly_ordered_default`. Rejected inputs raise before any insert:
  non-native byte order, non-int64 item size or format, multi-dimensional or
  misaligned buffers, length mismatch (`ValueError`); non-contiguous buffers
  (`ValueError` or `BufferError`, depending on the buffer producer); non-buffer
  timestamps, str/bytes payload containers, generators/iterators/sets as
  `objects` (`TypeError`).
  It is an ingest fast path, not a general interop surface: it does not change what
  `extend()` accepts, and a `TimelogBusyError` still means the records WERE committed.
  Do not write to, resize or free the `timestamps` buffer from another thread until the call returns. On a
  free-threaded build a row takes the value its element held when it was read, and a resize, of a stock
  `array.array` too, can make the call read freed memory and store values no thread wrote.

## Read API

- `log[t1:t2]` -> iterator over `[t1, t2)`
- `log[t1:]` -> iterator over `[t1, +inf)`
- `log[:t2]` -> iterator over `(-inf, t2)`
- `log[:]` -> full iterator
- `log[ts]` -> list of objects at exact timestamp
- `at(ts)` -> alias for exact timestamp lookup
- `ts in log` -> True if any record exists at exactly `ts`: it takes the first record of `point(ts)` and counts
  nothing. The lookup is a binary search in each source that can hold `ts` (one L1 segment, every L0 segment and
  memtable run), so its cost grows with the L0 segments; it is not O(log n) overall (`docs/performance.md`)
- `__iter__()` -> full iterator
- `len(log)` -> exact visible count, deletes applied (one snapshot per call; O(log S) over the S L1 segments plus
  O(K) over the memtable's runs and the L0 segments, and more for the pending deletes over the counted data: see
  `docs/performance.md`)
- `bool(log)` -> `False` when the log is closed or empty, so `if log:` means open and holding records and is safe
  after `close()`; as with any container, `log or default` replaces an empty log

Named query methods (equivalent to the slice forms, useful when passing
callables around): `range(t1, t2)`, `since(t1)`, `until(t2)`, `all()`,
`point(ts)` / `equal(ts)` (iterators over one timestamp's records).

Timestamp navigation: `min_ts()` / `max_ts()` return the smallest/largest
visible data timestamp or `None` when empty. For cheap
monitoring, `stats()["storage"]["min_ts"]` / `["max_ts"]` bound the stored
records instead: deletes never widen them, but a deleted record counts until
a flush or compaction reclaims it. `next_ts(ts)` / `prev_ts(ts)`
return the nearest strictly-greater / strictly-smaller visible timestamp.
`max_ts()` and `prev_ts()` search with counts, so their cost grows with the
logarithm of the gap they cross, not with the size of the log: walking back
over consecutive timestamps with `prev_ts()` takes one count a step. The
search starts at the last stored record, so the part of a pending delete
above it adds nothing; each count costs what `len()` of its range does.
For "first timestamp >= x", use `next_ts(x - 1)` (guard `x > TL_TS_MIN`).

`Contract`
- Records at one timestamp come in no promised order: not append order, and `log[ts][-1]` is not the newest. Store a
  sequence in the payload if you need one.
- `log[-1]` is the records at timestamp -1, not the last record, and a slice step other than 1 raises `ValueError`.
- Slices return SINGLE-USE iterators: a second `list(it)` yields `[]`.
  `len(it)` reports remaining rows without consuming them (and counts down
  as you iterate). It counts them in the iterator's snapshot on the first
  `len()` or `repr()`, so creating an iterator runs no count. A count that
  fails raises its error, such as `MemoryError`, from `len()` or `repr()`;
  the next call counts again. Materialize with `list(...)` if you need
  re-iteration.
- Reversed slice bounds follow sequence semantics: `log[100:10]` is an empty
  iterator (like `lst[100:10] == []`). The explicit `range(t1, t2)` method
  raises `ValueError` on reversed bounds instead.
- `reversed(log)` raises `TypeError` (the LSM read path is forward-only);
  iterate a bounded window and reverse the materialized list, or walk
  backwards with `prev_ts()`. `isinstance(log, collections.abc.Reversible)`
  is still `True`: it is the `__reversed__` that raises with this guidance.
- `log[ts]` returns a list of the objects at `ts` and pins nothing;
  `log[t1:t2]` returns a single-use iterator of `(ts, obj)` pairs that pins
  its snapshot, so `close()` raises until it is exhausted or closed. An open
  iterator also keeps memory alive (`docs/operations.md`, "Snapshot and
  Iterator Hygiene").
- `ts in log` takes a timestamp, as every timestamp argument does: `None`, a
  `str`, a tuple, a `float` or a `bool` raises `TypeError` (a value outside
  int64 `OverflowError`) instead of answering `False`.
- `log[ts] = obj` APPENDS — it never replaces (multimap semantics). For
  upsert behavior, `del log[ts]` first; each such delete adds about one
  tombstone interval, and once the flushed ones hold 4,096 a compaction runs
  that rewrites each window they touch (`docs/configuration.md`, "Pending
  deletes trigger compaction").

`TimelogIter`, what slices and the named query methods return:
- `next_batch(n)` -> a list of up to `n` `(ts, obj)` pairs, `[]` once exhausted or closed; `n < 0` raises `ValueError`. `n` must be an `int`: `True` reads one row, and `numpy.int64` raises `TypeError`.
- `view()` -> a `PageSpanIter` over the iterator's range (see Zero-Copy Views); `ValueError` once exhausted or closed, and `TimelogError` once the log is closed, which an open iterator outlives when a `with log:` block raised (it still yields its rows). It takes its own snapshot when called, not the iterator's, so it can show a later state. To read one state through spans, call `view()` when the reader opens and keep it open.
- `close()` releases its snapshot and may be called again. `closed` is `True` once closed or exhausted.
- `with log.range(t1, t2) as it:` closes it at the end of the block.
- A `MemoryError` from `next()` or `next_batch()` that comes after a row was fetched closes the iterator: the rows
  that call fetched are not returned, and reading on yields nothing. Start the read again. A `PageSpanIter` closes
  the same way when a span it fetched cannot be returned.

## Delete API

- `cutoff(ts)` -> delete before `ts`
- `delete(ts)` -> point delete via half-open range
- `delete(t1, t2)` -> delete range `[t1, t2)`. `delete(t1, None)` is `delete(t1)`, a point delete, as in 1.4.0. It
  is not an open end, unlike `log[t1:]` and `to_dict(t1, None)`: use `del log[t1:]`.
- `del log[ts]`
- `del log[t1:t2]`
- `delete_before(ts)`, `delete_range(t1, t2)`: the binding's names of `cutoff(ts)` and `delete(t1, t2)`; both work
  without a warning (see Deprecation Candidates)

`Contract`
- `t1 == t2` is an empty range: a no-op, no tombstone. `t1 > t2` raises `ValueError`; reads differ, as
  `log[100:10]` is an empty iterator.
- Point delete at `TL_TS_MAX` is not representable as `[ts, ts+1)` and raises `ValueError`.
- Every delete reaches every record in its range: no record is stored at
  `TL_TS_MAX` (see Write API), so `del log[t:]`, which deletes
  `[t, TL_TS_MAX)`, and `del log[:]`, `[TL_TS_MIN, TL_TS_MAX)`, leave no
  record behind.
- Deletes are logical and immediate for readers; physical memory reclaim
  happens via compaction (see `docs/operations.md`, "Space Reclaim After
  Deletes").

## Presets

- `Timelog.for_streaming(**overrides)` — background maintenance + `busy_policy="flush"`.
- `Timelog.for_bulk_ingest(**overrides)` — `maintenance="disabled"` + 16 MiB memtable +
  `busy_policy="flush"`; after the load call `flush()`, `compact()`, then `maint_step()` until it returns `False`.
- `Timelog.for_low_latency(**overrides)` — small memtable, `sealed_wait_ms=0`,
  `busy_policy="raise"`: every write must handle `TimelogBusyError` (the record is stored; never retry).

`Timelog()` itself also defaults to `busy_policy="raise"`. Under it, with `maintenance="disabled"` or
`for_low_latency()`, a plain append loop can raise `TimelogBusyError` although every record is stored: catch it without
retrying, or choose `busy_policy="flush"` or `"silent"` (`docs/configuration.md`, "Backpressure").

## Maintenance API

- `flush()` — synchronously seal + materialize all pending writes into segments.
- `compact()` — request compaction of all L0 work (background worker performs
  it; in `maintenance="disabled"` follow with `maint_step()`). With
  `compaction` caps it takes several steps. It does not flush: call `flush()`
  first so that it applies the deletes still in the memtable. A delete it
  leaves pending makes `len()`, `stats()` and each count step over the L1
  segments the delete covers, once a step has written L1 after the delete,
  until a later compaction applies it.
- `maint_step()` — perform one unit of maintenance manually (disabled mode):
  returns `True` when it did work, `False` when none is due, and raises when
  the step failed; its inputs stay in place. `MemoryError` is transient: call
  again. Loop `while log.maint_step(): pass`. On a background log, stopped or
  not, it raises `TimelogError`.
- `start_maintenance()` / `stop_maintenance()` — control the background worker.
  `stop_maintenance()` (and `close()`) waits for the step in flight, not for
  the sealed queue (from another thread, also for a write's backpressure wait:
  see Threads); pending sealed data stays readable and is flushed by `flush()`
  or the next `start_maintenance()`. A log opened with `maintenance="disabled"` cannot start a worker
  (`TimelogError`), and `reopen()` starts empty. To load and then run in the background, open a background log, call
  `stop_maintenance()`, load, then `start_maintenance()`.
- `maintenance_mode` (property) — `"background"` or `"disabled"`.

## Introspection

- `stats()` -> nested dict: `storage` / `memtable` / `operational` /
  `compaction_selection` / `adaptive` / `config`. `storage.min_ts` /
  `max_ts` bound the stored records and read as `None` when no record is
  stored (an empty log, or one that holds only deletes);
  `operational.busy_events` counts write-path backpressure under
  EVERY `busy_policy` (including `"silent"`); `config` echoes the effective
  instance configuration (`time_unit`, `maintenance`, `busy_policy`,
  `min_ts`, `mostly_ordered_default`) for dashboards. `adaptive.window` is
  the window of the first estimate or of the newest switch, in every mode
  (one hour in `time_unit` before the first compaction; an explicit
  `window_size` with `target_records` 0 reads back unchanged). An estimate within 2x of the current
  window, or a switch that finds no gap, leaves it; after a switch into a gap
  below the newest data it reports that gap's window. With epochs, older data
  keeps its own windows, so it is not every L1 segment's window.
  `adaptive.ewma_density`, `adaptive.flush_count` and `adaptive.failures`
  read 0 since 1.5 and are deprecated; 2.0 removes them. So do the six
  `adaptive` keys that do nothing since 1.5 (`alpha`, `hysteresis_pct`,
  `warmup_flushes`, `stale_flushes`, `failure_backoff_threshold`,
  `failure_backoff_pct`): each, in `adaptive=` or as its flat keyword, warns
  with a `DeprecationWarning` at the caller's line.
  `operational.maintenance_failures` counts failed background flush and
  compaction attempts: the worker retries with backoff (at most about 10
  attempts per second), so a growing value means maintenance is stuck. An
  explicit `compact()` whose step fails with anything but busy or
  out-of-memory is counted once and dropped.
- `validate()` -> `None`: checks every invariant of a snapshot of the log
  (O(N), with the GIL released while it walks) and raises `TimelogError` on a
  violation. It holds a reader pin meanwhile, so a concurrent `close()`
  raises.
- `closed` (property) -> `True` after `close()`. `time_unit` (property) -> `"s"`, `"ms"`, `"us"` or `"ns"`, and
  `None` for an object never initialised, `Timelog.__new__(Timelog)`. `busy_policy` (property) -> `"raise"`,
  `"silent"` or `"flush"`. All three still read after `close()`.
- `busy_events` (property) -> cumulative backpressure events.
- `extend_skipped` (property; also `stats()['operational']['extend_skipped']`) ->
  total records with invalid timestamps that `extend(..., insert_on_error=True)`
  skipped, including skips before an error that stopped the call. Deprecated
  with `insert_on_error`: reading the property warns with `DeprecationWarning`,
  and timelog 2.0 removes it, the `stats()` key and the keyword. The skip warning
  (`RuntimeWarning`) is deduplicated per call site by Python's warning
  machinery; this counter is the monitorable signal for recurring drops.
- `alloc_failures` (property) -> allocation failures in the drop callback
  (each keeps one removed payload alive until `close()`, never a UAF).
- `min_ts_floor` (property) -> the configured `min_ts` retention floor or
  `None`. Distinct from `min_ts()`, which reports the smallest timestamp in
  the data.
- `retired_queue_len` (property) -> objects awaiting deferred release. A call
  into the log releases those no open reader can still yield: all of them by
  default, at most `drain_batch_limit` per call when the constructor got one
  (0, the default, is unlimited; see `docs/configuration.md`).

`stats()` keys, as read from one snapshot; the `operational` and `compaction_selection` counters run since open:
- `storage`: `segments_l0`, `segments_l1`, `pages_total`, `records_estimate` (the visible records, deletes applied),
  `min_ts`, `max_ts`, `tombstone_count` (pending tombstone intervals).
- `memtable`: `active_records`, `ooo_records` (in the out-of-order buffer), `sealed_runs` (sealed, awaiting flush).
- `operational`: `seals_total`, `ooo_budget_hits` (times the out-of-order budget ran out), `backpressure_waits`
  (waits for sealed-queue room), `flushes_total`, `compactions_total`, `compaction_publish_ebusy` and
  `compaction_retries` (both count compaction publishes that found a newer flush and built again on it),
  `maintenance_failures`, `busy_events`, `extend_skipped`.
- `compaction_selection`: `select_calls`, `select_l0_inputs`, `select_l1_inputs`, `select_no_work` (selections with
  no L0 segment).
- `adaptive`: `window`, `ewma_density`, `flush_count`, `failures`.
- `config`: `time_unit`, `maintenance`, `busy_policy`, `min_ts`, `mostly_ordered_default`.

## Export API

- `to_dict(t1=None, t2=None)` -> `{timestamp: object}`
- `to_numpy(t1=None, t2=None, *, dtype=None)` -> `(timestamps, values)` numpy arrays (`dtype` is keyword-only)

`Contract`
- Bounds behave exactly like `log[t1:t2]` slicing: `None` = open end,
  half-open `[t1, t2)`, reversed bounds yield an empty result.
  `t2=TL_TS_MAX` exports every record from `t1` on, as `t2=None` does.
- Both exports are snapshot-isolated and hold a reader pin from the moment
  their snapshot is taken until they finish: a `close()` meanwhile raises. The
  bounds are read before the snapshot: a `close()` that runs then, as from a
  bound's `__index__`, returns, and the export raises `TimelogError`.
- `to_dict` collapses duplicate timestamps to ONE value (the last in
  iteration order). Which record wins is deterministic for a given storage
  state but otherwise unspecified — out-of-order ingestion and background
  compaction can reorder equal-timestamp records. Need a specific winner?
  Avoid duplicate timestamps or pick explicitly from `point(ts)`.
- `to_numpy` returns two fresh contiguous 1-D arrays: `int64` timestamps and
  `float64` values unless `dtype` overrides it. `dtype` must be a scalar
  numeric dtype (integer/float kind); anything else raises `TypeError`.
  Value conversion follows numpy: `bool` → 1.0/0.0, `None` → NaN under float
  dtypes (TypeError under integer dtypes), ints beyond 2^53 lose precision
  under the default — pass `dtype=np.int64` for exact big-int payloads.
  Duplicate timestamps are all exported (multimap). A non-convertible value
  raises its original exception with the failing row index attached as a
  note (PEP 678). The note is extra: an exception whose class refuses it
  (an `add_note` that raises) comes without it, and so does a plain
  `MemoryError`, which may be CPython's shared one. An error object that the
  payload raises again takes the note of a row once. The output is
  shape-compatible with `bulk_append` (values come back converted, not as the
  original objects).
- numpy is an optional dependency, imported lazily by `to_numpy` only;
  `to_dict` works without it. `pip install "timelog-lib[numpy]"` installs it with the package. Without numpy,
  `to_numpy()` raises `ModuleNotFoundError` with that advice; when numpy is installed and its own import fails on
  another missing module, that module's `ModuleNotFoundError` comes out as it is.

## Zero-Copy Views

- `views(t1=None, t2=None, *, kind="segment")`: both bounds or neither; one alone raises `ValueError`, and so does
  `t1 > t2`
- `page_spans(t1, t2, kind="segment")`: `t2=None` is the open end `[t1, +inf)`; `t1 > t2` raises `ValueError`
- `TimelogIter.view()`: the spans of the iterator's own range, from a new snapshot taken when `view()` is called, not
  the iterator's

`Contract`
- Bounded forms (`views(t1, t2)`, `page_spans(t1, t2)`, `range(t1, t2).view()`)
  are half-open; with no record at `TL_TS_MAX`, `t2=TL_TS_MAX` gives what
  `views()`, `page_spans(t1, None)` and `view()` of `all()` and `since(t)`
  give.
- `PageSpan.start_ts` is the span's first timestamp. `PageSpan.end_ts` (alias `last_ts`) is its last timestamp,
  inclusive, unlike the half-open ranges everywhere else: a one-record span has `start_ts == end_ts`.
- `PageSpan.timestamps` is a read-only memoryview of the span's `len(span)` int64 timestamps (format `q`), no copy;
  `copy_timestamps()` returns them as a new list.
- `PageSpan.objects()` returns a `PageSpanObjectsView` of the payloads: `len()`, an integer index, iteration, and
  `copy()` for a new list.
- `PageSpan.close()` may be called again; `closed` reads `True` after it. It raises `BufferError` while a memoryview
  of `timestamps` is alive: release that first, or take it with `with span.timestamps as ts:`.
- A `PageSpan` and a `PageSpanIter` close at the end of a `with` block. `PageSpanIter` has `close()` and `closed` too.
  A `PageSpan` cannot close while a memoryview of its `timestamps` is alive: a `with span:` block that succeeded then
  ends in the `BufferError` that `close()` raises. When the block raised, its own error propagates and the span stays
  open, and pins its snapshot, until the view is released and the span closed.

`Implementation note`
- Views expose physical storage spans and are not a semantic replacement for tombstone-filtered logical iterators.
- Views only see FLUSHED segments: on a freshly-written log, call `flush()`
  first or `views()` yields nothing while `len(log)` is non-zero.
- `PageSpan.objects()` returns a lazy view tied to the parent span. Once the parent `PageSpan` is closed,
  indexing, `len()` and `copy()` on the view raise `ValueError`, and so does `next()` on an iterator over it
  (`iter(view)` itself does not raise); an iterator that was already exhausted keeps raising `StopIteration`.

## Typing

The package ships its types (`py.typed`); mypy `--strict` and pyright accept the README and getting-started code.
- `Timelog()`, `reopen()`, `configure()` and the presets take `**kwargs: Unpack[TimelogOptions]`: a type checker
  flags an unknown keyword or a wrong value, such as `Timelog(time_unit=5, bogus=True)`. `TimelogOptions`,
  `AdaptiveConfig` and `CompactionConfig` type options built ahead of time:
  `opts: TimelogOptions = {"time_unit": "ns"}; Timelog(**opts)`.
- A preset returns the class it is called on: `MyLog.for_streaming()` is a `MyLog`.
- `log[ts]` is a `list[object]` and `log[t1:t2]` a `TimelogIter` of `tuple[int, object]`, so
  `for ts, obj in log[t1:t2]` gives `ts` the type `int`. Timestamp arguments take any `SupportsIndex`.
- `to_dict()` returns `dict[int, object]`, `to_numpy()` a pair of numpy arrays, the first of `int64`.

## Deprecation Candidates

These names and parameters work unchanged in 1.5. They are candidates for the next deprecation round, which will
warn with `DeprecationWarning` first, as the flat constructor keywords do now:
- the aliases `point`/`equal`, `views`/`page_spans`, `reopen`/`configure`, `at(ts)`/`log[ts]`,
  `cutoff`/`delete_before`, `delete`/`delete_range`/`del log[...]` and `PageSpan.end_ts`/`last_ts`;
- `mostly_ordered` and `mostly_ordered_default`, accepted and ignored;
- `kind=` of `views()` and `page_spans()`, whose only value is `"segment"`;
- `append()`'s legacy keyword names `obj_or_ts` and `obj_or_none`;
- the two `min_ts` keys of `stats()`: `config.min_ts` is the `min_ts` floor, `storage.min_ts` the smallest stored
  timestamp.
