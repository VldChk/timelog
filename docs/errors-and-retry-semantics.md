# Errors and Retry Semantics

Source of truth: `core/include/timelog/timelog.h` status-code documentation; the Python classes come from
`bindings/cpython/src/py_errors.c`.

## Status Model

- `TL_OK`: success
- `TL_EOF`: end/no work
- `TL_EINVAL`: caller contract violation
- `TL_ESTATE`: invalid state for operation
- `TL_EBUSY`: busy/transient depending on API family
- `TL_ENOMEM`, `TL_EOVERFLOW`: that engine call failed without commit. Python's `extend()` makes many engine calls,
  so earlier chunks can stand (see Retry by Call)
- `TL_EINTERNAL`: severe internal failure

## Critical Rule: `TL_EBUSY` on Writes

`Contract`
- For write APIs (`append`, `append_batch`, `delete_*`), `TL_EBUSY` means the write was accepted.
- Do not retry the same write blindly, or duplicates can be introduced.

## Maintenance and Flush Retries

`Contract`
- `TL_EBUSY` from `tl_maint_start()` / `tl_maint_stop()` means a stop is in progress: retry later. Flush and
  `tl_maint_step()` no longer return it for publish contention: flushes and compactions publish in turn.
  In Python these calls wait for each other, so `start_maintenance()` and `stop_maintenance()` do not raise it.
- `TL_ENOMEM` / `TL_EOVERFLOW` on write APIs indicate no write commit and are retryable after mitigation. The
  exception is Python's `extend()`: it commits chunks of 1,024 records, and the chunks before the failure stay stored
  (see Retry by Call).
- `tl_maint_step()` / `maint_step()` returns (raises) the status of a failed flush or compaction step; the
  step's inputs stay in place. `TL_ENOMEM` (`MemoryError`) is transient: call it again. `TL_EOF` (`False`) means
  no work is due; it is never returned while a flush fails.
- `TL_ESTATE` in a callback means the call was refused and did nothing. Inside `log_fn` or an allocator function of
  any log every call that takes a log is refused, and inside `on_drop_handle` of any log `tl_flush()`,
  `tl_maint_step()` and `tl_maint_stop()` are. Make the call after the callback returns. `tl_close()` there logs one
  `TL_LOG_ERROR` line and leaves the log open. C only: the Python binding runs no Python code in these callbacks.
- `tl_close()` with a snapshot still open is refused in the same way: one `TL_LOG_ERROR` line, nothing freed, the log
  and its worker as they were. Release the snapshots, then call it again. C only: Python's `close()` raises
  `TimelogError` while a reader is open, before the core is asked.
- The background worker retries a failed step with backoff (10 ms doubling to 100 ms, so at most about 10
  attempts per second), logs one `TL_LOG_WARN` per failure streak through `log_fn` (separate streaks for flush
  and compaction), and counts each failure in `tl_stats_t.maint_failures` /
  `stats()["operational"]["maintenance_failures"]`. A failed flush sleeps the worker, so while a flush keeps
  failing, writers see backpressure; a failed compaction waits out its backoff while the worker keeps flushing.
  An explicit `tl_compact()` / `compact()` whose step fails with anything but `TL_EBUSY` or `TL_ENOMEM` is logged
  and counted once, and the request is dropped.

## Python Exception Mapping

Each status raises one class. Only the last two rows are `TimelogError`s, so `except TimelogError` catches none of
the first four. `TL_OK` and `TL_EOF` raise nothing.

| Status | Exception | Seen when |
|---|---|---|
| `TL_EINVAL` | `ValueError` | A bad argument or configuration |
| `TL_ENOMEM` | `MemoryError` | An allocation failed |
| `TL_EOVERFLOW` | `OverflowError` | Size arithmetic overflowed: not expected in practice |
| `TL_EINTERNAL` | `SystemError` | An engine invariant or a thread join failed: please report it |
| `TL_ESTATE` | `TimelogError` | A closed log, or a call the log's state refuses, such as `maint_step()` in background mode |
| `TL_EBUSY` | `TimelogBusyError` | Backpressure on a write under `busy_policy="raise"` |

- `TimelogBusyError` is a subclass of `TimelogError`, so `except TimelogError` around a write catches it too. Catch
  `TimelogBusyError` first: it means the write stands. The message of timelog's own busy error says so: a write's
  `Do not retry this write.`, a delete's that a retry also deletes what was written since.
- A write raises `TimelogBusyError` only for its own backpressure. Code the write calls before it stores anything,
  or between `extend()`'s chunks, can make another write that raises one: an `extend()` input, a sized input's
  `__iter__`, a `bulk_append()` objects sequence, a timestamp's `__index__`, the step of `del log[a:b:step]`, a
  warning or signal handler. When that code lets it out, alone or in an exception group such as `asyncio.TaskGroup`
  raises, the write raises `TimelogError` from it, its `__cause__`: the other write is stored, and this one stored
  nothing but the rows an `extend()` note names. So `except* TimelogBusyError` does not take another write's for
  this one's, with two gaps. When the write must copy a group, the copy is rebuilt from the sequence the group was
  made from, so a list changed since then puts its present errors in the copy. A group class with its own `split`
  or `derive`, or a group that carries either as an attribute of its own, decides what `except*` hands a handler:
  timelog reads only the group's stored members. A group nested more than 100 deep, or one whose search would read
  more than a million of its members and their notes, as a group whose tuples hold one member many times over can
  (the group's own notes do not count), is not searched to its end and comes as `TimelogError` too, on every
  build. So does a group met when the stack is nearly used up, which the search's recursion guard refuses; where
  that happens differs by build and thread. So does a group with a member whose notes it does not read, as below.
  One case passes it on as is: a signal handler that raises it while `append`, `log[ts] = obj`, `bulk_append` or a
  delete waits for backpressure relief, runs the flush of `busy_policy="flush"`, or is about to free payloads the log
  retired. That write is stored or applied too. Python runs a signal handler at almost any point of a program, so a
  `TimelogBusyError` that a handler lets out can also come out of a write that stored nothing, and reads as that write's
  own. A signal handler must not let one out: catch it in the handler, as its write is stored. A keyword whose name is a
  `str` subclass passes it on as is too: CPython, or for `append()` timelog's own argument parser, builds the
  `TypeError` for an unknown keyword with that name's `__str__` before any record is stored, and what `__str__` raises
  comes out of the write unchanged.
- Two failures raise `TimelogError` where their status would raise `SystemError`. One is `validate()` finding a broken
  invariant. The other is the OS refusing the maintenance thread (opening a background log, `start_maintenance()`,
  `with log:`): `TimelogError("could not start the background maintenance thread (OS thread limit?); ...")`. It
  succeeds again once threads are free; for many logs use `maintenance="disabled"`.
- The binding checks arguments before any engine call: `TypeError` for a timestamp that is not an integer,
  `OverflowError` for one outside int64, `ValueError` for reversed delete bounds, a timestamp below `min_ts` (the
  floor the call read, `docs/python-api.md`, Threads) or a record at `TL_TS_MAX`. The call stores nothing, but for
  the earlier chunks of an `extend()` whose input, or one of its two containers, has no `len()`, such as an iterator.

## Retry by Call

| Call | Exception | What happened | Retry |
|---|---|---|---|
| `append`, `log[ts] = obj`, `bulk_append` | `TimelogBusyError` | Every record of the call is stored | Never: a retry stores duplicates |
| `append`, `log[ts] = obj`, `bulk_append` | `MemoryError` | No record of the call is stored, but see memory exhaustion below | After freeing memory |
| `extend` | `TimelogBusyError` | Every row is stored; it comes once, after the whole input | Never: a retry stores duplicates |
| `extend` | `ValueError`, `TypeError`, `OverflowError`, `MemoryError` or an error from the input, with no note | No row is stored, unless its note went missing, as it can under memory exhaustion, near the stack's end or after a signal. The error does not show that, so count the window before the call and check it after any error with no note, see below | Only the rows of the input after the first N the check counts, once the cause is fixed, when no row was skipped |
| `extend` | The same errors, with a note | The note (PEP 678) gives the count N of rows stored: `extend(): N record(s) from this iterable were committed before this error`. It is always the call's own: a note that an `extend()` run by the input left on its error is dropped | Only the rows of the input after the first N, once the cause is fixed, when no row was skipped and the log was not closed since the call's first commit: it holds those N rows. A log closed since then holds none of them: replay the whole input into the reopened log, after checking what it holds |
| `extend` | `TimelogError` that names the lifecycle rule, "the log was closed during this call" or "closed and reopened", alone or raised from the call's own error, `TimelogBusyError` included | Code the call ran, or another thread, closed the log during the call, and maybe reopened it: the N rows the message counts went with the closed log, and a reopened log holds none of them (`docs/python-api.md`, Threads). The call's own carries no note: one with an `extend()` note is another `extend()`'s that code the call ran let out, its message counts that call's rows, and the note gives this call's N | The whole input, into an open log, once the code that closed it, and any error it was raised from, are fixed. With a note: only the rows of the input after the note's N, once the cause is fixed, when no row was skipped and the log was not closed since the call's first commit. When the input, or an `extend()` it ran on the same log, closed it after that commit, the N rows went with the closed log: replay the whole input into the reopened log, after checking what it holds |
| `extend` | `TimelogError` raised from the input's error, or from one raised while it was copied, with or without a note | Neither that error nor a copy of it could take the note, see below; the note gives N as above | Only the rows of the input after the first N, once the cause is fixed, when no row was skipped and the log was not closed since the call's first commit, as above |
| `delete_range`, `delete_before`, `delete`, `cutoff`, `del log[...]` | `TimelogBusyError` | The delete is applied | Never: a retry also deletes what was written since |
| `delete_range`, `delete_before`, `delete`, `cutoff`, `del log[...]` | `MemoryError` | Nothing is applied, but see memory exhaustion below | After freeing memory |
| `flush`, `maint_step` | `MemoryError` | The step's inputs stay in place: no record is lost | Call again |
| Reads: iteration, slices, `len()`, `in`, `stats()`, navigation, exports | `MemoryError` | The log is unchanged. A reader that raised it after it fetched a row or a span is closed | Start the read again |
| Any other call | `ValueError`, `TypeError`, `OverflowError` | A bad argument: the call changed nothing | After fixing the argument |
| Any write | `TimelogError` raised from a `TimelogBusyError`, or from an exception group that holds one or an error with another `extend()`'s note, or that is too deep or too large to search, or from an error whose notes it does not read, see below | Code the write called made another write, which is stored, ran another `extend()`, or let out such a group or error. This one stored nothing, but the rows an `extend()` note names | This write, after the first N rows once the cause is fixed, when the log was not closed since the call's first commit; never the other write |
| Any call | `TimelogError` | See the mapping above | After fixing the state, such as reopening the log or closing its readers |
| Any call | `SystemError` | See the mapping above | Do not loop: report it |

- `TimelogBusyError` comes only under `busy_policy="raise"`, the default (see `docs/configuration.md`, "Backpressure").
  `flush`, `compact` and `maint_step` do not raise it. `compact` only records the request: on an open log it raises
  nothing of its own, only what a signal handler raises during the call.
- `extend()` never changes an error that other code can hold, such as the exception a failed
  `concurrent.futures.Future` raises to every caller of `result()`, but for the note it put on a
  stop while only it held it, which comes off in place after a reopen, even when code took the
  stop since, unless the input's close raises: the stop then keeps that note in the chain of what
  comes (`docs/python-api.md`, Threads). When the call must add its note or drop another
  call's, it raises a copy of the same type that only it holds. The copy keeps the error's other notes, adds the
  call's own, and has the original as its `__cause__`. Making it runs the type's copy code once more, as
  `copy.copy()` runs it: `__copy__`, a `copyreg` reducer, or `__reduce_ex__` and whatever it calls, such as
  `__reduce__`, `__init__` or `__setstate__`. An error that only the input holds, such as one it builds in its
  `raise` statement, is raised itself with the note. One it binds to a name before the raise, as in
  `err = FetchError(url, 503); raise err`, counts as held: its traceback keeps the input's frame, which holds the
  name. It comes as a copy, or as `TimelogError` when its class cannot be copied. To keep its type, raise it
  unbound, or give its class an `__init__` that passes its arguments on to `Exception.__init__`, so its `args`
  rebuild it. A free-threaded build also counts as held by other code an error that another
  thread made or that a weak reference names. Before 3.14 it cannot tell at all, so there an error that must change
  comes as `TimelogError`, with no copy made, but a plain `MemoryError` as a fresh one. A delete whose bound or step
  raises a held error with another `extend()`'s note drops that note by the same steps: a copy without it, or
  `TimelogError`, raised from the error.
- When neither the error nor a copy of it takes the note, `extend()` raises `TimelogError` with it, from the original.
  `copy.copy` may make no copy, as for an exception whose `__init__` takes other arguments than its `args`, or one
  other code holds, such as a cached instance. Or the error refuses the note: a frozen dataclass, a read-only
  `__notes__`, a `__notes__` that is not exactly a list, or a `__setattr__` that drops it. Any write reads an error's
  notes only from an exact list in its own `__dict__`, where none of its code runs, so an error whose class overrides
  attribute access, assignment or deletion or defines `__notes__`, or whose `__notes__` is not exactly a list, comes
  as `TimelogError` raised from it, alone or in a group, even with no note to add or drop. This rule assumes no code
  forges or hides a note on purpose, such as a `__dict__` key that equals `"__notes__"` only sometimes, or a dropped
  note's `__del__`: such code could delete rows directly too. An exception that is not an `Exception`, such as a
  framework's own stop, takes the same steps: one that cannot be copied comes as `TimelogError`, which an
  `except Exception` clause takes.
- An exception group whose member, at any depth, carries another `extend()`'s note, such as a task's failed
  `extend()` of another log, comes as `TimelogError` raised from it, with the call's own note, as a group with
  another write's `TimelogBusyError` does: `except*` hands a handler that member, and its note is not this call's.
  An `except*` handler finds the call's note on the group it gets when `extend()` raised a group, else on the error
  in that group.
- An exception that is not an `Exception`, such as `KeyboardInterrupt`, `SystemExit` or `asyncio.CancelledError`,
  raised while the copy is made comes in the error's place and takes the note by the same rules: itself when only
  `extend()` holds it, else a copy of it, else `TimelogError` raised from it. The stop that only `extend()` holds,
  or the copy, has the input's error as its `__context__`. An `Exception` raised there, such as a signal handler's
  `TimeoutError`, means no copy: it is the `__context__` of the `TimelogError` that comes. The copy and that
  `TimelogError` also have a `__cause__`, so a traceback or `logging.exception` prints the cause and not this
  `__context__`: read the attribute. When the copy of the C stream's error also closed and reopened the log, the
  note would count rows that went with the closed log: such a stop comes with no note, and any other error that
  comes gives way to the lifecycle rule's `TimelogError`, raised from it. An error the input's close raises, or its
  copy, comes with no note instead (`docs/python-api.md`, Threads).
- Rows skipped under the deprecated `extend(..., insert_on_error=True)` are not in N, so such a call cannot be resumed
  after N: convert the timestamps before the call. When their `RuntimeWarning` is an error
  and replaces another error of the call, it carries that error's note, but none when the
  log was closed and reopened since the first commit (`docs/python-api.md`, Threads).
- Memory exhaustion, the binding: it raises `MemoryError` itself from a call that stored rows only with their note,
  unless the note cannot be built or taken, as below. A write that met backpressure under `busy_policy="raise"` is
  stored, so when its `TimelogBusyError` cannot be built, the write returns normally and `busy_events` counts it. The
  `extend()` note of a plain `MemoryError` goes on a fresh one raised from the original, because CPython can hand one
  `MemoryError` object to many calls. When the note cannot be built, or no error can take it, the error comes without
  it, or CPython's shared `MemoryError` comes in its place: a note can be missing, never another `extend()`'s.
- Memory exhaustion, CPython: it can replace an exception it is unwinding, or one a signal handler raises, with
  `MemoryError`, or end the call in `SystemError: error return without exception set`, and may drop the original: a
  `TimelogBusyError`, a `KeyboardInterrupt` or any other signal handler's exception that came after the write was
  stored, under any busy policy, an `extend()` error with its note. On 3.12 it can drop an error raised in a
  generator, so that `extend()` returns as if the input ended, every row read before the error stored: the input's
  own error, or, when the input is not sized, that of timelog's check of a row. When the check of a sized input ends
  so, `extend()` raises `MemoryError` before it stores a row (F-297). On 3.12 its `copy.copy` can also keep the error
  it copied alive, so a held error that `extend()` copied can stay alive with its traceback (F-335). So a
  `MemoryError` or `SystemError` from any
  write, and an `extend()` error without its note, do not prove that nothing changed. Check the log before any other
  write, holding what serializes your writes from the call to the check: `len(log[t1:t2])` over the call's
  timestamps, or whether a delete's range is empty. Count the window before the call too: the rows a failed call
  stored are the first ones of its input, the count now minus the count before, so retry only the rest, as the
  example at the end of this page does. That holds only when no row was skipped and no other write or delete changed
  the window between the counts: hold what serializes your writes from the first count to the second. CPython can
  also crash the process there, in its own code, such as a warning's display or, on a free-threaded build, a call
  that lacks an argument, an import or a class statement, and so can numpy's own import, which
  `to_numpy()` makes on its first call: a loader that may run out of memory imports numpy first. There `to_numpy()`
  can also raise numpy's own `TypeError`, which is no bad argument. On a free-threaded build timelog's own code builds
  no list that CPython's `PyList_New` can crash in. The copy of a held error still can crash there, in the class's
  own copy code or in CPython's: a `__copy__`, `__reduce__` or `__init__` that builds a list, constructor arguments
  that are not an exact tuple, a stock `ExceptionGroup` made from a sequence that is no list or tuple, or a class
  whose `args` cannot rebuild it (F-295). CPython can also leave a Python-level buffer exported there. When
  `bulk_append()` is given an object whose class defines `__buffer__` in Python and the call fails with
  `MemoryError`, the memoryview that method returned can stay exported and refuse `release()`. `memoryview(obj)`
  does the same. Pass the memoryview or the array itself. On a build with a GIL, CPython 3.12
  to 3.15 can crash in a loop over a dict's `.items()` when one allocation fails. timelog's own code makes no such
  loop; your own loop can crash there, and so can a write whose input is a dict's items view, as in
  `log.extend(d.items())`: walk the keys, `log.extend([(ts, d[ts]) for ts in d])` (F-314).
- The stack's end: near it, as near memory exhaustion, a write can end in `RecursionError` in place of the error it
  would raise, with the call's note or without it, and any other `extend()` error can come without its note. There
  an error that no other code holds can also come as a copy raised from it, as a held one does. So a
  `RecursionError` or `MemoryError` from a write, and any `extend()` error without its note, do not prove that
  nothing was stored: check the log as above before a retry. Count the window before the call: the rows a failed
  call stored are the first ones of its input, the count now minus the count before. That holds only when no row was
  skipped and no other write or delete changed the window between the counts: hold what serializes your writes from
  the first count to the second.
- Ctrl-C: `extend()` takes one after each chunk of 1,024 rows it stores and at the input's end, and its note counts
  the rows stored. A `KeyboardInterrupt`, or any exception a signal handler raises, can also come just after a write
  finished, while it frees its input or returns: the write is then stored, and no note says so. So a
  `KeyboardInterrupt`, or any other exception a signal handler raises, with no note, does not prove that nothing
  changed: check the log as above before any retry. Count the window before the call: the rows a failed call stored
  are the first ones of its input, the count now minus the count before. That holds only when no row was skipped and
  no other write or delete changed the window between the counts: hold what serializes your writes from the first
  count to the second.

A loader that may meet such an error holds its writes' lock from the first count to the second, counts the window
before each call, then retries only the rest of its input:

```python
import threading

from timelog import Timelog

log = Timelog(maintenance="disabled")
log.extend((t, "earlier") for t in range(1, 3000, 2))   # the window already holds 1,500 rows
rows = [(t, "new") for t in range(0, 3000, 2)]          # this call's input: 1,500 rows
lock = threading.Lock()   # a second writer of the log takes the same lock


def source():   # an input that fails after 1,100 rows
    yield from rows[:1100]
    raise ConnectionError("source lost")


with lock:
    before = len(log[0:3000])   # count the window before the call
    try:
        log.extend(source())
    except ConnectionError:
        stored = len(log[0:3000]) - before   # the first rows of the input, with a note or without one
        print(stored)  # 1024
        log.extend(rows[stored:])            # retry only the rest
print(len(log[0:3000]))  # 3000
log.close()
```
