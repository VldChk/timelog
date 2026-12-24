# Release Notes

What each release changed. A release's entry starts with what its upgrade asks
of you. Deeper behavior contracts live in `docs/python-api.md`, `docs/configuration.md`, and
`docs/performance.md`.

## 1.5.0

Focus: the correctness, concurrency and performance fixes from the October 2026
review of 1.4.0.

Validation matrix green: the rigor tier of `demo/ci/validate_matrix.py`, the full
tier with long oracle, fuzz and durability budgets, ran on a private commit with
every leg but two: mutation testing, which moves to 2.0, and perf, in whose place
`benchmarks/ab.py` compared this release with 1.4.0. This tag's tree differs from
that commit's only in `lab/`, in a time limit on one test's `nm` call (F-490) and
in the lines that say so (`docs/testing-and-ci.md`).

Performance against 1.4.0, on one machine (tables, conditions and the comparison
with plain lists: `docs/performance.md`): `bulk_append()` is 1.51 times faster,
`extend()` of an iterator 1.63 times and creating a point iterator 1.15 to 1.23
times. A run of deletes in time order no longer grows with the deletes pending: 79
times faster over 100,000 of them. A delete that lands before pending ones still
shifts them. Point lookups and counts grow only with the logarithm of the L1
segments. A count still visits each segment of its range that a pending delete
covers, once a compaction has written L1 after the delete. A full collection
with 1M dicts in a log now costs about what it costs with a list. A single
`append()` is 8 to 11 % slower with another log in the process. While a log's payload table grows
into memory the process has not used, it takes 9 to 17 % less time, since that table takes
fewer page faults. On a log at a steady size an append runs about 80 more
instructions in the extension than in 1.4.0. Other calls are slower than in
1.4.0. `delete_before()` is 11 to 18 %
slower, `len()` and `stats()` 5 to 11 %, and `next_ts()` up to 4 %. A count over
sealed memruns that hold out-of-order runs is 5 to 11 % slower on this release's code
(`benchmarks/ab.py`'s `count_sealed_ooo`, a noisy row; up to 20 % on the November tree),
where 1.4.0 could count deleted rows. The maintenance of a dense stream after a sparse
history is 5 to 8 % slower (`backfill_dense`).
On a free-threaded build `next_batch(1)` takes about 18 % more time than in 1.4.0 and
`next_batch(8)` about 14 % more (3.14.3t; other small sizes were not timed): its list
starts with one item and grows, F-295's fix for a crash in CPython. Per row, a scan in
batches of 4,096 costs about what it did in 1.4.0.
Each snapshot now costs two more atomic operations, one at its acquire and one at its release (F-347): not timed here.

### Upgrading from 1.4.0

Most code keeps working. The lists below name what can break or change, and what to do. Any change in the later
sections that these lists do not name needs nothing from you. The Python block at the end of the first two lists
runs in the test suite (`python/tests/test_docs_examples.py`), so its steps do what they say.

**Python: code that raises now**

- No record may sit at `TL_TS_MAX`. `append()`, `log[ts] = obj`, `extend()` and `bulk_append()` raise
  `ValueError` at `2**63 - 1` (`sys.maxsize`). The call stores nothing, but `extend()` keeps the chunks stored before
  that row, counted in the note, when its input, or one of its two containers, has no `len()`, such as an iterator.
  To do: stamp far-future records `TL_TS_MAX - 1`.
  `TL_TS_MAX` stays valid as a query or delete bound, and `page_spans(t1, None)` is the open end.
- `extend()` raises on an invalid timestamp, as `append()` does. A `bool`, `float`, `str`, `None` or `datetime`
  raises `TypeError`, a value outside int64 `OverflowError`. 1.4.0 skipped those rows with a `RuntimeWarning`. To do:
  convert timestamps to integers in the log's `time_unit` before the call. Until 2.0, `insert_on_error=True` keeps
  the skipping.
- `extend()` of a list or tuple, or of two sized containers, stores nothing when a row is bad. To do: drop any code
  that skips the rows 1.4.0 had committed before it retries; send the corrected input whole, unless the error carries
  an `extend()` note: an error from the objects container of `extend(timestamps, objects)`, a warning raised as an
  error or a `MemoryError` can come after chunks are stored, and the note counts them; send only the rows after that
  count, when the log was not closed since the call's first commit. An iterator still commits chunk by chunk, and
  the exception's note counts what stands. `extend()` takes its
  inputs positionally only. A list is held for the call, up to about 96 bytes a row, 120 on 3.14t
  (`docs/python-api.md`): for a load near the memory limit, pass `iter(rows)`.
- `extend()` under `busy_policy="raise"` stores its whole input, then raises `TimelogBusyError` once if any chunk met
  backpressure. To do: drop any code that resends the rest of the input after a busy error. A resend now duplicates
  records.
- `extend(..., insert_on_error=False)` is no longer one all-or-nothing batch, as 1.4.0 documented it. A sized
  input is checked whole, then stored chunk by chunk: an error after the check, from the objects container of
  `extend(timestamps, objects)`, a warning raised as an error or a `MemoryError`, leaves the chunks stored before it,
  counted in the note. To do: retry only the rows after the note's count, when the log was not closed since the
  call's first commit, or pass a typed buffer to `bulk_append()`, one all-or-nothing engine batch.
- `extend(timestamps, "ab")` raises `TypeError`. To do: pass a list or tuple of payloads.
- Configuration has new bounds (`ValueError`). `memtable_max_bytes` and `ooo_budget_bytes` are 0 or at least 256,
  `sealed_max_runs` is at most 65,536, and the adaptive `min_window` is at most `max_window`. To do: raise or lower the
  value to the bound.
- Timestamps are checked more strictly. A `bool` raises `TypeError` in `point`, `equal`, `range`, `since`, `until`,
  `next_ts`, `prev_ts`, `delete_range`, `delete_before` and `page_spans`, and `append(ts, obj, ts=X)` raises
  `TypeError`. To do: pass one integer timestamp.
- Private and raw names went. To do: read `min_ts_floor`, not `Timelog._min_ts`; call `page_spans`, not the raw
  `_timelog.Timelog.views`; pass the raw type's constructor arguments and its `extend`'s `mostly_ordered` by keyword.
- Failures that 1.4.0 hid now raise. `maint_step()` raises when its flush fails, and `validate()` raises
  `TimelogError` on a broken invariant, where 1.4.0's wheels returned `None` without checking. A refused maintenance
  thread raises `TimelogError`, not `SystemError`. To do: catch `MemoryError` around a `maint_step()` loop that must
  survive it, and call again: it is transient. Move a `validate()` out of any per-batch loop: it now walks the whole
  log, O(N).
- A log that a `fork()` child inherited reads closed there: `close()` returns at once, and every method that reads or
  changes its records raises `TimelogError` and stores nothing. To do: open a new `Timelog` in the child.
- Pickling a log or a reader raises `TypeError` at `pickle.dumps()` on every protocol. To do: export the records
  with `to_dict()`, `to_numpy()` or `list(log)`.
- Type checkers read the facade now: a `str` variable passed as `time_unit`, `maintenance` or `busy_policy` fails mypy
  and pyright, and `Timelog(**cfg)` with an inferred dict fails mypy. To do: annotate the value as `TimelogOptions` or
  the `Literal`, or `cast` it.
- Deprecated names warn with `DeprecationWarning` at your line, so `-W error` stops there, and timelog 2.0 removes
  them. To do: delete `insert_on_error=False`, now the default; replace `insert_on_error=True` and `extend_skipped` by
  converting timestamps first; replace the 13 flat
  keywords (`adaptive_<key>`, `compaction_target_bytes`, `max_compaction_inputs`, `max_compaction_windows`) by
  `adaptive={...}` and `compaction={...}`; delete `alpha`, `hysteresis_pct`, `warmup_flushes`, `stale_flushes`,
  `failure_backoff_threshold` and `failure_backoff_pct`, which do nothing since 1.5. `stats()["adaptive"]` keys
  `ewma_density`, `flush_count` and `failures` read 0, without a warning.

**Python: code that runs and does something else**

- L1 windows come from the data unless `window_size` is set and `adaptive["target_records"]` is 0 (F-216). Queries
  return the same records; what changes is how many segments hold them. To do, if you need 1.4.0's hour:
  `window_size=3_600_000` on ms data. After loading a history, call `flush()` then `compact()` before live data.
  `compaction={"max_windows": N}` now caps a step at N windows of about 65,536 records, not N hours. "The default
  window" in `docs/configuration.md` names the shapes the default does not fix, each with its lever.
- `adaptive={"target_records": N}` now sizes a window from the stored timestamps. To do: read the window back from
  `stats()["adaptive"]["window"]`, and re-tune `min_window` and `max_window` against it if you set them.
- A log opened without `time_unit` warns once (`UserWarning`) when a timestamp looks like µs or ns since 1970, and
  stores the record. A delete's bound that looks so warns too, and the delete is applied (F-338). Where a warning
  filter raises it, such as `-W error`, `append()`, `log[ts] = obj` and `bulk_append()` store nothing, a delete
  deletes nothing, and `extend()` keeps the chunks before that row, counted in the note. The warning is spent either
  way, so a write made again is stored and a delete made again is applied: for `extend()`, send only the rows after
  the note's count, when the log was not closed since the call's first commit. To do: pass `time_unit`.
- `reopen()` and `configure()` keep every option you do not pass; 1.4.0 reset them to the defaults. To do: for the
  defaults, create a new `Timelog()`; after two opens that overlap, which breaks the lifecycle rule, pass them all.
- `close()` and `stop_maintenance()` no longer flush the sealed memtables first. After `stop_maintenance()` they stay
  readable; `close()` drops them with the log. To do: call
  `flush()` before `stop_maintenance()` if your next step needs them in segments, for `views()` say.
- A `with log:` body that raises while a reader is open leaves the log closed; 1.4.0 left it open. To do: open a new
  log if your code goes on writing after such a block.
- `flush()` and `maint_step()` no longer raise `TimelogBusyError` for a publish conflict (F-044). To do: delete such
  a handler around them.
- A busy error's message now gives the retry rule. A write's adds `Do not retry this write.`, a delete's
  `Do not retry this delete: a retry also deletes what was written since.` (F-331). To do: match `TimelogBusyError`,
  not its text.
- Some `stats()` keys changed meaning. `seals_total` counts `flush()`'s own seal; `backpressure_waits` counts real
  waits; `storage.min_ts` and `storage.max_ts` bound the stored records, so a new `Timelog(min_ts=X)` reports `None`
  and a `tombstone_count` of 0;
  `compaction_selection.select_l1_inputs` counts only the L1 segments a compaction replaces;
  `compaction_publish_ebusy` and `compaction_retries` both count rebases; `adaptive.window` is filled in every mode;
  `operational.maintenance_failures` is new. To do: re-read any dashboard or alert built on them.
- `bool(log)` of a closed log is `False`, where 1.4.0 raised. `repr(log)` reads `len=N`, not `len~N`. Some
  constructor errors read differently: an unknown keyword, a string or number option of the wrong type or too large
  to convert, `min_ts` included, and a rule only the engine checks now name `Timelog()`. Tracebacks print
  `timelog.TimelogError`. To do: match exception types, not their text or module path.
- `len(it)` and `repr(it)` count on first use, so a `MemoryError` from a count comes from them, not from creating the
  iterator. `next_batch(n)` allocates for the rows it returns: to do, nothing, and `next_batch(sys.maxsize)` now reads
  the rest.
- `inspect.signature(Timelog)` shows `(**kwargs: 'Unpack[TimelogOptions]') -> 'None'`. To do: read the option names
  from the keys of `TimelogOptions`.
- A write whose own code, such as an `extend()` input or a timestamp's `__index__`, lets out another write's
  `TimelogBusyError`, alone or in an exception group, raises `TimelogError` from it, its `__cause__` (F-265, F-276).
  That other write is stored; this one stored nothing but the rows an `extend()` note names, and
  `except* TimelogBusyError` no longer takes it. To do: around such a write, catch `TimelogBusyError` first, which
  means the write stands, then `TimelogError`, and resume after the note's N when the log was not closed since the
  call's first commit; never retry the other write.
- `extend()` never changes an error other code can hold, such as a failed `Future`'s,
  but for the note it put on a stop while only it held it, which comes off in place
  after a reopen, even when code took the stop since, unless the input's close raises:
  the stop then keeps that note in the chain of what comes. When it must add its note, it
  raises a copy of the error's type, or `TimelogError` when no copy can take the note, raised from the error (F-270,
  F-272, F-273). An error the input binds to a name before it raises it counts as held (F-279). To do: around
  `extend()`, catch `TimelogBusyError` first, which means the write stands, then `TimelogError` beside your own
  types; read the note on what comes and the original in `__cause__`. To keep a type, raise the error unbound, or
  give its class an `__init__` that passes its arguments on.
- An exception group from `extend()`'s input whose member carries another `extend()`'s note comes as `TimelogError`
  raised from it, with the call's own note (F-281). To do: catch `TimelogBusyError` first, which means the write
  stands; read N from what `extend()` raised, never from a member of its `__cause__`.
- An error whose class overrides attribute access, assignment or deletion or defines `__notes__`, or whose `__notes__`
  is not exactly a list, comes from any write as `TimelogError` raised from it (F-294). That holds alone or in an
  exception group, even with no note to add or drop. Examples are `urllib.error.HTTPError`, a frozen dataclass and an
  attrs class with `frozen=True` or validators; 1.4.0 raised each as itself. To do: catch `TimelogError` beside your
  own types and read the original in `__cause__`.
- A single `append()` costs 8 to 11 % more than in 1.4.0 while another log is alive in the process, because it registers
  its payload in the same lock hold as the engine insert. While a log's payload table grows into memory the process
  has not used, it costs 9 to 17 % less: that table takes fewer page faults. A log at a steady size takes no page
  faults on either version, and there an append runs about 80 more instructions in the extension
  (`docs/performance.md`). Batch writes cost less: `bulk_append()` 1.51 times, `extend()` of an iterator 1.63
  times. To do: on a hot path that holds rows
  anyway, use `bulk_append()`.

```python
import warnings

from timelog import TL_TS_MAX, Timelog, TimelogBusyError


def raised(call, *args, **kwargs):
    try:
        call(*args, **kwargs)
    except Exception as exc:
        return f"raises {type(exc).__name__}"
    return "no error"


log = Timelog(time_unit="us", maintenance="disabled")

# The far-future stamp is TL_TS_MAX - 1, and a delete up to TL_TS_MAX reaches it.
print(raised(log.append, TL_TS_MAX, "far"))           # raises ValueError
log.append(TL_TS_MAX - 1, "far")
log.delete(0, TL_TS_MAX)
print("after the delete:", len(log))                  # after the delete: 0

# extend() raises as append() does, and a bad row in a list stores nothing.
print(raised(log.extend, [(1, "a"), (2.5, "b")]))     # raises TypeError
print("after the bad list:", len(log))                # after the bad list: 0
log.extend([(1, "a"), (int(2.5), "b")])
print("after the fixed list:", len(log))              # after the fixed list: 2

# Until 2.0, insert_on_error=True keeps 1.4.0's skipping, and says it goes.
with warnings.catch_warnings(record=True) as caught:
    warnings.simplefilter("always")
    log.extend([(3, "c"), (4.5, "d")], insert_on_error=True)
print("skipping stored:", len(log))                   # skipping stored: 3
print("warned:", DeprecationWarning in [w.category for w in caught])  # warned: True

# Open ends: None in page_spans(), TL_TS_MAX as a bound.
log.flush()
print("same spans:", len(list(log.page_spans(0, None))) == len(list(log.page_spans(0, TL_TS_MAX))))  # same spans: True
log.close()

# reopen() and configure() keep what you do not pass.
log.configure(memtable_max_bytes=2**20)
print("still:", log.time_unit)                        # still: us
log.close()

# Configuration bounds.
print(raised(Timelog, memtable_max_bytes=255))        # raises ValueError

# A busy extend() stored its whole input: do not resend it.
busy = Timelog(time_unit="ms", maintenance="disabled", memtable_max_bytes=256, sealed_max_runs=1)
print(raised(busy.extend, [(i, "x") for i in range(5000)]))  # raises TimelogBusyError
print("stored:", len(busy))                           # stored: 5000
busy.close()

# One knob keeps 1.4.0's hour on ms data; without it, the window comes from the data.
hourly = Timelog(time_unit="ms", maintenance="disabled", window_size=3_600_000)
print("window:", hourly.stats()["adaptive"]["window"])  # window: 3600000
hourly.close()
```

**C API and builds**

- `tl_append()` and `tl_append_batch()` return `TL_EINVAL` for a record at `TL_TS_MAX` and store nothing. To do: stamp
  `TL_TS_MAX - 1`. `[t1, TL_TS_MAX)` still covers every record from `t1` on.
- `tl_stats_t` gains `maint_failures` at its end, and the shared library's soname is now
  `libtimelog.so.<major>.<minor>`. To do: rebuild C code. An old binary run against the new shared library has 8 bytes
  written past its `tl_stats_t`. Wheels are unaffected.
- `tl_maint_step()` returns the status of a failed flush instead of `TL_EOF`. To do: loop while it returns `TL_OK`. A
  loop that waits for `TL_EOF` spins on a persistent failure.
- `tl_maint_stop()` and `tl_close()` no longer drain the sealed queue. To do: call `tl_flush()` first if you need it.
- From `on_drop_handle`, `tl_flush()`, `tl_maint_step()` and `tl_maint_stop()` on any log return `TL_ESTATE`, and
  from `log_fn` or an allocator function every call that takes a log does. `tl_close()` from any of them is refused
  with one `TL_LOG_ERROR` line. In 1.4.0 most calls from an allocator inside a write or a flush hung, and
  `tl_close()` from `log_fn` or an allocator killed the process.
  1.4.0 ran them where they did not hang: from a drop that a seal or a compaction fired, `tl_flush()` returned
  `TL_OK` and `tl_maint_step()` `TL_OK` or `TL_EOF`, and `tl_maint_stop()` returned `TL_OK` on a log without a
  worker. To do: make these calls after the callback returns, on a thread of your own.
- `tl_close()` with a snapshot still open is refused: it logs one `TL_LOG_ERROR` line, frees nothing and returns, and
  the log and its worker stay as they were. 1.4.0's release build freed the log under the snapshot. To do: release
  every snapshot, then call `tl_close()`. A close that is refused and never repeated keeps the log's memory and its
  worker thread.
- A custom allocator is all or nothing, and `tl_open()` rejects a partial set with `TL_EINVAL`. To do: set
  `malloc_fn`, `realloc_fn` and `free_fn` together.
- `target_records == 0` now means 65,536, not "adaptive sizing off". To do: for a fixed window set `window_size` and
  leave `target_records` 0.
- `tl_open()` applies Python's new bounds with `TL_EINVAL`, and rejects a NaN `delete_debt_threshold`. To do: fix the
  value.
- The `tl_test_*` seams exist only in `timelog_hooks`, a test library no install ships (F-040). To do: remove any call
  to them outside the test programs.
- CMake: `TIMELOG_BUILD_DEMOS` defaults to `OFF`, `TIMELOG_STRICT_WARNINGS=ON` now reaches the binding on GCC and
  Clang, and a vendored copy needs `pyproject.toml` beside `CMakeLists.txt`. To do: pass `-DTIMELOG_BUILD_DEMOS=ON` for
  the native benchmark; turn strict warnings off if your compiler warns in the binding; vendor the file.
- `cmake --install --component core` refuses a sanitized build. To do: install from a Release build.
- A project that embeds timelog with `add_subdirectory()` keeps its own build type and gets no sanitizer. To do: set
  `CMAKE_BUILD_TYPE` in the parent if it relied on timelog forcing `Release`.
- A build needs CMake 3.21 or later. 1.4.0 declared 3.15, but its C17 setting is new in CMake 3.21 and the
  binding's FindPython3 components in 3.18. To do: install CMake 3.21 or later; pip's isolated build fetches it
  when the host's is older.
- A source build needs scikit-build-core 0.11 or later, which pip fetches. To do: raise it if you pin build
  requirements yourself. The sdist holds only what builds and tests the package: take `docs/` and `demo/` from a
  checkout.

Memview capture now always holds `writer_mu`: the retry and the locked fallback that 1.4.0 carried are gone,
since every capture held that lock already. No call, status or result changes, so this one needs nothing from you.

### Windows, macOS and arm64

Local validation runs on Linux on x86-64 only. GitHub's jobs ran the sources of commit 14ecca1f on the other
platforms on 20 Dec 2026, for pull request #26: run 50643596475 of `tests-pr.yml` and the runs beside it. Later
commits change only the documentation and one test's time limit (F-490, below).

- Windows, MSVC: the test jobs on CPython 3.12 to 3.15 passed the core's C tests, the binding's C tests and the
  Python tests. The core's Debug build passed its tests in `core-debug-windows`. The Windows subinterpreter and
  benchmark methodology jobs passed. One core test failed now and then on these runners, on 3.12, 3.13 and
  3.15 (F-394): `f104_switch_beside_readers` did not wait for its two reader threads, and Windows could start them
  after the writer had set its stop flag. It now waits for a scan by each before it writes, and stops them
  after the switch. No outcome of the library failed.
- These builds compile the mutex owner check as a relaxed atomic (F-035) and `TL_ASSERT`'s string under `/WX`
  (F-040). MSVC Release builds compile without a C4702 pragma (F-112) and an `<intrin.h>` include (F-117).
- On Windows, `sealed_wait_ms` or `maintenance_wakeup_ms` at 4,294,967,295 ms waits 49.7 days, not forever (F-036).
  The Windows jobs ran its test, which waits at that value and ends at a signal. No run waits the 49.7 days.
- macOS on Apple silicon: the test jobs on 3.12 to 3.15 built the binding without `_POSIX_C_SOURCE`, as F-258
  changed, and passed the C tests and the Python tests. One Python test failed now and then on these runners, on
  3.12 and 3.15 (F-441): `test_f089_contains_cost_does_not_grow_with_l1_segments` timed `in` on 400 scattered keys,
  whose cache misses grow with the number of L1 segments. It now times eight keys looked up 50 times each. No
  outcome of the library failed.
- macOS wheels for x86-64 run their tests under Rosetta. At the TestPyPI dry run, on 24 Dec 2026, one Python test
  hung there (F-490): `test_f040_the_extension_carries_no_test_seams` waited on `nm`, which never answered, until
  pytest's 120 s limit ended the run. It now gives `nm` 60 seconds and then skips; the test jobs' build trees still
  run its check. No outcome of the library failed.
- macOS's timer signal lands late, and two timing bounds of the durability slice, a harness in the Python tests,
  failed there in earlier runs. The slice now counts a stream's Ctrl-C stops before the input's end, not one stop
  before its half, and on macOS as on Linux needs two of them in its 40 programs. In Release builds on macOS it
  holds no floor on how many of the timer Ctrl-Cs aimed at a write or a delete land inside that call (F-393); each
  one that lands is still checked.
- Linux on arm64: the test jobs on 3.13 and 3.14t passed natively, and so did the cp314t aarch64 wheel's build and
  tests.

Not yet proved:

- MinGW: no CI job builds it. The MinGW items under "C library, build and wheels" were checked with clang only: a
  type-check against stub Windows headers and a MinGW-target configure (F-160).
- Most wheels of the release workflows. Pull requests build three: cp313 and cp314t for Linux on x86-64, and cp314t
  for Linux on arm64. The rest, every Windows and macOS wheel among them, first build at the TestPyPI dry run before
  the tag.

### Known limitations

1.5.0 leaves the cases below as they are, as exceptions to the promises of this note, of `docs/python-api.md` and of
`docs/errors-and-retry-semantics.md`. Timelog 2.0 changes the write contract. A write's own `TimelogBusyError` still
means the write is stored or applied: never retry it. On 3.12 under memory exhaustion that error can come with
part of an `extend()`'s input unstored, as below. After the other errors below, read the log back before a retry:
`len(log[t1:t2])` over the call's timestamps, or whether a delete's range is empty, as "Retry by Call" in
`docs/errors-and-retry-semantics.md` says.

- **A signal handler's error.** A handler that writes to a log must catch what its write raises. What a handler lets
  out at the first instruction of `extend`, `delete`, `cutoff` and `del log[...]`, such as another write's
  `TimelogBusyError`, reads as that write's own, though the write stored nothing.
- After a write's last store or delete, what a handler lets out, Ctrl-C's `KeyboardInterrupt` too, passes as it is.
  The write is stored or applied, and a note on that error is another call's: read the log back.
- **Memory exhaustion.** A write's error can lack its `extend()` note, carry another call's, come wrapped twice or
  chained to an earlier error, or give way to `MemoryError` or `SystemError`. Read the log back after such a write.
  On 3.13 one failed allocation in `delete()`, `cutoff()` or `del log[...]` with a bound that raises can leave every
  later error of that thread chained to the bound's error.
- On 3.12 `extend()` can even return, or raise its busy error, with part of its input stored, and a held error it
  copied can stay alive, as CPython's `copy.copy` keeps it: read the log back.
- On a free-threaded build one failed allocation can kill the process where CPython builds a list. Such places
  include `extend()`'s copy of a held error, a call that lacks an argument, an import and a class statement. Where
  memory can run out, a build with the GIL avoids this defect.
- A `bulk_append()` that fails with `MemoryError` can leave the memoryview of an object whose class defines
  `__buffer__` in Python exported for good, as `memoryview(obj)` does. Pass the memoryview or the array itself.
- **Code that replaces timelog's or CPython's classes or methods.** What a write raises then is not promised. A
  `TimelogBusyError.__init__` that raises makes a busy write return with no error, and a base class behind `Timelog`
  that derives from the private `timelog._timelog.Timelog` runs in place of the engine's writes: read the log back.
  Its `__init__` must pass every keyword on, the private `_min_ts_floor` included: one it drops leaves the log with
  the floor it had, none on a first open and the old one on a reopen, so the log's floor can differ from
  `min_ts`: read `min_ts_floor` back.
- An error class whose copy shares its `__dict__`, as a `__setstate__` that sets `self.__dict__ = state` does, gets
  `extend()`'s note on the error other code holds. Use `self.__dict__.update(state)`.
- Code that forges or hides a note on purpose is outside the promises, and a note of yours that holds `extend()`'s
  text, then a NUL character, is dropped as another call's. Keep `extend()`'s text out of your notes.
- A read whose key or `views()` kind has a `__class__` property, or whose slice step is an `int` subclass with its own
  `__ne__`, that writes to another log lets that write's `TimelogBusyError` out as it is. The other write is stored.
- A `str` subclass as a keyword name, or as a key in an error's `__dict__`, runs its own code inside a write: CPython,
  or for `append()` timelog's own argument parser, builds an unknown keyword's `TypeError` with that name's
  `__str__`, and what that raises comes out unchanged. Use plain `str` names.
- A row whose `__iter__` raises an exception group that is also a `ValueError` or `TypeError` comes as `extend()`'s
  pairs `ValueError`, even when the group holds another write's `TimelogBusyError`. The group is its `__cause__`.
- An exception group whose list changed since it was made, or whose class has its own `split` or `derive`, can hand
  `except* TimelogBusyError` another write's busy error: read the log back.
- **A converted group's message.** An exception group with a member whose notes timelog does not read, such as
  `urllib.error.HTTPError` or a frozen dataclass, comes as `TimelogError` whose message names causes the group does
  not have. The group is its `__cause__`.
- **Threads on a free-threaded build.** Another thread that resizes the `timestamps` buffer while `bulk_append()`
  reads it can make the call store values no thread wrote. Leave the buffer alone until the call returns.
- On 3.14t another thread that changes a held error's attributes while `extend()` copies it can crash the process, as
  `copy.copy()` of that error does without timelog. Change no error while a write may raise it.
- **A manual reimport.** After a reimport that drops timelog from `sys.modules`, the two copies do not know each
  other's error classes: a `TimelogBusyError` of one passes through a write of the other as it is, and while
  `timelog._api` stays loaded a bad bound to a new log's delete raises `TypeError` about `_renote`. Import timelog
  once.

### What changed

#### Writes and `extend()`

- Writing at `TL_TS_MAX` (`2**63 - 1`, such as `sys.maxsize`) now raises
  `ValueError`: `append()`, `log[ts] = obj` and `bulk_append()` (its whole
  batch) store nothing; `extend()` takes it as an invalid timestamp, so a sized
  input, or two sized containers, stores nothing, and any other input keeps the
  chunks before that row, counted in the note. Such a record could
  never be deleted: in 1.4.0 `del log[:]`, `cutoff()` and `delete(t1, t2)` all
  stopped below it, only `close()` dropped it, and `views()` and `view()` left
  it out. `TL_TS_MAX - 1` is the largest
  record timestamp; every delete now reaches every record, and every span
  query every flushed record.
  `page_spans(t1, None)` (new: `None` is the open end) gives what
  `page_spans(t1, TL_TS_MAX)` gives.
  C API: `tl_append()` and `tl_append_batch()` return `TL_EINVAL` there and
  store nothing, the whole batch included. `TL_TS_MAX` stays valid as a query
  or delete bound, so `[t1, TL_TS_MAX)` covers every record from `t1` on.
- `extend()` now raises on an invalid timestamp, like `append()`: a `bool`,
  `float`, `str`, `None` or `datetime` timestamp raises `TypeError`, one
  outside int64 `OverflowError`. 1.4.0 skipped such rows with a
  `RuntimeWarning`, so float epoch seconds or datetimes stored nothing without
  an error. `insert_on_error` is deprecated (`DeprecationWarning` at the
  caller's line) and timelog 2.0 removes it with `extend_skipped`, whose read
  warns the same way; until then
  `insert_on_error=True` keeps skipping with the `RuntimeWarning`, and
  `insert_on_error=False`, now the default behaviour, also accepts an iterator
  (1.4.0 raised `TypeError`). On a closed log `extend()` raises `TimelogError`
  before it checks a row.
- `extend_skipped` and the skip warning count the rows that
  `insert_on_error=True` skipped before an error that stops `extend()`; 1.4.0
  lost them.
- `extend()` validates a sized input (a list, a tuple, the timestamps of
  `extend(timestamps, objects)` when both containers are sized) whole before
  storing it: a bad row (below `min_ts`, not a pair, an invalid timestamp) now
  stores nothing. The objects container is read as the rows are stored: an
  error from it, or a `len()` of it that differs from what it yields, comes
  after the chunks stored before it, counted in the note; under
  `insert_on_error=True` it comes before any row is stored. 1.4.0 had
  already committed `floor(k/1024)*1024` rows, so a retry after fixing the row
  duplicated them. An iterator is still stored chunk by chunk; an error after
  a commit now carries a note with the number of records committed. A sized
  input whose `len()` differs from the rows it yields raises `ValueError` and
  stores nothing; 1.4.0 returned with the rows it yielded, so two containers
  that both said 2 and yielded 1 stored 1 row (F-007).
  `extend()` takes its rows, or its timestamps and objects, positionally only,
  and the raw `_timelog.Timelog.extend` takes `mostly_ordered` only as a
  keyword. Checking a sized input whole holds it for the call, where 1.4.0
  held no row (Python heap per row, 64-bit CPython 3.13; up to twice as much
  on 3.14t): a list of `(int, obj)` pairs about 8 bytes, about 64 when the
  rows are lists, not tuples, and about 96 when each timestamp needs
  converting (`numpy.int64`): both take a new pair per row;
  `extend(timestamps, objects)` about 8 bytes, the checked timestamps
  only, or 40 for converted ones.
- `extend()` under `busy_policy="raise"` now stores its whole input and then
  raises `TimelogBusyError` once if any chunk met backpressure. 1.4.0 stopped at
  the first busy chunk and dropped the rest of the input; under
  `insert_on_error=False` it stored the whole input and raised nothing.
- `extend(timestamps, "ab")` raises `TypeError`: a `str` or `bytes` objects
  container is rejected, as in `bulk_append()`; 1.4.0 stored one record per
  character.
- Raw `_timelog.Timelog.extend`: an item whose timestamp conversion raises
  propagates that error, and `__index__` runs once per item; 1.4.0 cleared the
  first error and converted again.
- Raw `_timelog.Timelog.extend` raises `ValueError` for a row below the `min_ts` floor, as `append()` does. It
  stores no row of an exact list or tuple; another iterable keeps the chunks before that row, counted in the note.
  It stored such rows: only the facade's `extend()` checked the floor (F-327).
- `log[ts] = obj` is the C `append(ts, obj)`, without a Python layer; its
  errors read like `append()`'s. `extend()` of a list still checks each row in
  Python before the engine stores it; an exact `(int, obj)` tuple passes as it
  is, with no conversion and no new tuple.
- A float or datetime timestamp gets one `TypeError` text from every method:
  `log[ts]`, `at()`, `in`, the deletes, `views()` and `extend()` give
  `append()`'s. A subclass of `datetime`, such as `pandas.Timestamp`, gets
  the plain `TypeError` there, as from `append()`; 1.4.0 gave those facade
  methods the hint for it.
- A `datetime.date` timestamp gets a hint of its own from every method,
  `int(datetime.datetime.combine(d, datetime.time(),
  datetime.timezone.utc).timestamp() * 1000)` with `time_unit='ms'`, the
  milliseconds of its midnight in UTC. 1.4.0's `append()` gave it the
  datetime hint, whose `dt.timestamp()` a date does not have (F-377).
- `point`, `equal`, `range`, `since`, `until`, `next_ts`, `prev_ts`,
  `delete_range`, `delete_before`, `page_spans` and the raw
  `_timelog.Timelog.extend` reject a `bool` timestamp with `TypeError`, as
  `append()` and `log[ts]` already did; 1.4.0 read `True` and `False` as 1
  and 0. A float or datetime timestamp there gets the hint `append()` gives,
  and a value outside int64 the same `OverflowError` text.
- A timestamp of more than `sys.get_int_max_str_digits()` digits, 4,300 by default, raises `OverflowError` from every
  method, as the docs say. Its text printed the value, so CPython's `ValueError` for the digit limit came instead,
  and `extend(insert_on_error=True)` raised where it skips. The text leaves out an int too large for a float (F-327).
- `append(ts, obj, ts=X)` raises `TypeError` (the timestamp is given twice);
  1.4.0 ignored `ts=X` and stored the record at `ts`. `ts=None` is still
  accepted.
- A write that fails with `MemoryError` because the log cannot grow its
  payload table stores nothing, but `extend()` keeps the chunks stored before
  the failed one, of a list as of an iterator, counted in the note; `close()` no
  longer warns about handle-tracking degradation afterwards. 1.4.0 stored the records, kept their
  payloads alive after `close()` and only emitted that `ResourceWarning`.
- A delete that the engine refuses with `MemoryError` changes nothing; 1.4.0
  could apply part of it and leave every later flush failing. A `MemoryError`
  that a signal handler raises can come from a delete that is applied: check
  the range.
- Deletes in time order no longer slow down as earlier deletes pile up before
  a flush: one costs O(log T + k) for T pending tombstone ranges, k of them
  touched; a delete that lands before pending ones still shifts them once,
  O(T). 1.4.0 paid O(T) per delete and O(k x T) for one `delete_before()`
  over k earlier deletes.
- Out-of-order appends no longer slow down after a delete covers records
  still in the out-of-order buffer: the buffer keeps flushing into sorted
  runs at its chunk size and drops the deleted records on the way; their
  `on_drop_handle` callbacks still fire at the next seal. 1.4.0 skipped that
  flush and rescanned the whole buffer on every append until the memtable
  sealed, quadratic in the appends (worst under `Timelog.for_bulk_ingest()`).
- Known cost: while another log is alive in the process, a single `append()`
  is 8 to 11 % slower than in 1.4.0 (each write registers its payloads before
  the engine insert, in the same lock hold; a write of more than 4096 payloads
  registers them before that hold, 4096 at a time). While a log's payload
  table grows into memory the process has not used, it takes 9 to 17 % less time,
  since that table takes fewer page faults. That is the case
  `benchmarks/accepted.txt` signs at a ceiling of 1.10. A log at a steady size
  takes no page faults on either version, and there an append runs about 80
  more instructions in the extension. `bulk_append()`
  is 1.51 times faster on 3.13 and 1.38 on 3.14t.
- Under `busy_policy="raise"`, a write whose `TimelogBusyError` cannot be built returns as stored, and
  `busy_events` counts it. 1.4.0 raised `MemoryError`, which reads as nothing stored, so a retry doubled the write
  (F-263, `docs/errors-and-retry-semantics.md`).
- The note of a plain `MemoryError` from `extend()` goes on a fresh `MemoryError` raised from it. CPython can hand
  one `MemoryError` object to many calls, so a note on it would reach later calls (F-264,
  `docs/errors-and-retry-semantics.md`).
- Another write's `TimelogBusyError` that a write's own code lets out comes as `TimelogError` raised from it. 1.4.0
  passed it on as the write's own, so rows never stored read as stored (F-265,
  `docs/errors-and-retry-semantics.md`).
- An `extend()` error carries only the call's own note: a note that an `extend()` run by the input left on it is
  dropped, under memory exhaustion too, where the call's own note can be missing (F-266, F-287,
  `docs/errors-and-retry-semantics.md`).
- `extend()` takes a Ctrl-C after each chunk of 1,024 rows it stores and at the input's end, with the note of the
  rows stored. 1.4.0 held it until a sized input was stored whole, then raised it with no note (F-267,
  `docs/errors-and-retry-semantics.md`).
- Under `insert_on_error=True`, the skip warning raised as an error while `extend()` closes its input carries the
  call's note, but none when the log was closed and reopened since the first commit (F-269, F-423,
  `docs/errors-and-retry-semantics.md`).
- `extend()` changes no error other code can hold: when it must change one, it raises a copy of its type with the
  call's note, or `TimelogError`, raised from the error. The one exception is the note it put on a stop while only
  it held it, which comes off in place after a reopen, even when code took the stop since, unless the input's
  close raises (F-270, F-425, `docs/errors-and-retry-semantics.md`).
- A warning hook's `TimelogBusyError` at `extend()`'s close comes as `TimelogError` raised from it, as at every
  other site (F-271, `docs/errors-and-retry-semantics.md`).
- An error that cannot take the note, such as a frozen dataclass or one whose `__notes__` is not exactly a list,
  comes as `TimelogError` raised from it, with the note. 1.4.0 raised it with no note, which reads as nothing
  stored (F-272, `docs/errors-and-retry-semantics.md`).
- A write reads an error's notes only from an exact list in its own `__dict__`, where none of its code runs: an error
  whose class overrides attribute access, assignment or deletion or defines `__notes__`, or whose `__notes__` is not
  exactly a list, comes as `TimelogError` raised from it, alone or in a group, even with no note to add or drop. Such
  code could answer otherwise near the stack's end, and a loader then resumed after rows never stored (F-294,
  `docs/errors-and-retry-semantics.md`).
- A copy that `copy.copy` hands back from a cache counts as held, so the note never goes on it (F-273,
  `docs/errors-and-retry-semantics.md`).
- A Ctrl-C or `SystemExit` raised while `extend()` copies an error comes in its place, with the note. An
  `Exception` raised there is the `__context__` of the `TimelogError` that comes (F-274,
  `docs/errors-and-retry-semantics.md`).
- Such a stop that other code holds takes the steps of any held error: a copy with the call's note, raised from it,
  else `TimelogError` (F-275, `docs/errors-and-retry-semantics.md`).
- On 3.13t every error counts as held, as that build cannot tell. So an error that must take the call's note, a
  Ctrl-C or `SystemExit` too, comes as `TimelogError` raised from it, with the note. An `except Exception` clause
  takes it. A plain `MemoryError` comes as a fresh one (`docs/errors-and-retry-semantics.md`).
- An exception group that holds another write's `TimelogBusyError` at any depth comes as `TimelogError` raised from
  it, so `except* TimelogBusyError` never takes it (F-276). The facade's deletes take the C binding's notes core,
  so another `extend()`'s note on an error of a bound or a step goes, as from the C deletes, and run no code of a
  timestamp or a group before its test (F-282, F-283, `docs/errors-and-retry-semantics.md`).
- Under memory exhaustion a stored write can still end in `MemoryError` or in `SystemError: error return without
  exception set`, or, near the stack's end, in `RecursionError`: check the log before a retry (F-277,
  `docs/errors-and-retry-semantics.md`). Count the window before the call: the rows a failed call stored are the
  first ones of its input, the count now minus the count before. That holds only when no row was skipped and no
  other write or delete changed the window between the counts: hold what serializes your writes from the first count
  to the second. On 3.12 CPython can drop the input's error, or, when the input is not sized, that of the check of a
  row, and `extend()` then returns as if the input ended.
- On 3.12, under memory exhaustion, `extend()` of a sized input could return normally with rows missing: CPython
  3.12 drops a generator's error when it cannot allocate while it releases the generator's frame. One failed
  allocation was enough when the input had a bad row: the rows before it were stored. With two containers the call
  raised `zip()`'s `ValueError` instead, after its first chunk. The check now raises `MemoryError` then, before a
  row is stored (F-297, `docs/errors-and-retry-semantics.md`).
- A signal handler must not let a `TimelogBusyError` out. Python runs a handler at almost any point, so that error
  can come out of a write that stored nothing and read as that write's own. After any exception a handler raises,
  with no note, check the log before a retry, as after a `KeyboardInterrupt` (F-296,
  `docs/errors-and-retry-semantics.md`).
- An exception group whose member carries another `extend()`'s note comes as `TimelogError` raised from it, with the
  call's own note, as `except*` would hand a handler that member (F-281, `docs/errors-and-retry-semantics.md`).
- On a free-threaded build one failed allocation no longer crashes the process in `next_batch()`, `copy_timestamps()`,
  a span's `objects().copy()`, `to_numpy()` once numpy is imported, `bulk_append()` of objects that are not a list or
  tuple, `extend()` of a sized input, or the list `copy.copy` builds for `extend()`'s copy of a held error:
  free-threaded CPython's `PyList_New` can crash there when it cannot allocate a list's items (3.13 to 3.15, up to
  the patch release that fixes it), and timelog builds no such list. The copy takes
  `copy.copy`'s steps without its list, and 3.13t makes none, as it would drop it. The copy can still crash in
  CPython where the class's own copy code builds a list, where its constructor arguments are not an exact tuple,
  for a stock `ExceptionGroup` made from a sequence that is no list or tuple, and for a class whose `args` cannot
  rebuild it (F-295, `docs/errors-and-retry-semantics.md`).
- On a build with a GIL one failed allocation in `Timelog()` or `reopen()` no longer crashes the process. CPython
  3.12 to 3.15 crashes in a loop over a dict's `.items()` when it cannot allocate the loop's result tuple, and every
  open made such a loop. timelog walks keys now. Your own loop over `.items()`, and `log.extend(d.items())`, can
  still crash there in CPython (F-314, `docs/errors-and-retry-semantics.md`).
- `bulk_append()` copies the timestamps and gives their buffer back before it runs code of yours, such as
  `mostly_ordered`'s `__bool__` or a warning hook. Code there that resized the buffer, as `ctypes.resize()` or NumPy's
  `resize(refcheck=False)` do, made the call read freed memory and store other timestamps. The copy goes into memory
  the call already took, one more pass of 8 bytes a row: not timed here (F-333).
- A Ctrl-C still pending as `append()`, `log[ts] = obj`, `bulk_append()`, `extend()` or a delete ends raises
  `KeyboardInterrupt` from the call, which is stored, before it frees payloads the log retired; `extend()`'s note
  counts its rows. The first such payload's `__del__` took it: CPython printed it there and the call returned
  normally (F-336).

#### L1 windows

- With the default `window_size=0`, a log sizes its L1 windows from its own
  timestamps, as `adaptive={"target_records": ...}` does, at 65,536 records
  per window: the lower median of the time 65,536 records take to arrive, in
  ticks. ms, µs and ns integers get the same segments, and one far record
  never sets the window once the estimate samples three or more records; from
  two, their gap sets it (F-216, F-205). This changes how data is segmented,
  not what a query returns. 10,000 daily records make 1 L1 segment instead of
  10,000, and 20,000 hourly records 1 instead of 20,000, also written live;
  4,000,000 records at 1 kHz make 62 segments of 65.5 s instead of 2 on ms
  data, and 200,000 records one per second 4 instead of 56. Settings that
  count windows count the picked ones: `compaction={"max_windows": N}` caps a
  step at N windows of about 65,536 records, not N hours; a step always takes
  its first L0 segment, whatever that spans. 1.4.0 read its hour as 3,600,000
  ticks of any unit: 3.6 ms on ns data. Until the warm-up's first 2^20 stored
  records, a window more than 2x off can start an epoch of windows for the
  newest data; older data keeps its windows, and no record is copied. The
  windows freeze at the first compaction at or past the warm-up's end whose
  estimate finds a window; records that mostly share one timestamp find none
  (F-235). After loading a history, call `flush()` then `compact()` before
  live data: a month of minute bars, then 1,000,000 ticks at 1 kHz, keep 19
  segments, against 39,567 without the step and 721 for 1.4.0's hour. Records
  that mostly share one timestamp, such as loads stamped with one date, size
  no window: the log keeps its window until data with spacing arrives (F-235).
  "The default window" in `docs/configuration.md` counts the shapes the
  default does not fix, each with its lever: a history compacted with the live
  data, a history loaded below live data, one record dated ahead of a live
  stream, a burst in the warm-up's last compaction, phases of density inside
  the first estimate, dense data turning sparse after the warm-up, and a
  sparse history of more than 2^20 records before a stream with stragglers.
  `window_size=3_600_000` on ms data keeps 1.4.0's hour. C:
  `target_records == 0` now means 65,536, not "adaptive sizing off"; for a
  fixed window set `window_size` and leave `target_records` 0.
- Adaptive window sizing (`adaptive={"target_records": ...}`) now sizes a
  window from the stored timestamps: the lower median of the time
  `target_records` records take to arrive, in ticks of any unit, so one far
  record no longer sets it once the estimate samples three or more records;
  from two, their gap does. With one record at ts 0 beside a 100 records/s
  stream (728,001 records, target 4,096) 1.4.0 took a 229-year window and 1
  segment, now 40.96 s and 179 segments (F-221). An estimate past int64 kept
  one hour in `time_unit`: a ns stream got 3.6 ms windows and 728,001
  segments, at target 65,536 now 655.36 s and 13 (F-222). Until a warm-up of
  16 windows' worth of records ends, at most max(2^20, `target_records`), a
  window more than 2x off can start a new epoch of windows for new data; older
  data keeps its windows, and no record is rewritten. The windows freeze at
  the first compaction at or past the warm-up's end whose estimate finds a
  window.
- The adaptive `min_window`, `max_window` and `window_quantum` act on every
  log that picks its window, the default included, so they are checked for
  every configuration: a negative value or `min_window` above `max_window`
  raises `ValueError` (C: `TL_EINVAL`) also without `target_records`. 1.4.0's
  engine ignored both there; its binding already refused a negative value,
  so in Python only `min_window` above `max_window` is new. Python checks
  `alpha` for every configuration, as 1.4.0 did; the engine checks `alpha`
  and `hysteresis_pct` only with `target_records` set, as in 1.4.0.
- `stats()["adaptive"]["window"]` (C: `tl_stats_t.adaptive_window`) reports
  the window in effect in every mode, so the picked default can be read
  back; without adaptive sizing it read 0.
- A computed adaptive window below half a `window_quantum` (below 0.5
  without a quantum) now shrinks the window to one quantum instead of
  keeping the current one. A median fill time of 0, most stored records
  sharing their timestamp, still keeps it (F-235).
- A log opened without `time_unit` warns once (`UserWarning`) when a
  timestamp looks like µs or ns since 1970, above the ms value of
  9999-12-31T23:59:59.999: if so, pass `time_unit`. `TL_TS_MAX - 1`, the far
  future sentinel that replaces a write at `TL_TS_MAX`, neither warns nor
  spends the warning. The warning changes nothing; the record is stored,
  unless a warning filter raises it: then that write stores nothing, but
  `extend()` keeps the chunks before that record, counted in its note. The first such
  timestamp spends it, unless `min_ts` refuses it (F-216).
- The adaptive settings `alpha`, `hysteresis_pct`, `warmup_flushes`,
  `stale_flushes`, `failure_backoff_threshold` and `failure_backoff_pct` do
  nothing since 1.5: a call that passes any of them, as a key of `adaptive=`
  or as its flat keyword, gets one warning that names each
  (`DeprecationWarning`, at the caller's line; a
  `reopen()` too), and timelog 2.0 removes them. They are still parsed and
  validated. `stats()["adaptive"]` keys `ewma_density`, `flush_count` and
  `failures` (C: `adaptive_ewma_density`, `adaptive_flush_count`,
  `adaptive_failures`) read 0 and are deprecated (F-213). The C struct
  layouts do not change.

#### Compaction and flush

- Compaction no longer throws its merge away when the application flushes,
  however often it flushes: a `flush()` that lands during a compaction (as
  `busy_policy="flush"` and `for_streaming()` issue on backpressure, or a loop
  that flushes after each write) only adds newer data, so the finished merge
  is now published on top of it. 1.4.0 threw the merge away and started over,
  so a steady stream of such flushes could stop compaction for as long as the
  writes went on, while L0 segments and deleted payloads piled up. The price:
  a `flush()` that arrives while a compaction publishes waits for that
  publish, one or two manifest builds (each copies the segment lists) and the
  swap, and a compaction publish can wait for the `flush()` in progress.
  `flush()` and `maint_step()` no longer raise `TimelogBusyError` for a publish
  conflict.
  `compaction_publish_ebusy` and `compaction_retries` now both count these
  rebases, one manifest build each; their difference, the compaction steps
  that gave up after 3 lost publishes in 1.4.0, stays 0.
- Compaction replaces only the L1 segments it changes: those whose window
  gets new records, and those whose record span (first to last record) a
  flushed delete newer than the segment overlaps.
  1.4.0 rewrote every L1 segment between the oldest and the newest timestamp
  of the flushed data, deletes included, so `cutoff()` / `delete_before()`
  next to fresh appends rewrote the whole retained history at every
  compaction, and so did one late record.
  `stats()["compaction_selection"]["select_l1_inputs"]` (C:
  `compaction_select_l1_inputs`) now counts only these segments, the ones a
  compaction selects: each is replaced by a segment that keeps the full pages
  its window's new records cannot reach (none under a newer delete of its
  records), or kept as it is when it keeps every page and none of those
  records survives.
  The space of records whose delete is not flushed yet comes back when that
  delete is compacted, or earlier if their segment is rewritten anyway.
- Compaction keeps the full pages of a window that its new records cannot
  reach instead of rewriting the window: at each compaction an in-order
  stream now copies its new records and the window's last page, whatever the
  window's size. 1.4.0 rewrote the whole window every time (30 copies per
  record for 20M in-order records in one window). A late record copies its
  window from its page on: a compaction copies from the page of the window's
  earliest new record, so late records spread over a window keep 1.4.0's
  cost (with 1 % of 10M records in one window arriving late, at random over
  the history, and maintenance every 20,000 records: 15.2 copies per record,
  as in 1.4.0), and so does random-order data. A delete or a cutoff over a window's records
  still rewrites the window. A compaction also builds its pages as it merges
  instead of collecting each window first: one dense window of 1M
  random-order records peaks at 32 bytes per record instead of 49 (74 in all
  on 1.4.0, which also kept 25 from the unsorted batch that loaded them).
  Results are unchanged.
- A compaction that removes and re-adds many L1 segments (a delete or a load
  of late records across many sparse windows) now validates its manifest in
  O(n log n) of the segment count instead of O(n^2), with an in-tree heap sort
  that allocates nothing (the C library's `qsort` it replaces has a worst case
  that depends on the platform, and glibc's allocated a copy of the list
  outside the configured allocator). In 1.4.0 one late record in a log of
  100,000 one-record windows cost tens of billions of pointer comparisons,
  while the background worker could not flush and writes raised
  `TimelogBusyError`. A manifest build also no longer sorts the whole L1 list
  again: it merges in the segments a compaction adds, and a flush, which adds
  none, sorts nothing (1.4.0: 64,608 comparisons per flush over 10,000 L1
  segments).
- Compaction also runs once flushed deletes hold 4,096 tombstone ranges,
  however few L0 segments that is: per-event deletes (`del log[ts]`, small
  `delete_range()` calls) no longer pile up and slow every read until
  `max_delta_segments` segments arrive (for good on an idle log). Cost: each
  such compaction rewrites every window a pending delete touches; with deletes
  spread over the whole log that is every live record, once per flushed
  memtable of deletes (counted in `docs/configuration.md`).
- With compaction caps (`compaction={...}`), one `compact()` now compacts all
  L0 work over several steps: `maint_step()` keeps returning `True` until it is
  done, and the background worker keeps going. 1.4.0 did one capped step and
  left the rest.
- Compaction works with records at the edges of the timestamp range (`NaT`,
  `TL_TS_MIN`, `TL_TS_MAX - 1`), with deletes up to `TL_TS_MAX`, and with a
  non-zero `window_origin`; 1.4.0 raised from `maint_step()` and stopped
  compacting.
- Out-of-order records are sorted with an in-tree merge sort when the
  memtable flushes or seals and when a snapshot copies the out-of-order
  buffer: O(n log n) on every platform C library, and its temporary memory
  comes from the configured allocator. 1.4.0 used the C library's `qsort`.

#### Reads

- `len()`, `in` and range counts agree with iteration when a sealed,
  unflushed memtable holds out-of-order records.
- Point lookups and narrow counts no longer scan every L1 segment: they find
  the segments of their range by a binary search over L1's windows, so their
  cost grows only with the logarithm of the number of L1 segments. At 83,334
  L1 segments and 1M records, through the C API at a 2 GHz cap, a point lookup
  takes 0.95 us against 147 to 171 us in 1.4.0, 154 to 179 times faster, and a
  point count 0.83 us against 809 us, about 970 times.
- Creating an iterator (a slice, `point()`, `iter(log)`, `since()`) no longer
  counts its rows; `len(it)` and `repr(it)` count them on first use, with the
  same result. 1.4.0 counted on every creation, which grew with the L1
  segments and the pending deletes the range covers. A count that fails
  raises its error, such as `MemoryError`, from `len()` or `repr()`, and the
  next call counts again.
- `ts in log` takes the first record at `ts` instead of counting every record
  there; the answer is unchanged.
- A point lookup (`point()`, `log[ts]`, `ts in log`) holds at most 256 of the
  records at its timestamp; past that it streams them, as `equal()` does.
  `log[ts]` still returns a list of every payload there.
  1.4.0 copied all of them before it returned the first: 24 MiB for a million
  records at one timestamp.
- Open-ended reads (`all()`, `since()`, slices without an end), `min_ts()`,
  `next_ts()`, counts, `len()` and `stats()` no longer walk every L1 segment
  (one per window of the log's history): L1 is one source of a read, which
  opens its segments as it reads them, and a count takes the segments inside
  its range from sums each manifest keeps. Over 8,000 one-record segments an
  open-ended read visits 2 of them to open and return its first row, not
  8,000, and allocates 1,600 bytes, not 1.4 MB, and opens each further one as
  it reads into it; a count visits its two edge segments and two more per
  pending delete. A delete that a compaction of any window has run after still
  makes a count visit each L1 segment it covers, until a compaction applies
  it. `compact()` does not flush: call `flush()` first to apply a delete.
- `page_spans()` and `views()` over a window late in a long history no
  longer step over every earlier L1 segment: over 8,000 one-record segments a
  span of the last two visits 2 of them, not 8,000.
- `max_ts()` and `prev_ts()` no longer read every visible record below their
  bound: they search with counts, logarithmic in the gap they cross, with the
  same results. Over 8,000 records, `max_ts()` makes one count where 1.4.0
  read every record, and 100 `prev_ts()` steps back from the end make 100
  counts where it read about 785,000 records. Walking back with `prev_ts()`,
  as the `reversed()` error suggests, now costs one count a step over
  consecutive timestamps. The search starts at the last stored record: the
  part of a pending delete above it, as `del log[t:]` writes up to
  `TL_TS_MAX`, adds no count.
- Reads find the pending deletes over their range with a binary search instead
  of walking all of them. When those deletes sit in one place, such as the
  memtable, a read uses them where they are and copies nothing. When they sit
  in two or more places, as when some are flushed and later ones are still in
  the memtable, a read copies those over its range once when it opens, so
  `since()`, `min_ts()` and `next_ts()` over the whole log still grow with
  them. A count
  deducts from each part of the log only the deletes over its records. With
  100,000 point deletes pending in the memtable, a narrow count or iterator,
  `next_ts()` and `since()` do as much work as with 10,000; 1.4.0 walked them
  from the first and copied those in range. A full count, `len(log)` and
  `stats()` still pay for each pending delete over the data they count. A
  count of the memtable checks only its records under a pending delete:
  1.4.0 checked every memtable record in the range once any delete lay in
  it.

#### Memory

- A log whose records hold many distinct payload objects keeps less memory
  for them: 56 to 59 bytes per distinct payload in all in a fresh process (1
  to 3 million payloads, RSS on 3.14), against 124 to 158 in 1.4.0, which
  also kept every payload table it had outgrown until `close()`. After
  another log in the same process it can be up to twice that, 73 to 90
  bytes (112 at 700,000 payloads), against 149 to 166 in 1.4.0: glibc then
  serves the tables from its heap and keeps freed ones there for reuse. The
  table follows the payloads the log still holds: a retention window whose
  payloads are ever new objects (references into a large pool, say) no
  longer grows it, and once deletes have taken about seven in eight of its
  distinct payloads away, the next write shrinks it; `close()` frees it. It
  has room for 2^31 distinct live payloads; past that, a write that must grow
  it raises `MemoryError`, "out of memory", and stores nothing, while an
  `extend()` keeps the chunks it stored before.
- Garbage collection visits a log's payloads in the order they were first
  stored, and only the payload table's entries. 1.4.0 walked every slot of a
  hash table and visited the payloads in address-hash order, which CPython
  3.14 pays for heavily: a full collection walked them in an order with no
  locality, unlike the same dicts in a list. With 1M dicts bulk-loaded into a
  log, a full collection now takes 1.13 times what a list takes on 3.14 (31 ms
  against 28), where 1.4.0 took 25.7 times (762 ms against 30). On 3.13 it is
  1.12 times, at a spread of 0.14 (1.4.0: 5.1), and on 3.14t 1.21 times (1.4.0:
  2.1).
- `close()` releases the payloads without allocating memory. 1.4.0 needed 8
  bytes per record for it and, when that allocation failed, kept every
  payload alive without a warning.
- An unsorted `bulk_append()` (C: `tl_append_batch()`) no longer keeps
  memory after it is flushed: 1.4.0 reserved the batch in both the in-order
  and the out-of-order buffer and kept the latter's capacity for the life of
  the log (24-48 bytes per row). One million shuffled rows now peak at 73
  bytes per row and keep 16 once flushed and compacted; 1.4.0 peaked at 98
  through the configured allocator plus 24 inside libc's `qsort`, and kept 41.
- A read right after a write or a delete no longer copies the memtable under
  the writer lock: the first snapshot after one (any `point()`, `len()`,
  iterator or count) copied every in-order record not yet sealed and every
  pending delete, about 12 MB at 500,000 records, and the writer waited for
  it. Snapshots now share those records and deletes; a capture copies only
  the out-of-order buffer. That buffer is one chunk while it keeps flushing
  into sorted runs. Once 32 runs wait and the sealed queue is full, every
  out-of-order write is stored and reports busy, and the buffer grows with
  each one, without bound, until a seal succeeds.
- While a snapshot is open (a compaction or a background flush holds one
  too), the writer copies what it shares instead of changing it: a growth of
  the in-order buffer or of the pending deletes copies it (once per
  doubling), a seal that drops records copies the survivors (one that drops
  none keeps the buffer as it is), and a delete that starts before the last
  pending delete ends (`delete_before()` always does) copies the pending
  deletes, 32 bytes each; a delete after every pending one, as in a
  time-ordered upsert, does not.
- An open reader keeps the in-order buffer it shares at that buffer's
  capacity: up to 1.5x `memtable_max_bytes` at the presets' sizes while
  seals succeed, twice what 1.4.0 copied for it at worst. At those sizes a
  batch smaller than `memtable_max_bytes` can take it to 3x; at other sizes,
  or with a larger batch or a memtable that cannot seal, it can go further.
  Readers opened between two of its growths share one buffer, where 1.4.0 gave
  each its own copy (`docs/operations.md`).
- After a flush the flushed memtable is freed as soon as no open reader holds
  it; 1.4.0 kept the last one alive until the next read: 43 instead of 16
  bytes per row on an idle log after a bulk load.
- A sealed memtable waiting for its flush keeps 16 bytes per row unless a
  snapshot still reads it at the seal; 1.4.0 kept the doubled buffer of
  single appends: 24 bytes per row at a power-of-two `memtable_max_bytes`
  (every preset's), up to 32 at other sizes and after large batches.
- An open reader no longer holds back payloads written after it opened; it
  delays only payloads inserted before it and removed after it (see
  `docs/operations.md`).
- An open reader no longer holds back removed records of `None` and the other
  immortal objects (`True`, `False`, small ints): they need no release and go
  at once. Another payload object stored many times still waits, 32 bytes per
  removed record as in 1.4.0, while a reader opened after its first insert is
  open.
- `drain_batch_limit=N` now bounds every call, the first after a mass delete
  included: a call releases at most N removed payloads and checks at most
  max(N, 4096) of them against the open readers. 1.4.0 walked the whole
  backlog on every write.
- With the default `drain_batch_limit=0`, a reader that closes while another
  thread frees payloads no longer leaves the payloads it held back queued until
  the next call, as 1.4.0 could.

#### Lifecycle, threads and maintenance

- Free-threaded 3.14t: concurrent readers next to `gc.collect()` no longer
  deadlock the process.
- After `stop_maintenance()`, a write that finds the sealed queue full reports
  busy at once instead of waiting `sealed_wait_ms` for a worker that does not
  run; `backpressure_waits` no longer counts those waits. The write is stored,
  as before.
- On Windows, `sealed_wait_ms` or `maintenance_wakeup_ms` at the top of its
  range, 4,294,967,295 ms, waits 49.7 days, as on Linux and macOS; 1.4.0
  waited forever there, since Windows reads that value as "infinite".
- `maint_step()` raises when its flush fails (`MemoryError` is transient:
  call again); 1.4.0 returned `False` ("no work")
  and left the data queued. A background worker whose flush or compaction
  keeps failing now retries with backoff, at most about 10 attempts per second,
  instead of spinning a core; it logs one `TL_LOG_WARN` per failure streak
  (1.4.0: nothing, or a line per attempt) and counts the failures in
  `stats()["operational"]["maintenance_failures"]`. A failing compaction does
  not slow flushing: the worker keeps flushing while it waits out the backoff.
  An explicit `compact()` that fails with anything but busy or out-of-memory
  is counted once and dropped.
- A flush that fails after its own seal, such as a `flush()` that raises `MemoryError` or the automatic flush of
  `busy_policy="flush"`, now asks the background worker at once to flush the run it left queued (C: `tl_flush()`).
  1.4.0 left that run to the worker's timed wake-up, up to `maintenance_wakeup_ms` later. Meanwhile a write that
  found the sealed queue full could wait out `sealed_wait_ms` and report busy; its records were stored.
- `close()` and `stop_maintenance()` return after the maintenance step in
  flight; 1.4.0 first flushed every sealed memtable run and ran one compaction.
  Runs left behind by `stop_maintenance()` stay readable, and `flush()` or the next
  `start_maintenance()` flushes them; a `compact()` the stop interrupted runs
  after that start. C API: `tl_maint_stop()` ends a write's backpressure wait at once instead of letting it wait
  out `sealed_wait_ms`: the write reports busy, or, when a flush already in flight freed a slot, seals and returns as
  a relieved write does; it is stored either way. A `tl_maint_start()` that follows before the write wakes lets the
  wait go on. In Python, `stop_maintenance()` and
  `close()` from another thread wait for a write's backpressure wait, up to
  `sealed_wait_ms`, as for any long call (see `docs/python-api.md`, Threads).
- Writes and maintenance calls on one log may now come from several threads: each engine call takes its turn.
  1.4.0's docs asked you to serialize every write yourself. An `extend()` is many calls, so another thread's write
  or delete can land between its chunks of 1,024 rows. Lifecycle calls (`close()`, `reopen()`, `configure()`) still
  need your own serialization against every other use, reads included (see `docs/python-api.md`, Threads).
- Reads from one thread (`len()`, `in`, iteration, `stats()`, `min_ts()`,
  `views()`, `retired_queue_len`) no longer wait for the whole of another thread's
  `flush()`, `compact()`, `maint_step()` or `stop_maintenance()`, and on GIL
  builds the rest of the interpreter keeps running during those calls. 1.4.0
  made every such read wait for the whole call while it held the GIL, which
  froze every Python thread for as long as the call ran. A write from another
  thread still waits for the call (see `docs/python-api.md`, Threads). A Ctrl-C during one of these calls, or
  while a write waits for backpressure relief or runs the flush of
  `busy_policy="flush"`, now raises from it, where 1.4.0 could lose it in a
  payload's `__del__`; the write's records stay stored.
- A write that waits for backpressure relief (the sealed queue is full and the
  background worker has not caught up, up to `sealed_wait_ms`) no longer stops
  other threads: they run and read during the wait, and on 3.14t a garbage
  collection no longer waits for it. 1.4.0 waited inside the engine call
  holding the GIL and the log's lock. The wait, its bound and the busy outcome
  on timeout are unchanged. A write that is busy for another reason (an
  out-of-order flush refused at the run limit or by an allocation) stays busy,
  as in 1.4.0, also when its seal waited for the worker; it waits only when
  the sealed queue is full, and `backpressure_waits` counts only waits that
  started.
- A `with log:` body that raises while a reader is open (an iterator, a
  `PageSpan`, an exported memoryview) leaves the log closed: the open readers
  keep reading their snapshots, and the engine and its maintenance thread
  close when the last one ends. 1.4.0 left the log open. When the body
  succeeds, `__exit__` still raises the `close()` error and the log stays
  open.
- `reopen()` and `configure()` keep every option you do not pass:
  `log.configure(memtable_max_bytes=...)` keeps the log's `time_unit`,
  `maintenance`, `busy_policy` and sizes; `adaptive` and `compaction` are each
  replaced as a whole when passed, and a deprecated flat keyword such as
  `adaptive_target_records` changes only its key of the stored dict. 1.4.0 reset
  everything but `min_ts` and `mostly_ordered_default` to the defaults:
  `time_unit` `"ms"`, a background worker, `busy_policy` `"raise"`. For the
  defaults, create a new `Timelog()`. After two opens that overlap, which
  breaks the lifecycle rule, the options kept can be either call's: pass them
  all (F-460).
- `reopen()` releases the payloads a closed log kept before it opens the new engine. A `with log:` body that raised
  under an open reader leaves such a log. A kept payload whose `__del__` called `close()` closed the new engine
  inside `reopen()`, which returned normally with the log closed; one that appended wrote into the new log. Now
  that `__del__` finds a closed log, and `reopen()` returns with the log open and empty (F-299).
- An `extend()` whose log was closed and reopened after its first commit, by its input, a payload's `__del__`, a
  warning hook or another thread, returned normally with part of its rows or none: the rest went with the closed
  log. One whose log was closed after its last commit returned normally too. Now it raises `TimelogError` that names
  the lifecycle rule and the rows that went with the closed log, with no note: one
  with an `extend()` note is another `extend()`'s that code the call ran let out,
  and the note is this call's. Another error after such a reopen, such as one of
  its input, comes with no note, as in 1.4.0. A reopen with another `min_ts` after `extend()` read the input's floor
  and before the first commit, or during the check of a sized input, stored rows below the new floor; now it stores
  nothing and raises when the call's check or its first commit sees the new floor. A change that neither sees
  returns normally: one undone before then, or one the check missed to a floor the commit counts as equal (no
  `min_ts` counts as `TL_TS_MIN`) or with no row left to commit; each row stored is at or above the floor of the
  log that holds it. One before the floor is read, from `mostly_ordered` or the first `len()`, has every row
  checked against the new floor (F-298, F-427, F-446).
- An `append()`, `log[ts] = obj` or `bulk_append()` during which the log was closed and reopened with a `min_ts`
  above a row could store that row below the new floor and return normally: on 3.14t when another thread did it,
  and on any build in a `bulk_append()` whose `timestamps` object ran Python code as the call released its buffer,
  such as a `__release_buffer__` method, when that code did it or let another thread do it. Now the rows go into
  the log open when they are stored, checked against its floor: a row below it raises `ValueError` and nothing is
  stored (F-459).
- An `extend()` whose log was closed and reopened as it took its stream's error, by a `sys.monitoring` callback, a
  signal handler, another thread or a payload's `__del__` as the stream released the rows it had not stored (in the
  raw `_timelog.Timelog.extend`, the row it refused too), raised that error with no note, or `TimelogBusyError` "All
  records were committed", on the reopened, empty log. Now it raises the lifecycle rule's `TimelogError`, raised
  from that error, also before the first commit (F-423, F-445, F-452, F-453). An error the stream took after a
  reopen, such as one by the input's own `finally` clause as the error left it, stands, and so does an error raised
  by code that comes before the stream, such as a sized input's check, or a `MemoryError` of the stream as it sets
  up, before it reads a row. So does the raw extend's error for a refused row whose payload only the binding's own
  tuple of that row held, such as a row that is a generator: the binding releases that tuple as it refuses the row;
  a row it refuses below the floor, when that release reopened the log with another floor, raises the rule's
  `TimelogError` instead.
- An error that a warning hook raises as `extend()` closes its input takes the call's note only when the log was not
  closed and reopened since the first commit (F-423).
- An `extend()` whose input closed the log, so its stream raised "Timelog is closed", and whose warning hook or
  payload's `__del__` reopened the log as `extend()` closed the input or released the rows it had not stored, raised
  "Timelog is closed" on an open, empty log. So did one whose sized input's `__iter__`, objects' `__len__` or
  `mostly_ordered`'s `__bool__` closed the log before the stream ran, when a `sys.monitoring` callback, a signal
  handler or another thread reopened it as `extend()` took the error. Now each raises the lifecycle rule's
  `TimelogError`, raised from it (F-424, F-452).
- An `extend()` whose stream's commit found the log closed, while another thread reopened it right then, could raise
  "Timelog is closed" with no note on the open, empty log, its rows gone with the closed log. Now it raises the
  lifecycle rule's `TimelogError` (F-434).
- A `KeyboardInterrupt` or `SystemExit` that `extend()` raises after its log was closed and reopened comes with no
  note: itself when only `extend()` held it as it noted it and the input's close did not raise it again, as in
  1.4.0, so an `except Exception` clause does not take it; a held one, on 3.14t also one another thread made, as
  itself when no note must go on or come off it, as before the first commit; else as its copy, raised from it, or,
  when it cannot be copied, on any build, as `TimelogError` raised from it, as any stop that must take the note on
  3.13t does, and that error gives way as any other (F-275, F-425).
- A `reopen()` or `configure()` that raises opens nothing and saves nothing: the log keeps the options it had. One
  that failed while it copied an `adaptive` or `compaction` dict of a class of your own left the log open on the new
  engine with the saved options of the old one (F-300). A signal handler's exception that Python raises after the
  open can still leave the log open, with the old options, the new ones or a mix, as `docs/python-api.md` says.
- The log saves the values an open read. An option given as an object with `__index__` or `__float__`, at the top
  level or inside `adaptive` or `compaction`, is converted once; a `reopen()` that does not pass it again runs none
  of its code. Before, each `reopen()` converted it again, and could open with another value or fail on an option
  the call never named (F-302).
- A `fork()` child no longer hangs on a log it inherited, also when another
  thread was inside a call on the log at the fork (F-030). The log reads closed
  there: `close()`, the finalizer and interpreter exit return at once and leave
  the engine's memory to the child's exit, and every method that reads or
  changes its records raises `TimelogError`. A row iterator, page span or
  memoryview made before the fork reads on from its snapshot. Open a new log in
  the child (see `docs/operations.md`).
- When the OS refuses the maintenance thread (thread limit), `Timelog()`,
  `start_maintenance()` and `with log:` raise `TimelogError("could not start
  the background maintenance thread (OS thread limit?); use
  maintenance=\"disabled\" for many instances")`; 1.4.0 raised
  `SystemError: internal error`.
- Garbage collection frees a log reachable from a live iterator's payload,
  and a log resurrected by its finalizer stays GC-tracked. Subinterpreter
  teardown with an open reader no longer leaks a thread.
- A garbage cycle through a `Timelog` subclass that defines `__del__` and a
  payload without its own cycle clearing, such as a tuple holding the log or
  the log's bound method (`log.append(1, (log,))`), is collected: its engine
  and maintenance thread are released. 1.4.0 leaked both, and nothing showed
  in `gc.garbage`.
- `reopen()` raises while readers of a finalizer-closed engine are still
  alive.
- Free-threaded 3.14t: another thread changing an `adaptive={...}` or
  `compaction={...}` dict while `Timelog(...)` reads it no longer crashes the
  process; the constructor checks a private copy of its keys.
- `Timelog()`, `bulk_append()` and `page_spans()` hold their keyword arguments
  for the whole call. A callback that emptied the caller's dict, as
  `_thread.start_new_thread` passes it, could free one mid-call and crash the
  process.
- Free-threaded 3.14t: `close()` called just as another thread closes the last
  reader no longer frees the engine while that reader still reads it.
- A second `reopen()` (or `__init__`) that reaches the binding's open while it
  opens the engine for another call, from another thread or from an argument's
  `__index__` / `__float__` that the binding converts, raises
  `TimelogError("Timelog initialization already in progress")`; 1.4.0 opened a
  second engine over the first and leaked it with its maintenance thread, and
  on 3.14t could crash a call racing the reopen. A `reopen()` nested in a log's
  first open does not reach it: the log has no options to reopen yet, and the
  facade raises `TimelogError("Timelog is closed")`. A conversion that handles
  either error and returns a valid value lets the outer call go on; one that
  lets it out makes the outer call raise it, with nothing opened. That guard
  covers only the binding's open, which publishes the engine with its `min_ts`
  floor.
  `min_ts` is converted by the facade first: in a `reopen()`, a `reopen()`
  from its `__index__` opens the log, and the outer call raises `TypeError:
  Timelog already initialized`; in a first open that `reopen()` raises
  `TimelogError("Timelog is closed")`, as above. Nothing leaks either way.
- Free-threaded 3.14t: `close()` or `reopen()` on a log its finalizer closed
  while a reader was open no longer frees the payload bookkeeping under a
  call running in another thread.
- Free-threaded 3.14t: interpreter exit no longer hangs when a module-teardown
  `__del__` reads the log (`len()`, `stats()`, a range) or drops an open reader
  while daemon threads were reading it. 1.4.0 let such a thread be frozen at
  exit while it held the binding's internal reader lock. No thread now
  re-attaches to the interpreter while it owns one of the log's locks, so none
  can be frozen holding one at exit. CPython's own per-object lock on an
  iterator or PageSpan that two threads use at once is not covered.

#### Options, errors and protocols

- New bounds, checked at open (`ValueError`; C: `TL_EINVAL`):
  `memtable_max_bytes` and `ooo_budget_bytes` are 0 (the default) or at least
  256 bytes, and `sealed_max_runs` is at most 65,536. 1.4.0 accepted smaller
  sizes, which sealed and flushed on almost every append, and any run count
  (`sealed_max_runs=2**33` reserved 64 GiB at open).
- `Timelog(min_ts=X)` and its `reopen()` no longer delete `[TL_TS_MIN, X)` from
  the new, empty engine, which only left a tombstone: a new log reports
  `stats()["storage"]["tombstone_count"]` 0. The floor works as before.
- A numeric option passed at its minimum value is no longer mistaken for
  "not passed": `window_origin=-2**63` is applied, and `-2**63` for an option
  that must be non-negative raises the usual `ValueError`, as a keyword or
  inside `adaptive={...}` / `compaction={...}`. 1.4.0 silently used the
  default. Values in those dicts are converted like the keywords (an object
  with `__index__` is accepted).
- CPython 3.12: when an allocation fails while `Timelog(...)` reads its
  arguments, the constructor raises `MemoryError`; 1.4.0 could silently use
  the default for a value you passed, and debug builds raised `SystemError`.
- The 13 flat constructor keywords documented as deprecated (`adaptive_<key>`,
  `compaction_target_bytes`, `max_compaction_inputs`, `max_compaction_windows`)
  now emit `DeprecationWarning` at the caller's line, so `-W error` finds them;
  the values still apply, except those of the six settings below that do
  nothing. Use `adaptive={...}` and `compaction={...}`; timelog 2.0 removes the
  flat keywords (the raw `_timelog.Timelog` keeps them until then).
- The private `Timelog._min_ts` property, which 1.4.0 kept for older readers,
  is gone: read the public `min_ts_floor`.
- The `TypeError` of an unknown keyword, such as `Timelog(foo=1)`, names
  `Timelog()`, where 1.4.0 said "this function". A configuration only the
  engine rejects (a page, memtable or OOO
  budget of 1 to 255 bytes, more than 65,536 sealed runs, an adaptive
  `min_window` above `max_window`, or `hysteresis_pct` above 100 with
  `target_records` set) reads
  "Timelog(): invalid configuration: ..." with those rules instead of "invalid
  argument". `adaptive` and `compaction` values are named by their dict key
  (`adaptive['alpha'] must be finite`), also when passed by a flat keyword.
  The raw `_timelog.Timelog` takes keyword arguments only.
- A string or number option of the wrong type, or an integer too large to
  convert, names `Timelog()` and its parameter, with the same exception type: `time_unit=None`
  reads "Timelog() time_unit: argument must be str, not None" (1.4.0:
  "argument 1 must be str, not None"), `memtable_max_bytes=2**70` "Timelog()
  memtable_max_bytes: Python int too large to convert to C ssize_t".
  So does `min_ts`: `min_ts=2**63` reads "Timelog() min_ts: timestamp
  9223372036854775808 is outside int64 range [...]", still an `OverflowError`
  (F-339). A value outside an option's range, such as
  `sealed_wait_ms=-1` or `memtable_max_bytes=-1`, names only the parameter, as
  in 1.4.0.
- A key of `adaptive` or `compaction` is known by its whole text. A known name followed by a NUL character and
  more text, such as `"target_records\0x"`, opened the log and its value was never read; it now raises `ValueError`
  ("Unknown key ..."), and the message shows the whole key, as `repr()` does. A key of a `str` subclass whose hash or
  equality is not `str`'s was accepted the same way: its value is now read. Two keys with the same text raise
  `ValueError` (F-301).
- `repr()` of an iterator whose range ends at `TL_TS_MAX`, such as `log.range(0, TL_TS_MAX)` or
  `log.until(TL_TS_MAX)`, prints that end: `<TimelogIter [0..9223372036854775807) remaining=3>`. It printed the open
  form `[0..)`, which is `since(0)`'s. Both read the same rows, since no record is at `TL_TS_MAX` (F-308).
- A `MemoryError` from `next_batch()` or from a `PageSpanIter` closes the reader when it comes after rows or a span
  were fetched, as one from `next()` does. `next_batch()` raised it with the iterator open and past the rows it had
  dropped, 4,097 or more on a GIL build, and a `PageSpanIter` past a span: code that caught the error and read on
  got the rows after a gap. Reading on now yields nothing: start the read again (F-307).
- A change for code that kept a view: a `with span:` block that ends while a memoryview of `span.timestamps` is
  alive raises `BufferError` ("cannot close PageSpan: buffer is exported"), as `span.close()` does. It ended normally
  with the span open and its snapshot pinned, so a later `log.close()` raised. Release the view inside the block, or
  take it with `with span, span.timestamps as ts:`. When the block itself raised, its error propagates as before and
  the span stays open until the view is released (F-306).
- A drain of removed payloads keeps the exception its caller is raising. A log released by a failed call, as the
  temporary in `make_log().append(bad_ts, obj)`, is torn down under that call's error. With a subclass that defines
  `__del__` and removed payloads still waiting, a payload of a C type whose deallocator clears the error indicator
  turned the `TypeError` into `SystemError: error return without exception set`. Payloads with a Python `__del__` or
  a weakref callback never did: CPython keeps the error around those itself (F-310).
- Pickling a `Timelog` or any of its readers (`TimelogIter`, `PageSpanIter`,
  `PageSpan`, `PageSpanObjectsView`) raises `TypeError: cannot pickle '<type>'
  object` at `pickle.dumps()` on every protocol, as `copy.copy()` and
  `copy.deepcopy()` do. 1.4.0 gave the log's protocols 0 and 1 the message
  "argument 1 must be str", and the readers' protocols 0 and 1 wrote a payload
  that failed only at `pickle.loads()`, possibly in another process.
- `bool(log)` of a closed log is `False`; 1.4.0 raised `TimelogError`, so
  `if log: log.close()` raised after a close. An open log keeps container
  truthiness: an empty one is falsy.
- `repr(log)` reads `len=N`: `len()` is exact (1.4.0 printed `len~N`).
- The raw `_timelog.Timelog.views`, a second name of `page_spans`, is removed;
  `timelog.Timelog.views()` is unchanged. A `kind=` error from `views()` no
  longer names `page_spans`.
- `PageSpan.objects()`: an index below `-len(view)` raises `IndexError`; 1.4.0
  added the length a second time and returned a payload (`view[-4]` of three
  was `view[-1]`).
- An exhausted iterator over `PageSpan.objects()` keeps raising
  `StopIteration` after its span is closed; 1.4.0 raised
  `ValueError: PageSpan is closed`.
- `next_batch(n)` allocates for the rows it returns, not for `n`:
  `next_batch(sys.maxsize)` returns the remaining rows (1.4.0 raised
  `MemoryError`), and `next_batch(10**7)` on three rows no longer allocates
  160 MB.
- A `PageSpan` buffer requested with `PyBUF_ND` but without `PyBUF_STRIDES` no
  longer carries strides.
- `Timelog.__new__(Timelog)`, never initialised, reports `closed` as `True`
  (1.4.0: `False`, while every method raised "Timelog is closed"); `with` on it
  and its `reopen()` raise that `TimelogError` too, its `time_unit` reads
  `None` and its `extend_skipped` 0, as its `busy_events` does (1.4.0: it
  entered the `with`, `reopen()` said "must be closed to reopen",
  `time_unit` read `'s'` and `extend_skipped` raised `AttributeError`).
- `timelog.__version__` and `timelog._timelog.__version__` report the version
  the extension was built from, the package's: a `--target` install inside an
  app directory no longer reports the app's version, and a malformed app
  `pyproject.toml` no longer breaks `import timelog`.
- `import timelog` no longer loads `importlib.metadata`, `tomllib` and
  `pathlib`; 1.4.0 imported them only to look up its version, most of its
  import time.
- `import timelog` no longer imports `datetime`: in isolated subinterpreters,
  on CPython 3.12 builds with a shared `_datetime` module and on 3.13 with two
  such interpreters alive, that import crashed the process. A program's own
  `import datetime` there still crashes; the fault is CPython's, and 3.14 does
  not have it.
- `from timelog import *` brings `TL_TS_MIN` and `TL_TS_MAX`, and type
  checkers accept `from timelog import TL_TS_MAX`; 1.4.0 left both out of
  `__all__`.

#### Introspection and types

- `stats()["operational"]["seals_total"]` now also counts the seal that
  `flush()` does itself, so `seals_total - flushes_total` no longer goes
  negative.
- `stats()["storage"]["min_ts"]` / `["max_ts"]` and the span in `repr()` now
  bound the stored records; deletes no longer widen them. 1.4.0 included the
  deleted ranges: `cutoff(1000)` on an empty log reported
  `[-9223372036854775808..999]`, as did every new `Timelog(min_ts=1000)`;
  such a log now reports `None`. A deleted record still counts until a flush
  or compaction reclaims it. C API: the same for `tl_stats_t.min_ts` /
  `max_ts`.
- `to_numpy()` without numpy names the `timelog-lib[numpy]` extra. A numpy that is installed and fails on a missing
  module of its own raises that module's `ModuleNotFoundError` as it is (F-304).
- `to_numpy()` raises the payload's own conversion error when the error's class refuses the row note: an `add_note`
  that raised came out in its place. An error object that a payload raises again takes the note of a row once, not
  once per export (F-303). A plain `MemoryError` from a conversion now comes without the row note, as it may be
  CPython's shared one (F-268). 1.4.0 noted it like any other error.
- `validate()` now checks the log in the wheels: it walks every component of
  a snapshot (O(N), with the GIL released) and raises `TimelogError` on an
  invariant violation. 1.4.0 wheels returned `None` without checking, and
  Debug builds raised `SystemError`. C API: `tl_validate()` runs the same
  full check in Release builds instead of returning `TL_OK`. Both accept the
  wrap of the 32-bit segment generation counter (after 2^32 memtable flushes
  and compaction steps, empty and most failed ones included), which 1.4.0's
  Debug-build check reported as corruption.
  They also check what 1.4.0 skipped: the sealed memtables that wait for a
  flush (record order, tombstones, bounds), that every page of an L1 segment
  but its last is full, the layout compaction's page sharing keeps, and each
  delete that waits for compaction against the compacted segments it overlaps:
  a delete that a segment already applied must cover none of its records.
- `inspect.signature()` and `help()` show the parameters of every method, those
  written in C included; 1.4.0 raised `ValueError` for `range`, `since`,
  `extend`, `__exit__` and a dozen more, and on Python 3.12 for most methods.
  `TimelogError` and `TimelogBusyError` carry their contract as docstrings and
  belong to the module `timelog`: tracebacks print `timelog.TimelogError`
  (1.4.0: `timelog._timelog.TimelogError`).
- Type checkers keep the facade type through `with`: in `with Timelog() as
  log:` the name `log` is a `timelog.Timelog` (or the subclass used), so mypy
  and pyright accept `log[ts] = obj`, `extend(timestamps, objects)`,
  `to_dict()` and a `return` inside the block; 1.4.0's stub typed it as the C
  base class.
- The type stub `timelog/_timelog.pyi` matches the runtime (stubtest checks
  it): type checkers reject the keyword timestamps that raise `TypeError`
  (`range(t1=1, t2=2)`, `delete_before(cutoff=5)`) and
  `PageSpan.objects().closed`, which does not exist, and accept every call
  form of `append()` that runs, its keywords `obj_or_ts` and `obj_or_none` and
  `ts=None` included (F-363). A timestamp may be any
  integer type with `__index__`, such as `numpy.int64`, `page_spans()` takes
  `t2=None`, and `memoryview(span)` type-checks.
- The package is typed for mypy `--strict` and pyright: the keywords of
  `Timelog()`, `reopen()`, `configure()` and the presets are typed, so a
  checker flags `Timelog(time_unit=5, bogus=True)`; the presets return the
  class they are called on, and `log[t1:t2]` is a `TimelogIter` of
  `(int, object)` pairs, `log[ts]` a `list[object]`, so the README's
  `for ts, obj in log[t1:t2]` type-checks. The option types `TimelogOptions`,
  `AdaptiveConfig` and `CompactionConfig` are exported. 1.4.0's facade was
  untyped: mypy `--strict` rejected the constructor and nine methods, and
  pyright the README loop. Typed code that passes a `str` variable as
  `time_unit`, `maintenance` or `busy_policy` now fails mypy and pyright, and
  `Timelog(**cfg)` with an inferred dict fails mypy: annotate the value as
  `TimelogOptions` or the `Literal`, or `cast` it.
  `inspect.signature(Timelog)` and `help()` show
  `(**kwargs: 'Unpack[TimelogOptions]') -> 'None'`, where 1.4.0 named
  `(*, min_ts=None, mostly_ordered_default=True, **kwargs)`; the keywords are
  the keys of `TimelogOptions` and are listed in the class docstring.

#### C API

- A custom allocator is all or nothing. `tl_open()` rejects a partial
  set with `TL_EINVAL`: `malloc_fn`, `realloc_fn` and `free_fn` go together,
  `calloc_fn` stays optional. 1.4.0 rejected a `malloc_fn` without
  `realloc_fn` with `TL_EINVAL`; it accepted every other partial set and
  silently used libc for every allocation.
- `tl_open()` rejects a NaN `delete_debt_threshold` with `TL_EINVAL`;
  1.4.0 accepted it and silently switched the delete-debt trigger off (Python
  already rejected it).
- A failed maintenance-thread start is logged at `TL_LOG_ERROR` through
  `log_fn` before `tl_open()` / `tl_maint_start()` return `TL_EINTERNAL`.
- New `tl_wait_backpressure(tl, timeout_ms)` performs the bounded
  backpressure wait outside a write call: open with `sealed_wait_ms = 0`, and
  after a write returns `TL_EBUSY` wait where blocking is acceptable.
  `backpressure_waits` now counts one per call that finds the sealed queue
  full and may wait: a busy write with `sealed_wait_ms = 0`, as in
  `Timelog.for_low_latency()`, no longer adds one. A `tl_wait_backpressure()`
  with a timeout of 0 adds one, and so does a call whose slot freed before it
  waited.
- `tl_stats_t` gains `maint_failures` at the end. C code that uses
  `tl_stats_t` must be rebuilt against the new header: an old binary run
  against the new shared library gets 8 bytes written past its `tl_stats_t`
  (memory corruption). Wheels are unaffected.
- `tl_maint_step()` returns the status of a failed flush
  instead of `TL_EOF`, so call it while it returns `TL_OK` (a loop that waits
  for `TL_EOF` spins on a persistent failure); a failed step consumes an
  explicit `tl_compact()` request unless it failed with `TL_ENOMEM` or
  `TL_EBUSY`, in both modes (1.4.0's `tl_maint_step()` kept it);
  `tl_maint_stop()` and `tl_close()` no longer drain the sealed queue; in a
  fork child `tl_close()` frees nothing and `tl_maint_start()` returns
  `TL_ESTATE`; a manual-mode compaction overflow is returned instead of logged
  at `TL_LOG_ERROR`.
- A callback that calls `tl_flush()`, `tl_maint_step()`, `tl_maint_stop()` or
  `tl_close()` on any log is refused (F-337). Inside `on_drop_handle` the
  first three return `TL_ESTATE` and do nothing, and `tl_close()` logs one
  `TL_LOG_ERROR` line and leaves the log open. Inside `log_fn` or an allocator
  function every call that takes a log returns `TL_ESTATE`, and a line logged
  inside `log_fn` reaches it once more, no further. In 1.4.0
  `tl_flush()` from a drop returned `TL_OK` when a seal or a compaction fired
  the drop and never returned when a flush fired it; `tl_maint_stop()` on the
  worker returned `TL_EINTERNAL`, after which every stop returned `TL_EBUSY`
  and `tl_close()` aborted; `tl_close()` from a drop freed the log under the
  engine and the process died; most calls from an allocator inside a write
  or a flush hung, and `tl_close()` from `log_fn` or an allocator killed the
  process. The header still forbids every timelog call from a
  callback, and nothing else is checked: appends, deletes and reads from a
  drop work today. A callback must return: after a longjmp out of one its
  thread stays refused, and the refused `tl_close()` says so. A drop that
  waits for a thread that calls timelog may never return.
- `tl_close()` with a snapshot still open is refused in every build (F-347).
  The core counts the snapshots that `tl_snapshot_acquire()` returned and
  `tl_snapshot_release()` has not taken back. While one is open, `tl_close()`
  logs one `TL_LOG_ERROR` line with their number and returns before it stops
  the worker: nothing is freed, and every call and every open snapshot stay
  valid. A `tl_close()` after the releases closes the log. A build with
  `TL_DEBUG` logs the line and then asserts, as it asserted before. 1.4.0's
  release build did not look: it freed the log, and the next use of the
  snapshot read freed memory. Without a `log_fn`, or with `TL_LOG_NONE`, the
  refusal is silent.
  Iterators are not counted. The header now lists once, near its top, the
  seven rules that stay the caller's own, and each sentence that repeats one
  names it.

#### C library, build and wheels

- C library and wheels: `libtimelog.a` and the extension no longer carry the
  test seams, the `tl_test_*` failpoints and counters; 1.4.0 compiled them
  into every build. Only the test programs' copy of the library has them.
- C library: `cmake --install --component core` installs `libtimelog.a` (1.4.0
  installed only the headers). Built with GCC, or with Clang 17 or later for
  Linux, its objects carry machine code next to the LTO bytecode, so the
  archive links with the other compiler or without an LTO plugin, embedded
  with `add_subdirectory()` too; clang for macOS or MinGW, which refuses fat
  objects beside `-flto`, and wheel builds keep 1.4.0's slim objects. GCC and
  Clang Release builds keep a packager's `CMAKE_C_FLAGS_RELEASE` (MSVC builds
  still set their own).
- C library: `cmake --install --component core` refuses a sanitized build
  (a top-level Debug build is ASan+UBSan by default) with a message that
  names the way out, also when `--config` names another build type (a
  single-config tree holds the one it was configured with); 1.4.0 installed
  its archive, and a plain program that linked it failed with thousands of
  undefined sanitizer references.
- C library: a project that embeds timelog with `add_subdirectory()` keeps its
  own build type and gets no sanitizer (`TIMELOG_SANITIZER` defaults to `none`
  there); 1.4.0 forced `Release` on a parent with no build type and broke a
  Debug parent's link with thousands of sanitizer references. A parent that
  sets `TIMELOG_SANITIZER` as a normal variable before `add_subdirectory()`
  gets it from the first configure on.
- C library: `-DTIMELOG_BUILD_SHARED=ON` builds with the core tests on, which
  link their own static copy (1.4.0 failed at link), and the shared
  library is versioned: soname `libtimelog.so.<major>.<minor>` (1.4.0:
  unversioned `libtimelog.so`). C programs linked against the 1.4.0 shared
  library must be rebuilt.
- Linux wheels are hardened: full RELRO, a stack protector
  (`-fstack-protector-strong`) and `_FORTIFY_SOURCE=2`. 1.4.0 wheels had
  partial RELRO and neither of the other two. Every GCC/Clang Release build
  now compiles with the last two.
- GCC and Clang Release builds add `_FORTIFY_SOURCE=2` only when the
  compiler, the flags and a parent project's compile definitions and options
  leave the level below 2, so a higher level is kept: 3 by default on Ubuntu's
  GCC, a packager's `-D_FORTIFY_SOURCE=3` (as Fedora's flags pass), or a
  parent's `add_compile_definitions(_FORTIFY_SOURCE=3)` or
  `add_compile_options(-D_FORTIFY_SOURCE=3)` (a level set inside a generator
  expression is not seen and ends at 2). In the same way
  `-fstack-protector-strong` is added only below it, so a packager's
  `-fstack-protector-all` is kept. The Linux wheels' compiler sets neither and
  gets both.
- The Intel macOS wheels for CPython 3.12 and 3.13 admit macOS 10.13, but
  `append()` without a timestamp read the clock by `timespec_get`, which
  macOS has only from 10.15. On 10.13 and 10.14 that call has no target and
  ends the process; 1.4.0 has the same defect. Outside Windows the clock is
  now `clock_gettime(CLOCK_REALTIME)`, which `time.time_ns()` reads too.
  Apple clang builds now refuse a call newer than their deployment target
  (F-369).
- A 32-bit x86 Linux build stops with "timelog requires 8-byte alignment of
  int64_t (32-bit x86 is not supported)"; 1.4.0's message read like a
  performance note. (32-bit Windows aligns `int64_t` to 8 bytes, so its
  builds are not stopped; they are not supported either.) On Windows with
  MinGW or clang-gnu, the debug lock tracker's declaration now matches its
  definition (1.4.0 declared it in an MSVC-only form), and a MinGW Debug
  build defaults to no sanitizer, since MinGW's GCC ships no sanitizer
  runtime. Both were checked with clang only (a type-check against stub
  Windows headers, a MinGW-target configure); no CI job builds MinGW yet, so
  the MinGW build itself is pending CI.

#### Packaging, security and docs

- The metadata states the licence in the PEP 639 form,
  `License-Expression: MIT` and `License-File: LICENSE` (Metadata-Version
  2.4), instead of the whole licence text and a licence classifier. Building
  from source needs scikit-build-core 0.11 or later; pip fetches it.
- `pip install "timelog-lib[numpy]"` installs numpy for
  `to_numpy()`; the keywords are new; the classifiers add `Typing :: Typed`, CPython only and
  free-threading beta, and the project page links the documentation and this
  changelog.
- Wheels for regular CPython 3.15 on Linux, macOS and Windows, and the 3.15
  classifier; 1.4.0 has none, so pip on 3.15 builds it from the sdist, which
  needs a C compiler. Free-threaded wheels stay at 3.14t.
- The sdist holds only what builds and tests the package:
  `core/`, `bindings/`, `python/`, `CMakeLists.txt`, `pyproject.toml`,
  `README.md` and `LICENSE`. 1.4.0's also shipped the CI workflows, the docs,
  the demos, the agent notes, coverage data with a local path, and any
  untracked file at the top of the tree it was built from.
- `SECURITY.md` says how to report a vulnerability (privately,
  through GitHub's private vulnerability reporting), what a report should
  give, and that only the latest minor release gets security fixes. 1.4.0
  had no security policy.
- `docs/python-api.md` now covers the whole public surface: the iterator
  and span attributes, the `stats()` keys and the `timelog-lib[numpy]` extra.

### For contributors

#### Docs and project

- `AGENT.md` is gone; `CLAUDE.md` is the guide for agents.
- `docs/performance.md` has one Complexity table for the data operations,
  with its terms and conditions, and the other pages point to it. Each
  published benchmark table now states the release it was measured on and
  what its run did not record. `demo/bench_api.py` is the tracked harness
  behind those tables: it prints both key orders and its own provenance line.
- `python/tests/test_docs_examples.py` runs the README and getting-started
  examples and these upgrade notes, and fails
  when `docs/python-api.md` or `docs/configuration.md` leaves
  out a public name, a `stats()` key or a constructor option.
- The matrix's lab legs and its mutation leg skip with their reason in a checkout
  without the private `lab/`.
- `demo/compare_baselines.py` compares timelog with plain lists, `array`, `deque` and
  `SortedKeyList`; `docs/performance.md` says when timelog is and is not the right tool (F-151).
- `docs/CI_TESTS.md` specifies the two rulesets for `main`, which
  are repository settings no file can prove: a change reaches `main` only
  through a pull request whose required checks pass, the release commit too,
  and the admin cannot push to it. It lists the 32 required checks, every job
  that runs on each pull request but Coverage. 1.4.0's list left out the ASan
  and CodeQL jobs, and no check was required.
- A `v*` tag publishes to PyPI only when the tagged commit is on
  `main`, tests-pr and sanitizers pass on it in full, and its sdist installs in
  a fresh venv and passes the suite; then the `pypi` environment waits for its
  reviewer, a repository setting. 1.4.0 published any `v*` tag once the sdist
  and wheels were built. The TestPyPI dry run has the same gates but the two
  that read a tag.

#### Build

- The version lives only in `pyproject.toml`; CMake reads it from
  there, so a vendored copy of the sources needs that file too.
- `TIMELOG_BUILD_DEMOS` defaults to `OFF`. Plain `cmake` then configures
  an unpacked sdist, which ships no `demo/`; `-DTIMELOG_BUILD_DEMOS=ON` asks for
  the native benchmark in a checkout.
- The `adaptive_segmentation_demo` target of `TIMELOG_BUILD_DEMOS` is
  gone; it waited on `adaptive_flush_count`, which reads 0 since 1.5.
- Plain CMake builds with the default `TIMELOG_STRICT_WARNINGS=ON` now fail on
  a compiler warning in the binding, as they already did in the core (GCC and
  Clang; MSVC unchanged). pip and wheel builds are unaffected. The binding's
  sources no longer get the core's `_POSIX_C_SOURCE=200809L`, which CPython
  3.15's `Python.h` defines as 202405L. On Linux they take the value from
  `Python.h`; on macOS `Python.h` defines none, so they build without it.
- Debug builds (GCC, Clang) compile with `-Og -fno-omit-frame-pointer`
  instead of `-O0`, so the Debug and sanitizer tests run the atomics with the
  memory orders the wheels ship instead of seq_cst. gdb may show some locals
  as `<optimized out>`.
- Sanitizer Debug builds (`TIMELOG_SANITIZER=address-undefined`) stop at the
  first undefined-behaviour report whatever `UBSAN_OPTIONS` says; 1.4.0
  printed the report and went on, so a local run could pass where CI failed.
- On Linux the binding's C tests now link and run against a static
  libpython, the default of a plain `./configure` and of pyenv; 1.4.0's
  README build stopped at their link.

#### C and binding tests

- C test suite (`test_timelog`): a failed threaded test ends the run (1.4.0
  kept going while its threads ran on), and on POSIX a test still running
  after 300 s ends it with exit code 124.
- A `TL_TEST_GROUPS` or `TL_TEST_FILTER` selection that runs no
  test exits 1 (1.4.0 passed with 0 tests), and `ctest` runs the stress group
  in short mode (`core_group_stress`, 4 tests, about 10 s; 1.4.0 ran none).
- `test_timelog` carries its LeakSanitizer suppressions, so
  `ctest` and a direct run on a Debug (ASan) tree pass without
  `LSAN_OPTIONS`; 1.4.0 failed `timelog_tests` and
  `core_group_snapshot_lifetime` unless it was set by hand.
- The expected-failure entries `core_f060_empty_selection` and
  `core_f149_ub_canary` pass only when their binary exits non-zero with its
  own message (`no tests ran`; UBSan's `runtime error: signed integer
  overflow`), through `core/tests/expect_fail.cmake`. As `WILL_FAIL` entries
  they passed on any non-zero exit, a binary that died at startup included.
- Binding C tests: a test whose assertion fails prints `FAIL` and no `PASS`, as
  `py_f082_harness_tests` checks. 1.4.0 printed both, though its summary and
  exit code were right.

#### Correctness E2E and benchmarks

- Correctness E2E fails when the checker crashes after writing a passing
  summary, when the summary is missing or unreadable, when `close()` or a
  non-busy `flush()` raises at shutdown, and on an `UNCONFIRMED_TRANSIENT`
  result (a wrong answer that a re-query no longer shows); its side probes
  run in CI, and each run uses a new, logged seed.
- Correctness E2E (`demo/correctness_checker.py`): a leg that ends before the
  first boundary or side probe (a slow runner) runs each once at the end, and
  the summary counts them (`boundary_probes`, `side_probes`). The checker's
  default fail set is the CI gate's (`CONFIRMED_ENGINE_BUG`, `CHECKER_BUG`,
  `UNCONFIRMED_TRANSIENT`; the driver passes none of its own), and the
  reproduction command a failure publishes starts with `python` and carries the
  run's OOO rates, `--ci-profile` and `--fail-statuses`. In 1.4.0 it named the
  Windows `py` launcher and, run as published, passed a run the gate failed.
- Methodology benchmarks (`demo/timelog_benchmark.py`, the
  benchmark-methodology workflows): a run exits 2 when the engine returns
  the wrong number of rows, judged after every measured run. The read
  scenarios check that iterating the log yields `len(log)` rows, as many as
  were fed; D1-D3 that the deleted range is empty and every other row
  survives; D4, F4 and J1 their exact row counts. Complexity is judged on
  every run too, and J2 fails above an exponent of 1.5. In 1.4.0 an engine
  that dropped every second row, or whose delete wiped the log, passed, and
  complexity was judged on the last run only.
- Methodology benchmarks: D1-D3, E1 and E2 load their rows in setup and report
  `ms_per_op` for the one delete, cutoff, flush or compaction they time (1.4.0
  timed D1's load with its delete and reported it in ops/s); A2B is labelled
  `engine_only`; F4 reads every span; K1's quick run makes 50,000 appends, so
  the background worker runs inside it. p95, p99 and the confidence interval
  need 10 samples (`null` below, as in the `pr` profile's 3 runs), and both
  workflows run with `--no-tracemalloc`.
- Methodology benchmarks: the throughput comparison against a stored baseline
  is gone, with `--baseline`, `--update-baseline` and `timelog_demo.py
  --methodology-baseline`; the baseline was never committed, so the gate read
  `na` on every run. Medians are reported, not gated, and
  benchmark-methodology-main no longer has write permissions or opens
  baseline pull requests.

#### CI jobs

- Tests-pr runs the core, binding, facade and demo tests on Linux, Windows
  and macOS for CPython 3.12, 3.13, 3.14 and 3.15, on Linux 3.14t with no
  `PYTHON_GIL` set, and on native Linux arm64 for 3.13 and 3.14t, where hardware
  can reorder what an x86 host never does. Before, macOS built no core or binding test, 3.14t never
  ran the binding tests, and regular 3.14 ran the facade suite only in the
  release's wheel jobs, after the tag. A new job, `py-debug`, runs the facade
  suite on a `Py_DEBUG` CPython 3.14 with a Debug engine, and the
  compatibility freethreading leg builds the binding's test seams and runs
  the seam tests.
- Tests-pr, packaging-pr and docs-check also run on every push to `main`,
  so the Release-mode, Windows, macOS and packaging suites check what lands
  there; tests-pr and sanitizers can be called by a release workflow
  (`workflow_call`). The README's Tests and Packaging badges show `main`'s
  push runs, not the last run of any branch.
- `coverage.yml`'s new `native` job measures the C code (gcov, gcovr) over
  the core groups, the binding tests and pytest, and fails under a ratchet of
  92 % of lines.
- A `typing` job in `tests-pr.yml` runs ruff, mypy `--strict` and pyright
  (pinned) on `python/timelog`, type-checks the clients in
  `python/tests/typing` (`client_ok.py` must pass; every line of
  `client_bad.py` must fail, with a targeted ignore that turns into an error
  if a type loosens) and runs stubtest with
  `python/tests/typing/stubtest-allowlist.txt`, which holds no entry: the
  stub matches the runtime, `append()` included (F-363).
- A `core-debug-windows` job in `tests-pr.yml` builds the core tests in
  Debug with MSVC and runs them, so the debug-only code (assertions, the lock
  tracker, the mutex owner check) compiles and runs on Windows; the Windows
  test job builds Release only.
- `demo/ci/check_docs_consistency.py` runs its self-check first and also
  reads `README.md`, `CLAUDE.md`, `ONE_PAGER.md` and `SECURITY.md`. It fails on
  a broken link there, a stated current version other than `pyproject.toml`'s,
  a backtick path that does not exist, and a workflow that
  `docs/testing-and-ci.md` does not name. In 1.4.0 its `--self-check` failed
  and no job ran it.
- The Layer A gate (`demo/ci/check_layer_a_static.py`) checks generic
  rules instead of historical names: process-global Python objects and
  static non-atomic scalars, static or extern `PyTypeObject` objects, the
  `PyGILState` attach calls, `PyState_*` lookups, single-phase
  `PyModule_Create` and `Py_MOD_GIL_USED`. It scans only the files git tracks
  (outside a git checkout it fails), reports true line numbers, and fails
  when it finds no source to scan.
  It flags a Python object pointer, any other non-const pointer (module state
  cached in a global, a `PyThread_type_lock`) and a non-atomic C scalar declared
  at file scope with or without `static` or `extern`, or `static` in a function,
  thread-local ones too; its generic rules matched only lines that start with
  `static`, and only Python object pointers without it.
- A compat leg (`demo/ci/run_compat_baseline.py`) whose process exits
  non-zero fails whatever pytest's counts say (a crash, an abort, TSan's exit
  66; the summary table has an Exit column); a leg still running after 20
  minutes is stopped with every thread's stack; the log has each leg's pytest
  output and the child's stderr (1.4.0 dropped both).
- A new `thread-sanitizer-core` job runs the C core groups under
  ThreadSanitizer (RelWithDebInfo, no suppressions), and both Python TSan jobs
  now fail the workflow. In 1.4.0 the two TSan jobs were advisory and the C
  suite never ran under TSan.
- CI and the local matrix: no TSan run takes a suppressions file
  (`.tsan-suppressions` is gone). `demo/ci/validate_matrix.py tsan-gate`
  counts the reports that involve timelog code; the interpreter's own reports
  are uploaded with the job's artifacts but do not fail it. In 1.4.0 the
  name-based rules could hide a race between timelog and CPython, and no report
  file was uploaded.
- CI and the local matrix: the TSan counter also counts a race inside a C-API
  call that timelog makes (timelog called the CPython function that raced,
  such as `PyDict_Next` on a dict another thread writes), unless
  CPython's own list names the race (`demo/ci/cpython_tsan_races.txt`, CPython
  3.14.3's `Tools/tsan/suppressions_free_threading.txt`, applied by the counter
  to the CPython frames only). On the stock free-threaded interpreter (the
  ft-tsan leg and CI's free-threaded job) it leaves out a race in a timelog
  `tp_traverse` slot that the collector calls with the world stopped, which
  TSan cannot see there (a release build of CPython 3.14 calls `tp_traverse`
  only so; a `Py_DEBUG` build does not); the TSan-built interpreter
  (ft-tsan-full) still counts it. The GIL-build subinterpreter job counts both a race after a finished
  thread and one in the collector's traversal (`tsan-gate --gil-build`), and
  the gate fails when its report directory is missing.
- Every Linux wheel that packaging-pr and the two release workflows build
  (x86_64 and aarch64) is checked for full RELRO (a `GNU_RELRO` segment as well
  as `BIND_NOW`), a stack protector and FORTIFY_SOURCE imports, by
  `demo/ci/wheel_hardening.py`. The check ran on packaging-pr's x86_64 wheels
  only and read `BIND_NOW` alone.
- The aarch64 wheels build and run the suite on GitHub's native arm runner,
  `ubuntu-24.04-arm`, in packaging-pr and both release workflows; each Linux
  job builds its own arch only. Under QEMU on an x86 runner, packaging-pr's
  aarch64 leg reached its 30-minute limit inside 1.5.0's suite and was
  cancelled.
- The free-threaded TSan job and every compat leg (the subinterpreter
  stress leg too) run the stress tests at full depth; only the wheel and
  packaging smoke runs set `TIMELOG_SHORT_STRESS=1`.
- Each wheel's test, cibuildwheel's `test-command`, runs the suite but the
  durability slice; tests-pr runs that slice from source on Linux, macOS and
  Windows. 1.4.0's wheel test ran the whole suite (F-373).
- The main-branch compatibility workflow runs the C stress group at full
  depth (`TL_TEST_GROUPS=stress TIMELOG_STRESS_TESTS=1 test_timelog`); `ctest`
  and the PR jobs run its short mode. No CI job ran the full depth before.
- Packaging-pr's cp313 leg and both release workflows check the sdist's
  contents, its top level and the file types below it
  (`demo/ci/validate_matrix.py sdist-check`, as the local pkg leg does), then
  install the package from the sdist alone and run the suite on it. The
  tracked `.coverage` and `coverage.xml` are gone and ignored.
- The Claude Code workflows are gone. `claude.yml` (`@claude` mentions)
  skipped all 54 of its runs, and the `claude-review` check
  (`claude-code-review.yml`) posted no review in 34. Both used the action,
  which takes an App token that can write contents, issues and pull requests.
  `demo/tests/test_ci_harnesses.py` fails if a workflow runs Claude Code again.
- CodeQL, Correctness E2E (Main) and Benchmark Methodology (Main) have no
  weekly schedule any more; they run on pushes to `main` (CodeQL on pull
  requests too) and on demand. GitHub disables a workflow with a schedule
  after 60 days without activity, and it had disabled all three since
  September 2026; enabling them again is a repository setting.
- The path filters of Benchmark Methodology and Correctness E2E (PR and
  Main) and of Compatibility Baseline (Main) name `CMakeLists.txt` and
  `pyproject.toml`, whose version CMake reads; the compatibility one also
  names `requirements-test.txt`, which it installs. The 1.4.0 release commit
  changed only such files and started neither main-branch run.
- Every workflow's token reads only (`permissions: contents: read` at
  the top), and a job that needs more asks for it itself: CodeQL's analysis
  `security-events: write`, Coverage's Codecov upload and the two publish
  jobs `id-token: write`. Before, nine workflows took the repository's
  default permissions, and CodeQL and Coverage granted their writes to every
  job.
- Tests and CI: a pytest test still running after 120 s ends the whole run
  with every thread's stacks (`timeout` and `timeout_method` in
  `pyproject.toml`, through pytest-timeout). A hang that holds its thread
  state attached ends only at the job limit. A binding `ctest` entry fails
  after 300 s; every CI job stops after 30 minutes (Benchmark Methodology
  (Main) after 90, the release wheel builds after 60). Before, a hang held
  its runner for GitHub's six hours.
- CI and release: every action runs at a fixed commit. Each `uses:` names a
  commit SHA and its version (`# v4.4.0`), the commit its tag named on 6
  November 2026. The tools that build the published files are pinned:
  cibuildwheel, build and twine in `.github/release-requirements.txt`, and
  for every isolated build scikit-build-core, cmake and ninja in
  `.github/build-requirements.txt`. 1.4.0's publish job ran
  `pypa/gh-action-pypi-publish@release/v1`, a branch, and every build took
  the latest tools.
- Dependabot (`.github/dependabot.yml`) opens one grouped pull request a
  week for the action pins and one for the Python tooling:
  `requirements-test.txt`, `pyproject.toml` and the two requirements files in
  `.github`. 1.4.0 had no update automation; Dependabot's alerts and
  security updates are repository settings.

## 1.4.0

Focus: export APIs and a large internal simplification at zero regression.

- `to_numpy(t1=None, t2=None, *, dtype=None)` exports a time range as a pair
  of fresh contiguous 1-D numpy arrays (`int64` timestamps, `float64` values;
  `dtype` overrides the value dtype with any scalar numeric dtype, e.g.
  `np.int64` for exact big-int payloads). numpy stays an optional dependency,
  imported lazily.
- `to_dict(t1=None, t2=None)` exports a time range as `{timestamp: object}`.
  Duplicate timestamps collapse to one value; which record wins is
  deterministic for a given storage state but otherwise unspecified (see
  `docs/python-api.md`). `to_dict` never imports numpy.
- Export bounds behave exactly like `log[t1:t2]` slicing; exports are
  snapshot-isolated, consume in bounded chunks so large exports cannot
  monopolize the GIL, and release their reader pin on every path. Conversion
  failures in `to_numpy` keep their original exception type with the failing
  row index attached as a note (PEP 678). Measured ~71-79 ns/record
  (`to_numpy`) and ~60 ns/record (`to_dict`) at 1M records.
- Internal simplification campaign: net -4,829 lines removed (dead functions,
  speculative surfaces, duplicated plumbing) with the full validation matrix
  green; same-harness A/B shows no regression and small wins (mixed read
  +5.5%, query-after-delete +7.2%, append +2.4%).
- `extend()` no longer raises a latent `SystemError` (NULL return without an
  exception) on non-EBUSY mid-stream engine failure.
- MSVC builds now use the C11 `<stdatomic.h>` backend (gated), aligning
  Windows atomics with the GCC/Clang path.

## 1.3.0

Focus: Python-facing usability and hot-path performance.

- `append(obj)` is handled in C, including auto-timestamping according to the
  instance `time_unit`.
- Common positional calls use lower-overhead dispatch paths:
  `append`, `range`, `since`, `until`, `point`, `equal`, `next_ts`,
  `prev_ts`, `delete_range`, and `delete_before`.
- `bulk_append(timestamps, objects)` adds an all-or-nothing typed-buffer ingest
  path for native-endian 1-D int64 timestamp buffers and list/tuple payloads.
- `extend(..., insert_on_error=True)` can skip type-invalid timestamps with a
  warning and exposes the cumulative `extend_skipped` counter; use
  `insert_on_error=False` for all-or-nothing validation.
- `min_ts` / `min_ts_floor`, richer `stats()["config"]`, `busy_events`, and
  `retired_queue_len` make long-running non-context-manager usage easier to
  monitor.
- `views()` / `PageSpan` usability is expanded with timestamp memoryviews,
  lazy `PageSpan.objects()`, `copy_timestamps()`, and typed stubs.
- Timestamp-buffer interop covers `bulk_append()` input buffers and
  `PageSpan.timestamps` memoryviews.
- Performance artifacts show v1.3 same-harness wins versus the v1.2.0 wheel:
  `append(obj)` 513.9 ns -> 117.1 ns, `append(ts, obj)` 352.1 ns -> 103.9 ns,
  and `bulk_append(np.int64 array, list)` 113.3 ns/record in its committed
  200k-record benchmark.

## 1.2.0

Focus: CPython runtime isolation and free-threaded readiness.

- The CPython extension uses multi-phase module initialization, per-module
  exception/type state, and module-owned heap types.
- Regular CPython 3.12-3.14 remains supported.
- Isolated subinterpreters with a per-interpreter GIL are supported.
- CPython 3.14t free-threaded builds are supported on the configured wheel set;
  the extension declares `Py_mod_gil = Py_MOD_GIL_NOT_USED` and import must not
  re-enable the GIL.
- Mutable binding state is synchronized explicitly with atomics, a core lock,
  handle-context locking, object critical sections, and atomic owner refs.
- Iterator, `PageSpan`, and handle/engine lifetime was refactored so readers can
  outlive the Python `Timelog` wrapper without use-after-free.
- CI gained required subinterpreter/free-threaded compatibility legs and
  advisory ThreadSanitizer coverage for the free-threaded stress suite.

## Persistent Contract Across Releases

- Timelog is in-memory. `close()` discards all records, flushed or not.
- `flush()` materializes pending writes into immutable in-memory segments while
  the instance is open; it is not durability.
- Writes and lifecycle operations on the same instance require external
  serialization. Snapshot readers can run concurrently.
- Write-path `TimelogBusyError` means the write was accepted; do not blindly
  retry the same write.
