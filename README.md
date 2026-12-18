# Timelog

In-memory, LSM-inspired, time-indexed multimap for Python.

Timelog stores many Python objects per timestamp, supports out-of-order ingest,
and answers timestamp/range queries from a native C17 engine through a CPython
extension.

[![License](https://img.shields.io/github/license/VldChk/timelog)](https://github.com/VldChk/timelog/blob/main/LICENSE)
[![PyPI version](https://img.shields.io/pypi/v/timelog-lib.svg)](https://pypi.org/project/timelog-lib/)
[![Python versions](https://img.shields.io/pypi/pyversions/timelog-lib.svg)](https://pypi.org/project/timelog-lib/)
[![Tests (PR)](https://github.com/VldChk/timelog/actions/workflows/tests-pr.yml/badge.svg?branch=main&event=push)](https://github.com/VldChk/timelog/actions/workflows/tests-pr.yml)
[![Packaging (PR)](https://github.com/VldChk/timelog/actions/workflows/packaging-pr.yml/badge.svg?branch=main&event=push)](https://github.com/VldChk/timelog/actions/workflows/packaging-pr.yml)
[![Dependency Review](https://github.com/VldChk/timelog/actions/workflows/dependency-review.yml/badge.svg)](https://github.com/VldChk/timelog/actions/workflows/dependency-review.yml)
[![Release (PyPI)](https://github.com/VldChk/timelog/actions/workflows/release-pypi.yml/badge.svg)](https://github.com/VldChk/timelog/actions/workflows/release-pypi.yml)
[![Coverage](https://codecov.io/gh/VldChk/timelog/branch/main/graph/badge.svg)](https://codecov.io/gh/VldChk/timelog)
[![CodeQL](https://github.com/VldChk/timelog/actions/workflows/codeql.yml/badge.svg)](https://github.com/VldChk/timelog/actions/workflows/codeql.yml)
[![Sanitizers](https://github.com/VldChk/timelog/actions/workflows/sanitizers.yml/badge.svg)](https://github.com/VldChk/timelog/actions/workflows/sanitizers.yml)
[![Python 3.12+](https://img.shields.io/badge/python-3.12%2B-blue)](https://github.com/VldChk/timelog)

## Why Timelog

Timelog is built for timestamp-first workloads where the core operation is "everything in `[t1, t2)`".  
It provides a native in-memory index with snapshot-consistent reads, out-of-order ingestion support, and sequenced range deletes.

At a high level, writes flow through mutable ingest state into immutable layers (memrun, L0, L1), while reads merge across layers with tombstone-aware filtering.  
The design is LSM-inspired, but explicitly scoped to an embedded in-memory engine.

Use it when you want a local Python object index optimized for:

- append-heavy event streams,
- range scans over integer timestamps,
- retention via logical deletes/tombstones,
- concurrent snapshot readers over live Python objects,
- zero-copy timestamp views for analytics-style scans.

For one thread, records in order and one payload object per record, two plain lists are the better tool: at 1,000,000
records they append 3.1 times faster and read a range 4.2 times faster. Timelog leads when records arrive out of order
and readers need a time-ordered view during ingest: 114 times at 1,000,000 records with a read every 100 writes. See
[Compared with plain Python structures](https://github.com/VldChk/timelog/blob/main/docs/performance.md#compared-with-plain-python-structures).

## Installation

Install from PyPI:

```bash
pip install timelog-lib
```

Or with `uv`:

```bash
uv add timelog-lib
```

`to_numpy()` needs numpy, an optional dependency: `pip install "timelog-lib[numpy]"`.

Distribution name is `timelog-lib`, import namespace stays `timelog`:

```python
from timelog import Timelog
```

## Runtime Support

- Regular CPython **3.12-3.15**.
- Isolated subinterpreters with a per-interpreter GIL.
- Free-threaded CPython **3.14t** (`Py_GIL_DISABLED=1`), Linux wheels only;
  importing Timelog does not re-enable the GIL.
- Typed package metadata is included (`py.typed` and `_timelog.pyi`).
- Platforms: 64-bit Linux (x86-64 and aarch64, glibc), macOS (x86-64 and
  arm64) and Windows x64. Not supported: 32-bit x86, and targets without
  native 64-bit atomics (mips32, ppc32, riscv32). Linux aarch64 wheels pass
  the Python test suite on a native arm64 runner, and Intel macOS wheels pass
  it under Rosetta. `tests-pr.yml` also builds and runs every suite natively
  on Linux arm64, for 3.13 and 3.14t.
- The C library builds as a static archive by default,
  `-DTIMELOG_BUILD_SHARED=ON` as a shared library. The
  shared library's soname carries the minor version
  (`libtimelog.so.<major>.<minor>`), so C code linked against it is rebuilt for
  each minor release. Its five `tl_pagespan_*` exports are internal to the
  Python binding, not part of the C API.
- Embedding the C library, with CMake 3.21 or later: `add_subdirectory()` after setting
  `TIMELOG_BUILD_PYTHON`, `TIMELOG_BUILD_CORE_TESTS` and `TIMELOG_BUILD_DEMOS`
  to `OFF` (as `core/tests/consumer/CMakeLists.txt` does), or link the
  installed `libtimelog.a` (`cmake --install <build> --component core`) with
  `-lpthread -lm`. A vendored copy needs `pyproject.toml` next to
  `CMakeLists.txt`: CMake reads the version from it. GCC and Clang Release
  builds keep a packager's `CMAKE_C_FLAGS_RELEASE`; MSVC builds replace it
  with their own (`/O2 /Ob2 /DNDEBUG /GL`).

Writes to one instance may come from several threads. Each engine call takes its
turn. An `extend()` is many calls: another thread's write or delete can land
between its chunks of 1,024 rows. Lifecycle operations must be externally
serialized. Independent snapshot readers can run concurrently.

## Highlights

Isolated subinterpreters and free-threaded CPython are supported. Auto-timestamp
`append(obj)` runs in C, `bulk_append()` ingests typed timestamp buffers directly,
and `to_numpy()` and `to_dict()` export a range. The
[release notes](https://github.com/VldChk/timelog/blob/main/docs/release-notes.md)
say what each release changed, and what an upgrade asks of you.

## Quickstart: Streaming

```python
from timelog import Timelog

log = Timelog.for_streaming(time_unit="ms")

# Auto-timestamp append
log.append({"event": "boot"})

# Operator-style explicit timestamp append
log[1_700_000_000_000] = {"event": "tick"}

# Half-open range query [t1, t2)
rows = list(log[1_700_000_000_000:1_700_000_000_001])
print(rows)  # [(1700000000000, {'event': 'tick'})]

log.close()  # deterministic cleanup; finalizer cleanup is best-effort
```

## Quickstart: Correctness Semantics

```python
from timelog import Timelog

log = Timelog(time_unit="ms")
log[10] = "A"
del log[5:15]              # delete [5, 15)
log[10] = "B"              # later insert at same ts

print(log[10])             # ['B']
print(list(log[0:20]))     # [(10, 'B')]

log.close()  # optional explicit cleanup
```

Timelog uses sequenced tombstones, so later inserts are not hidden by earlier deletes.

## Core Guarantees

- Time ranges are half-open: `[t1, t2)`.
- Reads are snapshot-consistent.
- Concurrency model: writers take turns, one engine call at a time, beside concurrent readers.
- Duplicate timestamps are allowed (multimap semantics).
- Write-path backpressure (`TimelogBusyError`) indicates the write was accepted; do not blind-retry the same write.
- `close()` discards all data. Timelog is in-memory; `flush()` improves open-instance visibility for readers, not durability.

## What Timelog Is (and Isn’t)

Timelog is:

- an embedded, in-memory timestamp index,
- optimized for append-heavy ingest and time-range retrieval,
- implemented in C17 with first-party CPython bindings.

Timelog is not:

- a durable storage engine,
- a distributed TSDB,
- a SQL query engine.

`close()` discards all data — the engine is in-memory, so nothing survives it.
`flush()` matters while the log is OPEN: it materializes pending writes into
immutable segments so zero-copy `views()` readers can see them.

## API Snapshot

Core Python facade surface:

- Constructors: `Timelog(...)`, `for_streaming(...)`, `for_bulk_ingest(...)`,
  `for_low_latency(...)`.
- Writes:
  - `append(obj)`, `append(obj, ts=...)`, `append(ts, obj)`.
  - `extend([(ts, obj), ...])` and `extend(timestamps, objects)`: an invalid
    timestamp raises as in `append()` (`insert_on_error=` is deprecated).
  - `bulk_append(timestamps, objects)` for contiguous native-endian int64 buffers
    plus a same-length list/tuple of payloads.
  - `log[ts] = obj`, `delete(t1, t2)`, `delete(ts)`, `cutoff(ts)`.
- Reads:
  - `log[t1:t2]`, `log[t1:]`, `log[:t2]`, `log[:]`.
  - `log[ts]` / `at(ts)`.
  - named iterators: `range`, `since`, `until`, `all`, `point` / `equal`.
  - iterator helpers: `len(it)`, `next_batch(n)`, and `it.view()`.
- Introspection and views:
  - `stats()`, `busy_events`, `retired_queue_len` (`extend_skipped` is
    deprecated with `insert_on_error`).
  - `views(...)` / `page_spans(...)` for zero-copy timestamp spans.
  - `PageSpan.timestamps` is a read-only memoryview; `PageSpan.objects()` lazily
    exposes the corresponding Python payloads.

See `docs/python-api.md` for the full behavior contract.

## Lifecycle, Threading, and Backpressure

- Most users should write `log = Timelog(...)` or use a preset constructor and
  keep the object for the required scope. A context manager is available but not
  required.
- Explicit `close()` gives deterministic cleanup. If omitted, collection
  auto-closes on a best-effort basis.
- Do not call `close()` concurrently with other operations on the same instance.
- Release active iterators, `PageSpan` objects, object views, and exported
  memoryviews before closing; they hold snapshot pins.
- Background maintenance can run automatically (`maintenance="background"`) or
  be controlled manually (`maintenance="disabled"` + `flush()` / `compact()` /
  `maint_step()`).
- `TimelogBusyError` on write operations means accepted write + pressure signal,
  not "write lost".

## Architecture

```text
Write Path                               Read Path
----------                               ---------
append/extend/delete                     snapshot + query([t1, t2))
      |                                           |
      v                                           v
  Memtable (mutable)  <--------------------  Snapshot view
      | seal
      v
  Memrun (immutable)
      | flush
      v
  L0 Segments (overlap)
      | compact
      v
  L1 Segments (windowed, non-overlap)
```

Reads plan sources across active + immutable layers, then run k-way merge with tombstone filtering based on sequencing/watermark state.  
Flush and compaction bound read fan-out over time.  
Deletes are logical tombstones; physical cleanup is deferred to maintenance.

`flush()` is a visibility operation, not durability: it publishes pending
writes into immutable in-memory segments so readers and zero-copy `views()` can
see them. A `close()` that returns has torn down the in-memory engine and
discarded all records; with a reader alive it raises and leaves the log open.

## Performance at a Glance

Measured on v1.5.0, same-harness A/B against v1.4.0 with `demo/bench_api.py`, AMD Ryzen AI 7 PRO 350, power-saver
profile with a 2 GHz cap, core 12, CPython `3.13.12`, 2026-11-09, commit `28d6c90`, five interleaved runs per side
(provenance, the 3.14t ratios and the limits: `docs/performance.md`):

| Operation | Unit | v1.4.0 | v1.5.0 | Change |
|---|---|---:|---:|---:|
| `append(obj)` | ns per call | 287.1 | 314.8 | 1.10x slower |
| `append(ts, obj)` | ns per call | 261.0 | 283.6 | 1.09x slower |
| `append(obj, ts=...)` | ns per call | 277.0 | 298.9 | 1.08x slower |
| `point(ts)`, random keys | ns per iterator, no record read | 745.0 | 622.7 | 1.20x faster |
| `equal(ts)`, random keys | ns per iterator, no record read | 779.5 | 696.3 | 1.12x faster |
| `next_ts(ts)`, random keys | ns per call | 682.1 | 699.8 | 1.03x slower |
| `range(t1, t2)`, random keys | ns per iterator, no record read | 823.0 | 734.9 | 1.12x faster |
| `delete_range(t1, t2)`, first 100,000 | ns per call | 25,868.8 | 327.6 | 79x faster |
| `delete_before(ts)` | ns per call | 176.6 | 209.0 | 1.18x slower |

The `append` rows hold with another log alive in the process. While a log's payload table grows into memory the
process has not used, v1.5.0 is faster: 0.83 to 0.91 times v1.4.0 by `benchmarks/ab.py`'s `py_append`. On a log at a
steady size it runs about 80 more instructions per append in the extension.

Batch writes, on the same run:

- `bulk_append(array('q'), list)`: **101.9 ns/record** on 200,000 records, 1.51x faster than v1.4.0
  (`docs/benchmarks/bulk_append.md`).
- `bulk_append` is **2.78x** faster than an `append(ts, obj)` loop and **2.75x** faster than `extend(zip(...))`.
- `extend(zip(...))` is 1.63x faster than v1.4.0.

Search-path optimization, `core/tests/bench_search_lower_bound.c` on the same machine:

- Size-gated branchless lower/upper-bound search measured **1.9x-4.9x faster**
  at gated sizes up to 262,144 records, and falls back to the neutral path for
  very large arrays where it no longer wins.

Historical scale snapshot (V0.9.3, `2026-02-15`, Linux x86_64, CPython `3.13.12`,
the 1 GB dataset `order_book_1GB_7pct_ooo_clean.csv`, `11,550,000` rows, 7% out of
order; a smaller dataset gives different numbers, `docs/BENCHMARK_1GB_7PCT_OOO_UNIX.md`):

- Batch ingest (`A2`): `191,105` records/sec.
- Full scan (`B4`): `18,088,679` records/sec.
- Append latency (`K1`, background): `p99 = 672 ns`.
- PageSpan iteration (`F1`): `1.48B` timestamps/sec on the timestamp-only span path.

Results are workload-, configuration-, and hardware-dependent.
The current publishable benchmark framing is `docs/performance.md`; older
reports are retained as historical snapshots.

Methodology and context:

- `docs/PERFORMANCE_METHODOLOGY.md`
- `docs/performance.md`
- `docs/benchmarks/bulk_append.md`
- `docs/benchmarks/max_delta_segments.md`
- `docs/BENCHMARK_1GB_7PCT_OOO_UNIX.md`
- `docs/BENCHMARK_REPORT.md`

Each data operation's cost, with its terms and conditions, is in the Complexity table of `docs/performance.md`. In short:

- in-order append is amortized O(1); an out-of-order record adds its share of one sort per head chunk,
- point and range reads cost one search per source, and maintenance keeps the sources few,
- a delete costs O(log T + k) for T pending tombstone intervals, k of them touched, plus one O(T) shift when it lands
  before pending ones.

## Documentation

- Index: `docs/index.md`
- Release notes: `docs/release-notes.md`
- Python API: `docs/python-api.md`
- Configuration: `docs/configuration.md`
- Error and retry semantics: `docs/errors-and-retry-semantics.md`
- Performance methodology: `docs/PERFORMANCE_METHODOLOGY.md`
- PyPI/release operations: `docs/pypi-release.md`

## License

MIT. See `LICENSE`.

## Contributing

PRs are welcome. Run core validation locally. Activate a venv first: CMake builds for the newest Python it finds, not for `python`, unless you pass
`-DPython3_EXECUTABLE=$(command -v python)`.

```bash
python -m pip install -r requirements-test.txt build twine
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DTIMELOG_BUILD_PYTHON=ON -DTIMELOG_BUILD_PY_TESTS=ON
cmake --build build --target timelog_e2e_build --config Release -j 2
ctest --test-dir build -C Release --output-on-failure
cmake -E env PYTHONPATH="$PWD/python" python -m pytest python/tests -q
```

Package build sanity:

```bash
python -m build
python -m twine check dist/*
```
