# Configuration

Sources of truth:
- C API config: `core/include/timelog/timelog.h` (`tl_config_t`)
- Python facade kwargs/presets: `python/timelog/__init__.py`

## Key Runtime Modes

- `maintenance="background"` (default)
- `maintenance="disabled"` (manual maintenance)

`Contract`
- In background mode, maintenance worker is auto-started by open.
- Each background instance owns one OS thread that wakes every
  `maintenance_wakeup_ms` (default 100 ms) even when idle: 2,000 idle logs are
  2,000 threads and measured 21 % of one core (v1.5.0, CPython 3.13, a 2 GHz
  cap, cores 12 and 14; v1.4.0 read 20 %). For many logs use
  `maintenance="disabled"` with periodic `flush()` / `maint_step()`, or a larger
  `maintenance_wakeup_ms`. When the OS refuses the thread (thread limit),
  opening a background log, `start_maintenance()` and `with log:` raise
  `TimelogError` ("could not start the background maintenance thread ...").

## Important Parameters

- `time_unit`: `s|ms|us|ns`
- `target_page_bytes`
- `memtable_max_bytes`
- `ooo_budget_bytes`
- `sealed_max_runs`
- `sealed_wait_ms` — how long a write waits for the worker to free a sealed
  slot; it waits only while the worker runs (manual mode or after
  `stop_maintenance()`: busy at once). In C, `tl_maint_stop()` ends a wait in
  progress, unless a `tl_maint_start()` follows before the waiting write
  wakes; in Python, a stop from another thread waits for it to end (see
  `docs/python-api.md`, Threads)
- `max_delta_segments` — the tiering↔leveling dial (see the dedicated section below)
- `window_size`, `window_origin`
- `delete_debt_threshold`
- `compaction={target_bytes,max_inputs,max_windows}` — caps on one compaction
  step, which always takes its first L0 segment, whatever that spans; an explicit `compact()` still covers all L0 work, over several steps
- `adaptive={target_records,min_window,max_window,hysteresis_pct,window_quantum,alpha,warmup_flushes,stale_flushes,failure_backoff_threshold,failure_backoff_pct}`
- Deprecated: the flat spellings `adaptive_<key>`, `compaction_target_bytes`,
  `max_compaction_inputs` and `max_compaction_windows`. Each call that uses one
  emits a `DeprecationWarning` at the caller's line (`-W error` makes it an
  exception); the value still applies, and timelog 2.0 removes them. One key
  passed both ways raises `ValueError`.
- `drain_batch_limit` — payload objects of removed records one call releases
  (Python only; see "Releasing removed payloads" below)
- `maintenance_wakeup_ms` — how often the background worker wakes when no work
  has woken it (default 100 ms; see Key Runtime Modes)
- `mostly_ordered_default` — the default of `extend(mostly_ordered=...)`; a hint,
  currently ignored by the engine (Python only)

Valid values, checked when the log opens (anything else raises `ValueError`,
or `OverflowError` for an integer outside the C type; C: `tl_open()` returns
`TL_EINVAL`). The message names the parameter, `adaptive` and `compaction`
values by their dict key (`adaptive['alpha'] must be finite`); the rules only
the engine checks (the byte minimum, the sealed-run cap, the adaptive window
bounds and `hysteresis_pct`) are listed together in one
`Timelog(): invalid configuration: ...` message. A key of `adaptive` or
`compaction` is one of the names above, as a whole: any other key raises
`ValueError` ("Unknown key ...", with the whole key as `repr()` shows it), a
known name followed by a NUL character among them, and so do two keys with
the same text (a `str` and a `str` subclass):

| Parameter | Valid values |
|---|---|
| `target_page_bytes`, `memtable_max_bytes`, `ooo_budget_bytes` | 0 (the default) or at least 256 bytes |
| `sealed_max_runs` | 0 (default 4) or 1 to 65,536 |
| `sealed_wait_ms`, `maintenance_wakeup_ms` | 0 to 4,294,967,295 ms, default 100; `maintenance_wakeup_ms=0` means the default, `sealed_wait_ms=0` busy at once |
| `max_delta_segments` | 0 (default 8) or a count up to `sys.maxsize` (9,223,372,036,854,775,807 on a 64-bit build) |
| `window_size` | 0 (sized from the data, about 65,536 records per window in ticks of any unit: see below) or positive, a fixed window when `target_records` is 0 (a nonzero target still picks) |
| `window_origin` | any timestamp (default 0). It aligns the open-time windows and, when the window is picked (the default, or with `target_records`), the first estimate's; an epoch started later aligns at its start, or at its end when it lies below all L1 data, so later window edges need not fall on the origin (window sizes stay multiples of the quantum, unless clamped to a `min_window` or `max_window` that is not one) |
| `delete_debt_threshold` | 0.0 (off, the default) to 1.0; NaN is rejected |
| `compaction` caps | 0 (unlimited, the default); `max_inputs` and `max_windows` up to 4,294,967,295, `target_bytes` up to `sys.maxsize` |
| `adaptive` | `target_records`: the records per window (0: 65,536), from the median time that many records take to arrive, in ticks; with an explicit `window_size` a nonzero target still picks. The window of new data may change until the warm-up ends, and older data keeps its own. For every config: no negative window or quantum, `min_window` at most `max_window`, `alpha` finite and 0.0 to 1.0, each count key within its C type. With `target_records` > 0 only: `hysteresis_pct` at most 100 (in C, `alpha` too). Those two and `warmup_flushes`, `stale_flushes`, `failure_backoff_threshold` and `failure_backoff_pct` do nothing since 1.5: each warns (`DeprecationWarning`), and 2.0 removes them |
| `drain_batch_limit` | 0 (unlimited, the default) to 4,294,967,295 |

## Releasing removed payloads: `drain_batch_limit`

When a flush or compaction physically removes a record, the log's reference
to its payload object is released later, by a drain at the end of a call into
the log, once no open reader can still yield the record. These calls end with
a drain when they return: every write (`append()`, `extend()`, `bulk_append()`,
`log[ts] = obj`, the deletes), `flush()`, `compact()`, `maint_step()`,
`stop_maintenance()`, `validate()`, `stats()` and every read that returns its
answer (`len(log)`, `log[ts]`, `ts in log`, `min_ts()`, `to_dict()` and their
kin). A read that returns a reader (a slice, `range()`, `views()`, a
`PageSpan`) drains nothing when it opens: the drain comes when the reader is
closed, exhausted or collected. `start_maintenance()` and the attributes,
`retired_queue_len` among them, drain nothing. A call that raises need not
drain: a write that raises `TimelogBusyError` stored its row and drained
nothing. With the default `drain_batch_limit=0` a drain releases
every payload it may, so it pauses in proportion to what it frees (each
payload's `__del__` included): the call after a large retention delete, or
the `close()` of a reader that held many payloads back.

For latency-sensitive callers, `drain_batch_limit=N` spreads that pause: a
call releases at most N payloads and checks at most max(N, 4096) against the
open readers; the rest wait for later calls. Each tick must then make enough
calls to keep up (about removed / N calls per tick), or the queue grows; watch
`retired_queue_len`. `close()` releases everything.

On free-threaded 3.14t, CPython runs an object's destructor on the thread that
created it, if that thread is still alive, the next time that thread runs
Python code, unless a garbage collection on another thread runs it first. On
3.14.3t a creator blocked in `join()` runs none until it wakes, so
`retired_queue_len` can read 0 before they run, and N bounds what one call
releases, not whose thread pauses.

On 3.14.3t, destructors that run Python code can also nest: each starts the
next queued destructor before its own body runs. When other threads release
many payloads while their creator runs Python, the nesting can pass the
recursion limit. CPython then skips those bodies, and for each `__del__` it
skips prints `Exception ignored while calling deallocator` with a
`RecursionError`. The payloads are still freed and the log loses no record.
The cause is CPython's: it does the same without timelog, and
`drain_batch_limit` does not bound it. To avoid it, give payloads no `__del__`
and no weakref callback: check a plain `weakref.ref` instead.

## The default window

L1 segments partition time into windows. With `window_size=0` (the default) a
log sizes them from its own timestamps: a window is the time about 65,536
records take to arrive (`adaptive={"target_records": N}` sets the count), the
lower median over a sample of the stored records, in ticks. The unit never
enters, so ms, µs and ns integers get the same segments, and one far record,
such as an epoch-0 sentinel or a row dated 9999-12-31, moves one sample and
not the window once the estimate samples three or more records; from two,
their gap sets it. Before the first compaction the window is one hour in
`time_unit`, so `time_unit` still sets the `append(obj)` clock, the labels and
that first window, delete debt included. `stats()["adaptive"]["window"]` (C:
`tl_stats_t.adaptive_window`) reports the window of the first estimate or of
the newest switch. `window_size=3_600_000` on ms data keeps 1.4.0's hour.

The warm-up is the first 2^20 stored records, or 16 windows' worth for a
target below 65,536, or one window's worth for a target above 2^20. The first
compaction estimates the window, then again each time
the stored records have doubled, and once at the warm-up's end. The windows
freeze at the first estimate at or past the warm-up's end that finds a
window; after one that finds none, the next compaction estimates again. An
estimate more than 2x off the window of the newest data can start a new epoch:
from past the last L1 segment that starts at or below the median new record,
up to the next segment's window. Data inside that window keeps its windows,
and where the two segments meet no epoch starts. Older data keeps its windows,
and no record is copied: the one L1 window the epoch starts in is cut short,
keeping its pages.

Records that share one timestamp size no window. When most of the sample
shares its timestamp, as in loads stamped with one date or one second that
hold more than 1.5 to 2 times the target per stamp (at the default, 98,304
records with 2 stamps, 131,072 with many), the median fill time is 0: that
estimate commits nothing, the window stays as it was, and the next
compaction estimates again. Three loads
of 100,000 records a day apart, each at one ms, then 10,000 records spread
over the three days: 50 L1 segments (an hour: 72). 1,100,000 records stamped
at whole seconds, 200,000 per second, then 1,000,000 at 1 kHz: 17. Until data
with spacing arrives the window is the open-time hour in `time_unit`, so on
µs or ns data pass `time_unit`.

The levers below take ticks, like every window bound: an hour is
`HOUR = 3_600_000` on ms data, `3_600_000_000` on µs and
`3_600_000_000_000` on ns, and "an hour" means `HOUR`. A literal
`3_600_000` on µs or ns data is 3.6 s or 3.6 ms, below the 65.5 s window,
so it changes nothing.

**After loading a history, call `flush()` then `compact()` before live data.**
In background mode `compact()` only requests the step: a script that must be
sure waits, writing nothing meanwhile, until `stats()["storage"]["segments_l0"]`
is 0. `segments_l1` above 0 does not show it: an earlier history, or a load the
worker flushed and compacted on the way, has L1 segments before the request. The history
then keeps its own windows. Minute bars, then 1,000,000 ticks at 1 kHz, L1
segments, the same in ms, µs and ns:

| Bars before the ticks | Default flow | `flush()`, `compact()`, wait | 1.4.0's hour |
|---|---|---|---|
| a week, 10,080 | 9,245 | 18 | 169 |
| a month, 43,200 | 39,567 | 19 | 721 |
| a quarter, 129,600 | 118,669 | 20 | 2,161 |
| a year, 525,600 | 25 | 26 | 8,761 |

Without the step, a history shorter than the first compaction (about 350,000
records in the default flow: eight seals of the 1 MiB memtable) is compacted
with the live data, and its bars sit alone in the ticks' windows.
`adaptive={"min_window": HOUR}` is the second lever: 721 segments for the
month, in every unit.

What the picker gives, counted on v1.5.0, L1 segments in every unit (1.4.0's
hour in parentheses, ms / µs / ns where they differ):
- 10,000 daily records: 1 segment of 65,536 days (10,000).
- 20,000 hourly records: 1 segment (20,000); hourly data written live, with a
  compaction every few records, 1 as well.
- 200,000 records one per second: 4 segments of 18.2 hours (56 / 55,556 /
  200,000).
- 4,000,000 records at 1 kHz: 62 segments of 65.5 s (2 / 1,112 / 1,111,111).
- A 100/s stream of 728,001 records with one record at ts 0: 13 segments of
  655 s (4 / 2,024 / 728,001).

Stragglers after a sparse backfill, at 100 records per second, one in 100,000
up to 24 hours late: 0.312 records copied per record, against 1.569 for an
explicit hour. Below about 18 records per second (65,536 per hour) the default
window passes an hour: at 10 per second, with a 64 KiB memtable, it copies 2.734
per record, against 1.719 for an hour, and `adaptive={"max_window": HOUR}` caps
it at the hour: 1.719.

Shapes the default does not fix, each with its lever, counted on v1.5.0:
- A history shorter than the first compaction, then live data, in the default
  flow: above, 39,567 segments for a month (45.8 bytes per record; an hour:
  721, 16.6). `flush()` then `compact()`: 19; `min_window` of an hour: 721.
  The worst history is just under half the first compaction: 170,000 bars
  give 155,656 segments, about 116 bytes per record (`min_window` of an hour:
  2,835, about 18). Under the default `busy_policy="raise"` such a bulk load
  can raise `TimelogBusyError` where an hour raises none: a quarter of bars
  raised it up to once per run on a quiet machine and up to 3 times on a loaded
  one, a count that depends on thread timing.
- A history loaded below live data that does not double the stored records:
  a month of bars after 200,000 ticks lands in the ticks' 65.5 s windows,
  39,570 segments (an hour: 721). `min_window` of an hour: 721.
- One record dated ahead of a live stream, compacted with the history: the
  stream stays in the history's wide window until it passes that record. A
  month of minute bars with one record 1 hour ahead, then 720,000 records at
  100 per second with stragglers: 5.564 records copied per record and 7
  segments, against 2.605 and 12 without that record (one 1 day ahead, in the
  next window, costs nothing: 2.605). At one record per second the two match,
  0.122. Keep future-dated records out of the history's compaction: write them
  after the stream passes them, or into another log.
- A burst in the warm-up's last compaction, in a log that compacts fewer than
  65,536 records at a time (frequent `flush()` or `compact()` calls, or manual
  maintenance): that burst sizes every later window, 15,275 segments after
  1,000,000 more records at one per second, against 32 without it (an hour:
  570). `min_window` at the stream's window, or `window_size`.
- Phases of density inside the first estimate, one median for all of them:
  14,531 segments, 21.8 bytes per record (an hour: 265, 16.1). `min_window` of
  an hour: 265.
- Dense data turning sparse after the warm-up: 525,616 segments, as an hour's
  525,601. Two logs; `window_size` is no lever.
- A sparse history of more than 2^20 records, then a stream with stragglers:
  the windows freeze on the history's and the stream pays them, 8.517 records
  copied per record against an hour's 1.569. Two logs: `window_size` or
  `max_window` of an hour give 1.569 but split the history into 1,100,026
  segments.
- Dense late data: see "In-memory cost note" below.

Windows that follow the load after the warm-up come in a later release.

## Backpressure: `busy_policy`

How write-path backpressure (engine `TL_EBUSY`) is surfaced. The default is `busy_policy="raise"`.
In every case THE WRITE WAS ACCEPTED — the policy only decides what happens next:

- `busy_policy="raise"` — raise `TimelogBusyError` (do not retry the write;
  it is already in the log). Right for latency-sensitive callers that want
  to shed load explicitly. One `extend()` call stores its whole input and
  then raises once, so shed load between calls, not inside one.
- `busy_policy="flush"` — synchronously flush to relieve pressure, then
  continue. The production default for streaming ingest (`for_streaming`).
  The flush is best effort: if it fails, the write still stands, nothing is
  raised and the failure is not kept. The rows wait in memory: the next
  `flush()` (in disabled mode also `maint_step()`) flushes them, and raises
  only if it fails itself; in background mode the worker retries it and counts
  `stats()["operational"]["maintenance_failures"]`.
- `busy_policy="silent"` — swallow the signal and continue. Use only with
  external monitoring: watch `stats()["operational"]["busy_events"]`, which
  counts backpressure under every policy.

So under the default a plain append loop can raise, although every record is
stored:

- `maintenance="disabled"`: no worker drains the sealed queue. At the default
  sizes every write raises from about record 218,000 until a `flush()`. That is
  in-order data; out-of-order data gets there sooner, random order by about
  record 30,000 (counted on v1.5.0: 218,454 and 30,429).
- `for_low_latency()`: `sealed_wait_ms=0`, so every write raises while the sealed
  queue is full. The one worker flushes nothing while it compacts, so the queue
  fills when a compaction outlasts the writer's next `sealed_max_runs` memtables,
  and one such compaction can mean tens of thousands of raises. A compaction
  copies much when records land across old windows or share one timestamp. A
  smaller memtable, a batch write or a faster writer fills the queue sooner. An
  in-order loop, or records at most 1,000 positions late, rarely fills it at the
  preset's size. Thread timing and the load decide the count.
- `Timelog()`: a write waits up to `sealed_wait_ms` (default 100 ms) for the
  worker, and raises if the queue is still full. On macOS a wall-clock change
  can stretch that wait; see `docs/operations.md`, Known Limits.

Catch `TimelogBusyError` and never retry the write, or choose `"flush"` or
`"silent"`:

```python
for ts, event in stream:
    try:
        log.append(ts, event)
    except TimelogBusyError:
        log.flush()   # the record is stored: relieve the queue, never retry
```

Chronic backpressure means maintenance cannot keep up: lower the ingest
rate, raise `memtable_max_bytes`/`sealed_max_runs`, or switch to
`maintenance="disabled"` + periodic manual `flush()` for bulk loads.

## Retention floor: `min_ts`

`Timelog(min_ts=X)` installs a persistent lower bound: writes below `X`
raise `ValueError`, but for an `append()`, `log[ts] = obj` or `bulk_append()`
during which the log was closed and reopened, which breaks the lifecycle rule
(`docs/python-api.md`, Threads). Read it back via `log.min_ts_floor` or
`stats()["config"]["min_ts"]`. (This is the configuration knob; the `min_ts()`
METHOD reports the smallest timestamp currently visible in the data.)

## Python Presets

- `for_streaming`: background + flush busy policy.
- `for_bulk_ingest`: disabled maintenance + larger memtable.
- `for_low_latency`: `busy_policy="raise"` with no wait + small memtable: every write must handle
  `TimelogBusyError`. It leaves `drain_batch_limit` at 0, so one call can free every payload a compaction retired: set
  it to bound that pause.

## Zero Semantics

`Contract`
- For most numeric fields, `0` means "use engine default".
- Exceptions are documented in the public header and facade docs (notably fields where `0` can mean disabled or immediate behavior).
- `window_size=0` means a window sized from the data and `adaptive["target_records"]=0` means 65,536: zeros no
  longer turn adaptive sizing off. Set `window_size` for a fixed window.

## Tuning `max_delta_segments` (the tiering↔leveling dial)

`max_delta_segments` (default **8**) bounds the number of L0 segments before the compaction worker
collapses them into the leveled L1. It is Timelog's single tiering↔leveling knob — an *analogy* for how
eagerly the overlapping L0 tier is collapsed; it does **not** change the L0→L1 merge algorithm or L1's
non-overlapping-window discipline, which are fixed.

- **Lower** (2–4) → eager *leveling*: compact often. Low read fan-in, but high write-amplification and
  compaction CPU.
- **Higher** (16–32) → lazy *tiering*: let L0 accumulate. Cheap writes, but higher read fan-in.

### Measured trade-off (saved experiments; directional, not contractual)

Knob matrix — *steady workload, N=400k, 3 paired-seed medians* (internal compaction benchmark; see
[the benchmark artifact](benchmarks/max_delta_segments.md)):

| `max_delta_segments` | write-amp (segment re-merge **proxy**, not bytes) | compaction CPU | point read p50 |
|---|---|---|---|
| 2  | 75.0 | 57.9 ms | ~720 ns |
| 8 (default) | 18.7 | 24.9 ms | ~690 ns |
| 32 | 2.68 | 5.6 ms | ~750 ns |

Measured on v1.2.0, which like 1.4.0 rewrote every window a compaction touched; a compaction now keeps the full pages its
new records cannot reach, so for in-order data the write-amp column overstates what is copied (see "In-memory cost
note" below).

The knob swings **write-amp ~28×** and **compaction CPU ~10×**, while **point-read latency stays nearly
flat** (~650–760 ns across steady / out-of-order / delete workloads). Reads stay flat because in-order and
mildly-out-of-order segments hold *disjoint* time ranges that fence-pointer pruning skips; in-order read
latency grows only gently with L0 depth (≈1.2× at 32 segments, ≈1.7× at 128).

**The exception — adversarial out-of-order overlap** (*N=200k*): when every L0 segment spans the whole time
domain, fence-pruning cannot skip any segment and every query merges all of them. There, **not compacting
costs ~5.3× read latency** (~600 ns → ~3170 ns); conversely, compacting uses ~23% fewer pages (49 vs 64).
This is the case the default protects against.

### Guidance

The write-amp and compaction-CPU figures below were measured on v1.2.0. Since compaction keeps pages, in-order
data copies about the same at any trigger, as counted on v1.5.0: 400,000 records at one per ms into a one-hour window
rewrite 0.015, 0.004 and 0 L1 records per record at triggers 2, 8 and 32 (2.185, 0.874 and 0 on 1.4.0, which shares no
pages). With 1 % of them late at random over the history they still rewrite 2.185, 0.874 and 0: the trade-off below now
concerns out-of-order and late data.

- **Default (8)** — balanced and safe for unknown / mixed workloads. Under adversarial out-of-order overlap
  it already delivers the compacted ~600 ns reads (a lower trigger gains nothing there), and it rewrites far
  less than an eager trigger = 2 (steady-workload write-amp 18.7 vs 75.0, above). It is a safe default under
  the current (limited) evidence — *not* a proven optimum. Changing it would need subprocess-isolated,
  ≥5-seed, 2–5M-record validation showing a higher value dominates **without** regressing the adversarial-OOO
  read cliff.
- **Lower (2–4)** — only if you must minimize read latency under *heavy out-of-order overlap* and can afford
  the cost: trigger = 2 measured a **write-amp of 75.0 and 57.9 ms compaction CPU** — ~4× the write-amp and
  ~2.3× the CPU of the default (table above). Usually unnecessary — the default already delivers ~600 ns
  out-of-order reads.
- **Higher (16–32)** — for **write-heavy, mildly-out-of-order** workloads whose segments
  fence-prune: cuts compaction CPU up to ~4.4× and write-amp up to ~7× **versus the default (8)** at little
  read cost (in-order data gains little since compaction keeps pages, above). Caveats:
  - The savings assume the **default unbounded `compaction.max_inputs` / `max_windows`**. If you cap those,
    each compaction drains only that many L0 segments, so a high trigger yields *more frequent, smaller*
    compactions and the savings shrink.
  - **Workload drift is silent.** A workload that starts in-order and later develops time-overlap inherits
    the ~5.3× read cliff with no error. The "free" read result depends on fence-pruning, which is
    `window_size`-sensitive.
  - The recommendation is in *segment count*; the byte and latency impact scales with `memtable_max_bytes`
    (bigger memtable → bigger L0 segments) and `window_size`.

### The "never compacts" trap

Raising `max_delta_segments` above the number of L0 segments your workload ever accumulates stops the
**automatic L0-count trigger** from firing. Compaction can *still* be driven by:

- pending deletes: compaction is also due once the L0 segments hold 4,096 tombstone intervals (see below);
- `delete_debt_threshold` (when > 0): delete / TTL-driven compaction still runs and drains the L0 backlog
  as a side effect; and
- an explicit `compact()` call, which requests compaction regardless of the knob.

The genuine trap is therefore a **delete-free workload that relies solely on the automatic trigger and never
calls `compact()`**. While it stays below the trigger, L0 is never merged and every read pays for each L0 segment.
The backlog does not grow without bound: the flush that reaches `max_delta_segments` segments makes compaction due.
In the benchmark, setting `max_delta_segments = 32` against a workload that only ever produced 16 L0 segments
compacted *zero* times → 5.3× slower reads. In manual mode (`maintenance="disabled"`) nothing runs between calls, so
L0 grows by one segment per flush, without bound, until a `maint_step()`: `maint_step()` runs
the automatic trigger as well as an explicit `compact()`; call `flush()` (or `compact()`) and drive
`maint_step()` until it returns `False`. With compaction caps that takes one step per capped compaction.

### Pending deletes trigger compaction

Compaction is also due once the L0 segments hold 4,096 tombstone intervals (a fixed constant, not a knob),
however few segments hold them. A read pays for the pending tombstones over its range: a narrow read finds
them by binary search, but a full count, `len` and `stats` grow with their number. With deletes pending in two or
more of the memtable, its sealed runs and the L0 segments, `min_ts()`, `next_ts()` and the start of a wide read such
as `iter(log)`, `since()` or `to_numpy()` also copy the deletes past their start. 1.4.0 also scanned each
source's pending tombstones from the first to start a read, and kept them until `max_delta_segments` segments
arrived, for good on an idle log. A tombstone counts once it is flushed: a background log flushes deletes one memtable at a time
(about 32,000 point deletes per MiB of `memtable_max_bytes`), so each such compaction folds a memtable's worth.
Repeated `cutoff()` / `delete_before()` calls coalesce into one interval and never trigger it.

Cost: each compaction it starts rewrites every window whose record span a flushed delete newer than its segment
overlaps, all of that window's live records, and, as every compaction does, the part of each window its new
records reach (see "In-memory cost note" below).
Counted in `f102_trigger_write_amplification` (core tests), 100,000 records in 10
windows and 4 rounds of 5,000 point deletes, each round flushed:

| Deletes | Records rewritten, trigger | One compaction at the end |
|---|---|---|
| spread over the whole log | 350,000 (17.5 per deleted record) | 80,000 (4 per deleted record) |
| in the newest 3 windows | 70,000 (3.5 per deleted record) | 10,000 (0.5 per deleted record) |

Deletes spread over a long history therefore cost a rewrite of the history per flushed memtable of deletes; deletes
of recent events rewrite only the recent windows.

### Not a space / delete lever

Space-amplification is driven by tombstones, not this knob (a delete-storm workload held space-amp ≈ 1.67 at
every trigger value). To reclaim deleted space, use `delete_debt_threshold` and `delete_before` / TTL
deletes, not `max_delta_segments`.

### In-memory cost note (RUM)

Because Timelog is in-memory, compaction write-amplification is CPU + transient RAM (memcpy) — not disk I/O,
fsync, or flash wear — which is *cheaper* than a disk LSM and why the default is comparatively relaxed. It is
**not free**, though. What one compaction copies, per window that gets new records, the figures counted on v1.5.0:
- the new records, plus the window's records from the first page a new record can land in to the window's end. The
  full pages before it are kept as they are, shared by the old and the new segment (1.4.0 copied the whole window
  every time: 30 copies per record for 20M in-order records in one window). An in-order stream copies its new
  records and the window's last page; a late record copies from its page to the window's end; random-order data
  over a dense window copies the window. A compaction copies from the page of the window's earliest new record, so
  late records spread over a window keep 1.4.0's cost: with 1 % of 10M records in one window arriving late, at
  random over the history, and maintenance every 20,000 records, compaction copies 15.2 records per record, as in
  1.4.0 (in order: 1.006).
- every stored record at the timestamp of the window's earliest new record, since the pages a compaction keeps hold
  only records below that timestamp. A timestamp that gets records in every compaction is therefore copied whole each
  time, and its cost grows with the square of its count. 240,000 records at one timestamp, compacted every 20,000,
  copied 1,560,000 records, against 265,892 with distinct timestamps.
- the whole window when a delete or a retention cutoff newer than its segment overlaps the segment's records
  (see "Pending deletes trigger compaction" above).

While it merges, a compaction's memory rises above the live data by the pages it writes, about the records it
copies, and at most one page of records more; its inputs, kept pages included, are live data already. 400,000
in-order records compacted into a window of 4M rise by 6.6 MB (16.5 bytes per new record; 196.4 MB on 1.4.0, which
shares no pages), with one late record in the middle of the window by 38.6 MB, and a full rewrite of one dense window of
1M random-order records peaks at 32 bytes per record, 16 of them live (1.4.0: 74, 25 of them kept from the unsorted batch
that loaded the records). The pages it does not keep are freed
after the publish, once no snapshot holds them. A flush holds about three times the memtable run it flushes (its
sorted records and their pages), bounded by `memtable_max_bytes` or the largest batch, not by the size of the log. The merge also costs CPU and cache pressure, and a very low trigger (2) compacts the
most often — the 75.0 write-amp / 57.9 ms above.

See also: [Compaction and Maintenance internals](internals/components/compaction-and-maintenance.md) ·
[Performance methodology](PERFORMANCE_METHODOLOGY.md).
