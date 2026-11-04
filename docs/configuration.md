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
  2,000 threads and measured 15 % of one core. For many logs use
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
  progress; in Python, a stop from another thread waits for it to end (see
  `docs/python-api.md`, Threads)
- `max_delta_segments` — the tiering↔leveling dial (see the dedicated section below)
- `window_size`, `window_origin`
- `delete_debt_threshold`
- `compaction={target_bytes,max_inputs,max_windows}` — caps on one compaction
  step; an explicit `compact()` still covers all L0 work, over several steps
- `adaptive={target_records,min_window,max_window,hysteresis_pct,window_quantum,alpha,warmup_flushes,stale_flushes,failure_backoff_threshold,failure_backoff_pct}`
- Deprecated: the flat spellings `adaptive_<key>`, `compaction_target_bytes`,
  `max_compaction_inputs` and `max_compaction_windows`. Each call that uses one
  emits a `DeprecationWarning` at the caller's line (`-W error` makes it an
  exception); the value still applies, and timelog 2.0 removes them. One key
  passed both ways raises `ValueError`.
- `drain_batch_limit` — payload objects of removed records one call releases
  (Python only; see "Releasing removed payloads" below)

Valid values, checked when the log opens (anything else raises `ValueError`,
or `OverflowError` for an integer outside the C type; C: `tl_open()` returns
`TL_EINVAL`). The message names the parameter, `adaptive` and `compaction`
values by their dict key (`adaptive['alpha'] must be finite`); the rules only
the engine checks (the byte minimum, the sealed-run cap and the two adaptive
bounds) are listed together in one `Timelog(): invalid configuration: ...`
message:

| Parameter | Valid values |
|---|---|
| `target_page_bytes`, `memtable_max_bytes`, `ooo_budget_bytes` | 0 (the default) or at least 256 bytes |
| `sealed_max_runs` | 0 (default 4) or 1 to 65,536 |
| `sealed_wait_ms`, `maintenance_wakeup_ms` | 0 to 4,294,967,295 ms, default 100; `maintenance_wakeup_ms=0` means the default, `sealed_wait_ms=0` busy at once |
| `max_delta_segments` | 0 (default 8) or any count |
| `window_size` | 0 (one hour in `time_unit`, widened once at the first compaction for sparse data: see below) or positive |
| `window_origin` | any timestamp (default 0). With `adaptive`, it aligns the first estimate's windows; an epoch started later aligns at its start, or at its end when it lies below all L1 data, so later window edges need not fall on the origin (window sizes stay multiples of the quantum) |
| `delete_debt_threshold` | 0.0 (off, the default) to 1.0; NaN is rejected |
| `compaction` caps | 0 (unlimited, the default) or any count |
| `adaptive` | `target_records` 0 (off) or the records per window, from the median time that many records take to arrive, in ticks: the window of new data may change until the warm-up ends, and older data keeps its own. `alpha` 0.0 to 1.0, `hysteresis_pct` at most 100 (both otherwise ignored, as are the other four keys), no negative window, `min_window` at most `max_window` |
| `drain_batch_limit` | 0 (unlimited, the default) to 4,294,967,295 |

## Releasing removed payloads: `drain_batch_limit`

When a flush or compaction physically removes a record, the log's reference
to its payload object is released later, by a drain on the next call into the
log (any write, read or maintenance call), once no open reader can still
yield the record. With the default `drain_batch_limit=0` a drain releases
every payload it may, so it pauses in proportion to what it frees (each
payload's `__del__` included): the call after a large retention delete, or
the `close()` of a reader that held many payloads back.

For latency-sensitive callers, `drain_batch_limit=N` spreads that pause: a
call releases at most N payloads and checks at most max(N, 4096) against the
open readers; the rest wait for later calls. Each tick must then make enough
calls to keep up (about removed / N calls per tick), or the queue grows; watch
`retired_queue_len`. `close()` releases everything.

## The default window

L1 segments partition time into windows of `window_size`; the grid freezes
when the first L1 segment is built, and the window never changes after that.
With `window_size=0` (the default) and no `adaptive={...}`, that first
compaction picks the window once, from the records waiting in L0: it starts
at one hour in `time_unit` and doubles while those records touch more windows
than they fill pages (a page holds about 4,000 records with the default
64 KiB pages), up to 24 hours. It counts the windows the records touch, not
the time from the oldest record to the newest, and reads only record
timestamps: a `delete_before()` says nothing about density.
`stats()["adaptive"]["window"]` (C: `tl_stats_t.adaptive_window`) reports the
window in effect, in every mode.

What widens:
- Hourly data: 20,000 hourly records make 834 L1 segments of 24 hours; 1.4.0
  made 20,000 one-record segments (up to 861 bytes per record). Timestamps in
  `us` or `ns` passed to the default `ms` unit (one "hour" is then 3.6 s or
  3.6 ms) widen the same way, within the same 24x cap.
- A first compaction with less than a page of records takes 24 hours at once
  when every record, two at least, sits alone in its hour: a live hourly
  series flushed early (eight `flush()` calls start a background log's first
  compaction) gets 24-hour windows, not one segment per record.
- Data near one page per hour can take two hours: a partly filled first and
  last hour count as hours touched (4,200 records per hour for ten hours from
  mid-hour touch 11 hours and fill 10 pages).
- Known issue: far records count one window at every size, so a first
  compaction of a page or more takes 24 hours when they are at least as many
  as its full pages, dense data or not: one `append(0, ...)` before 8,000
  dense records flushed in eight `flush()` calls does it.

What does not widen:
- Dense data keeps one hour while the hours its records touch, records far
  from the rest included (an epoch-0 sentinel, an old backfilled row), are no
  more than its full pages: each far record adds one window, not the time up
  to it. An hour of records at 100 per second keeps the one-hour window with
  one far record or ten.
- A first compaction with less than a page of records in which two records
  share an hour keeps one hour, for good.
- Daily and slower series: the window stops at 24 hours, so one record per
  day or less still gets one L1 segment per record (about 760 bytes each), as
  in 1.4.0. Pass `window_size` for such data, for example a week or a month
  in `time_unit`.

Cost: the wide window stays for good.
- Dense data written after a sparse backfill shares the 24-hour windows. A
  compaction keeps the full pages a window's new records cannot reach (see
  "In-memory cost note" below), so an in-order stream copies about what it
  copies with an explicit one-hour window: its new records and the window's
  last page. A delete or a retention cutoff over the window's records
  rewrites it whole, and a late record rewrites it from the record's page on:
  up to 24 times the records of a one-hour window each time.
- `delete_debt_threshold` measures the deleted share of a window, so a
  bounded `delete_range()` over one hour counts 1/24 in a 24-hour window
  (1.4.0: the whole one-hour window), and debt starts compaction later.
  `cutoff()` and `delete_before()` count in full, as before.
- An explicit `window_size` or adaptive sizing keeps 1.4.0's behaviour; pass
  `window_size` when the data's density is known.

## Backpressure: `busy_policy`

How write-path backpressure (engine `TL_EBUSY`) is surfaced. In every case
THE WRITE WAS ACCEPTED — the policy only decides what happens next:

- `busy_policy="raise"` — raise `TimelogBusyError` (do not retry the write;
  it is already in the log). Right for latency-sensitive callers that want
  to shed load explicitly. One `extend()` call stores its whole input and
  then raises once, so shed load between calls, not inside one.
- `busy_policy="flush"` — synchronously flush to relieve pressure, then
  continue. The production default for streaming ingest (`for_streaming`).
  The flush is best effort: if it fails, the write still stands and nothing
  is raised; the next `flush()` raises the failure (in disabled mode also
  `maint_step()`); in background mode the worker retries it and counts
  `stats()["operational"]["maintenance_failures"]`.
- `busy_policy="silent"` — swallow the signal and continue. Use only with
  external monitoring: watch `stats()["operational"]["busy_events"]`, which
  counts backpressure under every policy.

Chronic backpressure means maintenance cannot keep up: lower the ingest
rate, raise `memtable_max_bytes`/`sealed_max_runs`, or switch to
`maintenance="disabled"` + periodic manual `flush()` for bulk loads.

## Retention floor: `min_ts`

`Timelog(min_ts=X)` installs a persistent lower bound: writes below `X`
raise `ValueError`. Read it back via `log.min_ts_floor` or
`stats()["config"]["min_ts"]`. (This is the configuration knob; the `min_ts()`
METHOD reports the smallest timestamp currently visible in the data.)

## Python Presets

- `for_streaming`: background + flush busy policy.
- `for_bulk_ingest`: disabled maintenance + larger memtable.
- `for_low_latency`: stricter busy behavior + small memtable.

## Zero Semantics

`Contract`
- For most numeric fields, `0` means "use engine default".
- Exceptions are documented in the public header and facade docs (notably fields where `0` can mean disabled or immediate behavior).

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

Measured with 1.4.0, which rewrote every window a compaction touched; a compaction now keeps the full pages its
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

The write-amp and compaction-CPU figures below were measured with 1.4.0. Since compaction keeps pages, in-order
data copies about the same at any trigger: 400,000 records at one per ms into a one-hour window rewrite 0.015, 0.004
and 0 L1 records per record at triggers 2, 8 and 32 (2.185, 0.874 and 0 without page sharing). With 1 % of them
late at random over the history they still rewrite 2.185, 0.874 and 0: the trade-off below now concerns out-of-order
and late data.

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
calls `compact()`** — there, L0 (and read-amplification) grow unbounded. In the benchmark, setting
`max_delta_segments = 32` against a workload that only ever produced 16 L0 segments compacted *zero* times →
5.3× slower reads. In manual mode (`maintenance="disabled"`) nothing runs between calls: `maint_step()` runs
the automatic trigger as well as an explicit `compact()`; call `flush()` (or `compact()`) and drive
`maint_step()` until it returns `False`. With compaction caps that takes one step per capped compaction.

### Pending deletes trigger compaction

Compaction is also due once the L0 segments hold 4,096 tombstone intervals (a fixed constant, not a knob),
however few segments hold them. Each read pays for the pending tombstones it meets (the cost of iterator
creation, `len`, `stats` and `next_ts` grows with their count), and 1.4.0 kept them until `max_delta_segments`
segments arrived, for good on an idle log. A tombstone counts once it is flushed: a background log flushes deletes one memtable at a time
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
**not free**, though. What one compaction copies, per window that gets new records:
- the new records, plus the window's records from the first page a new record can land in to the window's end. The
  full pages before it are kept as they are, shared by the old and the new segment (1.4.0 copied the whole window
  every time: 30 copies per record for 20M in-order records in one window). An in-order stream copies its new
  records and the window's last page; a late record copies from its page to the window's end; random-order data
  over a dense window copies the window. A compaction copies from the page of the window's earliest new record, so
  late records spread over a window keep 1.4.0's cost: with 1 % of 10M records in one window arriving late, at
  random over the history, and maintenance every 20,000 records, compaction copies 15.2 records per record, as in
  1.4.0 (in order: 1.006).
- the whole window when a delete or a retention cutoff newer than its segment overlaps the segment's records
  (see "Pending deletes trigger compaction" above).

While it merges, a compaction's memory rises above the live data by the pages it writes, about the records it
copies, and at most one page of records more; its inputs, kept pages included, are live data already. 400,000
in-order records compacted into a window of 4M rise by 6.6 MB (16.5 bytes per new record; 204.7 MB without page
sharing), with one late record in the middle of the window by 38.6 MB, and a full rewrite of one dense window of 1M
random-order records peaks at 32 bytes per record, 16 of them live (1.4.0: 49). The pages it does not keep are freed
after the publish, once no snapshot holds them. A flush holds about three times the memtable run it flushes (its
sorted records and their pages), bounded by `memtable_max_bytes` or the largest batch, not by the size of the log. The merge also costs CPU and cache pressure, and a very low trigger (2) compacts the
most often — the 75.0 write-amp / 57.9 ms above.

See also: [Compaction and Maintenance internals](internals/components/compaction-and-maintenance.md) ·
[Performance methodology](PERFORMANCE_METHODOLOGY.md).
