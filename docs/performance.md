# Performance and Complexity

Primary methodology: `docs/PERFORMANCE_METHODOLOGY.md`.

## Measured on v1.3.0

v1.3 builds on the v1.2 subinterpreter/free-threaded runtime work and focuses
on reducing Python/C boundary overhead:

- `append(obj)` now stays in the C extension fast path for auto-timestamping.
- Common positional methods use `METH_FASTCALL`-style dispatch.
- `bulk_append(timestamps, objects)` ingests native int64 timestamp buffers
  without per-record tuple construction.
- Lower/upper-bound search uses a size-gated branchless path where the measured
  data shows a win, and keeps the conventional path for very large arrays.

Same-harness A/B against the v1.2.0 wheel:

| Operation | v1.2.0 median | v1.3.0 median | Ratio |
|---|---:|---:|---:|
| `append(obj)` | 513.9 ns | 117.1 ns | 4.39x |
| `append(ts, obj)` | 352.1 ns | 103.9 ns | 3.39x |
| `append(obj, ts=...)` | 364.7 ns | 109.6 ns | 3.33x |
| `point(ts)` | 457.1 ns | 337.1 ns | 1.36x |
| `equal(ts)` | 548.8 ns | 429.3 ns | 1.28x |
| `next_ts(ts)` | 393.8 ns | 299.8 ns | 1.31x |
| `range(t1, t2)` | 575.9 ns | 458.0 ns | 1.26x |
| `delete_range(t1, t2)` | 18,059.6 ns | 13,289.3 ns | 1.36x |
| `delete_before(ts)` | 109.7 ns | 80.8 ns | 1.36x |

Provenance: release v1.3.0 (`751a1cc`) against the v1.2.0 wheel (`e7e7efb`), published 2026-06-13 in `c708b2d`, Linux
x86_64, CPython `3.13.12`, pinned CPU, median of 5. The run recorded no CPU model or core, and its harness was not
tracked. `demo/bench_api.py` is the tracked harness now, so these numbers keep their label until a run of it replaces
them; do not compare its output with them.

The table states no key order and no log state. Its read rows are close to what a compacted log gives, the best case:
random keys cost more than sequential ones, and each L0 segment that can hold a key adds a search. `demo/bench_api.py`
prints both key orders.

The `delete_range` row is not a per-delete constant: it averages 100,000 point deletes, and up to
v1.4.0 each one cost O(T) in the T tombstones already pending, so the figure grew with the length of
the run (F-048). Deletes in time order now cost O(log T + k); one that lands before pending tombstones
still shifts them once, O(T). The row has not been re-measured since.

`bulk_append` measured provenance:

| Path | ns/record | Relative |
|---|---:|---:|
| `bulk_append(np.int64 array, list)` | 113.3 | 1.00x |
| `append(int(ts), obj)` loop after v1.3 append folding | 252.1 | bulk is 2.23x faster |
| `extend(zip(ts_list, objects))` | 397.2 | bulk is 3.51x faster |

Provenance: `docs/benchmarks/bulk_append.md`: tree `adc9c6f`, 2026-06-11, AMD Ryzen AI 7 PRO 350, CPython `3.13.12`,
200,000 records, median of 5.

Search microbenchmark, `core/tests/bench_search_lower_bound.c` on the v1.3 tree, best of 7 per size:

- Size-gated branchless search measured 1.9x-5.0x faster across the gated
  seams up to 262,144 records.
- At very large sizes the advantage disappears, so the implementation is
  deliberately gated rather than universally branchless.

These numbers are same-machine evidence for the v1.3 release work. They are
not a hardware-independent guarantee and should not be mixed with historical
1GB workload numbers below.

## Measurement Policy

`Contract`
- Compare only apples-to-apples scenarios with matching operation, timing boundary, unit, data shape, state profile, maintenance mode, layer, and environment.

## Complexity

This table is the one statement of what each operation costs; the other pages point here. It describes the current
code and states shapes, not speed. The numbers are in the tables above, with their conditions.

The terms:

- `S`: L1 segments. All of L1 is one source of a read, which opens its segments as it reaches them.
- `K`: the other sources: each L0 segment, and each sorted run of the memtable and of every sealed memrun. A source
  whose bounds miss the read costs one comparison.
- `P`: pages per source. `log P` covers the search of the page catalog and then of one page.
- `T`: pending tombstone intervals. The memtable, the sealed memruns and the L0 segments hold them until a compaction
  applies them. `T_m`: those in the memtable.
- `k`: the intervals a delete touches, or for a read those in its range.
- `M`: records a read returns. `D`: deleted records it reads and drops.
- `n`: records in the memtable. `H`: records in its out-of-order head, one chunk of 1,024 to 16,384 while head flushes
  run.
- `R`: records a flush or a compaction writes. `r`: sorted runs of a memrun, at most 34. `I`: input segments of a
  compaction.
- `W`: windows the L0 tombstones span, at most 1,001. `G`: distance from `min(bound, largest stored record)` to the
  answer.

| Operation | Time | Extra space |
|---|---|---|
| Snapshot, taken by every read call | O(H) + O(sealed memruns) + O(out-of-order runs) under the writer lock, then O(H log H) off it to sort the head copy. O(1) when the memtable has not changed since the last capture | O(H) |
| `append`, in order | O(1) amortized | 24 B per record |
| `append`, out of order | O(log H + T_m / H) amortized: every H records a head flush sorts the head and passes the memtable's tombstones once | 24 B per record |
| `extend`, `bulk_append` | O(batch): one pass checks the order and one copies, then each out-of-order record costs as above | 24 B per record |
| Seal, when the memtable is full | O(H log H) to sort the head, plus O(n + T_m) when tombstones are pending | O(n) when it copies survivors a reader shares |
| `delete_range`, `delete_before` | O(log T_m + k), plus one O(T_m) shift when the delete lands before pending intervals. Under a reader, a delete that does not start at or past the end of the last pending interval first copies them, O(T_m), under the writer lock | 32 B per interval |
| `range`, `since`, `until`, `all`, `equal`, iteration | O(log S + K (log P + log T)) to open, plus O(k) per source that holds tombstones in the range when two or more do; then O((M + D) log K + k) to read | O(K + k) |
| `point`, `at`, `log[ts]`, `ts in log` | O(log S + K (log P + log T)) plus the matches; past 256 matches it frees them and reads them all as `equal` does | O(K), and up to 256 matches held |
| `min_ts`, `next_ts` | What `since` costs to its first visible record | what `since` takes |
| `max_ts`, `prev_ts` | O(K) for the stored bounds, then at most 2 log2(G + 1) + 1 counts | what a count takes |
| `len()`, `stats()`, range counts | O(log S + K (log P + log T)) to start, plus O(log S + K log P) per interval in the range, plus one step per memtable record under one | O(k) when two or more sources hold tombstones in the range, else O(1) |
| Flush, per memrun | O(R log r) to merge, O(T) per source that holds tombstones to gather them, O(S + L0 segments) to build the new manifest | O(R), and the records it drops |
| Compaction step | Selection: O(S), plus O(log S + log P) per window an input touches, O(log S) per input tombstone and one step per L1 segment it covers. Merge: O(I^2 log P) to find the pages it keeps, O(R log I), O(T) per source that holds tombstones. Publish: O(S + L0 segments) | O(S + I + T), one page of output, and the records it drops |
| Delete debt, when `delete_debt_threshold` is set | O(L0 segments holding tombstones x T + W) | O(T) |

Conditions that change a row:

- Append through Python adds one payload-table update per record, O(1) amortized. Growing the table is O(live distinct
  payloads).
- A reader that holds the in-order buffer makes the next growth copy it, O(n) under the writer lock. Doubling keeps
  that amortized O(1) per record.
- The head's bound needs the head flush. At 32 out-of-order runs the flush is refused, and if the sealed queue is also
  full, `H` grows with every out-of-order write until a seal succeeds.
- A run of deleted records costs one seek, O(K log P), when the delete is newer than every source but L1. If some L1
  segment is as new as the delete, the seek first checks each L1 segment it would pass and stops at the first such
  segment. While the active memtable holds records in the range, every deleted record counts in `D`, at O(log K) each.
- A count over L1 steps over each L1 segment an interval covers instead of taking the prefix sums when a compaction ran
  after a delete, before the delete was flushed. `delete_range()` then `compact()` does it, since `compact()` does not
  flush. It lasts until a later compaction takes the delete from L0, and each count of `max_ts()` and `prev_ts()` pays
  it too. Call `flush()` before `compact()` to apply a delete.
- A compaction rewrites an L1 window only from the page where its first new record lands, so `R` excludes the full
  pages before it. A delete newer than the segment rewrites the whole segment.

## Decisions on Constant Factors

- No fast path for an iterator over one source: it runs through the plan, the k-way merge and the tombstone filter
  like any other, a few ns per record natively, which Python's per-record cost hides (F-109).
- `to_numpy()` and `to_dict()` are loops in Python. `views()` exposes timestamps as buffers without one: it is the
  fast path for bulk export (F-109).

## Reporting Rules

- Publish unit-consistent metrics (ops/sec vs records/sec vs queries/sec).
- Separate setup/warmup/measure/teardown timings.
- Include statistical summaries (median/p95/p99/MAD).
- Keep complexity claims tied to explicit sweep dimensions (`N`, `K`, `T`, `M`).

## API Micro-Benchmark

`demo/bench_api.py` measures what the tables at the top of this page show: nanoseconds per call through the Python
facade, with both key orders and `delete_range` by how many deletes came first. It prints a Markdown table and its
provenance line (commit, Python, CPU model, pinned core, date, command):

```bash
PYTHONPATH=python python3 demo/bench_api.py --cpu 6
```

Pick a quiet core of your own machine for `--cpu`. Compare two tables only when their provenance matches.

## Native C Engine Benchmark

For engine-only measurements (without Python wrapper/runtime overhead), use:

```bash
cmake -S . -B build-native \
  -DCMAKE_BUILD_TYPE=Release \
  -DTIMELOG_BUILD_PYTHON=OFF \
  -DTIMELOG_BUILD_CORE_TESTS=OFF \
  -DTIMELOG_BUILD_DEMOS=ON
cmake --build build-native --target timelog_native_benchmark -j2
./build-native/timelog_native_benchmark --records 5000000 --batch-size 4096 --ooo-rate 0.05 --scan-loops 1
```

Interpretation guardrails:

- This benchmark measures native Timelog APIs directly in C.
- It excludes Python object creation, Python/C boundary overhead, and Python iterator costs.
- It is valid for "engine ceiling" framing, not end-to-end application throughput claims.

## Python Methodology Benchmark (CSV auto-generation)

For end-to-end Python facade benchmarking, use:

```bash
python demo/timelog_benchmark.py \
  --profile pr \
  --data demo/generated_5pct.csv \
  --generate-data \
  --ooo-rate 0.05
```

Notes:

- The harness can auto-generate `generated_*.csv` inputs when missing.
- Scenario `A6` comparison data (`generated_5pct.csv` and `generated_20pct.csv`) is bootstrapped automatically.

## Historical Reports

- `docs/BENCHMARK_REPORT.md`
- `docs/BENCHMARK_1GB_7PCT_OOO_UNIX.md`
- `docs/benchmarks/max_delta_segments.md`

These are snapshots, not universal guarantees. The tables at the top of this
page are the newest published numbers, from v1.3.0.
