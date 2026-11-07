# Performance and Complexity

Primary methodology: `docs/PERFORMANCE_METHODOLOGY.md`.

## Current Release Snapshot (v1.3.0)

v1.3 builds on the v1.2 subinterpreter/free-threaded runtime work and focuses
on reducing Python/C boundary overhead:

- `append(obj)` now stays in the C extension fast path for auto-timestamping.
- Common positional methods use `METH_FASTCALL`-style dispatch.
- `bulk_append(timestamps, objects)` ingests native int64 timestamp buffers
  without per-record tuple construction.
- Lower/upper-bound search uses a size-gated branchless path where the measured
  data shows a win, and keeps the conventional path for very large arrays.

Same-harness A/B against the v1.2.0 wheel, Linux x86_64, pinned CPU,
CPython `3.13.12`, median of 5:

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

Artifact: `docs/benchmarks/bulk_append.md`.

Search microbenchmark:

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

## Safe Claim Framing

Use conditional wording tied to measured conditions:

- Insert path: amortized O(1) on memtable ingest path under bounded maintenance contention.
- Delete path: a delete costs O(log T + k) with T tombstone intervals pending and k of them touched, plus one O(T) shift when it lands before pending tombstones (deletes in append order shift nothing); avoid a universal O(1) claim.
- Point lookup: a binary search in the one L1 segment that can hold the timestamp and in each L0 segment and sealed
  memrun that can, O(log S + K log P) for S L1 segments, K other sources and P pages. It holds at most 256 matches;
  past that it frees them and reads every match again through the range iterator, as `equal()` does (F-049).
- Range query: O(log S) to find the first L1 segment, then O(M log K) for `M` records: all of L1 is one source of the
  merge, which opens its segments as it reads them (F-089); each L0 segment and memrun is a source. Its pending
  deletes cost a binary search per source that holds some, plus a copy of the k in range only when two or more
  sources hold some (F-102). A run of deleted records costs one seek when the delete is newer than every source but
  L1. Only when some L1 segment is as new as the delete does the seek first check each L1 segment it would pass, one
  step each; it stops at the first such segment (F-233). While the active memtable holds records in the range, every
  deleted record is read and dropped.
- Counts, `len()` and `stats()`: O(log S) over L1, whose segments inside the range come from the manifest's prefix sums,
  plus O(K) for the other sources. T pending tombstone intervals add a binary search per source, O(log T); each of the
  k in the range costs O(log P) per source whose records it overlaps and, over L1, O(log S), the segments it covers
  coming from the prefix sums (F-089, F-102). A memtable run checks only its records under a pending delete: two
  binary searches per delete and one step per record under it.
- The limit of that L1 term: a compaction that runs after a delete, before the delete is flushed, stamps its output
  with a seq at least the delete's. `delete_range()` then `compact()` does it, since `compact()` does not flush. Until
  a later compaction takes the delete from L0, a count steps over each L1 segment it covers, and so does each count of
  `max_ts()` and `prev_ts()`. Call `flush()` before `compact()` to apply a delete.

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

These are snapshots, not universal guarantees. Prefer the current-release
tables above for v1.3 release notes and README claims.
