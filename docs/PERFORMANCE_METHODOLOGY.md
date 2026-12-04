# Timelog Performance Methodology (Apples-to-Apples)

## 1. Goal

Define a repeatable, defensible method to evaluate Timelog performance and complexity claims without mixing incomparable measurements.

This methodology separates:
- correctness from performance
- end-to-end throughput from engine-only throughput
- operation-count benchmarks from row-throughput benchmarks
- steady-state complexity from one-time setup cost

## 2. "Apples" Contract (What Must Match Before Comparing)

Two results are comparable only if all fields below match.

| Dimension | Required Match | Examples of mismatch (not comparable) |
|---|---|---|
| Operation type | Same API behavior | `append` vs `extend`, `point` vs `range` |
| Timing boundary | Same boundary type | end-to-end (CSV+Python+engine) vs engine-only |
| Unit of work | Same denominator | rows/sec vs queries/sec |
| Data shape | Same distribution | 0% OOO vs 7% OOO, low vs high duplicates |
| State profile | Same hot/warm/cold state | memtable-hot vs post-flush segment scan |
| Maintenance mode | Same mode/config | background vs disabled/manual |
| Runtime layer | Same layer | Python facade vs C core |
| Environment | Same machine/build | debug vs release, different CPU governor |

If any dimension differs, treat comparison as directional only.

## 3. Canonical Measurement Types

Each benchmark must declare exactly one `measurement_type`.

1. `e2e`
- Includes parsing, object creation, API calls, and return processing.
- Use for user-visible throughput claims.

2. `engine_only`
- Excludes CSV parse and object construction from timed window.
- Use for data-structure/algorithm claims.

3. `api_overhead`
- Measures control-path APIs where rows are not the denominator (`len`, lifecycle ops, maintenance calls).
- Use ops/sec or latency distributions.

4. `mixed_workload`
- Interleaves writes/reads/deletes according to a fixed schedule.
- Use for tail-latency and interference claims.

## 4. Canonical Units (No Unit Ambiguity)

Each scenario must declare exactly one primary unit.

| Operation class | Primary unit | Secondary unit |
|---|---|---|
| Ingestion (append/extend) | `records_in_per_sec` | `ns_per_record_in` |
| Range scan | `records_out_per_sec` | `scan_ns_per_record_out` |
| Point lookup | `queries_per_sec` | `p50/p95/p99 query latency` |
| Delete / cutoff insertion | `ms_per_op` (one operation per run) | `p50/p95/p99 op latency` |
| Flush / compact | `ms_per_op` | bytes processed/op |
| Buffer/NumPy access | `timestamps_per_sec` or `bytes_per_sec` | latency distribution |

Rule: do not label op-count benchmarks as row-throughput benchmarks.

## 5. Timing Window Rules

Every scenario must publish four phases:
- `setup_time`: data generation/loading/preconditioning
- `warmup_time`: untimed warmup executions
- `measure_time`: only timed phase for KPI
- `teardown_time`: cleanup/finalization

KPI is computed only from `measure_time`.

## 6. State Profiles

Every read/write benchmark must declare one profile:

1. `hot`
- Data mostly in memtable / recently accessed structures.

2. `warm`
- Segment-backed but page cache likely warm.

3. `cold`
- Segment-backed after cache perturbation or fresh process.

4. `mixed`
- Interleaved hot + cold populations.

State must be reported in output metadata.

## 7. Complexity Hypotheses to Test

Theoretical claims are accepted only after scaling tests against controlled axes.

### 7.1 Insert path
Hypothesis:
- amortized append cost is constant per record at memtable layer

Validation:
- sweep `N` with fixed data shape and maintenance settings
- fit `ns_per_record_in` vs `N`
- pass condition: slope ~ 0 within tolerance and no superlinear exponent

### 7.2 Delete path
Hypothesis:
- delete is logical tombstone insertion, complexity depends on tombstone interval state

Validation:
- sweep tombstone interval count `T` and overlap patterns
- fit latency vs `log2(T)` and overlap factor
- do not claim strict O(1) unless experimentally and structurally justified

### 7.3 Point lookup
Hypothesis:
- effectively logarithmic in data size when source fan-out `K` is bounded

Validation:
- sweep `N` at fixed bounded `K`
- separately sweep `K` at fixed `N`
- model `latency = a + b*log2(N) + c*K + d*D`
  where `D` = duplicates at target timestamp

### 7.4 Range query
Hypothesis:
- seek overhead is logarithmic-like; iteration is linear in result size `M`

Validation:
- run `M=0`/tiny windows to estimate seek term
- run varied `M` windows to estimate scan term
- model `latency = a + b*log2(N) + c*M + d*M*log2(K)`
- with `K` fixed, `log2(K)` is a constant factor on `M`; `docs/performance.md` states the cost of each operation

## 8. Experiment Matrix

Minimum matrix for each release:

| Axis | Values |
|---|---|
| Data size `N` | 100K, 500K, 1M, 5M, 11.55M |
| OOO ratio | 0%, 1%, 7%, 20% |
| Tombstone density | 0%, 1%, 5%, 20% of covered time range |
| Fan-out state `K` | compacted (low K), fragmented (high K) |
| Maintenance mode | disabled/manual, background |
| Layer | engine-only, Python API, e2e |

Not every scenario needs full matrix, but complexity claims must include N/K sweeps.

## 9. Statistical Protocol

For each scenario point:
- warmup runs: >= 3
- measured runs: >= 10 (prefer 20)
- report median + p95 + p99 + MAD
- use confidence interval (bootstrap or t-interval) for headline metric

Regression acceptance uses medians, not single best run.

The harness (`demo/timelog_benchmark.py`) reports p95, p99 and the bootstrap confidence interval only from 10
samples up; with fewer they are `null` in the JSON and `-` in the report. The `full` profile follows this protocol
(3 warm-ups, 10 runs). The `pr` profile is a smoke run (1 warm-up, 3 runs): it checks the correctness and complexity
gates and reports medians, with no statistical claims.

Three smaller harnesses keep their own protocol:
- `demo/bench_api.py`, the API micro-benchmark behind the tables of `docs/performance.md`: 3 warm-ups and 10 runs by
  default, median and MAD of the runs, with its provenance line.
- `demo/compare_baselines.py`, the comparison with plain structures: 3 runs per cell, the minimum kept, every run in
  the JSON, with its provenance line. It reads large ratios on purpose, so it is not a regression gate.
- `core/tests/bench_search_lower_bound.c`: the best of 7 runs per size, not a median. It is advisory: it warns on a
  slowdown past 5% and fails only on a wrong answer.

## 10. Regression Gates

Use independent gates:

1. Correctness gate (hard fail: the harness exits 2)
- A wrong row count fails it. This gate checks that a timing run measured a working engine. It compares counts, not
  rows, so row contents, order and interval bounds belong to `python/tests`. The harness judges every measured run,
  outside the timed window:
  - every scenario: no `error` in its result;
  - the read scenarios on the shared, loaded log (categories B, C, F, G, H, I) and E1/E2: iterating the log yields
    `len(log)` rows, and that is the number of rows the scenario fed it, counted as fed, not by the engine;
  - D1-D3: the deleted range held rows (counted in the input) and holds none after the delete or cutoff, and every
    other row survives;
  - D4: the query after the delete returns as many rows as the input holds outside the deleted range;
  - F4: its spans hold as many timestamps as the scenario fed the log;
  - J1: each window returns exactly the number of rows it holds;
  - B7, B8: every `len()` call matches the row count, and the remaining-length contract holds.

2. Complexity gate (hard fail for release claims: the harness exits 3)
- Exponent/slope violates hypothesis tolerance: J1-J3, judged on every measured run. J2 fails above an exponent of
  1.5. J3 fails when doubling N takes 3.5 times as long or more, read from the fastest of three scans at each size.

3. Throughput (reported, not gated in CI)
- The harness reports each scenario's median and samples; CI gates no throughput number. On shared runners a 10 %
  threshold is noise (B4's samples spread 38 % within one run), and a stored baseline is comparable only when every
  dimension of section 2 matches, which shared runners do not guarantee. Judge a regression with an interleaved A/B
  on one machine: `benchmarks/ab.py` runs both builds alternately on pinned cores and gates only rows whose spread
  is below 10 %.

## 11. Output Schema Requirements

Each benchmark result row must include:
- `scenario_id`
- `measurement_type`
- `primary_unit`
- `timing_boundary`
- `state_profile`
- `dataset_id`
- `N`, `M`, `K`, `T`, `ooo_ratio`, `duplicate_rate`
- `maintenance_mode`
- `setup_time`, `measure_time`, `teardown_time`
- `median`, `p95`, `p99`, `mad`
- `expected_model` (equation or complexity form)

Without this metadata, result is informational only.

## 12. How To Interpret `timelog_demo.py` Results

The legacy demo mode (`timelog_demo.py` without `--methodology`) times each feature function whole: D1-D4, E1 and
E2 include loading their rows. Use the methodology harness for numbers: it loads in setup and times the named
operation alone (D1-D3, E1 and E2 in `ms_per_op`). A `[FAIL]` in the legacy mode compares that whole-function rate with
an old expected rate: it reports no wrong result. Two scenarios stay mixed there too:
- `D4` times the delete and the query after it together;
- `E3`/`E4` time appends under background maintenance and lifecycle calls, not a maintenance microbenchmark.

## 13. Recommended Next Implementation Steps

1. Annotate each `timelog_demo.py` feature with:
- `measurement_type`
- `primary_unit`
- explicit timed phase boundaries

2. Split mixed scenarios into separate benchmarks:
- setup benchmark
- operation microbenchmark
- integrated e2e benchmark

3. Add a small benchmark harness that:
- runs N/K/T sweeps
- fits scaling models
- emits complexity verdicts with confidence intervals

This enables precise claims in README without over- or under-stating complexity.
