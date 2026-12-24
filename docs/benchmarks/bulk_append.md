# `bulk_append` — measured provenance

Saved measurements of the `bulk_append(timestamps, objects)` typed-buffer ingest fast
path: v1.5.0 first, then the v1.3 run that introduced it.

## Results on v1.5.0 (2026-11-09)

`taskset -c 12,14 python3 demo/bench_api.py --cpu 12`, 200,000 records, distinct dict payloads, a fresh log per run
of the default configuration but `busy_policy="silent"`, ns/record, the median of five interleaved runs of the
harness on CPython 3.13.12 and of three on 3.14.3t, each the median of 10 runs after 3 warm-ups. The largest spread of
these rows is 0.04. AMD Ryzen AI 7 PRO 350, power-saver profile with a 2 GHz cap, main thread on core 12, worker on
core 14: the harness starts the worker on the cores it inherits but the `--cpu` one.

| Path | 3.13 | Relative | 3.14t | Relative | v1.4.0 on 3.13 |
|------|-----:|-----:|-----:|-----:|-----:|
| `bulk_append(array('q'), list)` | **101.9** | 1.00× | **71.9** | 1.00× | 153.7 |
| `append(ts, obj)` loop | 283.6 | bulk is **2.78×** faster | 295.9 | bulk is **4.12×** faster | 261.0 |
| `extend(zip(ts, objs))` | 279.9 | bulk is **2.75×** faster | 302.6 | bulk is **4.21×** faster | 455.2 |

`extend(zip(...))` no longer trails the append loop, as it did in the v1.3 run below.

## Method of the v1.3 run

- Harness shape: source-tree release build, 200,000 records, median of 5 repeats,
  ns/record. That harness was not tracked; `demo/bench_api.py` measures the same three
  paths, with an `array('q')` for the timestamps.
- Source tree: branch `release/v1.3`, tree at `adc9c6f` (contains the bulk_append
  implementation commit `6f9ca8f`; benchmark run on the working tree at that commit,
  which predates the later alignment-guard branch — one extra predictable branch
  per call, no re-run warranted).
- Host: AMD Ryzen AI 7 PRO 350, Linux, pinned to core 2 via `taskset`. Core 2 is that
  machine's choice, not a recommendation: pick a quiet core of your own.
- Python: CPython 3.13.12 (GCC 13.3.0), release build of `_timelog`
  (no sanitizers), staged extension `python/timelog/_timelog.cpython-313-x86_64-linux-gnu.so`.

## Results of the v1.3 run (2026-06-11, measured on the v1.3 tree above)

| Path | ns/record | Relative |
|------|-----------|----------|
| `bulk_append(np.int64 array, list)` | **113.3** | 1.00× (baseline) |
| `append(int(ts), obj)` loop (post-fold C append) | 252.1 | bulk is **2.23×** faster |
| `extend(zip(ts_list, objects))` | 397.2 | bulk is **3.51×** faster |

Endianness contract verified in the same run: a byteswapped (non-native) int64 array is
rejected with `ValueError: bulk_append() timestamps must be native byte order (byteswap
the array first)` and inserts nothing.

## Interpretation of the v1.3 run (bounded claims)

- The historical C2 figure "9–10× vs per-append" was measured against the **pre-v1.3
  Python-facade append** (~1 µs/record). v1.3's folded C `append` is itself ~4× faster
  than that baseline, so the honest v1.3 ratios are the ones above. Do not quote the
  9–10× figure for v1.3.
- 113 ns/record on v1.3, and 102 on v1.5.0 under a 2 GHz cap, place bulk ingest near the
  engine's batch-append cost; the remaining per-record overhead is dominated by
  per-object `INCREF` + handle encode, which any payload-carrying path must pay.
- `bulk_append` wins by skipping per-element tuple construction, argument dispatch, and
  `int` unboxing. The advantage grows with batch size and is workload-independent
  (in-order vs OOO ordering is handled downstream by the same engine paths as `extend`).
