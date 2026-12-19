# Performance and Complexity

Primary methodology: `docs/PERFORMANCE_METHODOLOGY.md`.

## Measured on v1.5.0

`demo/bench_api.py`, the same harness on v1.4.0 and on v1.5.0, both built with `CMAKE_BUILD_TYPE=Release`. Nanoseconds
through the Python facade, on CPython 3.13.12. Each write and delete row runs on a fresh log of the default
configuration but `busy_policy="silent"`. A ratio below 1 means v1.5.0 is faster:

| Operation | Unit | v1.4.0 | v1.5.0 | v1.5.0 / v1.4.0 | The ratio on 3.14t |
|---|---|---:|---:|---:|---:|
| `append(obj)` | ns per call | 287.1 | 314.8 | 1.10 | 1.09 |
| `append(ts, obj)` | ns per call | 261.0 | 283.6 | 1.09 | 1.11 |
| `append(obj, ts=...)` | ns per call | 277.0 | 298.9 | 1.08 | 1.09 |
| `bulk_append(array('q'), list)` | ns per record | 153.7 | 101.9 | 0.66 | 0.73 |
| `extend(zip(ts, objs))` | ns per record | 455.2 | 279.9 | 0.61 | 0.64 |
| `delete_range(t1, t2)`, first 1,000 | ns per call | 1,127.1 | 316.0 | 0.28 | 0.30 |
| `delete_range(t1, t2)`, first 10,000 | ns per call | 8,115.8 | 309.1 | 0.04 | 0.04 |
| `delete_range(t1, t2)`, first 100,000 | ns per call | 25,868.8 | 327.6 | 0.01 | 0.01 |
| `delete_before(ts)` | ns per call | 176.6 | 209.0 | 1.18 | 1.11 |
| `point(ts)`, sequential keys | ns per iterator, no record read | 518.2 | 420.5 | 0.81 | 0.83 |
| `equal(ts)`, sequential keys | ns per iterator, no record read | 570.3 | 490.5 | 0.86 | 0.91 |
| `next_ts(ts)`, sequential keys | ns per call | 467.0 | 487.0 | 1.04 | 1.00 |
| `range(t1, t2)`, sequential keys | ns per iterator, no record read | 612.5 | 532.0 | 0.87 | 0.97 |
| `point(ts)`, random keys | ns per iterator, no record read | 745.0 | 622.7 | 0.84 | 0.87 |
| `equal(ts)`, random keys | ns per iterator, no record read | 779.5 | 696.3 | 0.89 | 0.91 |
| `next_ts(ts)`, random keys | ns per call | 682.1 | 699.8 | 1.03 | 1.02 |
| `range(t1, t2)`, random keys | ns per iterator, no record read | 823.0 | 734.9 | 0.89 | 0.97 |

Provenance: AMD Ryzen AI 7 PRO 350, Linux x86_64, power-saver profile with a 2 GHz cap, main thread on core 12 and the
maintenance worker on core 14 (the harness ran under `taskset -c 12,14`; `--cpu 12` keeps the worker on the other
inherited cores), CPython 3.13.12 and 3.14.3t, 2026-11-09, v1.5.0's tree of that day. Each side ran the
harness interleaved, five times on 3.13 and three on 3.14t; a figure is the median of those medians, and the largest
spread (interquartile range over median) of any row is 0.03 on 3.13 and 0.04 on 3.14t. The harness's own line, its
paths shortened and its commit left out: `timelog 1.5.0, extension sha256 b6340dfe6eb7, asserts off, Python 3.13.12,
Linux x86_64, CPU AMD Ryzen AI 7 PRO 350 w/ Radeon 860M, pinned core 12, date 2026-11-09, command python3
demo/bench_api.py --cpu 12, N=200000, median of 10 runs, 3 warm-ups`. The cap slows every row; the machine runs faster
without it, so read the ratios first. Compare another table with these only when its provenance matches.

The rows that create an iterator read no record, and read rows run on a manual log compacted into L1, the best case:
each L0 segment that can hold a key adds a search. Random keys cost more than sequential ones.

A single `append()` reads three ways, and all three are true:

- With another log alive in the process, as in this table, v1.5.0 is 8 to 11 % slower. Each write registers its
  payload in the same lock hold as the engine insert.
- While a log's payload table grows into memory the process has not used, v1.5.0 is faster: `benchmarks/ab.py`'s
  `py_append`, a manual log of 200,000 distinct payloads, 15 rounds on this release's code on 18 Dec 2026, on cores 12 and 14
  under the balanced platform profile, reads 0.83 on 3.13 and 0.91 on 3.14t. 1.4.0's
  larger payload table takes page faults there. A loop over existing timestamps measured 295 ns at 0.057 faults per
  append for v1.4.0 and 262 ns at 0.023 for v1.5.0 on 3.13, and 313 and 274 ns at the same faults on 3.14t. With a log
  already held, v1.4.0 took no faults and read 243 and 250 ns, and v1.5.0 read 262 and 273 ns.
- On a log at a steady size, whose payload table already has room, neither version takes page faults. There v1.5.0
  runs about 80 more instructions per append in the extension than v1.4.0 on 3.13, by callgrind
  with a fixed hash seed.

Each `delete_range` row averages that many point deletes, in time order, on a log of 200,000 records. Up to v1.4.0 each
one cost O(T) in the T tombstones already pending, so the figure grew with the length of the run. Deletes in time order
now cost O(log T + k) and the three rows are level. A delete that lands before pending tombstones still shifts them
once, O(T). `delete_before` costs about 30 ns more than in v1.4.0.

On a free-threaded build a `next_batch()` call of few rows costs more than in v1.4.0. The list it returns starts with
one item and grows (F-295): free-threaded CPython's `PyList_New(n)` can crash the process when the list's item array
cannot be allocated, in 3.13 to 3.15 up to the patch release that fixes it (3.15.2 has the bug). A failed allocation
of the list object itself raises `MemoryError`. On 3.14.3t `next_batch(1)` takes 1.18 times v1.4.0's time and
`next_batch(8)` 1.14 times; on 3.13.12, which allocates the list at its size, they read 1.04 and 1.02. Other small
sizes were not timed. Each process builds a manual log of 200,000 rows, flushed and compacted as `benchmarks/micro.py`'s
`loaded()` builds its 100,000, and takes the best of five loops of 100,000 `next_batch(1)` calls, or 20,000
`next_batch(8)`, each on a fresh iterator. The two versions alternate, 15 processes each, pinned to core 12, on this
release's code on 18 Dec 2026 under the balanced profile. A figure is the median of the 15 bests; the one-row figure's
spread, largest minus smallest over the median, is 0.115. By callgrind with a fixed hash seed the two calls run 1.08
and 1.11 times v1.4.0's instructions on 3.14t. Per row, a scan of 100,000 rows in `next_batch(4096)` calls, its short
last batch and the empty call that ends it included, reads 1.015 on 3.14t and 0.998 on 3.13 (`benchmarks/ab.py`'s
`py_next_batch`, 15 processes a side on cores 12 and 14).

`bulk_append` against the other two ways to write records, v1.5.0, from the table above:

| Path | ns/record | Relative |
|---|---:|---:|
| `bulk_append(array('q'), list)` | 101.9 | 1.00x |
| `append(ts, obj)` loop | 283.6 | bulk is 2.78x faster |
| `extend(zip(ts, objs))` | 279.9 | bulk is 2.75x faster |

On 3.14t the same three read 71.9, 295.9 and 302.6, so bulk is 4.12x and 4.21x faster.
History and method: `docs/benchmarks/bulk_append.md`.

Search microbenchmark, `core/tests/bench_search_lower_bound.c`, three runs pinned to core 12 under the provenance above,
best of 7 per size:

- Size-gated branchless search measured 1.9x-4.9x faster than a plain binary search at the sizes it covers, 256 to
  262,144 records: 3.9x and 4.9x at 256, 1.9x and 2.2x at 262,144 (`tl_record_lower_bound`, then `tl_page_lower_bound`).
- At 262,145 records and above the gate passes it to the plain search, and the two read 0.97x to 1.00x. The advantage
  disappears at very large sizes, so the implementation is deliberately gated rather than universally branchless.

These numbers are one machine's evidence for this release. They are not a hardware-independent guarantee and should not
be mixed with the historical 1 GB workload numbers below.

## Compared with plain Python structures

For one thread, records in order and one payload object per record, two plain lists with `bisect` are the better
tool: at 1,000,000 records they append 3.1 times faster, load 10.5 times faster and read a range 4.2 times faster.
Timelog pays off when records keep arriving out of order and readers need a time-ordered view during ingest: with a
read every 100 writes it passes a list kept sorted near 2,000 records and leads it 114 times at 1,000,000. It also pays
off when readers need a consistent view next to a writer, which no row here measures.

`demo/compare_baselines.py` is the measurement. It imports the `timelog` on `sys.path`: an installed package or, after
a source build, `PYTHONPATH=python`:

```bash
python demo/compare_baselines.py --smoke
python demo/compare_baselines.py --json results.json
python demo/compare_baselines.py --check results.json
```

`--smoke` runs 2,000 records once per cell, to show that every cell works; its timings mean nothing. The default runs
1,000,000 records three times per cell and keeps the minimum. `--check` fails when a cell is missing, failed or has no
number; only `sortedkeylist` cells may skip, and `memory` cells where `/proc/self/statm` does not exist. Each cell runs
in its own process and fails if it stored or read the wrong number of rows.

The structures:

- `lists`: two parallel lists and `bisect`.
- `array`: an `array('q')` of timestamps, a list of payloads and `bisect`.
- `sortedkeylist`: a `SortedKeyList` of `(ts, obj)` pairs, when `sortedcontainers` is installed.
- `lists-sort-once`: a list of pairs, sorted once when ingest ends.
- `lists-offset`: two lists with a head offset, trimmed when half of each is dead.
- `deque`: a `collections.deque` of pairs.
- `timelog`: `Timelog(busy_policy="silent")`, the default background maintenance with backpressure that does not raise.
- `timelog-manual`: `Timelog(maintenance="disabled", busy_policy="flush")`.
- `timelog-batch`: the manual log, read with `next_batch()`.
- `timelog-views`: the manual log, read with `views()`.

### 1,000,000 records, one payload object per record

| Workload | Unit | lists | array | sortedkeylist | timelog | timelog-manual | Others |
|---|---|---:|---:|---:|---:|---:|---|
| append | ns per record | 106.9 | 174.6 | 739.0 | 329.1 | 324.1 |  |
| bulk | ns per record | 10.7 | 8.7 | 184.4 | 112.0 | 111.5 |  |
| late | ns per record | 164.9 | 248.8 | 781.0 | 340.0 | 345.4 |  |
| random | ns per record | 138,937.2 | - | 2,631.9 | 820.9* | 601.0 | `lists-sort-once` 886.1 |
| live | ns per record | 140,034.4 | - | - | 1,223.9 | 1,479.1 |  |
| tail | ns per round | 1,077.7 | 1,755.4* | 10,461.8 | 12,711.8 | 12,832.5 | `timelog-batch` 11,956.0 |
| point | ns per lookup | 1,977.3 | 2,376.4 | 3,264.0 | 1,782.1 | 1,778.2 |  |
| range | ns per range | 3,112.7 | 3,130.7 | 11,395.9 | 13,163.1 | 13,187.0 | `timelog-batch` 12,168.8; `timelog-views` 3,897.0 |
| scan | ns per row | 49.1 | 63.4* | 47.1 | 104.3 | 103.3 | `timelog-batch` 212.7; `timelog-views` 65.8* |
| retention | us per cut | 551.7 | - | 12,689.5 | 10.1 | 10.5 | `lists-offset` 2.2 |
| sliding | ns per record | 235.6 | - | - | 710.9 | 683.7 | `lists-offset` 138.9; `deque` 236.1 |
| memory | bytes per record | 96.4 | 48.3 | 170.3 | 88.2 | 96.9 |  |

Provenance: AMD Ryzen AI 7 PRO 350, Linux x86_64, power-saver profile with a 2 GHz cap, cores 12 and 14, CPython 3.13.12,
`sortedcontainers` 2.4.0, 2026-11-09, v1.5.0's tree of that day. The harness's own line, its paths shortened and its
commit left out: `timelog 1.5.0, extension sha256 b6340dfe6eb7, asserts off, Python 3.13.12, Linux x86_64, CPU AMD Ryzen AI
7 PRO 350 w/ Radeon 860M, pinned core 12,14, date 2026-11-09, command python3 demo/compare_baselines.py --json ...,
1000000 records, the minimum of 3 runs`. These figures hold on CPython 3.13. One run per cell on 3.14.3t gives the same
winner on every row at other ratios: two lists lead `append` 2.2 times and `range` 4.4 times, and timelog leads `live`
209 times.

Cells marked * spread 0.10 or more over their three runs. Five more runs of each give: `random`/`timelog` 837 to 875,
`tail`/`array` 1,835 to 2,088, `scan`/`array` 64 to 71, `scan`/`timelog-views` 66 to 72. All other cells spread
less than 0.10.

What each row says, at this size:

| Workload | One unit | Result | Why |
|---|---|---|---|
| `append` | One `append` per record, in order | Two lists lead 3.1 times. With one shared payload, 2.0 times. | A list stores a pointer. `append()` also registers the payload in the binding's live-handle table and inserts into the engine. |
| `bulk` | One record of a sorted load in one call | Two lists lead 10.5 times, 4.1 with one shared payload. | `list.extend` copies pointers. `bulk_append()` registers every payload. |
| `late` | One `append`, with 5 % of the records up to 1,000 positions late | Two lists lead 2.1 times. | A late record moves only a short tail of the list. |
| `random` | One `append`, in random order | Timelog leads a list kept sorted 169 times and `sortedkeylist` 3.2 times. On the loop alone it leads `lists-sort-once` 1.08 times, and the manual log 1.47 times. With the flush and compaction after its loop counted, 764 ns a record, the manual log leads 1.16 times. | Each insert into a sorted list moves every element behind it, so the cost per record grows with the list. `lists-sort-once` has no sorted view until ingest ends. |
| `live` | One `append` in random order, and every 100 records a read of up to 100 rows | Timelog leads a list kept sorted 114 times. | A sorted list moves every element behind each insert. A read of a log merges its memtable and L0 segments, so the rate of reads moves the crossover. |
| `tail` | Append one record, read the newest 100 | Two lists lead 11.8 times, their widest lead on a read. | A snapshot shares the active buffer and copies only the out-of-order head, and each row of the read crosses from C to Python. This cell took 29,964 ns on v1.4.0, which copied the active memtable per read. |
| `point` | Read the records at one timestamp | Level: timelog takes 0.90 of the lists' time. | Both sides are binary searches. |
| `range` | Read the objects of 100 rows | Two lists lead the iterator 4.2 times and `next_batch()` 3.9 times. `views()` trails them 1.25 times. | An iterator crosses from C to Python once per row. |
| `scan` | Visit one row in a Python loop | Two lists lead the iterator 2.1 times and `views()` 1.3 times. `next_batch()` trails the iterator 2.0 times. | `next_batch()` builds every pair of its batch before the loop reads one. |
| `retention` | Cut the oldest 0.5 %, then `len()` | `cutoff()` beats an eager delete 55 times on the time of the call, and `lists-offset` beats `cutoff()` 4.6 times. | `cutoff()` adds one tombstone and compaction frees the records later: the work is deferred, not saved. `reclaim_cpu_us_per_cut` in the JSON holds that cost: about 1,200 us per cut for `timelog` (1,129 to 1,254 over five more runs) and 935 for `timelog-manual`, more than the eager delete's 552. |
| `sliding` | One record of a steady window: append, cut every 0.5 %, `len()` | `lists-offset` is 5.1 times cheaper and `deque` 3.0 times. | They drop references. Timelog also pays for the flushes and compactions that free the records. |
| `memory` | Resident bytes per record when the store owns all of them | `timelog` holds 0.91 of two lists, the manual log 1.00, and `array` 0.50 of two lists. With one shared payload, 64 for two lists, 22 for `timelog` and 16 for `array`. | The binding keeps one live-handle entry per distinct payload. v1.4.0's `timelog` held 169 here. |

`sortedkeylist` is the slowest of the three on `append`, `late`, `point` and `retention`, and the fastest on `scan`.

### Where the rows cross

The `--records` runs and the same cells at the sizes between them, three runs each, the minimum:

| Records | `random` ns: lists | `lists-sort-once` | timelog | `live` ns: lists | timelog | `retention` us: lists | `lists-offset` | timelog | `memory` B: lists | timelog | manual |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 630 | 332 | 282 | 722 | 903 | 0.8 | 0.5 | 7.8 | 86.0 | 168 | 143 |
| 2,000 | 800 | 377 | 323 | 862 | 872 | 1.1 | 0.5 | 8.0 | 88.1 | 170 | 133 |
| 5,000 | 1,246 | 373 | 341 | 1,322 | 851 | 2.2 | 0.5 | 8.1 | 105 | 120 | 117 |
| 10,000 | 1,953 | 406 | 349 | 2,037 | 857 | 4.0 | 0.6 | 8.0 | 105 | 109 | 113 |
| 20,000 | 3,287 | 425 | 354 | 3,393 | 858 | 7.4 | 0.7 | 8.1 | 101 | 115 | 101 |
| 50,000 | 7,210 | 475 | 382 | 7,313 | 918 | 19.2 | 0.7 | 10.1 | 99.0 | 113 | 101 |
| 100,000 | 14,200 | 571 | 543 | 14,560 | 949 | 45.8 | 1.0 | 9.8 | 97.6 | 111 | 99.6 |
| 200,000 | 28,037 | 639 | 619 | 28,228 | 1,046 | 80.1 | 1.5 | 9.8 | 97.0 | 106 | 99.2 |
| 1,000,000 | 138,937 | 886 | 821 | 140,034 | 1,224 | 552 | 2.2 | 10.1 | 96.4 | 88.2 | 96.9 |

- On `random`, timelog leads a list kept sorted from the smallest size, 1,000 records, by 2.2 times. On the loop alone
  it leads `lists-sort-once` at every size here, by 1.03 to 1.24 times. With the flush and compaction after a manual
  log's loop counted, `lists-sort-once` leads at 10,000 and 100,000 records, 1.45 and 1.38 times, and the manual log
  leads at 1,000,000, 1.16 times.
- On `live`, two lists lead at 1,000 records, the two are level at 2,000, and timelog leads from 5,000, by 1.6 times. With
  a read after every write, a variant of this cell outside the harness, two lists read 16 us against 33 at 100,000
  records and 45 us against 35 at 300,000, so the crossover lies between those sizes.
- On `retention`, `cutoff()` passes an eager list delete near 20,000 records, 8.1 us against 7.4, and 10.1 against 19.2 at
  50,000. It does not pass `lists-offset` at any size here.
- On `memory`, `timelog` holds more than two lists up to 200,000 records, 106 bytes against 97, and less at 1,000,000. The
  manual log is level from 20,000 records. Small logs pay for their buffers: 168 bytes against 86 at 1,000.
- On `append`, two lists lead 2.2 times at 1,000 records and 2.5 at 100,000.

Below 1,000,000 records a cell takes milliseconds and more of them spread 0.10 or more, so read the large ratios only.
That is 9 cells of the 10,000 run and 16 of the 100,000 run, and in the table above: `random` for `lists-sort-once` at
100,000 and 200,000; `live` for lists at 20,000 and timelog at 50,000; `retention` for lists at 2,000, for
`lists-offset` at 2,000, 50,000, 100,000 and 200,000, and for timelog from 20,000 to 200,000.

### The other runs

10,000 records, one payload object per record:

| Workload | Unit | lists | array | sortedkeylist | timelog | timelog-manual | Others |
|---|---|---:|---:|---:|---:|---:|---|
| append | ns per record | 140.4 | 188.0 | 632.5 | 246.8 | 232.8 |  |
| bulk | ns per record | 8.1 | 6.2 | 168.2 | 77.9 | 71.9 |  |
| late | ns per record | 146.0 | 226.7 | 635.3 | 245.9 | 225.5 |  |
| random | ns per record | 1,952.8 | - | 1,475.5 | 349.0 | 333.5 | `lists-sort-once` 406.1 |
| live | ns per record | 2,037.5 | - | - | 856.8 | 844.8 |  |
| tail | ns per round | 971.3 | 1,661.4 | 10,116.2 | 12,997.3 | 13,511.5 | `timelog-batch` 12,067.0 |
| point | ns per lookup | 905.4 | 1,382.5 | 1,874.4 | 1,216.6 | 1,193.0 |  |
| range | ns per range | 1,309.5 | 1,726.0 | 9,544.0 | 12,100.1 | 12,012.7 | `timelog-batch` 11,279.2; `timelog-views` 3,132.5 |
| scan | ns per row | 53.3 | 69.9 | 47.2 | 107.9 | 111.3 | `timelog-batch` 213.2; `timelog-views` 68.9 |
| retention | us per cut | 4.0 | - | 39.5 | 8.0 | 8.1 | `lists-offset` 0.6 |
| sliding | ns per record | 201.2 | - | - | 721.8 | 694.6 | `lists-offset` 138.7; `deque` 208.8 |
| memory | bytes per record | 104.9 | 48.3 | 168.3 | 108.5 | 113.0 |  |

100,000 records, one payload object per record:

| Workload | Unit | lists | array | sortedkeylist | timelog | timelog-manual | Others |
|---|---|---:|---:|---:|---:|---:|---|
| append | ns per record | 113.3 | 187.7 | 668.6 | 280.9 | 252.7 |  |
| bulk | ns per record | 9.1 | 7.8 | 182.9 | 96.9 | 96.2 |  |
| late | ns per record | 151.0 | 244.2 | 708.4 | 283.1 | 252.9 |  |
| random | ns per record | 14,199.7 | - | 1,757.9 | 543.4 | 554.6 | `lists-sort-once` 571.1 |
| live | ns per record | 14,560.0 | - | - | 948.6 | 1,014.2 |  |
| tail | ns per round | 1,013.9 | 1,701.9 | 10,597.7 | 12,859.0 | 13,248.2 | `timelog-batch` 11,995.3 |
| point | ns per lookup | 1,200.2 | 1,747.7 | 2,189.2 | 1,536.3 | 1,509.8 |  |
| range | ns per range | 1,696.3 | 2,319.6 | 9,830.5 | 12,241.3 | 12,340.1 | `timelog-batch` 11,240.7; `timelog-views` 3,451.3 |
| scan | ns per row | 49.5 | 67.5 | 46.5 | 113.5 | 110.9 | `timelog-batch` 228.0; `timelog-views` 66.2 |
| retention | us per cut | 45.8 | - | 370.2 | 9.8 | 9.2 | `lists-offset` 1.0 |
| sliding | ns per record | 217.2 | - | - | 620.0 | 536.7 | `lists-offset` 139.0; `deque` 206.2 |
| memory | bytes per record | 97.6 | 49.4 | 170.0 | 111.5 | 99.6 |  |

1,000,000 records, one payload object shared by all, one run per cell (`--payload shared --repeat 1`):

| Workload | Unit | lists | array | sortedkeylist | timelog | timelog-manual | Others |
|---|---|---:|---:|---:|---:|---:|---|
| append | ns per record | 105.7 | 181.6 | 765.5 | 208.4 | 208.0 |  |
| bulk | ns per record | 7.5 | 6.1 | 185.7 | 30.7 | 30.1 |  |
| late | ns per record | 164.8 | 247.9 | 779.7 | 206.6 | 212.4 |  |
| random | ns per record | 140,110.7 | - | 2,658.6 | 771.8 | 451.7 | `lists-sort-once` 854.5 |
| live | ns per record | 139,092.7 | - | - | 1,106.7 | 1,219.0 |  |
| tail | ns per round | 1,245.0 | 1,930.1 | 10,585.8 | 13,052.5 | 13,077.4 | `timelog-batch` 11,335.7 |
| point | ns per lookup | 2,046.9 | 2,445.3 | 3,126.6 | 1,684.8 | 1,746.7 |  |
| range | ns per range | 2,918.1 | 2,680.9 | 11,542.6 | 13,138.8 | 13,088.2 | `timelog-batch` 12,532.0; `timelog-views` 3,891.7 |
| scan | ns per row | 55.2 | 66.1 | 46.4 | 112.2 | 117.4 | `timelog-batch` 206.7; `timelog-views` 65.3 |
| retention | us per cut | 503.6 | - | 12,708.1 | 10.1 | 11.5 | `lists-offset` 2.3 |
| sliding | ns per record | 232.6 | - | - | 523.8 | 392.0 | `lists-offset` 146.4; `deque` 245.4 |
| memory | bytes per record | 64.3 | 16.1 | 138.2 | 21.7 | 32.2 |  |

Each ran as above, its command changed only by those flags. `--check` passes on all four files.

### When timelog is the right tool

- Records arrive out of order continuously, and readers need a time-ordered view during ingest. The crossover depends
  on how often they read: near 2,000 records with a read every 100 writes, and past 100,000 with a read after every write.
- One thread writes while others read by time and need a consistent snapshot. Plain lists offer no snapshot. This
  benchmark does not measure this case; see [Threads](python-api.md#threads).

It is not the right tool for one thread, records in order and one payload object per record. Lists then write 2 to 3
times faster and read ranges 4 to 9 times faster, or 1.25 to 2.4 times against `views()`, and an `array('q')` with a
list holds about half the memory. For retention that only drops the oldest records, a `deque` or a head offset is cheaper.

### What this does not show

- One thread only. Plain lists have no thread safety, snapshots or background maintenance, and no row prices them.
- One machine at a 2 GHz cap, and three runs per cell on CPython 3.13 only. Absolute times are that state's, so read the
  ratios.
- One payload per record is timelog's worst case, since each distinct object takes a live-handle entry.
  `--payload shared` runs the other end.
- Reads run after `flush()` and a finished compaction, a log's best read state. A log with rows in the memtable or in
  L0 merges more sources.
- A `timelog` cell's clock does not count the worker's CPU on another core. A `timelog-manual` ingest cell flushes in
  its loop only under backpressure, and compacts after the clock stops. Only `sliding` calls `maint_step()` inside the
  timed loop.
- Ingest times stop when the loop ends. `settled_ns_per_record` in the JSON holds the flush and compaction after it.
- Faster reads through `views()` hold only for flushed data with no pending deletes: `views()` skips the memtable and
  does not filter deletes. See [Zero-Copy Views](python-api.md#zero-copy-views).
- Runs differ enough that a small ratio means nothing. Read the large ratios.
- `to_numpy()`, `PageSpan` export, free-threaded scaling and concurrent readers are not measured.

## Measurement Policy

`Contract`
- Compare only apples-to-apples scenarios with matching operation, timing boundary, unit, data shape, state profile, maintenance mode, layer, and environment.

## Complexity

This table is the one statement of what each data operation costs; the other pages point here. `views()`,
`page_spans()`, the exports, `validate()`, `close()` and `len(it)` have no row. It describes the current
code and states shapes, not speed. Its bytes were counted on v1.5.0. The other numbers are in the tables above, with their
conditions.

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
| `append`, in order | O(1) amortized | 24 B per record charged to the memtable; the buffers double, so up to 48 B held and 56 B at the peak of a doubling that must copy |
| `append`, out of order | O(log H + T_m / H) amortized: every H records a head flush sorts the head and passes the memtable's tombstones once | The same |
| `extend`, `bulk_append` | O(batch): one pass checks the order and one copies, then each out-of-order record costs as above | The same, and up to 73 B per record at the peak of an unsorted batch. Python adds 24 B per record for `bulk_append` and up to 96 B for `extend` (`docs/python-api.md`) for the call |
| Seal, when the memtable is full | O(H log H) to sort the head, plus O(n + T_m) when tombstones are pending | O(n) when it copies survivors a reader shares |
| `delete_range`, `delete_before` | O(log T_m + k), plus one O(T_m) shift when the delete lands before pending intervals. Under a reader, a delete that does not start at or past the end of the last pending interval first copies them, O(T_m), under the writer lock | 32 B per interval |
| `range`, `since`, `until`, `all`, `equal`, iteration | O(log S + K (log P + log T)) to open, plus O(k) per source that holds tombstones in the range when two or more do; then O((M + D) log K + k) to read | O(K + k) |
| `point`, `at`, `log[ts]`, `ts in log` | O(log S + K (log P + log T)) plus the matches; past 256 matches it frees them and reads them all as `equal` does | O(K), and up to 256 matches held |
| `min_ts`, `next_ts` | What `since` costs to its first visible record | what `since` takes |
| `max_ts`, `prev_ts` | O(K) for the stored bounds, then at most 2 log2(G + 1) + 1 counts | what a count takes |
| `len()`, `stats()`, range counts | O(log S + K (log P + log T)) to start, plus O(log S + K log P) per interval in the range, plus one step per memtable record under one | O(k) when two or more sources hold tombstones in the range, else O(1) |
| Flush, per memrun | O(R log r) to merge, O(T) per source that holds tombstones to gather them, O(S + L0 segments) to build the new manifest | O(R), and the records it drops |
| Compaction step | Selection: O(S), plus O(log S + log P) per window an input touches, O(log S) per input tombstone and one step per L1 segment it covers. Merge: O(I^2 log P) to find the pages it keeps, O(R log I), O(T) per source that holds tombstones. Publish: O(S + L0 segments). During the window warm-up, O(S + L0 segments) per step to sum the records, and at each estimate a sample of at most 65,536 timestamps and two sorts: at the first compaction, at each doubling up to the warm-up's end, and at every compaction while the median gap stays 0 | O(R) for the new pages, held beside the inputs until the publish; O(S + I + T); one page of merge buffer; and the records it drops |
| Delete debt, when `delete_debt_threshold` is set | O(L0 segments holding tombstones x T + W) | O(T) |

Conditions that change a row:

- A Python write, a maintenance call and a read that returns its answer end with a drain. A reader drains when it
  ends, not when it opens (`docs/configuration.md` names the calls). With the default `drain_batch_limit=0` a drain
  frees every payload maintenance retired, O(retired), and runs their destructors on the caller's thread;
  `drain_batch_limit=N` bounds it (`docs/configuration.md`). On free-threaded 3.14t, CPython runs an object's
  destructor on the thread that created it, if that thread is still alive, the next time that thread runs Python code,
  unless a garbage collection on another thread runs it first. On 3.14.3t a creator blocked in `join()` runs none
  until it wakes, so `retired_queue_len` can read 0 before they run, and N bounds what one call releases, not whose
  thread pauses. See `docs/configuration.md` for destructors that nest.
- Append through Python adds one payload-table update per record, O(1) amortized. Growing the table is O(live distinct
  payloads).
- A reader that holds the in-order buffer makes the next growth copy it, O(n) under the writer lock. Doubling keeps
  that amortized O(1) per record.
- The head's bound needs the head flush. At 32 out-of-order runs the flush is refused, and if the sealed queue is also
  full, `H` grows with every out-of-order write until a seal succeeds.
- A read right after an out-of-order write takes a fresh snapshot, which copies the out-of-order head and sorts the
  copy, O(H log H). Counted with callgrind on v1.5.0, 3,000 rounds of one append and one `ts in log` over 20,000
  records: after a random-order append the read costs 111 times as much as after an in-order append. Under
  `for_bulk_ingest()` it costs 385 times as much, since its head holds up to 4,369 records before a flush, against
  1,024 at the default.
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
  like any other. Natively that costs about 20 ns per record, against 0.8 for a raw walk of the same pages (v1.5.0, a
  2 GHz cap, 1,000,000 records in one L1 segment). Python's per-record cost of about 100 ns (`scan` above) hides most of
  it.
- `to_numpy()` and `to_dict()` are loops in Python: 201 and 154 ns per record on CPython 3.13, 258 and 173 on 3.14t, the
  same machine and 1,000,000 records. `views()` exposes timestamps as buffers without one, at 0.4 to 0.5 ns per record:
  it is the fast path for bulk export.

## Reporting Rules

- Publish unit-consistent metrics (ops/sec vs records/sec vs queries/sec).
- Separate setup/warmup/measure/teardown timings.
- Include statistical summaries (median/p95/p99/MAD).
- Keep complexity claims tied to explicit sweep dimensions (`N`, `K`, `T`, `M`).

## API Micro-Benchmark

`demo/bench_api.py` measures what the tables at the top of this page show: nanoseconds through the Python facade, per
call or per record as each row says, with both key orders and `delete_range` by how many deletes came first. `point`,
`equal` and `range` create and drop an iterator and read no record. It prints a Markdown
table and its provenance line (harness commit, extension hash, asserts on or off, Python, CPU model, pinned core, date,
command):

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
page are the newest published numbers, from v1.5.0.
