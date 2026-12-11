# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

# Timelog — Engineering Guide

This is an **IN-MEMORY** LSM-style time-indexed storage engine in C17 with CPython bindings.
**There is NO disk I/O** — all data lives in memory. PyPI package: `timelog-lib`, import as `timelog`.

## Mental Model

### What Timelog Does

Timelog stores `(timestamp, handle)` pairs and answers **time-range queries** efficiently.
The handle is a `uint64_t` that encodes a `PyObject*` in the CPython bindings.

Think of it as a specialized in-memory index optimized for:
- Append-heavy workloads (writes are cheap)
- Range scans (queries like "all events between t1 and t2")
- Snapshot isolation (readers hold `writer_mu` only for an O(1) + O(OOO head) + O(sealed queue) capture; invariant 6)
- Background maintenance (compaction happens asynchronously)

### LSM Architecture (All In-Memory)

```
Write Path:                              Read Path:

append(ts, handle) ─┐                    query([t1, t2))
                    │                           │
             ┌──────▼───────┐           ┌───────▼───────┐
             │   Memtable   │◄──────────│   Snapshot    │
             │  (mutable)   │           │  (consistent) │
             └──────┬───────┘           └───────┬───────┘
                    │ seal when full            │
             ┌──────▼───────┐                   │
             │   Memrun     │◄──────────────────┤
             │  (immutable) │                   │
             └──────┬───────┘                   │
                    │ flush (to memory)         │
             ┌──────▼───────┐                   │
             │   L0 Segs    │◄──────────────────┤  k-way merge
             │  (overlap)   │                   │  across all
             └──────┬───────┘                   │  components
                    │ compaction                │
             ┌──────▼───────┐                   │
             │   L1 Segs    │◄──────────────────┘
             │ (non-overlap)│
             └──────────────┘
```

**Key insight**: Data flows downward (memtable → memrun → L0 → L1) but queries
merge across ALL levels simultaneously. This is the essence of LSM.

### Core Data Structures

| Structure | Mutability | Contains | Purpose |
|-----------|------------|----------|---------|
| **Memtable** | Mutable | Sorted run + OOO head + sealed queue | Ingest buffer |
| **OOORunset** | Immutable | Refcounted array of sorted OOO runs | OOO run collection |
| **Memrun** | Immutable | Sealed memtable snapshot | Flush queue (ring buffer) |
| **Memview** | Immutable | Shared active run + tombstones, copied OOO head, pinned OOO runs + sealed | Snapshot delta state |
| **Page** | Immutable | `ts[]` + `h[]` arrays | ~64 KiB memory unit (`target_page_bytes`, ≈4K records) |
| **Segment** | Immutable | Page array + fence pointers | In-memory container |
| **Manifest** | Immutable | L0 + L1 segment catalogs (tombstones live on L0 segments) | Current state |
| **Snapshot** | Immutable | Manifest ref + memview | Consistent read view |

### OOO Mini-LSM Architecture (Option B)

Out-of-order records use a mini-LSM within the memtable: an O(1) insert into the head, and a sort per head chunk
(the amortized cost is in the Complexity table of `docs/performance.md`):

```
append(ts, handle)
       │
       ▼
┌──────────────────┐
│   active_run     │  ← In-order records (sorted)
├──────────────────┤
│   ooo_head       │  ← OOO append buffer (unsorted, O(1) insert)
├──────────────────┤
│   ooo_runs       │  ← Immutable sorted runs (refcounted runset)
└──────────────────┘
       │ seal when full
       ▼
┌──────────────────┐
│   Sealed Queue   │  ← Ring buffer of memruns (FIFO)
└──────────────────┘
```

**Key design decisions:**
- `ooo_head`: Mutable append-only buffer, O(1) insert; sorted into a new OOO run when it reaches
  `ooo_chunk_records` (below the OOO run limit) and at seal
- A head flush moves the records a newer tombstone covers into `pending_drops`; their drop callbacks
  fire at the next seal (F-046)
- `ooo_runs`: Immutable sorted runs stored in refcounted `tl_ooorunset_t`
- Queries use `tl_submerge` for internal k-way merge of delta components
- Tie-break ordering: `active_run` before `ooo_runs` (by generation) before `ooo_head`
- Generation numbers (`gen`) ensure deterministic ordering for equal timestamps

**Handles**: The C core stores `tl_handle_t` (uint64_t). For CPython bindings,
`tl_py_handle_encode(PyObject*)` casts the pointer to handle, and
`tl_py_handle_decode(handle)` casts it back. The engine is payload-agnostic.

---

## Critical Invariants (Never Violate)

### 1. Immutability After Publication

Once any structure is visible to snapshots, it MUST NOT be modified.
This lets a reader walk a snapshot with no lock; only the capture takes `writer_mu` (invariant 6).
Violation = data corruption or crashes.
One exception: the active run's and the active tombstones' buffers
(`tl_rcbuf_t`, F-043), which memviews share; the writer only appends past
every length it handed out, and rewrites or resizes a buffer in place only
while no memview holds it (invariant 6).

### 2. L1 Non-Overlap

L1 segments partition the time domain into non-overlapping windows.
Each L1 segment covers `[window_start, window_end)` and no two overlap.
Compaction uses **window bounds** (not record bounds) for L1 selection.

### 3. Sortedness

Within every page, `ts[0] <= ts[1] <= ... <= ts[n-1]`.
This enables binary search within pages.

### 4. Half-Open Intervals [t1, t2)

**EVERYWHERE**. Query ranges, tombstones, windows — all use half-open intervals.
- `[t1, t2)` means "t1 is included, t2 is excluded"
- Empty range: `t1 >= t2` for a query; for a delete `t1 == t2`, as `t1 > t2` returns `TL_EINVAL`
- Point query at T: `[T, T+1)`
- **No record is stored at `TL_TS_MAX` (D5)**: `tl_append` and `tl_append_batch` return `TL_EINVAL` for one (a
  batch stores nothing), and every binding and facade write raises `ValueError` first. `TL_TS_MAX - 1` is the
  largest record timestamp, so every `t + 1` of a record is representable and `[t1, TL_TS_MAX)` covers every
  record from `t1` on: every delete can reach every record. `TL_TS_MAX` stays valid as a query or delete bound

### 5. Tombstone Canonicalization

Tombstones form an interval set that is always:
- Sorted by start time
- Non-overlapping (no two intervals intersect)
- Half-open `[start, end)`
- Merged where they touch only when their `max_seq` is equal. Touching fragments with different `max_seq` stay apart:
  merging `[0, 10)@1` with `[10, 20)@2` would delete a record re-inserted between the two deletes (`tl_intervals_arr_validate`)

### 6. Snapshot Consistency

A snapshot sees exactly one consistent state by taking `writer_mu`, which also
serializes every manifest publisher:
```
Lock writer_mu → acquire manifest → capture/ref cached memview → capture op_seq → unlock
```
A flush swaps the manifest and pops the sealed queue in one `writer_mu` hold, and
that hold is what prevents a torn capture.

The capture under `writer_mu` is O(1) + O(OOO head) + O(sealed queue) (F-043):
the memview shares the active run's record and seq buffers and the active
tombstones' buffer (refcounted `tl_rcbuf_t`), copies the OOO head, and pins
the OOO runs and the sealed memruns. The writer only appends past the length
it handed out, and grows, rewrites, filters or shrinks a buffer in place only
while no memview shares it; otherwise it copies. It drops the memview cache
before every memtable change and before every pop (`tl__drop_memview_cache`),
so the cache never keeps a buffer shared or a popped memrun alive (F-161).
Three caveats:
- The OOO head copy is one chunk (`ooo_chunk_records`) only while the
  opportunistic head flush runs. At the run limit (32 runs) that flush is
  refused; if the seal then fails on a full sealed queue, nothing bounds the
  head until a seal succeeds: every OOO write is stored and returns TL_EBUSY,
  and a capture copies the whole head.
- A snapshot held across a growth or a seal shares the buffer, so the writer
  copies: a growth moves the run or the tombstones to a new buffer, a seal
  that drops records copies the survivors, and a seal that drops none hands
  the buffer to the memrun without fitting it to the run (F-108 part a).
  Seals during a compaction or a background flush take this path: each holds
  a snapshot for its whole merge or segment build.
- A tombstone insert under a snapshot is in place only when it starts at or
  after the end of the last pending interval. Any other, `tl_delete_before`
  included, first copies the pending intervals, 32 B each, under `writer_mu`
  (`intervals_reserve_shared`).

### 7. Sealed Queue Ring Buffer (H-07)

The sealed memrun queue is a fixed-capacity ring buffer, and `sealed_head` is the slot of the OLDEST memrun. The i-th
oldest memrun sits at `tl_memtable_sealed_index(mt, i)`, which wraps without overflow; `tl_memtable_sealed_at()` reads
through it. Never compute a slot by hand. A seal writes at index `sealed_len`, a pop clears index 0 and advances
`sealed_head`, and a memview capture pins index 0 up to `sealed_len - 1`, so FIFO order holds.

### 8. Memview Capture Under writer_mu (H-09, D24)

Memview capture runs only under `writer_mu` (`tl_snapshot_acquire_internal`), and every seal and every pop of
the sealed queue holds `writer_mu` too, so the queue cannot change during a capture. `copy_sealed_memruns`
allocates the pin array off `memtable_mu`, then pins the memruns oldest first under it (`TL_ASSERT(mt->sealed_len
== len)`). The epoch-validated retry and its locked fallback (H-09) were dead outside a test hook and are gone
(D24), with `sealed_epoch`. A capture path that does not hold `writer_mu` would need them back.

### 9. Window Grid Freeze (C-10)

L1 windows come from the window grid (`tl_grid_t`, at most `TL_GRID_MAX` = 48 epochs, each one window size over a
time range). A log picks its window during a warm-up, then the grid is **frozen** (`tl_compact_one()`):
- Every log picks except one with an explicit `window_size` and `target_records == 0`, which keeps one epoch for
  good: `pick = !tl->window_grid_frozen && (tl->config.window_size == 0 || tl->config.adaptive.target_records > 0)`
- The target is `target_records`, or 65,536 when it is 0: `target = a->target_records ? a->target_records :
  TL_WINDOW_TARGET`. The window is the lower median fill time of `target` records over a sample of stored
  timestamps, then `min_window`, `max_window` and `window_quantum` apply (`tl_adaptive_window`)
- A median fill time of 0, most of the sample sharing one timestamp, is no estimate (F-235): the window is formed
  only `if (d[(s - 1) / 2] > 0) {`, and the caller commits only `if (pst == TL_OK && w > 0) {`, so the grid stays
  and the next compaction estimates again. A median above 0 but under one tick still gives one tick
- The warm-up lasts W = min(16 x target, max(2^20, target)) stored records, 2^20 at the default:
  `warm = TL_MIN(w16, TL_MAX(TL_WINDOW_WARMUP, target))`. It estimates at the first compaction, at each doubling
  of the stored records and once at W: `basis == 0 || total / 2 >= basis || (total >= warm && basis < warm)`
- While L1 is empty, an estimate replaces the grid: `tl_grid_init(&grid, w, tl->config.window_origin)`
- With L1, an estimate more than 2x from the epoch that holds the median L0 record, `(x > 2 * y || y > 2 * x)`,
  starts an epoch `[b, c)` in the L1 gap past `lo`, the last L1 segment that starts at or below that median, up to
  the next segment `hi` (`tl__switch_epoch`): `tl_ts_t b = (lo == NULL) ? TL_TS_MIN : lo->max_ts + 1;` and
  `tl_ts_t c = (hi == NULL) ? TL_TS_MAX : hi->window_start;`. No gap or a full grid leaves the grid as it is:
  `(hi != NULL && b >= c) || !tl_grid_split(g, b, c, hi != NULL, w, &ng)`, and so does a `lo` that reaches the
  largest record timestamp, `lo->max_ts >= TL_TS_MAX - 1` (D5: the only gap past it starts at `TL_TS_MAX`)
- When `lo`'s window reaches past `b`, `(lo->window_end_unbounded || lo->window_end > b)`, the cut re-declares `lo`
  with its window ending at `b`: the same pages, generation and watermark, published alone before the compaction:
  `tl_compact_cut_init(&c, tl, cut, cut->max_ts + 1)`, built by `tl_segment_build_l1_pages(..., old->window_start,
  end, false, old->generation, old->applied_seq, ...)`
- The estimate at or past W freezes the grid for good: `freeze = total >= warm;` then
  `tl->window_grid_frozen = true;`
- L1 segments stay in time order and disjoint through every epoch and cut: the chained L1 source walks them in
  window order with no heap between segments (`tl_plan.c`: "L1: non-overlapping, sorted by window_start, so one
  source walks the segments the range overlaps")

### 10. L1 Validation in Release Mode (H-12, H-14)

L1 invariants are checked in **release builds**, not just debug:
- **H-12**: Records within window bounds (`min_ts >= window_start`, `max_ts < window_end`)
- **H-14**: Non-overlap validation after manifest sort

These checks prevent data corruption from reaching production.

---

## Lock Ordering

```
maint_mu → flush_mu → writer_mu → memtable_mu
```

**Never acquire a lock while holding a lock to its right.**

| Lock | Purpose | Held By | Duration |
|------|---------|---------|----------|
| `maint_mu` | Pending flags, worker state, the window grid | Worker, maintenance requests, `tl_compact_one()`'s grid reads | Short; the worker's condvar wait gives it up, and no merge or build runs under it |
| `flush_mu` | Serialize manifest publishers | Flush path, compaction publish | Medium (a flush drain, or a compaction's builds and swap) |
| `writer_mu` | Serialize writes, manifest publication and snapshot capture | Writers, publishers, readers at capture | Short for one insert, a capture and a publish. It grows with the data for a whole batch (order check, copy, seq fill, sort of its out-of-order share), a seal (sort, tombstone pass, survivor copy), a head flush (sort, tombstone pass), the O(T_m) tombstone copy under a reader, a growth copy under a reader, and a dropped memview's destruction |
| `memtable_mu` | Protect the sealed queue and its condvar | Seal, pop, memview capture, queue-length reads | Very short |

**Critical Rule**: Never build or merge while holding `writer_mu`. A write's own sort does run under it, and a large
batch's sort is the known exception, kept for 2.0.
Build segments OFF-LOCK, then briefly acquire to swap manifest.

**Deferred Signaling**: Release `writer_mu` first, then set the pending flag and signal the condvar under `maint_mu`
(`tl__maint_request_flush()`, `tl__maint_request_compact()`).

---

## Key Algorithms

### K-Way Merge (Read Path)

Queries merge K sorted sources (memview + L0 segments + one L1 source that walks the
L1 segments in window order).
Uses a min-heap of iterators, each yielding records in timestamp order.

**Two-level merge architecture:**
1. **Outer merge** (`tl_merge_iter`): Merges segment iterators + memview iterators
2. **Inner merge** (`tl_submerge`): Merges delta components within memview
   - Active run + OOO head + OOO runs → single sorted stream
   - Tie-break by `tie_id` (lower wins): run=0, ooo_runs=1..N, head=N+1

Complexity: O(N log K) where N = total records, K = source count
Memory: O(K) heap entries

### Binary Search (lower_bound)

For half-open `[t1, t2)` queries:
```c
i_start = lower_bound(ts, 0, n, t1);  // First ts >= t1
i_end = lower_bound(ts, 0, n, t2);    // First ts >= t2
// Scan [i_start, i_end)
```
Off-by-one is the #1 bug source. Test boundary conditions exhaustively.

### Tombstone Coalescing

When adding new tombstones, merge with existing interval set:
```
Input: existing intervals + new interval [t1, t2)
Output: the union, sorted and disjoint; each piece keeps the largest max_seq covering it (invariant 5)
```
`intervals_splice()` binary-searches the k intervals the new one touches, unions only those
with it, and splices the pieces in with one memmove of the tail (F-048).
Complexity: O(log T + k), plus an O(T) shift when the new interval lands before others
(none for deletes in append order). T = total intervals.

### Interval Filtering

During query, skip a record exactly when a tombstone covering it is newer than the record:
```
For each record at timestamp T with watermark W:
  S = max_seq of the interval that contains T (0 if none)
  If S > W: skip
  Else: yield record
```
W is the record's own seq in the active run and the OOO head, and the `applied_seq` of an OOO run, memrun or segment
(`tomb_seq > watermark` in `tl_filter.c`). A record written after a delete over it stays visible.
Uses cursor to avoid O(T) lookup per record — amortized O(1).
The intervals over the range come from two binary searches per component
(`tl_tombstones_slice`); when one component holds them all, the filter and the
count read its array in place, else their union is built (`tl_snapshot_tombstones`,
F-102). Each count deduction over L0, a memrun or the memtable takes only the
intervals over its own records, and a memtable run checks only its records
under one (two binary searches per interval). Over L1 a count takes the k
intervals of its range, each found by binary search in the catalog; one newer
than every L1 segment takes the segments it covers from `l1_prefix` (F-089).
The filter passes a run of deleted records with one seek when the delete is
newer than every source but L1; over L1 it checks the segments the seek would
pass, and only when some L1 segment is as new as the delete
(`tl_kmerge_iter_l1_stop`, F-233). A compaction after a delete and before its
flush (`tl_delete_range` then `tl_compact`, which does not flush) makes L1
that new: until a later compaction applies the delete, counts step over each
L1 segment it covers.

### Compaction Flow

```
Trigger check → Selection (window-based) → K-way merge (OFF-LOCK) → Publication (brief lock)
```
**Triggers**: L0 count >= `max_delta_segments`; L0 tombstone intervals >= `TL_COMPACT_TOMBSTONE_TRIGGER` (4096, a
compile-time constant, 64 in the oracle builds, 2 in enum_ops' small build; F-102, F-261); delete debt (when
configured).

**L1 selection (F-045)**: the L1 segment whose window holds an input L0 record (`tl_manifest_l1_find_window`), and
each L1 segment whose records an input tombstone newer than its `applied_seq` covers. Never every L1 inside the
hull of the L0 bounds: tombstones widen it (a cutoff from `TL_TS_MIN` made every compaction rewrite the history).

**Deferred drops**: Handle drop callbacks fire AFTER successful manifest publish, never during merge.

**Rebasing Publish Protocol (H-17, F-044):**
- `tl_compact_publish()` holds `flush_mu` from its manifest build to the swap: it builds
  OFF `writer_mu` on its pinned base, then takes `writer_mu` only to compare `tl->manifest`
  with that base and swap.
- A flush is the only other publisher and needs `flush_mu`: it waits for the publish (at
  most two builds and the swap) instead of landing inside it. One that published during the
  merge fails the first compare: the base becomes the live manifest (flushes only add newer
  L0 segments) and the build runs again, which no flush can overtake. The merge is never
  thrown away (1.4.0 threw it away on any flush).
- The publish in turn waits only for the memrun a flush is publishing (F-214): it raises
  `publish_waiting` right before it locks `flush_mu`, and `tl_flush()`, holding `flush_mu`, checks it
  before each memrun and, while it is raised, waits on `publish_done`, which gives `flush_mu`
  up, until the publish has swapped. At most one flush publishes ahead of a waiting publish,
  however tight a `tl_flush()` loop runs; `flush_mu` itself is not fair (without the hand-off
  a publish waited for thousands of flushes on a loaded machine). `tl__flush_one()` does not
  wait: the worker publishes on its own thread, and the contract serializes `tl_maint_step()`
  with the other maintenance calls.
- The rebuilt manifest must still hold every input (`validate_removals`); otherwise
  `TL_EINVAL`, no retry: only a second, out-of-contract compactor causes it.
- A compaction adds no L0 segment: an L0 segment's bounds span its tombstones, so the merged windows cover
  every input tombstone and no residual remains (F-041; H-19's residual builder is gone).
- Metrics: each rebase adds +1 to `compaction_publish_ebusy` and +1 to `compaction_retries`;
  their difference (the steps that gave up after 3 lost publishes, in 1.4.0) stays 0.
  `tl_compact_one()` publishes once, twice with a cut; only the test failpoint `tl_test_force_ebusy_count`
  makes a publish return `TL_EBUSY`.

**Delete Debt Calculation (H-18):**
- The sweep is cursor-based, O(T+W), not O(T*W): one pass with cursor position tracking
- First it unions the L0 tombstones, one segment at a time: O(T) per segment that holds some, and O(T) space
- `TL_MAX_DEBT_WINDOWS` (1000) caps it: a span of more than 1001 windows returns 1.0, as does an unbounded tombstone

---

## Memory Management

### Allocation Wrappers

```c
void* tl__malloc(tl_alloc_ctx_t* ctx, size_t size);
void* tl__calloc(tl_alloc_ctx_t* ctx, size_t count, size_t size);
void* tl__realloc(tl_alloc_ctx_t* ctx, void* ptr, size_t new_size);
void tl__free(tl_alloc_ctx_t* ctx, void* ptr);
```
Always use these. They respect custom allocators and enable tracking.

### Page Builds

`tl_page_build()` allocates each page with one reference, its builder's. A
segment takes one reference per catalog page and drops them when it is
destroyed (`tl_segment_build_l1_pages()` calls `tl_page_acquire()` per page;
`segment_destroy()` calls `tl_page_release()`), so a failed build releases what
it took. Compaction builds each window's L1 segment from a page list: the full
pages it keeps from the window's old segment, then the pages its merge built,
whose builder references it drops after the build (`tl__flush_window()`).

### Reference Counting

Manifests, segments and pages use reference counting:
```c
tl_manifest_acquire(m);  // refcnt++
tl_manifest_release(m);  // refcnt--; if (0) destroy
tl_page_acquire(p);      // a holder that already holds p takes one more
tl_page_release(p, a);   // the last release frees the page
```
Snapshots "pin" the manifest they reference, its segments and their pages. While
pinned, those structures cannot be freed. An L1 segment can share its leading
full pages with the segment it replaced (F-103), so one page can belong to an
old segment that a snapshot pins and to its successor; it is freed with the
last segment that holds it. Never `tl_page_destroy()` a page a segment holds:
it frees the page whatever its count; drop the reference with
`tl_page_release()`.

### Manifest Builder Validation (H-10, H-11)

The manifest builder performs validation at build time:
- **Level validation (H-10)**: Segments added to correct level (L0/L1)
- **Duplicate detection (H-11)**: Checks for:
  - Within-list duplicates (same segment added twice)
  - Add+remove same segment
  - Adding segment already in base manifest
- On validation failure: Returns error, caller must release manifest

---

## Error Handling

### C Status Codes

```c
typedef enum tl_status {   // core/include/timelog/timelog.h is the source of truth
    TL_OK        = 0,   // Success
    TL_EOF       = 1,   // End of iteration / no work (not an error)
    TL_EINVAL    = 10,  // Invalid argument
    TL_ESTATE    = 20,  // Invalid state (wrong maintenance mode, etc.)
    TL_EBUSY     = 21,  // Resource busy: its meaning depends on the call (below)
    TL_ENOMEM    = 30,  // Allocation failed
    TL_EOVERFLOW = 31,  // Arithmetic overflow
    TL_EINTERNAL = 90   // Internal bug or system failure
} tl_status_t;
```

**Critical**: on a write call (`tl_append*`, `tl_delete*`), `TL_EBUSY` means the operation **succeeded** but
backpressure occurred. Do NOT rollback, do NOT retry — the record is already in the log.
Elsewhere it does not mean that: `tl_maint_start()` and `tl_maint_stop()` return it while a stop is in progress (retry
later), and `tl_flush()` and `tl_maint_step()` no longer return it (F-044). `docs/errors-and-retry-semantics.md` has
the Python exception mapping and a retry table per call.

### Cleanup Pattern

```c
tl_status_t my_function(args) {
    tl_status_t st = TL_OK;
    void* a = NULL;
    void* b = NULL;

    a = tl__malloc(size_a);
    if (!a) { st = TL_ENOMEM; goto cleanup; }

    b = tl__malloc(size_b);
    if (!b) { st = TL_ENOMEM; goto cleanup; }

    // Do work...
    st = TL_OK;

cleanup:
    if (st != TL_OK) {
        tl__free(a);
        tl__free(b);
    }
    return st;
}
```

---

## CPython Binding Rules

### Thread State and Locking (post-Layer-B)

The binding supports three CPython modes: regular (single interpreter),
subinterpreters with per-interpreter GIL (3.12+), and free-threaded
(3.14t, `Py_mod_gil = Py_MOD_GIL_NOT_USED`). The thread-safety
contract:

- **Always have an attached Python thread state** when calling Python C-API.
  Under free-threaded builds the GIL is absent; an attached thread state on
  the correct interpreter is the only precondition. Probe with
  `PyThreadState_GetUnchecked()` + `PyThreadState_GetInterpreter()` on 3.13+
  (see `tl_py_attached_to_interp`), NOT `PyGILState_Check()`.
- **Detach the active thread state** around long C work, releasing a GIL where
  present: `flush`, `compact`, `maint_step`, `stop_maintenance`, `validate`, explicit
  user `close`. For `PyTimelog` long engine calls, use the op-token helpers
  (`tl_py_core_call_strict`): take `core_lock` with `tl_py_lock_writable`,
  take the op token and release `core_lock` (`tl_py_begin_long_op_locked`),
  detach, call the core, give the token back (`tl_py_end_long_op`) before
  reattaching, then do Python cleanup after reattach. Never hold `core_lock`
  across a detach (F-002): readers would wait for the whole call. Writes run
  attached; the engine is opened with `sealed_wait_ms = 0`, and a write that
  returns `TL_EBUSY` waits in `tl_wait_backpressure` the same way
  (`tl_py_unlock_after_write`, F-003).
  Finalizer/dealloc cleanup keeps the thread state attached.
- **Internal locks** (see LLD §5.4):
  - L1 `PyTimelog.core_lock` (`PyThread_type_lock`): lifecycle + engine entry,
    attached, short but for a batch write, which holds it for its whole engine insert. Writers and lifecycle calls take it with
    `tl_py_lock_writable` (waits out a long call); readers with plain
    `TL_PY_LOCK`, so they never wait for one.
  - Op token `PyTimelog.op_busy` + `op_lock` (F-002): held by the one thread
    inside a long engine call, detached, without `core_lock`. Waiters use
    `TL_PY_WAIT_FREE` (detached on free-threaded builds, attached on GIL
    builds).
  - L2 `handle_ctx.live_lock` (`tl_py_mutex_t`, a yield spinlock that waits
    attached, F-167): live-handle hash table. A write registers its payloads
    under it inside its `core_lock` hold (`core_lock → live_lock`, F-173); a
    batch of more than 4,096 payloads registers them before it takes
    `core_lock`, 4,096 per `live_lock` hold (F-211); a write the table cannot
    fit grows it (O(live)) with `core_lock` released.
  - L2b `handle_ctx.pin_lock` (`tl_py_mutex_t`, waits attached, F-167): the
    pin list and the blocked lists; taken under `core_lock` at pin entry.
  - L4 per-object `TL_PY_OBJ_LOCK` (`Py_BEGIN_CRITICAL_SECTION`): mutable
    fields on PyTimelog{Iter}, PyPageSpan{Iter}, PyPageSpanObjects{View,Iter}.
  - Binding lock order: `core_lock → {op_lock, pin_lock, live_lock}`; the
    three are leaves (their holders take no other binding lock).
- **Hard invariant**: no `Py_DECREF`, weakref callback, warning, or any code
  that may execute Python may run while ANY internal lock is held. Use the
  collect-under-lock / execute-outside-lock pattern.
- **Atomics**: `PyTimelog.closed` and `PyTimelog.tl` are `_Atomic`. Hot-path
  `CHECK_CLOSED` macros use `atomic_load_explicit(acquire)`. Writes happen
  under `core_lock` with `atomic_store_explicit(release)`.

```c
/* PyTimelog long-call pattern (tl_py_core_call_strict). */
if (tl_py_lock_writable(self, 1) < 0) return -1;   /* core_lock, no long call in flight */
tl_timelog_t* tl = self->tl;
tl_py_begin_long_op_locked(self);       /* op token taken, core_lock released */
Py_BEGIN_ALLOW_THREADS
st = core_call(tl);                     /* no Python C-API */
tl_py_end_long_op(self);                /* before reattaching */
Py_END_ALLOW_THREADS
/* Python cleanup / Py_DECREF happens here, with no internal locks held. */
```

### Handle Lifecycle (Lock-Free Retired Queue)

When the engine drops handles (a compaction, a flush or a seal), the `on_drop_handle` callback
enqueues them to a lock-free Treiber stack (MPSC). It calls no Python C-API: it may run detached
(the worker, a flush, a backpressure wait) or attached, inside a write that seals (F-029).

```
on_drop_handle: malloc node {next, obj, stamp} → push to retired stack (CAS, ACQ_REL)
drain_retired:   exchange head (ACQ_REL) → gate per 4096-node chunk (pins; blocked nodes
                 wait on their pin) → Py_DECREF each releasable node, no lock held → free node
```

**Pins and the interval gate (F-152)**: `pins_enter()` stamps a pin from `pin_epoch` in the
same `core_lock` hold as `tl_snapshot_acquire`; `pins_exit_and_maybe_drain()` after releasing.
A retired node is `{next, obj, stamp}`, 24 bytes: its removal stamp. The drain looks up its
payload's first live insert epoch (`ins`, sampled inside the write's `core_lock` hold, or before
it for a batch of more than 4,096 payloads, which is conservative; kept in the live table) per
4096-node chunk and releases the node unless an open pin P has
`ins < P.stamp <= stamp`; immortal payloads go at once (F-170). A closing pin hands its blocked
list back to the retired stack in O(1), and the drain gates it again (F-171).
One drainer at a time (`drain_guard`): a drain that finds it taken sets `drain_again` and tries
once more, and the holder takes another pass while it was set, so a closing pin's hand-back
during another thread's drain is released before both calls return (F-252). A limited drain,
`drain_batch_limit` above 0, takes no extra pass: the hand-back waits for the next call, as its
leftovers do.
The pin list and the blocked lists live under `pin_lock`; the atomic `pins` count only gates
`close()` and `reopen()`.

### Reference Counting

| Rule | Example |
|------|---------|
| Functions return new references | Caller owns result, must DECREF |
| Store object? INCREF first | `Py_INCREF(obj); self->stored = obj;` |
| Remove stored object? DECREF after | `Py_DECREF(self->stored); self->stored = NULL;` |
| Error path? Rollback INCREFs | If INCREF then fail, DECREF before return |
| **TL_EBUSY? Do NOT rollback** | Record is already in engine, don't DECREF |

### Buffer Protocol (PageSpan)

PageSpan provides zero-copy timestamp access via Python's buffer protocol:

```c
// bf_getbuffer: export buffer
view->buf = span->ts;
view->len = span->len * sizeof(int64_t);
view->obj = Py_NewRef((PyObject*)span);
span->exports++;

// bf_releasebuffer: release buffer
span->exports--;
```

**Critical**: Cannot close span while buffers are exported (raise `BufferError`).

### Exception State Preservation

All cleanup paths must preserve exception state across `Py_DECREF` calls.
Use the project macros from `bindings/cpython/include/timelogpy/py_module_state.h`
(they wrap the 3.12+ `PyErr_GetRaisedException` / `PyErr_SetRaisedException` APIs;
the deprecated `PyErr_Fetch`/`PyErr_Restore` pair is not used in binding sources):
```c
TL_PY_PRESERVE_EXC_BEGIN;
// Py_DECREF operations that may run __del__
TL_PY_PRESERVE_EXC_END;
```

### Handle Ownership and on_drop_handle

The `on_drop_handle` callback has a specific, narrow contract:

**When it fires:**
- During compaction when a tombstone physically deletes a record
- During flush when a tombstone removes sealed records
- For both: AFTER successful manifest publish (not speculatively)
- At a seal, for records a tombstone deleted while still in the memtable: the active run's, and those
  an OOO head flush moved into `pending_drops` (F-046). After `writer_mu` is released, on the thread
  that sealed (a write, `tl_wait_backpressure()` or `tl_flush()`)

**On which thread (F-029):** flush and compaction drops on the worker or the caller of `tl_flush()` /
`tl_maint_step()`; seal drops on the thread whose call sealed, before that call returns: a writer's
inside `tl_append*()` / `tl_delete*()`. No lock that readers or writers take is held (a flush keeps
`flush_mu`). Two threads may run it at once, a writer's seal and the worker's flush or compaction, so
it must be thread-safe. The callback must not call timelog APIs and must not block on a lock any thread
may hold around its timelog calls; `tl_on_drop_fn` in `timelog.h` is the contract.

**When it does NOT fire:**
- For tl_close() itself: it reports no record, but it joins a running worker, whose step in progress may
  fire drops until the join ends
- When segments are released
- For records not covered by tombstones

**Implication for bindings:**
- The CPython binding must track inserted PyObject* refs independently
- At Timelog.close(), the binding should DECREF all tracked refs
- The on_drop_handle callback is for tombstone-based physical deletes only

---

## Testing Strategy

### What to Test

1. **Boundary conditions**: `TL_TS_MIN`, `TL_TS_MAX`, empty inputs
2. **Half-open semantics**: Edge cases of `[t1, t2)`
3. **Tombstone correctness**: Coalescing, filtering, edge overlaps
4. **Concurrency**: Multiple readers, reader vs writer, background worker
5. **Error paths**: `ENOMEM` recovery, cleanup on failure
6. **Invariant preservation**: Run validators after every operation (`tl_validate`, compiled into every build)

### Sanitizers (Non-Negotiable)

ASan+UBSan are **automatically enabled** in a top-level `CMAKE_BUILD_TYPE=Debug` build on GCC/Clang.
TSan requires a separate build (incompatible with ASan).

```bash
# ASan + UBSan (default in Debug)
cmake -B build -DCMAKE_BUILD_TYPE=Debug && cmake --build build
ctest --test-dir build --output-on-failure

# ThreadSanitizer (separate build, no ASan). setarch -R (Linux) turns ASLR off:
# on kernels with high mmap entropy TSan aborts with "unexpected memory mapping"
cmake -B build-tsan -DCMAKE_BUILD_TYPE=RelWithDebInfo -DCMAKE_C_FLAGS="-fsanitize=thread -g"
cmake --build build-tsan && setarch -R ctest --test-dir build-tsan --output-on-failure
```

---

## Project Layout

```
core/include/timelog/timelog.h     # PUBLIC API (source of truth for all C types/functions)
core/src/                          # C core engine
  tl_timelog.c                     # Top-level orchestrator
  internal/                        # Alloc, sync, heap, intervals, recvec
  storage/                         # Page, segment, manifest, window
  delta/                           # Memtable, memrun, memview, OOO run, flush (write path)
  query/                           # Snapshot, plan, filter, iterators, merge (read path)
  maint/                           # Compaction, adaptive segmentation
core/tests/                        # C unit tests (test_main.c entry point)
bindings/cpython/src/              # CPython extension (_timelog): py_timelog, py_iter, py_span, py_handle, py_errors
bindings/cpython/tests/            # C-level binding tests (embedded Python)
python/timelog/                    # Pure Python facade (_api.py + __init__.py)
python/tests/                      # Python facade tests (pytest)
lab/                               # Resilience lab (private, on local branches only): oracle-driven concurrency/property harness; lab/ci/ the process tools
demo/                              # Benchmark harnesses: timelog_benchmark.py (methodology), bench_api.py (API micro-benchmark), the native benchmark
demo/ci/                           # CI helper scripts (static phase checks, compat baseline runner, validation matrix, durability harness)
benchmarks/                        # Interleaved A/B runner ab.py and its micro benchmarks micro.py, micro.c (see docs/PERFORMANCE_METHODOLOGY.md)
```

---

## Performance Characteristics

### Complexity

`docs/performance.md` holds the one Complexity table: every data operation, its terms and its conditions (F-052). A change
to what an operation costs changes that table.

### Background Maintenance (Default)

Background maintenance is **enabled by default** (`TL_MAINT_BACKGROUND`). The worker
auto-starts in `tl_open()` and handles flush/compaction asynchronously. This is the
right default for most use cases (streaming writes, typical workloads).

For **bulk ingestion of out-of-order data**, the worker keeps compacting overlapping L0 segments while the load runs.
The merge holds no engine lock: the cost is its CPU, and a writer that fills the sealed queue waits for the worker.

**Override for bulk OOO ingestion**:
```python
Timelog(maintenance="disabled", busy_policy="flush")
```
Such a log stays manual: drive it with `flush()` and `maint_step()`; `start_maintenance()` raises `TimelogError`. To
go back to background maintenance after the load, open with `maintenance="background"`, call `stop_maintenance()`
before the load and `start_maintenance()` after it.

---

## Code Style

### Naming Conventions

| Category | Pattern | Example |
|----------|---------|---------|
| Public C API | `tl_<noun>_<verb>()` | `tl_snapshot_acquire()` |
| Internal C | `tl__<module>_<func>()` | `tl__maint_request_flush()` |
| C Types | `tl_<name>_t` | `tl_segment_t` |
| Constants | `TL_<NAME>` | `TL_OK`, `TL_TS_MIN` |
| Python types | `Py<Name>` | `PyTimelog`, `PyPageSpan` |

### Common Pitfalls

**C Core**:
1. Holding `writer_mu` during build — blocks writers and snapshots
2. A flush's manifest swap and sealed-queue pop outside one `writer_mu` hold —
   snapshots can observe source/output double visibility
3. Off-by-one in binary search — wrong results
4. Signed overflow in timestamp math — UB
5. Using `malloc()` directly — breaks custom allocator
6. L1 selection by record bounds — violates non-overlap (use window bounds)
7. Sealed-queue slot computed by hand — index the ring only through `tl_memtable_sealed_index()` (H-07)
8. Memview capture without `writer_mu` — the sealed queue can change under it (H-09, D24)
9. Changing a window after the grid froze, or starting an epoch outside an L1 gap — violates grid freeze and
   L1 order (C-10)
10. Cross-page ordering not checked — sortedness violation (H-13)
11. Delete debt O(T*W) algorithm — use cursor-based O(T+W) (H-18)
12. PageSpan hook fires before arming — symmetric arm/fire pattern (H-15)
13. Merge iterator ignores error state — must propagate errors (H-16)

**Python Bindings**:
14. Python C-API without an attached thread state on the owning interpreter —
    crash or cross-interpreter corruption; free-threaded builds do not make
    Python C-API calls thread-state-free
15. Missing INCREF on return — leak or UAF
16. Closing span with exported buffer — must raise `BufferError`
17. DECREF before INCREF on borrowed ref — UAF
18. Rollback INCREF on `TL_EBUSY` — wrong (record IS in log)
19. Raising after a commit with `PyErr_Format`: a failed build reports the stored write as
    `MemoryError`; `tl_py_raise_busy` returns it as stored instead (F-263)
20. A change to an exception other code can hold: a failed Future raises one object to every
    caller, CPython one `MemoryError` once 16 are alive; `tl_py_renote`, the one notes core of
    the C stream and the facade's `Timelog._renote`, changes it only when it holds the only
    reference, else a copy only it holds, and a change counts only when it reads back; an
    input's error bound to a name counts as held; an error that is not an `Exception` the copy
    raises takes the same steps; `tl_py_made` gives `TimelogError`, or F-264's fresh
    `MemoryError`, the notes, or none when it cannot take them; when it cannot be built, what that
    call raised takes them when only it holds it, never what the copy raised, and CPython's shared
    `MemoryError` comes as it is in the error's place, so a note can be missing, never another
    call's (F-264, F-265, F-270, F-272, F-273, F-275, F-279, F-287)
21. Passing on an error of code a write calls as the write's own: another write's
    `TimelogBusyError`, alone or in an exception group, or another `extend()`'s note;
    `tl_py_renote` drops such a note on the error itself (F-266), and `tl_py_foreign` tests a
    group's members: it reads each group's own tuple and each member's notes, keeps the recursion
    guard beside its depth and visit bounds, each counting as another call's outcome, and counts a
    member's notes as visits; `tl_py_notes` reads notes only where no code of the error's type
    runs, an exact list in its own `__dict__` under the generic attribute access with no
    `__notes__` in the MRO, and any other error's notes are unknown, not none, as a property can
    answer otherwise near the stack's end: the walk counts that member as another call's, and the
    renote gives that error no note and writes nothing on it, so `TimelogError`, or F-287's
    fallback, takes the call's (F-288, F-294); `tl_py_not_own` runs both, the facade's extend and
    deletes run them through `Timelog._renote`, `_coerce_ts` without a log runs `Timelog._foreign`
    alone, and no caller code runs before the test (F-265, F-266, F-276, F-281, F-282, F-283,
    F-285, F-288, F-294)
22. A C loop that commits chunks with no `PyErr_CheckSignals()`: a Ctrl-C waits for the whole
    input, then raises with no note; extend's stream checks per chunk (F-267)
23. A cleanup that raises after a noted extend() error, such as closing the input that warns
    its skips: its error replaces the note; extend copies the note over (F-269), and runs no
    code that can raise before it does: `type(stream) is GeneratorType`, as an ABC's
    `isinstance()` raises RecursionError near the stack's end (F-286)
24. An import after module init, such as `PyImport_ImportModule` on an error path or an
    `import` inside a facade function: made near the stack's end, it can leave CPython's import
    lock held, and the process hangs at its exit; `copy` is imported at module exec into the
    module state, the facade's modules at its top, and only `to_numpy()` imports numpy (F-289);
    CPython's display of a write's warning imports `linecache` and `tokenize`, so the facade's top
    imports them too (F-292)
25. A list that free-threaded CPython builds with `PyList_New(n > 0)`: 3.13 to 3.15 release it
    before its item pointer is set when the item array fails, and the process crashes; so does a
    list display in the facade, 3.14's `tuple()` or `PySequence_Tuple` of an iterable that is not
    a list or tuple (`PyList_New(16)`), `copy.copy`'s own list, and a `[` in a format of
    `Py_BuildValue`, `PyObject_CallFunction` or `PyObject_CallMethod`, which is `PyList_New(n)` too;
    `check_layer_a_static.py` flags a sized `PyList_New` and such a format. A list the free list gives is
    safe on 3.14 and 3.15 only, and any collection empties the free list. Build lists with
    `tl_py_list_new` and `tl_py_list_put` or `list()`, tuples with `tl_py_sequence_tuple` or
    `tuple()` of a list, and copy an error with `tl_py_copy`, which builds no list on a
    free-threaded build; code the copy runs, the class's own or CPython's, can still crash there (F-295)

---

## Design Documents

| Document | Purpose |
|----------|---------|
| `docs/index.md` | Canonical docs entry point |
| `docs/what-is-timelog.md` | Product definition and scope |
| `docs/python-api.md` | Python-facing API reference |
| `docs/configuration.md` | Runtime configuration and presets |
| `docs/errors-and-retry-semantics.md` | Error contracts and retry rules |
| `docs/operations.md` | Lifecycle and troubleshooting |
| `docs/getting-started.md` | Quick-start guide |
| `docs/performance.md` | Performance characteristics |
| `docs/PERFORMANCE_METHODOLOGY.md` | Benchmark methodology |
| `docs/testing-and-ci.md` | Test strategy and CI configuration |
| `docs/pypi-release.md` | Release and publishing process |
| `docs/glossary.md` | Terminology reference |
| `docs/internals/hld.md` | Architecture overview |
| `docs/internals/components/write-path.md` | Memtable/flush write mechanics |
| `docs/internals/components/read-path.md` | Snapshot and query mechanics |
| `docs/internals/components/storage-and-manifest.md` | Storage layout and publication |
| `docs/internals/components/compaction-and-maintenance.md` | Maintenance and compaction |
| `docs/internals/components/adaptive-segmentation.md` | Adaptive window behavior |
| `docs/internals/components/python-binding-architecture.md` | CPython binding design |
| `docs/internals/components/tombstone-watermark-model.md` | Tombstone sequencing model |
| `docs/timelog_lld_gil_free_subinterpreters.md` | GIL-free / subinterpreters LLD (Layer A + Layer B) |
| `docs/CI_TESTS.md` | CI test matrix and execution |
| `docs/BENCHMARK_REPORT.md` | Benchmark results and analysis |
| `docs/BENCHMARK_1GB_7PCT_OOO_UNIX.md` | Large-scale benchmark report (1 GB, 7% OOO) |

---

## Engineering Review Status (June 2026)

All critical and high-priority issues of the June 2026 review were resolved:

| Category | Issues | Status |
|----------|--------|--------|
| **Critical (C-01 to C-14)** | 14 issues | ✅ All resolved |
| **High (H-01 to H-21)** | 21 issues | ✅ All resolved |

**Key improvements:**
- **Option B OOO Mini-LSM**: an O(1) insert for out-of-order records, sorted per head chunk
- **Ring buffer sealed queue**: `tl_memtable_sealed_index()` wraps without overflow (H-07)
- **Memview capture under writer_mu**: the sealed queue cannot change during a capture (H-09; the
  two-phase retry was deleted as dead code, D24)
- **Window grid freeze**: Prevents L1 partitioning violation (C-10)
- **Release-mode L1 validation**: Catches corruption early (H-12, H-14)
- **O(T+W) delete debt sweep**: Linear cursor-based algorithm (H-18)
- **Rebasing publish protocol**: the compaction publish holds `flush_mu` from build to swap and
  rebases over a flush instead of throwing the merge away (H-17, F-044)

**GIL-free milestone (merged June 2026, PR #20):**
- **Layer A (interpreter isolation)**: Multi-phase module init, per-module state,
  heap types, no process-global Python objects; `Py_MOD_PER_INTERPRETER_GIL_SUPPORTED`
  on 3.12+
- **Layer B (free-threaded safety)**: `Py_mod_gil = Py_MOD_GIL_NOT_USED` on 3.13+;
  explicit synchronization (atomics, `core_lock`, `live_lock`, per-object critical
  sections) replaces interpreter-lock serialization
- New test surfaces: `test_subinterpreters.py`, `test_free_threading.py`,
  `test_freethreaded_stress.py`; static phase checker `demo/ci/check_layer_a_static.py`

**v1.3 additions (June 2026):**
- **`bulk_append(timestamps, objects)`**: typed-buffer C ingest fast path on the binding
  (native-endian int64 buffer + parallel sequence; single all-or-nothing `tl_append_batch`;
  see `docs/python-api.md` and `docs/benchmarks/bulk_append.md`)
- **Shared-memview wrapper leak fixed** (`core/src/delta/tl_memview.c`): the wrapper struct
  leaked 152 bytes per shared memview since the snapshot cache landed; CI's pure-C sanitizer
  leg now runs LeakSanitizer (`.lsan-suppressions` covers two by-design misuse tests)

Test counts: `ctest` and `pytest --collect-only` are the source of truth.

---

## Build & Test Commands

### Linux (Primary Development Platform)

```bash
# Configure + build (Debug with ASan/UBSan linked automatically)
cmake -B build -DCMAKE_BUILD_TYPE=Debug -DTIMELOG_BUILD_PYTHON=ON -DTIMELOG_BUILD_PY_TESTS=ON
cmake --build build -j$(nproc)

# Run all C tests (core + binding)
ctest --test-dir build --output-on-failure

# Run a single C test suite by name
ctest --test-dir build -R timelog_tests --output-on-failure   # core only
ctest --test-dir build -R py_handle_tests --output-on-failure # single binding suite

# Run test exe directly for verbose output
./build/test_timelog 2>&1 | tail -30

# Python facade tests (requires staged _timelog.so)
PYTHONPATH=python python3 -m pytest python/tests/ -v

# Run a single Python test file
PYTHONPATH=python python3 -m pytest python/tests/test_facade.py -v

# Dev install via scikit-build-core (alternative to PYTHONPATH)
pip install -e .

# Release build (no sanitizers)
cmake -B build-rel -DCMAKE_BUILD_TYPE=Release
cmake --build build-rel -j$(nproc)

# Sanitizers (explicit, separate build)
cmake -B build-asan -DCMAKE_BUILD_TYPE=Debug   # ASan+UBSan (default in Debug)
cmake -B build-tsan -DCMAKE_C_FLAGS="-fsanitize=thread -g"  # TSan (separate; run it under setarch -R)
```

### Windows

```bash
# Configure (Visual Studio generator)
cmake -B build -G "Visual Studio 17 2022" -A x64

# Build + test (MUST pass -C Debug on Windows)
cmake --build build --config Debug
ctest --test-dir build -C Debug --output-on-failure

# Python — use the py launcher with explicit version
py -V:3.13 -m pytest python/tests/ -v
```

### Pytest Markers

```bash
# Skip slow/special tests
python3 -m pytest python/tests/ -v -m "not stress"
python3 -m pytest python/tests/ -v -m "not subinterpreters and not freethreading"
```

Markers defined: `subinterpreters`, `freethreading`, `stress`, `timing`, `timeout` (`pyproject.toml`).

### Free-Threaded (3.14t) and Subinterpreter Testing

```bash
# Free-threaded leg (requires a 3.14t interpreter, e.g. via pyenv)
PYTHONPATH=python python3.14t -m pytest python/tests/test_free_threading.py -v

# Compatibility-baseline legs (same harness CI uses; legs: subinterpreters, freethreading, stress)
PYTHONPATH=python python3.14t demo/ci/run_compat_baseline.py --legs subinterpreters,freethreading \
  --summary-json demo/benchmark_runs/compat.local.json --summary-md demo/benchmark_runs/compat.local.md

# Static phase checks (run in tests-pr.yml / docs-check.yml)
python3 demo/ci/check_layer_a_static.py      # Layer A interpreter-isolation contract
python3 demo/ci/check_docs_consistency.py    # docs/code consistency
```

### Resilience Lab (differential + property suite)

`lab/` is a private oracle-driven concurrency/property harness (126 scenarios, run on
3.13 / 3.14t / TSan). The maintainer's local branches track it as droppable commits; no
pushed branch holds it and no CI workflow runs or names it. `lab/ci/` holds the process
tools, private too: the mutation ratchet `mutants.py`, the revert gate `revert_check.py` with
its two maps, the push tools, and the tools' tests `test_process_tools.py`. `lab/ci/strip_lab.py TIP
NEW_BRANCH` makes the branch to push, lab/ filtered out of every commit; it pushes nothing,
and `lab/ci/pre-push` refuses a push that reaches lab/. When present: `lab/run_lab.py` is the entry point,
`lab/harness.py` + `lab/oracle.py` + `lab/generators.py` the machinery,
`lab/CONCURRENCY_CONTRACT.md` the contract under test. A scenario added or removed changes
`LAB_ALL` in `demo/ci/validate_matrix.py`. `.git/info/exclude` lists `lab/`, so a new file
there needs `git add -f`. In manual mode `Differential.compact()` drains `maint_step()`:
`Timelog.compact()` alone only arms a request.

### Validation Matrix

```bash
python3 demo/ci/validate_matrix.py --root DIR --tier quick         # c-asan, py-313, py-314t, static, durability
python3 demo/ci/validate_matrix.py --root DIR --tier full          # every leg
python3 demo/ci/validate_matrix.py --root DIR --legs lab-313,lab-314t
```

Interpreters come from `TL_PY_<KEY>` (`312 313 314 314T DBG DBGFT TSANFT`; the rigor tier's
durability campaign also needs `315`). A leg whose
prerequisite is missing is SKIP with its reason, and any tier then exits 3. A checkout
without `lab/` skips `lab-313`, `lab-314t` and `mutation`, and `ft-tsan-full` notes it. See
`docs/testing-and-ci.md`. A `demo/ci/durability.py` shape that opens logs of its own checks them before it closes
them, and no local list or held error's traceback may then keep a payload alive: the G1 refcount check counts it.
`caller()` clears a held error's traceback with `object.__setattr__`: an error that refuses a note can refuse that
write too (F-272). A finding's ratchet rows join the durability suite's list in `lab/ci/mutants.py` once a shape
draws it, and a row no program can fail stays out with its reason.
A check compares every count and length a read reports, not only its rows: `len()` of an iterator, a span's
length, `view()` (dur-j-1, dur-j-3); under faults each read surface is armed on its own (dur-j-2). A reach
counter counts an outcome, not a draw (dur-j-9). Every run checks each floor at its rate times the programs; a
run under 100 programs skips a floor only on the builds `SLICE_SKIP` names for it, where an unmutated slice
missed it (dur-j-6, dur-n-12). Each parameter class of a documented surface is drawn where its neighbours are and
compared with the ledger: sizes past an internal bound such as `next_batch(5000)`, open ends and ends inside the
data, strided, read-only and refused buffers (dur-l-3 to dur-l-6). Each fault mode meets each surface: armed
faults, a signal's Ctrl-C, a Ctrl-C from code the call runs, a hostile `__del__`, every busy policy, threads on
3.14t, subinterpreters, a closed log and the stack's end. A class or mode not drawn has a reason a code line or a
run shows (dur-n-10). A program draws the same alone or in a batch child: its
payload ids start from its seed and earlier garbage is collected first (dur-l-2). A batch fails when a program
never finished (dur-l-11). A nested `armed()` restores the outer call's state, and harness code that a call under
test runs goes through `armed(..., on=False)` (dur-l-1, dur-l-13).

### CMake Options

| Option | Default | Purpose |
|--------|---------|---------|
| `TIMELOG_BUILD_PYTHON` | ON | Build CPython extension |
| `TIMELOG_BUILD_PY_TESTS` | ON | Build C-level binding tests |
| `TIMELOG_BUILD_CORE_TESTS` | ON | Build core C test executable |
| `TIMELOG_STRICT_WARNINGS` | ON | `-Werror` / `/WX` |
| `TIMELOG_STAGE_PYTHON_MODULE` | ON | Copy `_timelog.so` into `python/timelog/` |
| `TIMELOG_BUILD_DEMOS` | OFF | Build the native benchmark (a checkout only: `demo/` is not in the sdist) |
| `TIMELOG_BUILD_SHARED` | OFF | Build the C library as a shared library |
| `TIMELOG_SANITIZER` | `address-undefined` at top level (MinGW and embedded: `none`) | Sanitizer set of a non-MSVC Debug build: `address-undefined`, `thread` or `none` |
| `TIMELOG_NATIVE_OPT` | OFF | `-march=native` for benchmarks |

### CI Workflows

The project has extensive CI in `.github/workflows/` (15 workflows). Key workflows:
- `tests-pr.yml` — C core + binding + Python + demo tests on PRs and pushes to main: Linux, Windows and macOS
  × 3.12-3.15, Linux 3.14t, native Linux arm64 × 3.13 and 3.14t (F-237); `py-debug` (facade suite on a Py_DEBUG 3.14), `core-debug-windows` (MSVC Debug
  core groups), `typing`; the release can call it (`workflow_call`); includes Layer A static check
- `sanitizers.yml` — ASan/UBSan/TSan matrix (includes a 3.14t free-threaded TSan leg); `workflow_call` too
- `compatibility-baseline-pr.yml` / `compatibility-baseline-main.yml` — subinterpreters/freethreading/stress legs;
  the freethreading leg builds the test seams (`-DTL_PY_MODULE_TEST_HOOKS`) and runs the seam tests
- `packaging-pr.yml` — sdist contents check (`validate_matrix.py sdist-check`), sdist install + suite (cp313),
  wheel build + install + suite (cp313, cp314t x86_64; cp314t aarch64 on the native arm runner `ubuntu-24.04-arm`)
- `correctness-e2e-pr.yml` / `correctness-e2e-main.yml` — Full E2E correctness
- `benchmark-methodology-pr.yml` / `benchmark-methodology-main.yml` — Benchmark methodology runs
- `coverage.yml` — Python facade coverage, and the `native` job: gcov and gcovr over the core groups, binding tests and
  pytest, with a line ratchet (`--fail-under-line`) that only rises; both upload to Codecov
- `codeql.yml` / `dependency-review.yml` — Security analysis
- `docs-check.yml` — Docs consistency (`demo/ci/check_docs_consistency.py`) and a pinned actionlint
- `release-pypi.yml` / `release-testpypi.yml` — PyPI publishing: a `v*` tag publishes only from a commit of
  `main`, after the called tests-pr and sanitizers, the sdist install + suite and the wheel builds pass, and once
  the `pypi` environment's reviewer approves; the TestPyPI dry run, from any branch, has the same gates but the tag
  checks. Required checks and the two rulesets on `main`: `docs/CI_TESTS.md`

Workflow rules (`docs/CI_TESTS.md`, Workflow Rules; WorkflowTests in `demo/tests/test_ci_harnesses.py` check them):
every `uses:` names a commit SHA and its `# vX.Y.Z`, and `.github/dependabot.yml` proposes weekly updates; the
release tools are pinned in `.github/release-requirements.txt` and the build backend in
`.github/build-requirements.txt`; every token reads only (CodeQL's analysis, Coverage and the publish jobs ask for
their writes at job level); every job has `timeout-minutes`; no workflow has a `schedule:`; a Linux wheel builds on
a runner of its own arch, never under QEMU (F-368). A pytest test still
running after 120 s ends the whole run with every thread's stacks. A hang that holds its thread state attached ends
only at the job limit. A binding ctest fails after 300 s.

### When In Doubt

1. Read the relevant design doc (see Design Documents)
2. Check invariants after every operation
3. Run sanitizers
4. Prefer immutability
5. Test boundary conditions
6. Remember: **NO DISK I/O** — everything is in memory
