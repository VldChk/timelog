# Internals: Compaction and Maintenance

Sources:
- `core/src/maint/tl_compaction.*`
- `core/src/tl_timelog.c`

## Maintenance Control Plane

- Background mode: worker loop executes flush/compaction work.
- Manual mode: caller executes incremental maintenance steps.

`Contract`
- In background mode, worker auto-starts at open.

## Compaction Goals

1. Bound read amplification.
2. Maintain L1 non-overlap.
3. Reclaim tombstoned data physically.

## Tuning: `max_delta_segments` (the tiering↔leveling dial)

`tl_compact_needed()` requests compaction when the L0 segment count reaches `max_delta_segments`, when the L0
segments hold `TL_COMPACT_TOMBSTONE_TRIGGER` (4,096, a compile-time constant) tombstone intervals (F-102), or when
delete-debt reaches `delete_debt_threshold`; an explicit `tl_compact()` requests compaction regardless of all three.
The background worker or manual `tl_maint_step()` call performs the merge.
`max_delta_segments` (default 8) is the tiering↔leveling dial: lower
collapses the overlapping L0 tier into leveled L1 eagerly (low read fan-in, high write-amp + compaction
CPU); higher lets L0 accumulate (cheap writes, higher read fan-in). It controls the *eagerness of L0
collapse only* — the L0→L1 merge and L1 non-overlap discipline are invariant.

`Implementation note`
- The per-compaction drain is bounded independently by `max_compaction_inputs` / `max_compaction_windows`
  (`tl__compact_select_greedy`), so a high trigger with a low `max_inputs` produces more frequent, smaller
  compactions than the trigger count alone suggests.
- In-memory write-amp is CPU + a transient RAM rise of the pages a compaction writes (only partly bounded by
  `max_compaction_windows`) + per-handle re-traversal in the CPython binding — cheaper than disk, not free.

See [Configuration → Tuning `max_delta_segments`](../../configuration.md) for the measured trade-off curve
and tuning guidance.

## Page Sharing (F-103, D7)

`Implementation note`
- Pages are immutable and refcounted, so the L1 segment a compaction builds for a window can hold pages of the
  segment it replaces: `tl_segment_build_l1_pages()` takes one reference per page of its list. Each L1 input keeps
  its full pages before the first page whose last record is at or after the window's smallest L0 input record
  (`tl__keep_pages()`); the merge reads the input from its first page not kept (`tl_segment_iter_init_pages()`),
  and the window's segment is the kept pages followed by the pages the merge built (`tl__flush_window()`).
- An input keeps no page when a tombstone of the merge's filter set newer than it overlaps its records (D19): its
  window is rewritten, so the delete applies to every record.
- An input that keeps every page while its window gets no surviving record (its new records were deleted) stays
  in the manifest as it is: the merge drops it from its inputs.
- The merge cuts its output into pages as records arrive and buffers at most one page (F-108 b), so the memory a
  compaction adds is the pages it writes.
- Sharing matches an L1 input to its window's output by `window_start`, so it relies on every L1 window being a
  window of the merge's grid (C-10): the frozen grid, or during an adaptive warm-up the grid of the last switch,
  whose cut keeps it so (see Grid Freeze). A merge on another grid must not share.

## Publish and Rebase

`Contract`
- One compaction runs at a time: the background worker, or a `tl_maint_step()` caller in manual mode (not
  thread-safe by contract). A flush is the only other publisher of the manifest.
- Publish holds `flush_mu` from its manifest build to the swap: it builds the new manifest without `writer_mu`, then
  takes `writer_mu` only to compare the manifest pointer and swap it.
- A flush that arrives meanwhile waits for the publish: for its manifest build, a second build if the publish
  rebases, and the swap; a build copies the segment lists, O(L0 + L1) pointers plus the sort of the L1 segments it
  adds. In turn a compaction publish waits for the memrun a flush is publishing, and no longer (F-214): a `tl_flush()`
  that holds `flush_mu` and finds a compaction publish waiting for it lets that publish go first, before its next
  memrun (a `tl_flush()` drain publishes one per sealed memrun). So at most one flush publishes between a publish's
  request for `flush_mu` and its swap, however tight a `tl_flush()` loop runs. `flush_mu` itself is not fair:
  without the hand-off, a flusher took it again before the woken publish ran, and next to a tight loop a publish
  waited for thousands of flushes on a loaded machine while L0 grew by one segment each.
- If a flush published while the compaction merged, the merge stays valid: the flush added only L0 segments newer
  than every input, and the merge already applied their tombstones up to its snapshot's `op_seq`. Publish rebases:
  it rebuilds on the live manifest, which no flush can overtake under `flush_mu`, and swaps that (F-044). A merge is
  never thrown away. 1.4.0 threw it away on any such flush, so a stream of application flushes
  (`busy_policy="flush"`, `for_streaming()`) could keep compaction from ever landing.
- The rebuilt manifest must still hold every input (the builder's removal check); otherwise publish fails with
  `TL_EINVAL`, which only a second, out-of-contract compactor can cause.
- A compaction adds no L0 segment: an L0 segment's bounds span its tombstones, so the merged windows cover every
  input tombstone (F-041).

`Implementation note`
- `tl_compact_one()` merges once and publishes once. Each rebase, about one per compaction that a flush overlapped,
  adds 1 to `compaction_publish_ebusy` and 1 to `compaction_retries`. Their difference counted the steps that gave
  up after 3 lost publishes (1.4.0 threw a merge away at each lost publish); it stays 0. Only the test failpoint
  `tl_test_force_ebusy_count` makes a publish return `TL_EBUSY`.
- The hand-off (F-214) blocks, it does not spin: the publish raises `publish_waiting` right before it locks
  `flush_mu`, and lowers it and broadcasts `publish_done` under `flush_mu` after the swap (or a failed build).
  `tl_flush()`, before each memrun, calls `flush_let_publish_first()` holding `flush_mu`: it waits on `publish_done`
  while the count is nonzero, which gives `flush_mu` up, so it reads the memrun to flush after it. `tl__flush_one()`
  does not wait: the worker publishes on its own thread, and the contract serializes `tl_maint_step()` with the other
  maintenance calls. The lock order does not change: the waiting publish needs only `flush_mu`.

## Grid Freeze

`Implementation note`
- A log with an explicit `window_size` and `target_records` 0 keeps one epoch of `window_size` for good. Every other
  log picks its window during a warm-up (min(16 x target, max(2^20, target)) stored records, target 0 meaning
  65,536), and the first estimate at or past its end that finds a window freezes the grid
  (`window_grid_frozen`), to preserve partition invariants (C-10); page sharing relies on them too (see Page
  Sharing).
- Before the freeze, while L1 is empty, an estimate replaces the grid. With L1, an estimate more than 2x off can
  start an epoch past the last L1 segment that starts at or below the median L0 record, up to the next segment's
  window, and cuts that segment's window to end where the epoch starts, re-declaring the segment over the same
  pages, with its generation and watermark. Changing a window after the freeze, or outside such a gap, would
  violate C-10.
- A switch that cuts publishes twice, the cut and then the compaction, both through `tl_compact_publish()`: the same
  rebase over a flush and the same hand-off (F-214). See `adaptive-segmentation.md`.
