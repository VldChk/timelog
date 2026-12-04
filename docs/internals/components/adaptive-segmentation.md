# Internals: Adaptive Segmentation

Sources:
- `core/src/maint/tl_adaptive.*` (the picker)
- `core/src/maint/tl_compaction.c` (`tl_compact_one()`: the estimate, the switch, the cut, the commit)
- `core/src/storage/tl_window.*` (the grid of epochs)

## Purpose

Adaptive segmentation sizes the L1 window from the stored timestamps, so a window holds about R records whatever
the time unit: R is `target_records`, or 65,536 when it is 0. Every log picks but one with an explicit
`window_size` and `target_records` 0, which keeps one epoch of `window_size` for good (`tl_compact_one()`'s
`pick`).

## Inputs

- `target_records`, 0 meaning 65,536
- the clamp, `min_window` and `max_window`, and the snap, `window_quantum`, validated for every config
- `alpha`, `hysteresis_pct`, `warmup_flushes`, `stale_flushes`, `failure_backoff_threshold` and
  `failure_backoff_pct` are parsed and ignored since 1.5; the facade warns for each (F-213). The binding checks
  each one's range for every config; the engine checks `alpha` and `hysteresis_pct` only with `target_records` > 0. No state feeds on flushes: the EWMA and its stats fields, which read 0, went with them.

## Behavior

`Implementation note`
- **The picker**, `tl_adaptive_window()`: every stride-th timestamp of the L0 segments, at most 65,536, sorted; the
  lower median of the fill times `ts[i + r] - ts[i]`, r samples standing for R records, scaled to R. In ticks, so the
  unit never enters. Fill times subtract as uint64; the scale runs in double, saturates at `TL_TS_MAX` past int64
  (F-222) and gives one tick below one. A median of 0, most sampled records sharing their timestamp, is no estimate
  (F-235): nothing commits, the grid stays, and the next compaction estimates again. Then clamp, snap (half up, at
  least one quantum), clamp. A far record moves one fill time, so it never becomes the window when two or more fill
  times are sampled; with two records the one fill time is theirs (F-221, F-205). The sample buffer comes from the
  log's allocator; without it the step returns `TL_ENOMEM` before any commit, cut or merge, and the next step
  estimates again.
- **The cadence**: the warm-up is W = min(16R, max(2^20, R)) records in L0 and L1. An estimate runs at the first
  compaction, when the stored records have doubled since the last estimate (`window_basis`), and once when they
  first reach W. The first estimate at or past W that finds a window sets `window_grid_frozen`: no estimate
  and no new epoch after it (C-10).
- **The epochs**: the grid (`tl_grid_t`) holds up to `TL_GRID_MAX` (48) epochs of `{start, size}`. Epoch 0 starts
  at `TL_TS_MIN` and aligns at the grid's origin, every other epoch at its own start, and a window ends at the next
  epoch's start. While L1 is empty, an estimate replaces the grid with one epoch of its window, aligned at
  `window_origin`.
- **The switch**: with L1, the estimate is compared with the window of the epoch that holds head, the sample's
  median timestamp, so a few far records in L0 cannot place the epoch once three or more records are sampled;
  with two, head is the upper one. More than 2x apart, it switches: lo is the last L1 segment that starts at or
  below head, hi the next. The new epoch covers [b, c): b past lo's last record (`TL_TS_MIN` without lo, and no
  switch when lo reaches `TL_TS_MAX - 1`, the largest record timestamp: D5 stores nothing past it), c at hi's
  window, where the old grid resumes (`tl_grid_split`), open-ended without hi; a new epoch 0 aligns at c. No gap
  (b at or past c), or a grid past 48 epochs: no switch; the estimate still commits its basis and its freeze.
- **The cut**: when lo's window reaches past b, `tl_compact_cut_init()` re-declares lo with the window [lo's start,
  b): a new segment over lo's pages in order, with lo's generation (the tie order of range reads) and lo's
  `applied_seq` (so a newer delete still in L0 applies to its records). No record is copied, and snapshots that pin
  lo read it as before. It publishes alone through `tl_compact_publish()`: it rebases over a flush, and takes the
  F-214 hand-off, as any compaction.
- **The watermark check**: `tl_validate()` checks every L0 delete against the L1 segments it overlaps. A delete at
  or below a segment's `applied_seq` was applied when the segment was built, so it must cover none of its records;
  a cut that took a newer watermark fails it. A correct log never fails it. Take an L1 segment built from snapshot
  seq s and an L0 delete T at or below s: T was in that snapshot, in the memview or in L0, and the merge's filter set
  read both (`tl_snapshot_collect_tombstones()`), so the merge dropped every input record written before T. A record
  written after T sits in T's memrun or a later one, and T outlives a merge only from a memrun not yet flushed or an
  L0 segment not selected; selection takes an L0 prefix, so no later record under T was an input. A compaction
  leaves no residual of T (F-041), and page sharing keeps no page under a delete newer than the input
  (D19), so the argument holds for kept pages too. The check costs one pass over the L0 deletes, a binary search in
  L1 for each, and one seek per overlapping segment whose watermark is not below the delete. The generation has no
  validator: reads use it only to order ties, and the switch tests' range reads compare a tie record for record.
- **The commit**: the window, the grid, the basis and the freeze commit together under `maint_mu`, right after the
  estimate, or after its cut's publish. A cut that fails to publish commits nothing. Only the one compactor changes
  L1, so an estimate stays valid whatever its compaction then does. The compaction merges on the new grid: L0
  records at or past b land in the new epoch's windows, late records below b keep their epoch's.
- **The freeze and its L0**: the freezing estimate reads L0 alone, as every estimate once L1 exists, so that L0
  sizes the windows of every later record: a burst or a lull there sets them for good. Windows that follow the load
  after the warm-up come in a later release; `docs/configuration.md` ("The default window") counts the shapes that
  need them, each with its lever.
- **The bounds, by count**: at most one switch per estimate, and a warm-up runs at most log2(W) + 2 estimates, 22
  at the default target and 66 at any. A switch adds at most 2 epochs, so a grid reaches at most 45 epochs at the
  default target and 133 at any; `TL_GRID_MAX` is 48, so only a target above 2^20 can fill it, and then a switch
  that would pass it is skipped while its estimate still commits. A switch copies no record: a cut holds one array
  of page pointers, 8 bytes per page of the cut segment, and publishes once more than the compaction (two manifest
  swaps). The grid is 784 bytes per log, copied once per compaction and once per trigger check.
- **The state and its lock**: `effective_window_size` (the window of the first estimate or of the newest switch,
  reported as `tl_stats_t.adaptive_window`), `window_basis`, `window_grid_frozen` and `grid` live in `tl_timelog_t`
  under `maint_mu`; the compactor is their only writer. The picker runs off every lock on a manifest pinned under a
  brief `writer_mu`. Trigger checks and `tl_test_grid` copy the grid under `maint_mu`; no read, flush or validator
  reads it, since every segment carries its own window.

`Out of scope`
- Adaptive behavior is an implementation strategy; API contract remains timestamp/range semantics.
