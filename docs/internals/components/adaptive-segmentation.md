# Internals: Adaptive Segmentation

Sources:
- `core/src/maint/tl_adaptive.*` (the picker)
- `core/src/maint/tl_compaction.c` (`tl_compact_one()`: the estimate, the switch, the cut, the commit)
- `core/src/storage/tl_window.*` (the grid of epochs)

## Purpose

With `target_records` (R) set, adaptive segmentation sizes the L1 window from the stored timestamps, so a window
holds about R records whatever the time unit.

## Inputs

- `target_records`
- the clamp, `min_window` and `max_window`, and the snap, `window_quantum`
- `alpha`, `hysteresis_pct`, `warmup_flushes`, `stale_flushes`, `failure_backoff_threshold` and
  `failure_backoff_pct` are validated and ignored. The flush density feed (`tl_adaptive_update_density`) still runs
  but sets no window.

## Behavior

`Implementation note`
- **The picker**, `tl_adaptive_window()`: every stride-th timestamp of the L0 segments, at most 65,536, sorted; the
  lower median of the fill times `ts[i + r] - ts[i]`, r samples standing for R records, scaled to R. In ticks, so the
  unit never enters. Fill times subtract as uint64; the scale runs in double, saturates at `TL_TS_MAX` past int64
  (F-222) and gives one tick below one. Then clamp, snap (half up, at least one quantum), clamp. A far record moves
  one fill time, so it never becomes the window (F-221, F-205). The sample buffer comes from the log's allocator;
  without it the step returns `TL_ENOMEM` before any commit, cut or merge, and the next step estimates again.
- **The cadence**: the warm-up is W = min(16R, max(2^20, R)) records in L0 and L1. An estimate runs at the first
  compaction, when the stored records have doubled since the last estimate (`window_basis`), and once when they
  first reach W. That last estimate sets `window_grid_frozen`: no estimate and no new epoch after it (C-10).
- **The epochs**: the grid (`tl_grid_t`) holds up to `TL_GRID_MAX` (48) epochs of `{start, size}`. Epoch 0 starts
  at `TL_TS_MIN` and aligns at the grid's origin, every other epoch at its own start, and a window ends at the next
  epoch's start. While L1 is empty, an estimate replaces the grid with one epoch of its window, aligned at
  `window_origin`.
- **The switch**: with L1, the estimate is compared with the window of the epoch that holds head, the sample's
  median timestamp, so a few far records in L0 cannot place the epoch. More than 2x apart, it switches: lo is the
  last L1 segment that starts at or below head, hi the next. The new epoch covers [b, c): b past lo's last record
  (`TL_TS_MIN` without lo, and no switch when lo holds `TL_TS_MAX`), c at hi's window, where the old grid resumes
  (`tl_grid_split`), open-ended without hi; a new epoch 0 aligns at c. No gap (b at or past c), or a grid past 48
  epochs: no switch; the estimate still commits its basis and its freeze.
- **The cut**: when lo's window reaches past b, `tl_compact_cut_init()` re-declares lo with the window [lo's start,
  b): a new segment over lo's pages in order, with lo's generation (the tie order of range reads) and lo's
  `applied_seq` (so a newer delete still in L0 applies to its records). No record is copied, and snapshots that pin
  lo read it as before. It publishes alone through `tl_compact_publish()`: it rebases over a flush, and takes the
  F-214 hand-off, as any compaction.
- **The watermark check**: `tl_validate()` checks every L0 delete against the L1 segments it overlaps. A delete at
  or below a segment's `applied_seq` was applied when the segment was built, so it must cover none of its records;
  a cut that took a newer watermark fails it.
- **The commit**: the window, the grid, the basis and the freeze commit together under `maint_mu`, right after the
  estimate, or after its cut's publish. A cut that fails to publish commits nothing. Only the one compactor changes
  L1, so an estimate stays valid whatever its compaction then does. The compaction merges on the new grid: L0
  records at or past b land in the new epoch's windows, late records below b keep their epoch's.
- **The freeze and its L0**: the freezing estimate reads L0 alone, as every estimate once L1 exists, so that L0
  sizes the windows of every later record: a burst or a lull there sets them for good.
- **The state and its lock**: `effective_window_size` (the window of the first estimate or of the newest switch,
  reported as `tl_stats_t.adaptive_window`), `window_basis`, `window_grid_frozen` and `grid` live in `tl_timelog_t`
  under `maint_mu`; the compactor is their only writer. The picker runs off every lock on a manifest pinned under a
  brief `writer_mu`. Trigger checks and `tl_test_grid` copy the grid under `maint_mu`; no read, flush or validator
  reads it, since every segment carries its own window.

## Without adaptive sizing: the default window (F-104, D31)

`Implementation note`
- With `window_size = 0` and adaptive sizing off, `tl_compact_one()` computes a candidate next to the adaptive one
  (`tl__sparse_window`) until the grid freezes: the default (1 hour in `time_unit`) doubled while the L0 records
  touch more windows of the candidate size than they fill pages (`tl_page_builder_compute_capacity(target_page_bytes)`
  records each), at most 24x the default (`TL_SPARSE_WINDOW_CAP`).
- Evidence: the windows the records touch, counted by `tl__l0_windows` (from each counted window, the next record
  past it on any L0 segment: one binary search per segment and window, distinct across overlapping segments, and
  the count stops past what the loop needs). Never the span from the oldest record to the newest, where one far
  record made dense data take the cap (F-205), and never tombstones. A far record still counts one window at every
  size, so a first compaction of a page or more with at least as many far records as full pages takes the cap
  (CP5-V-6, CP6d's to fix).
- Below a page of L0 records: the cap when every record, two at least, sits alone in its default window, the case
  that made one L1 segment per record (D31, CP5-B-2); otherwise the default.
- The candidate commits only with the grid freeze, after a successful publish that built L1 segments; a compaction
  that built none leaves the default for the next one to decide. `tl_stats()` reports the effective window
  (`adaptive_window`) in every mode.
- Cost (D6, D31): the window stays wide for good. Dense data after a sparse backfill shares windows up to 24x wider:
  an in-order stream copies about what it copies with a one-hour window (compaction keeps pages, F-103, F-206), a
  late record rewrites its window from its page on and a delete over the window's records rewrites it whole, up to
  24 times a one-hour window. Daily and slower series keep one segment per record under the
  cap (CP5-B-13); they need an explicit `window_size`. Delete debt is a window's deleted share, so a bounded
  `delete_range` counts less in a wider window (CP5-B-11). An explicit `window_size` or adaptive sizing skips all
  of this.

`Out of scope`
- Adaptive behavior is an implementation strategy; API contract remains timestamp/range semantics.
