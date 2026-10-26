# Internals: Adaptive Segmentation

Sources:
- `core/src/maint/tl_adaptive.*`
- `core/src/maint/tl_compaction.c`

## Purpose

Adaptive segmentation tunes effective window size to keep segment density near a target under varying data distributions.

## Inputs

- `target_records`
- window bounds (`min_window`, `max_window`)
- hysteresis and quantum snapping
- EWMA smoothing (`alpha`)
- warmup/staleness/backoff controls

## Behavior

`Implementation note`
- Candidate window is computed from density estimates and constrained by guardrails.
- Resizing is disabled when grid is frozen.
- Success/failure feedback updates adaptive state.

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
- Cost (D6, D31): the window stays wide for good. Dense data after a sparse backfill shares windows up to 24x wider;
  each compaction of an in-order stream rewrites its current window (F-206; 11x to 13x the copy work of a one-hour
  window, counted at 20 and 100 records per second), and a delete or late record in a window rewrites it whole,
  until CP6b's page sharing (D7) covers that shape. Daily and slower series keep one segment per record under the
  cap (CP5-B-13); they need an explicit `window_size`. Delete debt is a window's deleted share, so a bounded
  `delete_range` counts less in a wider window (CP5-B-11). An explicit `window_size` or adaptive sizing skips all
  of this.

`Out of scope`
- Adaptive behavior is an implementation strategy; API contract remains timestamp/range semantics.
