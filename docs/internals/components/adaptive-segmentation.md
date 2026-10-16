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

## Without adaptive sizing: the default window (F-104)

`Implementation note`
- With `window_size = 0` and adaptive sizing off, `tl_compact_one()` computes a candidate next to the adaptive one
  (`tl__sparse_window`) until the grid freezes: the default (1 hour in `time_unit`) doubled while the L0 records
  average less than one page (`tl_page_builder_compute_capacity(target_page_bytes)` records) per window, at most
  24x the default (`TL_SPARSE_WINDOW_CAP`).
- Evidence: at least one page of L0 records; record bounds only (`record_min_ts` / `record_max_ts`), never the
  tombstone-widened segment bounds. The test is `span / w >= n / cap` (the records touch at most `span / w + 1`
  windows), which cannot overflow.
- The candidate commits only with the grid freeze, after a successful publish that built L1 segments; a compaction
  that built none leaves the default for the next one to decide.
- Cost (D6): the window stays wide for good, so dense data after a sparse backfill shares windows up to 24x wider,
  and a delete or late record in one rewrites it whole. An explicit `window_size` or adaptive sizing skips this.

`Out of scope`
- Adaptive behavior is an implementation strategy; API contract remains timestamp/range semantics.
