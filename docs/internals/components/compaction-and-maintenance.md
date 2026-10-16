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
- In-memory write-amp is CPU + a transient old+new RAM spike (only partly bounded by
  `max_compaction_windows`) + per-handle re-traversal in the CPython binding — cheaper than disk, not free.

See [Configuration → Tuning `max_delta_segments`](../../configuration.md) for the measured trade-off curve
and tuning guidance.

## Publish and Retry

`Contract`
- One compaction runs at a time: the background worker, or a `tl_maint_step()` caller in manual mode (not
  thread-safe by contract). A flush is the only other publisher of the manifest.
- Publish builds the new manifest off-lock, then takes `writer_mu` only to compare the manifest pointer and swap it
  inside the `view_seq` window.
- If a flush published while the compaction merged, the merge stays valid: the flush added only L0 segments newer
  than every input, and the merge already applied their tombstones up to its snapshot's `op_seq`. Publish rebases:
  it rebuilds on the live manifest and swaps that (F-044). 1.4.0 threw the merge away, so a stream of application
  flushes (`busy_policy="flush"`, `for_streaming()`) could keep compaction from ever landing.
- The rebuilt manifest must still hold every input (the builder's removal check); otherwise publish fails with
  `TL_EINVAL`, which only a second, out-of-contract compactor can cause.
- L0 additions are placed by generation, so a residual tombstone segment and the newer flushed L0 segments stay in
  generation order (modulo 2^32).

`Implementation note`
- `tl_compact_one()` merges once and publishes up to 3 times (`TL_COMPACT_MAX_RETRIES`). An attempt is lost when the
  manifest moved since its base was taken (since selection for the first attempt, since the previous attempt for the
  others). Each lost attempt adds 1 to `compaction_publish_ebusy` and, when another attempt follows, 1 to
  `compaction_retries`: an exhausted step adds 3 and 2 and returns `TL_EBUSY`. Since F-044 a lost attempt costs one
  manifest rebuild, not a merge, so the counters count rebases: about one per compaction that a flush overlapped.

## Grid Freeze

`Implementation note`
- After L1 creation, window grid is frozen (`window_grid_frozen`) to preserve partition invariants.
