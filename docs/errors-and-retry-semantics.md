# Errors and Retry Semantics

Source of truth: `core/include/timelog/timelog.h` status-code documentation.

## Status Model

- `TL_OK`: success
- `TL_EOF`: end/no work
- `TL_EINVAL`: caller contract violation
- `TL_ESTATE`: invalid state for operation
- `TL_EBUSY`: busy/transient depending on API family
- `TL_ENOMEM`, `TL_EOVERFLOW`: operation failed without commit
- `TL_EINTERNAL`: severe internal failure

## Critical Rule: `TL_EBUSY` on Writes

`Contract`
- For write APIs (`append`, `append_batch`, `delete_*`), `TL_EBUSY` means the write was accepted.
- Do not retry the same write blindly, or duplicates can be introduced.

## Maintenance and Flush Retries

`Contract`
- `TL_EBUSY` from `tl_maint_start()` / `tl_maint_stop()` means a stop is in progress: retry later. Flush and
  `tl_maint_step()` no longer return it for publish contention: flushes and compactions publish in turn (F-044).
- `TL_ENOMEM` / `TL_EOVERFLOW` on write APIs indicate no write commit and are retryable after mitigation.
- `tl_maint_step()` / `maint_step()` returns (raises) the status of a failed flush or compaction step; the
  step's inputs stay in place. `TL_EBUSY` and `TL_ENOMEM` (`TimelogBusyError`, `MemoryError`) are transient:
  call it again. `TL_EOF` (`False`) means no work is due; it is never returned while a flush fails.
- The background worker retries a failed step with backoff (10 ms doubling to 100 ms, so at most about 10
  attempts per second), logs one `TL_LOG_WARN` per failure streak through `log_fn` (separate streaks for flush
  and compaction), and counts each failure in `tl_stats_t.maint_failures` /
  `stats()["operational"]["maintenance_failures"]`. A failed flush sleeps the worker, so while a flush keeps
  failing, writers see backpressure; a failed compaction waits out its backoff while the worker keeps flushing.
  An explicit `tl_compact()` / `compact()` whose step fails with anything but `TL_EBUSY` or `TL_ENOMEM` is logged
  and counted once, and the request is dropped.

## Python Exception Mapping

- Engine errors surface through `TimelogError` hierarchy.
- `TimelogBusyError` is used for busy-policy-visible write/backpressure outcomes.
- `TL_EINTERNAL` raises `SystemError`, except when the OS refuses the maintenance thread (opening a background
  log, `start_maintenance()`, `with log:`): `TimelogError("could not start the background maintenance thread
  (OS thread limit?); ...")`. It succeeds again once threads are free; for many logs use
  `maintenance="disabled"`.
- Operational handling should follow engine semantics above.
