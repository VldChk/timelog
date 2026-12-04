# Internals: Python Binding Architecture

Sources:
- `bindings/cpython/include/timelogpy/*`
- `bindings/cpython/src/*`
- `python/timelog/__init__.py`

## Layers

1. C engine (`timelog`)
2. CPython extension (`_timelog`)
3. Python facade (`timelog` package API)

## Handle and Lifetime Model

`Contract`
- Engine stores opaque handles; payload interpretation is outside core engine.

`Implementation note`
- Binding uses handle encode/decode and retirement draining patterns.
- Python C-API interactions require an attached Python thread state. On
  regular builds that also coincides with the active interpreter's GIL;
  on per-interpreter-GIL builds the lock is interpreter-local; on
  free-threaded (Py_GIL_DISABLED) builds the GIL is absent and the
  attached thread state is the only precondition the binding relies on.
  All mutable extension state is explicitly synchronized — see LLD §5.4
  for the synchronization matrix.
- Locks: `core_lock` (lifecycle and engine entry, short attached sections),
  the op token `op_busy` + `op_lock` (held, detached, by the one thread in a
  long engine call or a write's backpressure wait), `live_lock` (the
  live-payload table) and `pin_lock` (the open readers of the interval gate),
  and per-object critical sections. Order: `core_lock` before `op_lock`,
  `live_lock` or `pin_lock`, which are leaves. No Python runs under any of
  them, and no thread re-attaches holding one of the four locks. Full rules:
  LLD §5.4.
- The engine's `on_drop_handle` (a lock-free push to the retired stack) runs
  on whichever engine thread drops records, a writer's included; the drain
  that releases the payloads runs on an attached Python thread.

## Iterators and Views

- Snapshot-backed iterator types map to Python iteration APIs.
- PageSpan interfaces expose high-throughput timestamp access patterns.

## Error Surface

- C status codes map into Python exception hierarchy.
- Busy/error semantics must preserve engine retry contracts.
