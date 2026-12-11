# What Is Timelog

Timelog is a native-C, in-memory, time-indexed multimap for Python.

`Contract`
- Primary key is `timestamp` (`int64`).
- Range semantics are half-open: `[t1, t2)`.
- Duplicate timestamps are allowed and preserved.
- Reads are snapshot-consistent.
- Writes may come from several threads. Each engine call takes its turn. An `extend()` is many calls: another
  thread's write or delete can land between its chunks of 1,024 rows.

`Problem solved`
- Timestamp-driven systems repeatedly need queries like "all rows in `[t1, t2)`" and "drop rows before `t_cutoff`".
- Generic Python containers are not designed for efficient time-range navigation and retention.
- Timelog provides a lightweight embedded index for these operations without requiring a full TSDB.

`Implementation note`
- Timelog uses a mutable ingest layer (memtable), immutable paged segments, and background/manual maintenance (flush/compaction).
- The design is LSM-inspired but specialized for in-memory timestamp indexing.
- `flush()` materializes pending writes into immutable in-memory segments while
  the instance is open; it is not persistence. A `close()` that returns has
  discarded all records.

`Positioning`
- Timelog's wedge is **cheap out-of-order append at the memtable layer (its cost is in `docs/performance.md`)** and **snapshot-safe concurrent reads over live Python objects**: appends stay cheap even when timestamps arrive out of order, and independent threads read consistent snapshots while writes proceed.
- Late records are cheap to append, not to compact: a compaction copies a window from the page of its earliest new record on, so late records spread over a window cost what they did in 1.4.0, a cost that grows with the records per window ([Configuration, In-memory cost note](configuration.md#in-memory-cost-note-rum)).
- It is *not positioned as* the fastest static range-query index. Range scans are fast, but the differentiator is out-of-order ingestion plus concurrency over Python objects — not winning every static benchmark.

`Current runtime support`
- Regular CPython 3.12-3.15.
- Isolated subinterpreters with per-interpreter GIL.
- Free-threaded CPython 3.14t on the supported wheel set. The extension opts
  into `Py_MOD_GIL_NOT_USED` and synchronizes mutable binding state explicitly.

`Out of scope`
- Timelog is not a distributed database.
- Timelog is not a vectorized analytics engine for payloads.
- Timelog is not durable storage.
