#ifndef TIMELOG_H
#define TIMELOG_H

/**
 * @file timelog.h
 * @brief Timelog V1 Public API
 *
 * Timelog is an in-memory, time-indexed multimap optimized for:
 * - Fast time-range selection: [t1, t2), since(t), until(t)
 * - Fast time-based eviction: drop everything older than T
 * - Out-of-order ingestion via LSM-style L0 delta layer
 *
 * Key concepts:
 * - Timestamps are int64_t in a chosen resolution (s/ms/us/ns)
 * - Handles are opaque uint64_t tokens for payloads
 * - Duplicates (same timestamp) are allowed; tie order is unspecified
 * - Reads use snapshot isolation; writes require external single-writer coordination
 *
 * Timestamp Range Semantics:
 * - A record's timestamp is TL_TS_MIN to TL_TS_MAX - 1: tl_append and
 *   tl_append_batch refuse TL_TS_MAX with TL_EINVAL, because no half-open
 *   delete [t1, t2) could reach a record there (t2 <= TL_TS_MAX)
 * - Query and delete bounds span the FULL int64 range; TL_TS_MAX is a valid
 *   exclusive end, so [t1, TL_TS_MAX) covers every record from t1 on
 * - All range APIs use half-open intervals [t1, t2) where t1 is inclusive, t2 exclusive
 * - Unbounded queries (since/until) use explicit API functions, not sentinel values
 *
 * Example - querying at timestamp boundaries:
 *   tl_iter_t* it;
 *   tl_iter_equal(snap, TL_TS_MAX - 1, &it);   // All records at INT64_MAX - 1, the largest stamp
 *   tl_iter_point(snap, TL_TS_MAX - 1, &it);   // The same, as tl_iter_equal
 *   tl_iter_equal(snap, TL_TS_MAX, &it);       // Valid, and always empty
 *   tl_iter_range(snap, t1, TL_TS_MAX, &it);   // Every record from t1 on, as tl_iter_since
 */

#include <stdint.h>
#include <stddef.h>

#include "tl_export.h"

#ifdef __cplusplus
extern "C" {
#endif

/*===========================================================================
 * Thread-Safety Model (consolidated)
 *
 * Concurrency contract:
 * - Writes (tl_append*, tl_delete*, tl_wait_backpressure, tl_flush, tl_compact):
 *   Single-writer required. Caller must serialize writes externally
 *   (caller's rule 1).
 *
 * - Reads (tl_snapshot_acquire, tl_iter_*, tl_scan_*, tl_min/max/next/prev_ts):
 *   Thread-safe. Multiple concurrent readers are supported via snapshots.
 *
 * - Snapshots:
 *   Iterators derived from a snapshot must be destroyed before releasing it
 *   (caller's rule 4). Every snapshot is released before tl_close(), which
 *   is refused while one is open (see tl_close).
 *
 * - Maintenance (tl_maint_start, tl_maint_stop):
 *   Thread-safe. See function docs for mode constraints and idempotency.
 *   tl_maint_step: manual mode only; a write call: serialize it with the
 *   writes and the other maintenance calls; readers may run concurrently
 *   (snapshot isolation); never race tl_close().
 *
 * - Lifecycle (tl_close):
 *   NOT thread-safe. tl_close() must not race with any other API call on
 *   the same instance. Caller must ensure exclusive access during close
 *   (caller's rules 2 and 3).
 *
 * - fork():
 *   A child process supports only tl_close() on an instance it inherited
 *   (see tl_close). Open a new instance in the child.
 *
 * - Callbacks (on_drop_handle, log_fn, the allocator):
 *   None may call timelog (caller's rule 5; see each). Inside log_fn or an
 *   allocator function of any log, every call that takes a log returns
 *   TL_ESTATE, and tl_close logs an error and returns. Inside on_drop_handle
 *   of any log, four calls on any log are refused: tl_flush, tl_maint_step
 *   and tl_maint_stop return TL_ESTATE, and tl_close logs an error and
 *   returns (see tl_on_drop_fn). The other calls from a drop, and calls on a
 *   snapshot or an iterator, are not checked.
 *===========================================================================*/

/*===========================================================================
 * The caller's rules
 *
 * Seven rules are the caller's own. The library cannot check them, or checks
 * only what a rule names: a break it does not check returns no error, and
 * what follows is a crash, a hang, a leak, or lost or wrong records. Each is
 * written once, here; a sentence of this header that repeats one says
 * "caller's rule N".
 *
 * 1. One writer. The caller serializes the write and maintenance calls on an
 *    instance: tl_append*, tl_delete*, tl_wait_backpressure, tl_flush,
 *    tl_compact and tl_maint_step. Reads run beside them.
 * 2. tl_close() alone. While it runs, no other thread is inside any call on
 *    the instance.
 * 3. Nothing after tl_close(). A close that was not refused frees the
 *    instance: any later use of it, tl_close() included, reads freed memory.
 * 4. Iterators before their snapshot, and one release. Every iterator of a
 *    snapshot is destroyed before tl_snapshot_release() of it, and a
 *    snapshot is released once. A build with TL_DEBUG asserts that no
 *    iterator is left; a release build does not look.
 * 5. Callbacks. on_drop_handle, log_fn and the allocator functions are
 *    thread-safe, never call timelog, and return: a longjmp out of one leaves
 *    its thread marked as inside it, so the calls refused in a callback stay
 *    refused on that thread, and a lock the engine held around the callback
 *    stays held. Each has rules of its own where it is declared. What is
 *    refused is listed under Callbacks above; nothing else is checked.
 * 6. Payloads. A handle is an opaque token: timelog never reads or frees
 *    what it stands for. on_drop_handle reports the records a delete
 *    physically removed, which an open snapshot may still yield; tl_close()
 *    reports none. Keep track of the handles you store.
 * 7. One header. Code is built against the header of the library it links:
 *    structs grow between releases (tl_stats_t in 1.5), and code built
 *    against an older header must be rebuilt. Nothing checks it in a static
 *    link.
 *
 * Checked since 1.5, in every build: tl_close() with a snapshot of the
 * caller's still open is refused, and the log stays as it was (see tl_close).
 *===========================================================================*/

/*===========================================================================
 * Forward declarations (opaque types)
 *
 * A const tl_timelog_t* or const tl_snapshot_t* parameter is logically const:
 * the call changes no record, but may still take locks and update internal
 * counters and caches.
 *===========================================================================*/

typedef struct tl_timelog  tl_timelog_t;
typedef struct tl_snapshot tl_snapshot_t;
typedef struct tl_iter     tl_iter_t;

/*===========================================================================
 * Fundamental types
 *===========================================================================*/

/** Timestamp type (unit determined by configuration) */
typedef int64_t  tl_ts_t;

/**
 * Timestamp boundary constants.
 *
 * TL_TS_MIN is a valid record timestamp. TL_TS_MAX is not: the half-open
 * interval [TL_TS_MAX, TL_TS_MAX+1) cannot be expressed in signed int64, so
 * no delete could reach such a record, and tl_append / tl_append_batch return
 * TL_EINVAL for it. TL_TS_MAX - 1 is the largest record timestamp, and every
 * record lies in [TL_TS_MIN, TL_TS_MAX): tl_delete_range(tl, TL_TS_MIN,
 * TL_TS_MAX) deletes them all. As a query or delete bound TL_TS_MAX is valid.
 *
 * For unbounded queries, use the explicit API functions:
 * - tl_iter_since(snap, t1, &it)  for [t1, +inf)
 * - tl_iter_until(snap, t2, &it)  for (-inf, t2)
 */
#define TL_TS_MIN  INT64_MIN
#define TL_TS_MAX  INT64_MAX

/** Opaque payload handle */
typedef uint64_t tl_handle_t;

/** Record returned by reads and accepted by batch writes */
typedef struct tl_record {
    tl_ts_t     ts;
    tl_handle_t handle;
} tl_record_t;

/*===========================================================================
 * Status codes
 *
 * Error code semantics:
 * - TL_OK:        Operation succeeded
 * - TL_EOF:       End of iteration, or no work to do (not an error)
 * - TL_EINVAL:    Invalid argument (NULL pointer, a delete with t1 > t2,
 *                 invalid config value, out-of-bounds index). A read of
 *                 t1 >= t2 is empty and a delete of t1 == t2 does nothing:
 *                 both return TL_OK
 * - TL_ESTATE:    Invalid state: the wrong maintenance mode, or a call
 *                 refused in a callback (see Callbacks above)
 * - TL_EBUSY:     Resource temporarily busy. Context-dependent:
 *                 - Write APIs (tl_append*, tl_delete*): Write WAS accepted,
 *                   but a seal/maintenance issue occurred:
 *                   (a) Sealed queue full (backpressure), OR
 *                   (b) Seal allocation failed (rare TL_ENOMEM remapped), OR
 *                   (c) OOO head flush failed after insert (runset allocation/backpressure).
 *                   DO NOT RETRY - would cause duplicates. In manual mode or
 *                   after tl_maint_stop() call flush(); while the background
 *                   worker runs it handles it (or wait in
 *                   tl_wait_backpressure()).
 *                 - tl_wait_backpressure(): timeout, no worker runs, or the
 *                   write's own insert was busy (c). The write already
 *                   stands; nothing to undo.
 *                 - Maintenance/flush APIs (tl_flush, tl_maint_step): not
 *                   returned since 1.5, where flushes and compactions publish
 *                   in turn and no publish is lost (F-044).
 *                 - tl_maint_start(), tl_maint_stop(): Stop in progress - retry later.
 * - TL_ENOMEM:    Memory allocation failed. For write APIs (tl_append*),
 *                 this means NO data was inserted - caller can rollback
 *                 (e.g., DECREF handles) and retry later.
 * - TL_EOVERFLOW: Arithmetic overflow (extreme timestamp calculations,
 *                 array size overflow). For write APIs, this means NO
 *                 data was inserted - caller can rollback and retry.
 * - TL_EINTERNAL: Internal error (thread creation failed, invariant violation
 *                 - should not occur in normal operation)
 *
 * Retryability guide:
 * - TL_EBUSY for writes and tl_wait_backpressure: NOT retryable as a write
 *   (data is already in log)
 * - TL_EBUSY for tl_flush/tl_maint_step: not returned since 1.5 (no publish
 *   conflict, F-044)
 * - TL_EBUSY for tl_maint_start, tl_maint_stop: Retryable after short delay
 * - TL_ENOMEM/TL_EOVERFLOW for writes: Retryable (no data was inserted)
 * - TL_EINVAL, TL_ESTATE: Not retryable without caller fix
 * - TL_EINTERNAL: Usually indicates a bug; may or may not be retryable
 *===========================================================================*/

typedef enum tl_status {
    TL_OK        = 0,   /* Success */
    TL_EOF       = 1,   /* End of iteration / no work */
    TL_EINVAL    = 10,  /* Invalid argument */
    TL_ESTATE    = 20,  /* Invalid state */
    TL_EBUSY     = 21,  /* Resource busy - see status code docs for context */
    TL_ENOMEM    = 30,  /* Out of memory (often retryable) */
    TL_EOVERFLOW = 31,  /* Arithmetic overflow */
    TL_EINTERNAL = 90   /* Internal error (bug or system failure) */
} tl_status_t;

/** Get human-readable description of status code. */
TL_API const char* tl_strerror(tl_status_t s);

/*===========================================================================
 * Configuration
 *===========================================================================*/

typedef enum tl_time_unit {
    TL_TIME_S  = 0,
    TL_TIME_MS = 1,
    TL_TIME_US = 2,
    TL_TIME_NS = 3
} tl_time_unit_t;

typedef enum tl_maint_mode {
    TL_MAINT_DISABLED   = 0,
    TL_MAINT_BACKGROUND = 1
} tl_maint_mode_t;

/**
 * Log verbosity levels (passed to log_fn callback).
 * Use TL_LOG_NONE in config to disable all logging.
 */
typedef enum tl_log_level {
    TL_LOG_ERROR = 0,   /* Critical errors only */
    TL_LOG_WARN  = 1,   /* Warnings and errors */
    TL_LOG_INFO  = 2,   /* Informational messages */
    TL_LOG_DEBUG = 3,   /* Debug output */
    TL_LOG_TRACE = 4,   /* Verbose tracing */
    TL_LOG_NONE  = -1   /* Disable all logging */
} tl_log_level_t;

/**
 * Custom allocator interface.
 *
 * All or nothing: leave every function NULL to use libc, or set malloc_fn,
 * realloc_fn and free_fn (calloc_fn is optional; without it, calloc is
 * malloc + memset). tl_open() rejects any other combination with TL_EINVAL.
 * The engine's sorts call no libc qsort: their scratch memory comes from this
 * allocator. The Python binding installs none, so its logs use libc; its test
 * builds (TL_PY_MODULE_TEST_HOOKS) install a seeded fault injector.
 *
 * Allocator callbacks may run on writer, reader, or maintenance threads and
 * some internal paths call them while holding timelog mutexes. Implementations
 * must therefore be thread-safe, non-reentrant, bounded, and C-only: they must
 * not call back into timelog APIs, acquire application locks that can call
 * timelog, or execute Python/runtime callbacks from language bindings
 * (caller's rule 5). Inside one, every call that takes a log returns
 * TL_ESTATE and tl_close() is refused (F-337); calls on a snapshot or an
 * iterator are not checked.
 */
typedef struct tl_allocator {
    void* ctx;
    void* (*malloc_fn)(void* ctx, size_t size);
    void* (*calloc_fn)(void* ctx, size_t count, size_t size);
    void* (*realloc_fn)(void* ctx, void* ptr, size_t new_size);
    void  (*free_fn)(void* ctx, void* ptr);
} tl_allocator_t;

/**
 * Log callback. Called from API callers' threads and from the maintenance
 * worker (its failures log one TL_LOG_WARN per failure streak), so it must be
 * thread-safe, and it must not call timelog (caller's rule 5). Inside it,
 * every call that takes a log returns TL_ESTATE and tl_close() is refused
 * (F-337); calls on a snapshot or an iterator are not checked. The line of a
 * refused tl_close() reaches log_fn inside itself, once: a line logged
 * inside that second call is dropped, so a log_fn that closes on every line
 * cannot recurse.
 */
typedef void (*tl_log_fn)(void* ctx, int level, const char* msg);

/**
 * Handle drop callback -- "retire" notification for physically deleted records.
 *
 * Invoked for each record covered by a tombstone that the engine physically
 * removes:
 *  - by a flush or a compaction: after the publish that removes the record,
 *    on the maintenance worker or on the thread calling tl_flush() or
 *    tl_maint_step();
 *  - by a seal of the memtable, for memtable records a tombstone deleted: on
 *    the thread whose call sealed it (tl_append*(), tl_delete*(),
 *    tl_wait_backpressure() or tl_flush()), before that call returns. No
 *    manifest publish is involved.
 * Not called for logical tombstone insertion or segment release. tl_close itself
 * reports no record, but it joins a running worker, whose step in progress may
 * fire drops until the join ends.
 *
 * WARNING: Existing snapshots may still reference the handle. Do NOT free
 * the payload immediately. Use epoch-based reclamation or reference counting
 * (caller's rule 6).
 *
 * Threading: two threads may run it at once, a writer's seal and the worker's
 * flush or compaction, so it must be thread-safe. It runs outside the locks the
 * engine's readers and writers take (a flush still holds its own flush lock).
 * Must not call back into timelog APIs (caller's rule 5), and must not block
 * on a lock that any thread may hold around its timelog calls: a write that
 * seals runs it on the writer's own thread, inside tl_append*() or
 * tl_delete*(). Nor may it wait for a thread that calls timelog: a drop that
 * a flush fired holds that log's flush lock, which the thread's tl_flush()
 * waits for, and a drop on the worker is what the thread's tl_maint_stop()
 * or tl_close() waits for. Neither returns, and no check can tell that
 * thread from one the drop does not wait for.
 *
 * A call from it on any log (F-337): tl_flush(), tl_maint_step() and
 * tl_maint_stop() return TL_ESTATE and do nothing; tl_close() logs one
 * TL_LOG_ERROR line and returns with the log open. Any log, not only its
 * own: a drop that flushes a second log may fire that log's drops, whose
 * calls would come back to the first. Inside log_fn or an allocator
 * function every call that takes a log is refused (see tl_log_fn).
 * Before 1.5 these calls ran: tl_flush() from a drop returned
 * TL_OK when a seal or a compaction fired the drop and never returned when a
 * flush fired it; tl_maint_stop() on the worker failed to join itself
 * (TL_EINTERNAL with glibc), after which tl_close() aborted; tl_close() freed
 * the log under the engine.
 * No other call is checked. Appends, deletes and reads from it work today; a
 * write that finds the sealed queue full on the worker's thread waits
 * sealed_wait_ms for a flush that only that thread could run, then returns
 * TL_EBUSY (stored). A build with TL_DEBUG asserts the engine's lock order:
 * there tl_compact(), tl_stats(), tl_maint_start(), or a write that seals in
 * background mode, aborts when a flush fired the drop.
 *
 * Lifetime: Caller retains ownership of handles not covered by tombstones.
 * At tl_close(), remaining records are NOT reported via this callback;
 * track inserted handles independently if cleanup-at-close is needed
 * (caller's rule 6).
 *
 * @param ctx    User-provided context (from tl_config_t.on_drop_ctx)
 * @param ts     Timestamp of the dropped record
 * @param handle Handle of the dropped record
 */
typedef void (*tl_on_drop_fn)(void* ctx, tl_ts_t ts, tl_handle_t handle);

/**
 * Adaptive segmentation configuration (embedded in tl_config_t).
 * Compaction sizes L1 windows from the stored timestamps whenever window_size
 * is 0 or target_records > 0: the lower median of the time target_records
 * records (0: 65,536) take to arrive, in ticks of any unit, clamped to
 * [min_window, max_window], snapped to window_quantum, clamped again. Until a
 * warm-up of min(16 x target, max(2^20, target)) stored records ends, a
 * window more than 2x off can start a new epoch of the grid for new data, and
 * older data keeps its windows; the grid freezes at the first compaction at
 * or past the warm-up's end whose estimate finds a window. Only
 * target_records, the bounds and the quantum act. The six others are ignored
 * since 1.5 and removed in 2.0 (alpha and hysteresis_pct validated only with
 * target_records > 0, as in 1.4.0; the four others never).
 * Zeros no longer mean disabled: set window_size for a fixed window.
 */
typedef struct tl_adaptive_config {
    uint64_t    target_records;             /**< records per L1 window; 0 = 65,536 */
    tl_ts_t     min_window;                 /**< Minimum window size, ticks (0 = none) */
    tl_ts_t     max_window;                 /**< Maximum window size, ticks (0 = none) */
    uint32_t    hysteresis_pct;             /**< Ignored since 1.5; removed in 2.0 */
    tl_ts_t     window_quantum;             /**< Snap to multiples (0 = no snapping) */
    double      alpha;                      /**< Ignored since 1.5; removed in 2.0 */
    uint32_t    warmup_flushes;             /**< Ignored since 1.5; removed in 2.0 */
    uint32_t    stale_flushes;              /**< Ignored since 1.5; removed in 2.0 */
    uint32_t    failure_backoff_threshold;  /**< Ignored since 1.5; removed in 2.0 */
    uint32_t    failure_backoff_pct;        /**< Ignored since 1.5; removed in 2.0 */
} tl_adaptive_config_t;

/** Configuration for tl_open() */
typedef struct tl_config {
    tl_time_unit_t  time_unit;

    size_t          target_page_bytes;      /* 0 => default (64 KiB); else >= 256 */
    size_t          memtable_max_bytes;     /* 0 => default (1 MiB); else >= 256 */
    size_t          ooo_budget_bytes;       /* 0 => memtable_max_bytes / 10; else >= 256 */

    size_t          sealed_max_runs;        /* 0 => default (4); at most 65536 */
    uint32_t        sealed_wait_ms;         /* default: 100ms. Backpressure wait timeout.
                                             * NOTE: 0 = no waiting (immediate TL_EBUSY;
                                             * wait later with tl_wait_backpressure).
                                             * Unlike other fields, 0 is NOT "use default".
                                             * Writers wait only while the background
                                             * worker runs; else TL_EBUSY at once. */

    /* Maintenance timing */
    uint32_t        maintenance_wakeup_ms;  /* 0 => default (100ms). Periodic wake interval. */

    /*
     * max_delta_segments: 0 => default (8). Bounds the L0 segment count: when
     * L0 reaches this many segments, compaction collapses them into the leveled
     * L1. The tiering<->leveling dial -- an analogy for how eagerly the
     * overlapping L0 tier is collapsed; it does NOT change the L0->L1 merge or
     * L1's non-overlap discipline. Lower = eager leveling (low read fan-in, high
     * write-amp + compaction CPU); higher = lazy tiering (cheap writes, higher
     * read fan-in). Raising it above the L0 count a workload accumulates stops
     * the *automatic* L0 trigger -- 4096 tombstone intervals in L0,
     * delete_debt_threshold and an explicit tl_compact() still fire, but a
     * delete-free workload that never calls tl_compact() then keeps up to that
     * many L0 segments unmerged, and every read pays for each. Measured curve +
     * guidance: docs/configuration.md.
     */
    size_t          max_delta_segments;

    tl_ts_t         window_size;            /* 0 => sized from the data, about
                                             * 65,536 records per window in ticks
                                             * of any unit (adaptive below); one
                                             * hour in time_unit until the first
                                             * compaction. >0 => a fixed window
                                             * (with target_records 0). tl_stats()
                                             * reports the window in
                                             * adaptive_window
                                             * (docs/configuration.md) */
    tl_ts_t         window_origin;          /* default: 0 */

    double          delete_debt_threshold;  /* [0.0, 1.0], NaN rejected; 0.0 =>
                                             * disabled. Counts only tombstones
                                             * flushed to L0 segments: on an idle
                                             * instance call tl_flush() after large
                                             * deletes. */
    size_t          compaction_target_bytes;/* optional cap */
    uint32_t        max_compaction_inputs;  /* optional cap */
    uint32_t        max_compaction_windows; /* default: 0 (unlimited) */

    tl_adaptive_config_t adaptive;          /* Adaptive segmentation (zeros: the
                                             * default picker, see above) */

    tl_maint_mode_t maintenance_mode;

    tl_allocator_t  allocator;
    tl_log_fn       log_fn;
    void*           log_ctx;
    tl_log_level_t  log_level;              /* max log level (default: TL_LOG_INFO) */
    tl_on_drop_fn   on_drop_handle;         /* physical delete callback */
    void*           on_drop_ctx;
} tl_config_t;

/** Initialize cfg to default values. cfg must not be NULL. */
TL_API tl_status_t tl_config_init_defaults(tl_config_t* cfg);

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

/**
 * Create a new timelog instance.
 *
 * @param cfg Configuration, or NULL to use defaults from tl_config_init_defaults().
 *            The config is copied; it need not persist after this call.
 * @param out Output pointer for new instance (must not be NULL)
 * @return TL_OK on success; TL_EINVAL if out is NULL or config is invalid;
 *         TL_ENOMEM on allocation failure; TL_EINTERNAL if worker thread fails
 *
 * Maintenance:
 * - When maintenance_mode == TL_MAINT_BACKGROUND (the default), the background
 *   maintenance worker is automatically started during tl_open(). No separate
 *   call to tl_maint_start() is needed for normal operation.
 * - When maintenance_mode == TL_MAINT_DISABLED, no worker is started and the
 *   caller must call tl_flush() and tl_maint_step() manually.
 *
 * If a log_fn callback is configured, informational messages may be logged
 * during open (and close) operations.
 */
TL_API tl_status_t tl_open(const tl_config_t* cfg, tl_timelog_t** out);

/**
 * Destroy a timelog instance and release all resources.
 *
 * @param tl Instance to close (NULL is safe)
 *
 * The call frees the instance: any later use of tl, by any API call
 * including tl_close() itself, is undefined behaviour (caller's rule 3). The
 * two refusals below free nothing and leave tl valid.
 *
 * DATA LOSS WARNING:
 * Timelog is an in-memory engine. tl_close() discards all records, flushed or
 * not. tl_flush() only materializes pending memtable records into immutable
 * segments for readers while the log is open; it does not persist data beyond
 * tl_close().
 *
 * Preconditions:
 * - Every snapshot is released before tl_close(): each tl_snapshot_acquire()
 *   that returned TL_OK has had its tl_snapshot_release(). With one still
 *   open tl_close() is refused (F-347): it logs one TL_LOG_ERROR line with
 *   their number and returns. Nothing was freed or stopped: the worker runs,
 *   every call and every open snapshot stay valid, and a tl_close() after
 *   the releases closes the log. Every build refuses; a build with TL_DEBUG
 *   then asserts, which aborts. The call returns no status: without a log_fn,
 *   or with log_level TL_LOG_NONE, the refusal is silent, and a log that is
 *   never closed again leaks.
 *   Before 1.5 a release build did not look and freed the log under the
 *   snapshot. tl_close() reads the number once, with no lock, before it
 *   stops the worker: a release that races it breaks caller's rule 2.
 *   Iterators are not counted: caller's rule 4.
 * - Background maintenance (if enabled) will be stopped automatically
 * - Not from a callback: on a thread that is inside on_drop_handle, log_fn
 *   or an allocator function of any log, tl_close() logs one TL_LOG_ERROR
 *   line and returns; the log stays open and nothing is freed (F-337). The
 *   call returns no status: do not call it there.
 *
 * Thread Safety:
 * - tl_close() must NOT race with any other API call on the same instance
 *   (caller's rule 2). The caller must ensure no other thread is calling
 *   tl_append, tl_flush, tl_snapshot_acquire, tl_snapshot_release,
 *   tl_maint_start, tl_maint_stop, or any other API while tl_close() is
 *   executing.
 * - This is consistent with the single-writer model: external coordination
 *   is required for lifecycle transitions.
 * - If internal worker stop does not return TL_OK, close aborts rather than
 *   tearing down state before maintenance quiescence.
 *
 * fork(): in a child process that inherited tl, tl_close() returns at once
 * and frees nothing (the inherited locks may be held by parent threads that
 * do not exist in the child); process exit reclaims the memory. Close or
 * drop an inherited instance only; open a new one in the child.
 */
TL_API void tl_close(tl_timelog_t* tl);

/*===========================================================================
 * Write API (single-writer externally required: caller's rule 1)
 *===========================================================================*/

/*
 * Backpressure and Error Semantics:
 *
 * TL_EBUSY (backpressure):
 * - Write calls may return TL_EBUSY when:
 *   (a) Sealed queue full (sealed_max_runs reached, maintenance can't keep up)
 *   (b) Seal allocation failed (rare - memrun struct allocation failed)
 *   (c) OOO head flush failed after insert (runset allocation/backpressure)
 * - CRITICAL: TL_EBUSY means ALL data WAS accepted. DO NOT RETRY.
 *   Retrying would create duplicate records. In manual mode, call tl_flush()
 *   to relieve pressure. In background mode, wait for maintenance to catch up.
 *   A writer waits up to sealed_wait_ms for a free slot only while the worker
 *   runs; manual mode, or after tl_maint_stop(), returns TL_EBUSY at once.
 *   With sealed_wait_ms == 0 no write waits; tl_wait_backpressure() does the
 *   same wait as a call of its own. On a platform without
 *   pthread_condattr_setclock, macOS among them, these waits follow the wall
 *   clock, and a clock change can stretch or shorten one; see
 *   docs/operations.md.
 *
 * TL_ENOMEM / TL_EOVERFLOW (true failures):
 * - These mean NO data was inserted - operation has all-or-nothing semantics.
 * - For tl_append_batch: either ALL records were inserted, or NONE were.
 * - Caller can safely rollback (e.g., DECREF all handles) and retry later.
 *
 * Summary: TL_EBUSY = data accepted (don't retry), other errors = no data (can retry).
 */

/** Append flags */
typedef enum tl_append_flags {
    TL_APPEND_NONE               = 0,
    TL_APPEND_HINT_MOSTLY_IN_ORDER = 1 << 0, /* a hint; currently ignored by the engine */
    TL_APPEND_HINT_MOSTLY_ORDER  = TL_APPEND_HINT_MOSTLY_IN_ORDER /* alias */
} tl_append_flags_t;

/**
 * Append a single record. See backpressure/error semantics above.
 * TL_EINVAL, nothing stored, when ts == TL_TS_MAX (see TL_TS_MAX).
 */
TL_API tl_status_t tl_append(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t handle);

/**
 * Append a batch of records atomically (all-or-nothing on failure).
 * A single internal sequence number is assigned to the whole batch.
 * TL_EINVAL, nothing stored, when any record has ts == TL_TS_MAX.
 * @param flags  Bitwise OR of tl_append_flags_t values (hints; currently ignored by the engine)
 */
TL_API tl_status_t tl_append_batch(tl_timelog_t* tl, const tl_record_t* records,
                                   size_t n, uint32_t flags);

/**
 * Insert a tombstone covering [t1, t2). t1 == t2 is an empty range: no tombstone,
 * returns TL_OK. Returns TL_EINVAL if t1 > t2.
 * [t1, TL_TS_MAX) reaches every record from t1 on: none is stored at TL_TS_MAX.
 */
TL_API tl_status_t tl_delete_range(tl_timelog_t* tl, tl_ts_t t1, tl_ts_t t2);

/** Insert a tombstone covering [TL_TS_MIN, cutoff). No-op if cutoff == TL_TS_MIN. */
TL_API tl_status_t tl_delete_before(tl_timelog_t* tl, tl_ts_t cutoff);

/**
 * Wait for backpressure relief after a write returned TL_EBUSY.
 *
 * The bounded wait a write does inside the call (sealed_wait_ms), as a call
 * of its own: open with sealed_wait_ms = 0 so that no write blocks, and call
 * this where blocking is acceptable, e.g. with the caller's own locks
 * released and, in a language binding, detached from the runtime. It holds
 * no engine lock while it waits; readers and the worker proceed.
 *
 * Waits up to timeout_ms for the worker to free a slot in the sealed queue
 * (returns at once if there is room), then performs the seal the write could
 * not, as the in-write wait does: TL_OK leaves the engine where a relieved
 * in-write wait leaves it, the run sealed and queued for the worker. The seal
 * may call on_drop_handle for records it drops, like a write. A write whose
 * TL_EBUSY came from its insert (an out-of-order head flush that failed:
 * cause (c) above) stays busy, as after an in-write wait: TL_EBUSY at once
 * when it left no seal pending, else after the seal it left pending. On a
 * platform without pthread_condattr_setclock this wait follows the wall
 * clock, as above.
 *
 * @return TL_OK     Room in the queue, and the pending seal is done
 *         TL_EBUSY  Timeout, or the seal failed (the records stay stored); or
 *                   after the seal, when the write's insert was busy (c); or
 *                   at once, with no wait, when no worker runs (manual mode,
 *                   or after tl_maint_stop()): nothing can free a slot; or at
 *                   once when no seal is pending
 *         TL_EINVAL tl is NULL
 *
 * backpressure_waits counts one per wait that starts (the sealed queue full
 * when the call begins); a write that returned TL_EBUSY without waiting
 * (sealed_wait_ms == 0) counts none, so an event counts once. A
 * tl_maint_stop() that lands during the wait ends it with TL_EBUSY, as it
 * ends a write's in-call wait, with two exceptions. If a flush already in
 * flight frees a slot first, the wait ends relieved: the call seals and
 * returns as above, TL_OK unless the write's insert was busy (c). If a
 * tl_maint_start() follows before the waiting thread wakes, the wait goes on.
 * The write is stored in every case.
 *
 * Threading: a write call, under the same contract as tl_append (serialize
 * it with the other writes; never race tl_close()).
 */
TL_API tl_status_t tl_wait_backpressure(tl_timelog_t* tl, uint32_t timeout_ms);

/**
 * Synchronous flush of active + sealed memruns; publishes L0 before return.
 *
 * Returns:
 * - TL_OK: All flushable data published
 * - TL_EBUSY: not returned since 1.5, where no compaction publishes while a
 *             flush publishes (F-044)
 * - TL_ENOMEM/TL_EOVERFLOW: Build failed (inputs preserved; retry later)
 * - TL_EINVAL: tl is NULL
 * - TL_ESTATE: called from a callback (see Callbacks at the top); nothing is
 *              flushed (F-337)
 * - TL_EINTERNAL: a bug, the manifest moved under flush_mu; the memrun stays queued. Report it.
 */
TL_API tl_status_t tl_flush(tl_timelog_t* tl);

/**
 * Request compaction. Sets compact_pending flag; actual merge runs in
 * maintenance (the worker, or tl_maint_step in manual mode). The request
 * covers all L0 work: with compaction caps it takes several steps. A step
 * that fails with TL_ENOMEM or TL_EBUSY keeps it; any other failure of its
 * step consumes it (logged once and counted in maint_failures by the worker).
 * It does not flush: call tl_flush first so that it applies the memtable's
 * deletes. A delete it leaves pending makes each count step over the L1
 * segments the delete covers once a step has written L1 after the delete (see
 * tl_snapshot_count_range).
 */
TL_API tl_status_t tl_compact(tl_timelog_t* tl);

/*===========================================================================
 * Snapshot API (read isolation)
 *===========================================================================*/

/**
 * Acquire a consistent read snapshot. Thread-safe (multiple concurrent readers).
 * Until released, a snapshot keeps alive what it can read, the active
 * memtable's in-order buffer at its capacity included, and the snapshots
 * acquired between two growths of that buffer share it. While seals succeed
 * and records come one at a time, that buffer stays within 1.5x
 * memtable_max_bytes at power-of-two sizes. At those sizes a
 * tl_append_batch() smaller than memtable_max_bytes can take it to 3x. At
 * other sizes, or with a larger batch or a memtable that cannot seal, it can
 * go further.
 * A snapshot that this call returned with TL_OK is open until its
 * tl_snapshot_release(), and tl_close() is refused while one is open (see
 * tl_close). A call that fails opens nothing. TL_ESTATE: called inside
 * log_fn or an allocator function (F-337).
 */
TL_API tl_status_t tl_snapshot_acquire(const tl_timelog_t* tl, tl_snapshot_t** out);

/**
 * Release a snapshot (NULL is safe). All iterators derived from it must be
 * destroyed first. The snapshot pointer is single-owner; callers must not
 * release the same snapshot concurrently or more than once (caller's rule
 * 4).
 */
TL_API void tl_snapshot_release(tl_snapshot_t* s);

/*===========================================================================
 * Read API (iterators)
 *===========================================================================*/

/* Iterate records in [t1, t2). */
TL_API tl_status_t tl_iter_range(const tl_snapshot_t* snap, tl_ts_t t1, tl_ts_t t2,
                                 tl_iter_t** out);

/* Iterate records in [t1, +inf). */
TL_API tl_status_t tl_iter_since(const tl_snapshot_t* snap, tl_ts_t t1,
                                 tl_iter_t** out);

/* Iterate records in [MIN_TS, t2). */
TL_API tl_status_t tl_iter_until(const tl_snapshot_t* snap, tl_ts_t t2,
                                 tl_iter_t** out);

/** Iterate all records with timestamp == ts (range-based, handles TL_TS_MAX overflow). */
TL_API tl_status_t tl_iter_equal(const tl_snapshot_t* snap, tl_ts_t ts,
                                 tl_iter_t** out);

/** Point lookup: iterate all records with timestamp == ts. It holds up to 256
 *  matches; past that it streams all of them through tl_iter_equal.
 *  Duplicates are returned; tie order is unspecified. */
TL_API tl_status_t tl_iter_point(const tl_snapshot_t* snap, tl_ts_t ts,
                                 tl_iter_t** out);

/** Advance iterator and write next record to out. Returns TL_EOF when exhausted. */
TL_API tl_status_t tl_iter_next(tl_iter_t* it, tl_record_t* out);

/** Destroy iterator. NULL is safe. */
TL_API void tl_iter_destroy(tl_iter_t* it);

/*===========================================================================
 * Scan API (visitor pattern)
 *===========================================================================*/

typedef enum tl_scan_decision {
    TL_SCAN_CONTINUE = 0,
    TL_SCAN_STOP     = 1
} tl_scan_decision_t;

typedef tl_scan_decision_t (*tl_scan_fn)(void* ctx, const tl_record_t* rec);

/** Scan records in [t1, t2), calling fn for each. Stops early if fn returns TL_SCAN_STOP. */
TL_API tl_status_t tl_scan_range(const tl_snapshot_t* snap, tl_ts_t t1, tl_ts_t t2,
                                 tl_scan_fn fn, void* ctx);

/*===========================================================================
 * Count API
 *===========================================================================*/

/* Count visible records in full snapshot range [MIN_TS, +inf). */
TL_API tl_status_t tl_count(const tl_timelog_t* tl, uint64_t* out);

/* Count visible records in [t1, t2). */
TL_API tl_status_t tl_count_range(const tl_timelog_t* tl, tl_ts_t t1, tl_ts_t t2,
                                  uint64_t* out);

/**
 * Count visible records in a snapshot range [t1, t2) or [t1, +inf).
 *
 * @param snap         Snapshot to query
 * @param t1           Range start (inclusive)
 * @param t2           Range end (exclusive) - ignored if t2_unbounded
 * @param t2_unbounded If nonzero, treat range as [t1, +inf)
 * @param out          Output count
 * @return TL_OK on success
 *
 * Complexity: O(log S) over the S L1 segments, by the manifest's prefix sums,
 * plus O(K log P) over the other sources; each pending tombstone interval in
 * the range adds O(log S + K log P), and a memtable run checks only its
 * records under one. A compaction that ran after a pending delete, before the
 * delete was flushed, as tl_compact right after tl_delete_range does, makes
 * the count step over each L1 segment that delete covers until a later
 * compaction applies it.
 */
TL_API tl_status_t tl_snapshot_count_range(const tl_snapshot_t* snap,
                                            tl_ts_t t1, tl_ts_t t2,
                                            int t2_unbounded,
                                            uint64_t* out);

/*===========================================================================
 * Timestamp navigation
 *
 * Convenience functions for finding min/max timestamps and navigating between
 * adjacent timestamps. These are intended for diagnostic/debugging use cases.
 *
 * **Performance note**: Forward navigation (tl_min_ts, tl_next_ts) opens an
 * iterator and reads its first visible record: O(log S + K (log P + log T))
 * with no deleted record ahead (see each). Backward navigation (tl_max_ts,
 * tl_prev_ts) searches with exact counts, O(log G) of them, where G is the gap
 * it crosses (see each).
 *
 * Where: S = L1 segments, K = other sources (each L0 segment, each run of the
 * memtable and of a sealed memrun), P = pages per source, T = pending tombstone
 * intervals, N = total visible records. docs/performance.md has every cost.
 *===========================================================================*/

/**
 * Get the minimum timestamp in the snapshot (first visible record).
 *
 * @param snap Snapshot to query
 * @param out  Output parameter for minimum timestamp
 * @return TL_OK   Success, *out contains minimum timestamp
 *         TL_EOF  No visible records (empty or all deleted)
 *         TL_EINVAL  snap or out is NULL
 *         TL_ENOMEM  Iterator allocation failed
 *
 * Complexity: O(log S + K log P) typical - creates iterator and fetches first
 * record. Pending tombstone intervals cost a binary search per source that holds
 * some; when two or more sources do, the iterator also copies their union
 * (F-102). If tombstones delete early records, the function must scan past
 * them to find the first VISIBLE record, degrading to O(N) in tombstone-heavy
 * edge cases. For truly performance-critical paths with heavy deletes,
 * consider maintaining your own min tracker.
 */
TL_API tl_status_t tl_min_ts(const tl_snapshot_t* snap, tl_ts_t* out);

/**
 * Get the maximum timestamp in the snapshot (last visible record).
 *
 * @param snap Snapshot to query
 * @param out  Output parameter for maximum timestamp
 * @return TL_OK   Success, *out contains maximum timestamp
 *         TL_EOF  No visible records (empty or all deleted)
 *         TL_EINVAL  snap or out is NULL
 *         TL_ENOMEM  A count's allocation failed
 *
 * Complexity: at most 2 floor(log2(G + 1)) + 1 counts (tl_snapshot_count_range),
 * G being the gap between the largest stored timestamp and the result: one
 * count when the last stored record is visible. Deleted records at the top
 * stay stored until a flush or compaction drops them, and widen G; a pending
 * delete's end above the last stored record does not. The largest stored
 * timestamp takes O(K), as in tl_stats.
 */
TL_API tl_status_t tl_max_ts(const tl_snapshot_t* snap, tl_ts_t* out);

/**
 * Find the next timestamp strictly greater than the given timestamp.
 *
 * @param snap Snapshot to query
 * @param ts   Reference timestamp
 * @param out  Output parameter for next timestamp
 * @return TL_OK   Success, *out contains next timestamp after ts
 *         TL_EOF  No visible records after ts
 *         TL_EINVAL  snap or out is NULL
 *         TL_ENOMEM  Iterator allocation failed
 *
 * Complexity: O(log S + K log P) typical - creates iterator at ts+1 and fetches first.
 * Pending tombstone intervals cost a binary search per source that holds
 * some; when two or more sources hold some past ts, the iterator also copies
 * the union of those (F-102). If tombstones delete records after ts, the
 * function must scan past them to find the first VISIBLE record, degrading to
 * O(N) in tombstone-heavy edge cases.
 *
 * Note: If ts == TL_TS_MAX, returns TL_EOF (no overflow).
 */
TL_API tl_status_t tl_next_ts(const tl_snapshot_t* snap, tl_ts_t ts, tl_ts_t* out);

/**
 * Find the previous timestamp strictly less than the given timestamp.
 *
 * @param snap Snapshot to query
 * @param ts   Reference timestamp
 * @param out  Output parameter for previous timestamp
 * @return TL_OK   Success, *out contains previous timestamp before ts
 *         TL_EOF  No visible records before ts
 *         TL_EINVAL  snap or out is NULL
 *         TL_ENOMEM  A count's allocation failed
 *
 * Complexity: at most 2 floor(log2(G + 1)) + 1 counts (tl_snapshot_count_range),
 * G being the gap between min(ts - 1, the largest stored timestamp) and the
 * result; a pending delete's end above the last stored record does not count.
 * The cost follows the gap, not the number of records: walking back over
 * consecutive timestamps takes one count a step.
 *
 * Note: If ts == TL_TS_MIN, returns TL_EOF (no underflow).
 */
TL_API tl_status_t tl_prev_ts(const tl_snapshot_t* snap, tl_ts_t ts, tl_ts_t* out);

/*===========================================================================
 * Maintenance control
 *===========================================================================*/

/**
 * Start the background maintenance worker thread.
 *
 * In TL_MAINT_BACKGROUND mode, the worker is automatically started by
 * tl_open(), so this function is typically only needed to restart the
 * worker after calling tl_maint_stop().
 *
 * @param tl Timelog instance
 * @return TL_OK       Worker started successfully (or already running)
 *         TL_EINVAL   tl is NULL
 *         TL_ESTATE   Mode is not TL_MAINT_BACKGROUND
 *         TL_EBUSY    Stop in progress (STOPPING state) - retry later
 *         TL_EINTERNAL Thread creation failed (logged at TL_LOG_ERROR; each
 *                     background instance owns one OS thread)
 *
 * Thread Safety: Safe to call from any thread.
 * Idempotency: If already running, returns TL_OK without action.
 * fork(): returns TL_ESTATE in a child of the process that opened tl.
 */
TL_API tl_status_t tl_maint_start(tl_timelog_t* tl);

/**
 * Stop the background maintenance worker thread.
 *
 * Signals the worker to exit and blocks until it terminates. The worker
 * finishes the flush or compaction step in flight and starts no other: sealed
 * memruns it did not flush stay queued and readable, and tl_flush() or a
 * restarted worker flushes them.
 * Safe to call regardless of mode (allows cleanup in tl_close).
 *
 * @param tl Timelog instance
 * @return TL_OK       Worker stopped or already stopped (in a fork() child:
 *                     at once, there is no worker to join)
 *         TL_EINVAL   tl is NULL
 *         TL_ESTATE   Called from a callback (see Callbacks at the top), on
 *                     any thread, the worker's own included: nothing is
 *                     signalled or joined, the worker runs on (F-337)
 *         TL_EBUSY    Another thread is already stopping the worker; retry later
 *         TL_EINTERNAL Thread join failed (severe error)
 *
 * Thread Safety: Safe to call from any thread; the callers that TL_ESTATE
 *                names are refused.
 * Idempotency: Returns TL_OK if already stopped. If another thread is already
 *              stopping the worker, returns TL_EBUSY so callers do not mistake
 *              an in-flight stop for completed quiescence.
 */
TL_API tl_status_t tl_maint_stop(tl_timelog_t* tl);

/**
 * Perform one unit of maintenance work (manual mode only).
 *
 * Priority: flush one sealed memrun, else compact one step. Call it while it
 * returns TL_OK. TL_EOF: no work is due. TL_EBUSY or TL_ENOMEM: transient,
 * call it again later. Any other status is a failure to surface, not to retry
 * in a loop: its inputs stay, so a failing flush fails again on the next call.
 * An explicit tl_compact() request stays pending while compaction caps leave
 * L0 work, one capped step per call; after any failed flush; and after a
 * compaction that failed with TL_ENOMEM or TL_EBUSY. Any other compaction
 * failure consumes it.
 *
 * @param tl Timelog instance
 * @return TL_OK       Work was performed
 *         TL_EOF      No work to do
 *         TL_EINVAL   tl is NULL, or another tl_maint_step() running at the
 *                     same time (out of contract: see Thread Safety) took an
 *                     input of this step's compaction
 *         TL_ESTATE   Mode is not TL_MAINT_DISABLED, or called from a
 *                     callback (see Callbacks at the top; F-337)
 *         TL_ENOMEM   Build failed (inputs preserved, retry later)
 *         TL_EBUSY    Transient (retry later); not returned since 1.5, where a
 *                     publish no longer loses to a concurrent flush (F-044)
 *         TL_EINTERNAL  A bug: a flush's manifest moved under flush_mu; report it
 *         Any other status: the flush or compaction step failed; its inputs
 *         (the sealed memrun, the L0 segments) stay in place.
 *
 * Thread Safety: manual mode only; a write call: serialize it with the writes
 * and the other maintenance calls; readers may run concurrently (snapshot
 * isolation); never race tl_close().
 */
TL_API tl_status_t tl_maint_step(tl_timelog_t* tl);

/*===========================================================================
 * Statistics and diagnostics
 *===========================================================================*/

typedef struct tl_stats {
    /* Storage layer metrics */
    uint64_t segments_l0;       /* L0 (delta) segments */
    uint64_t segments_l1;       /* L1 (main) segments */
    uint64_t pages_total;       /* Total pages across all segments */
    uint64_t records_estimate;  /* Snapshot-time tombstone-aware visible record count */
    /* Bounds of the stored records: tombstones never widen them, but a deleted
     * record counts until a flush or compaction reclaims it. tl_min_ts() and
     * tl_max_ts() give the bounds of the visible records. */
    tl_ts_t  min_ts;            /* Smallest stored timestamp */
    tl_ts_t  max_ts;            /* Largest stored timestamp. None stored:
                                 * min_ts > max_ts (TL_TS_MAX, TL_TS_MIN) */
    uint64_t tombstone_count;   /* Number of tombstone intervals */

    /* Memtable/delta layer metrics (snapshot-time values) */
    uint64_t memtable_active_records;  /* Records in active run buffer */
    uint64_t memtable_ooo_records;     /* Records in OOO buffer */
    uint64_t memtable_sealed_runs;     /* Sealed memruns pending flush */

    /* Operational counters (cumulative since open) */
    uint64_t seals_total;              /* Total memtable seals performed */
    uint64_t ooo_budget_hits;          /* Times OOO budget was exceeded */
    uint64_t backpressure_waits;       /* Waits for sealed-queue room: in a write
                                        * (sealed_wait_ms > 0) or in
                                        * tl_wait_backpressure(); one per event */
    uint64_t flushes_total;            /* Total flush operations completed */
    uint64_t compactions_total;        /* Total compaction operations completed */
    uint64_t compaction_retries;       /* Manifest rebuilds after a rebase: equal
                                        * to compaction_publish_ebusy */
    uint64_t compaction_publish_ebusy; /* Rebases: compaction publishes that found
                                        * that a flush published during the merge
                                        * and built again on it (F-044; 1.4
                                        * returned TL_EBUSY). Minus
                                        * compaction_retries: the steps that gave
                                        * up after 3 lost publishes in 1.4; 0 now */
    /* Compaction selection observability */
    uint64_t compaction_select_calls;      /* Selection attempts */
    uint64_t compaction_select_l0_inputs;  /* Total L0 inputs selected */
    uint64_t compaction_select_l1_inputs;  /* Total L1 inputs selected */
    uint64_t compaction_select_no_work;    /* Selections with no L0s */

    /* Adaptive segmentation metrics. adaptive_window is filled in every mode
     * (the window picked from the data, or window_size); the other three
     * read 0 since 1.5 and are removed in 2.0. */
    tl_ts_t  adaptive_window;          /* Current effective window size */
    double   adaptive_ewma_density;    /* 0 since 1.5 */
    uint64_t adaptive_flush_count;     /* 0 since 1.5 */
    uint32_t adaptive_failures;        /* 0 since 1.5 */

    /* Added in 1.5.0 at the end, so older fields keep their offsets; code
     * built against an older header must be rebuilt (the struct grew:
     * caller's rule 7). */
    uint64_t maint_failures;           /* Failed background flush/compaction
                                        * attempts; each one backed off */
} tl_stats_t;

/** Gather aggregate statistics from a snapshot into out. */
TL_API tl_status_t tl_stats(const tl_snapshot_t* snap, tl_stats_t* out);

/** Validate snapshot invariants in every build: one walk over every
 *  component, O(N), then for each delete pending in an L0 segment one step
 *  per L1 segment it overlaps; k deletes over one L1 segment visit it k
 *  times. Returns TL_EINTERNAL on an invariant violation. */
TL_API tl_status_t tl_validate(const tl_snapshot_t* snap);

#ifdef __cplusplus
}
#endif

#endif /* TIMELOG_H */
