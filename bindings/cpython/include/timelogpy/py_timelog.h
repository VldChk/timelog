/**
 * @file py_timelog.h
 * @brief PyTimelog CPython extension type declaration
 *
 * This module provides the PyTimelog type which wraps tl_timelog_t*
 * and exposes a stable, low-overhead Python API for writes, deletes,
 * and maintenance.
 *
 * Thread Safety:
 *   Single-writer API contract: the same instance must not be used
 *   concurrently for *writes* or lifecycle operations without external
 *   serialization. Snapshot-based iterators are safe for concurrent reads
 *   from independent threads.
 *
 *   The binding's internal synchronization layers:
 *     - per-instance core_lock (PyThread_type_lock), held only briefly
 *     - per-instance op token (op_busy + op_lock) for long engine calls
 *     - atomic mirrors for the hot-path closed/tl fields
 *     - per-object Py_BEGIN_CRITICAL_SECTION on mutable extension fields
 *     - live_lock on the handle context's live-handle table
 *     - pin_lock on the handle context's open readers (the interval gate)
 *     - atomic refcount on the core tl_pagespan_owner
 *     - lock-free retired-stack between the engine threads that drop
 *       records (on_drop_handle) and the drain
 *
 *   Thread states required, not the GIL: Python C-API access requires an
 *   attached thread state on the owning interpreter. The binding detaches
 *   the active thread state, releasing a GIL where present, around long
 *   core calls such as flush(), compact(), maint_step(), stop_maintenance(),
 *   a write's backpressure wait (F-003) and explicit close(); the long calls
 *   hold the op token, not core_lock, so other threads' reads never wait for
 *   them (F-002). The lazy range count of len(it) and repr(it)
 *   deliberately stays attached (a detach per call reset GIL fairness
 *   timers and let a hot reader loop starve the writer; v1.3 fix).
 *   Finalizer and dealloc cleanup keep the thread state attached.
 *
 *   Supported builds:
 *     - Regular CPython 3.12-3.15 (single interpreter).
 *     - Isolated subinterpreters with per-interpreter GIL (3.12+).
 *     - Free-threaded CPython 3.14t (Py_GIL_DISABLED=1): the module's
 *       PyModuleDef declares Py_mod_gil = Py_MOD_GIL_NOT_USED.
 *
 * Known Limitations:
 *   - Timelog is in-memory. close() discards all records, flushed or not.
 *     flush() only materializes pending writes for readers while the log is
 *     open. The binding tracks inserted handles and releases Python objects
 *     during close().
 *
 * See: docs/python-api.md
 *      docs/internals/components/python-binding-architecture.md
 */

#ifndef TL_PY_TIMELOG_H
#define TL_PY_TIMELOG_H

#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdatomic.h>
#include <stdint.h>

#include "timelog/timelog.h"
#include "timelogpy/py_handle.h"
#include "timelogpy/py_errors.h"
#include "timelogpy/py_module_state.h"

#include <stdatomic.h>
#include <stdint.h>

typedef struct tl_py_engine_ctx {
    _Atomic(uint64_t) refcnt;
    tl_timelog_t* tl;
} tl_py_engine_ctx_t;

/*===========================================================================
 * Busy Policy Enum
 *
 * Controls behavior when TL_EBUSY is returned from write operations.
 *
 * CRITICAL: TL_EBUSY from tl_append/tl_delete_* means the record/tombstone
 * WAS successfully inserted, but backpressure occurred. This is NOT a
 * failure - the data is in the engine.
 *
 * Note: tl_flush and tl_maint_step no longer return TL_EBUSY for a publish
 * conflict (F-044). Busy policy only applies to write operations.
 *
 * Policy options:
 * - RAISE:  Raise TimelogBusyError (record IS inserted)
 * - SILENT: Return success silently (record IS inserted)
 * - FLUSH:  Flush to relieve backpressure, return success (record IS inserted)
 *===========================================================================*/

typedef enum {
    TL_PY_BUSY_RAISE  = 0,  /**< Raise TimelogBusyError (record IS inserted) */
    TL_PY_BUSY_SILENT = 1,  /**< Return success silently */
    TL_PY_BUSY_FLUSH  = 2   /**< Flush to relieve backpressure, return success */
} tl_py_busy_policy_t;

/*===========================================================================
 * PyTimelog Type
 *
 * Python wrapper for tl_timelog_t* with lifetime management.
 *===========================================================================*/

typedef struct {
    PyObject_HEAD

    /**
     * Engine instance.
     * Set to NULL after close() to prevent use-after-free.
     *
     * Atomic so fast-path checks (CHECK_CLOSED) and the strict/best_effort
     * core-call paths can read without taking core_lock. Writes happen
     * under core_lock with memory_order_release.
     */
    _Atomic(tl_timelog_t*) tl;

    /**
     * Lifecycle state.
     * 0 = open, 1 = closed.
     * Set early in close() to prevent reentrancy.
     *
     * Atomic mirror of the lifecycle state so the fast-path unlocked
     * closed check is synchronized, not racy. Writers hold core_lock and
     * use memory_order_release; readers may use memory_order_acquire
     * without the lock.
     */
    _Atomic(uint8_t) closed;

    /**
     * 1 while __init__ / reopen() runs (F-005). Set by a compare-and-swap
     * from 0 before anything else, cleared on every return: a second
     * initializer (re-entrant from a conversion callback, or concurrent)
     * is refused instead of overwriting the first one's engine.
     */
    _Atomic(uint8_t) initializing;

    /**
     * Refcounted handle/lifetime context.
     * Iterators and PageSpan owner hooks hold independent references so GC
     * clearing a Timelog cannot invalidate active snapshot pins.
     *
     * Atomic, and mutated (set to NULL) only under core_lock: a mutation or
     * maintenance path captures an OWNED reference under core_lock before it
     * performs post-commit bookkeeping (live-tracking / retired drain) off the
     * lock, so a concurrent close() can neither null the field from under it
     * nor free the context while that bookkeeping is in flight. close() defers
     * the live-table teardown to the refcount destructor (refcnt -> 0), which
     * by definition runs with no other reference outstanding.
     */
    _Atomic(tl_py_handle_ctx_t*) handle_ctx;

    /**
     * Refcounted engine lifetime context.
     * Iterator snapshots and PageSpan owners hold independent references so
     * GC clearing a Timelog cannot free tl_timelog_t before their core
     * snapshots have been released.
     */
    tl_py_engine_ctx_t* engine_ctx;

    /**
     * Per-instance lock around every engine entry and lifecycle step. Held
     * only for short attached sections: never across a detach (F-002).
     */
    PyThread_type_lock core_lock;

    /**
     * The op token (F-002): one thread at a time runs a long engine call
     * (flush, compact, maint_step, stop_maintenance) detached WITHOUT
     * core_lock, so readers and getters keep running.
     * The holder sets op_busy under core_lock and holds op_lock for the
     * whole call; it clears op_busy, then releases op_lock, before it
     * re-attaches. Writers and lifecycle calls wait until op_busy is clear
     * (tl_py_lock_writable), so writes and long calls stay mutually
     * exclusive as the engine requires; readers never look at it. op_lock is
     * allocated next to core_lock, kept across reopen, freed in tp_dealloc.
     */
    _Atomic(uint8_t) op_busy;
    PyThread_type_lock op_lock;

    /** The process's fork count when __new__ made this object (F-030): a
     *  fork() child counts higher and refuses the log (TL_PY_FORKED). */
    uint32_t fork_gen;

    /**
     * The unit hint (F-216): 1 while the log, opened without time_unit, has
     * not warned that a timestamp looks like us or ns (tl_py_unit_check).
     * Stored under core_lock at every (re)open; read relaxed and cleared by
     * an exchange on the write paths, without core_lock.
     */
    _Atomic(uint8_t) unit_hint;

    /**
     * The count of opens (F-298): __init__ and each reopen() add one under
     * core_lock as they publish the engine; nothing resets it. extend()'s
     * stream reads it at its first commit and compares it under core_lock at
     * each later commit, and once more after its last drain: a change means
     * the rows it stored went with a closed log. On an error it reads it
     * before and after it releases the rows it did not store, and stakes the
     * open whose reopen makes the error false (F-445, F-452), which the
     * facade's _renote and _settle compare as the error leaves (F-423).
     */
    _Atomic(uint64_t) opens;

    /**
     * Config introspection (stored for Python access).
     * Set during init. `time_unit` is read on the append auto-timestamp hot
     * path (tl_py_now_ts) without core_lock, so it is atomic: written with
     * release at (re)open, read with acquire. `maint_mode` and `busy_policy`
     * are read without core_lock too (getters, __enter__, the busy path), so
     * they are relaxed atomics: a reopen racing them is misuse, but no torn
     * read (CP3-A-8).
     */
    _Atomic(tl_time_unit_t) time_unit;
    _Atomic(tl_maint_mode_t) maint_mode;

    /*
     * min_ts floor guard (single source of truth for the facade's min_ts).
     * has_min_ts_floor == 0 -> no guard; otherwise append() rejects ts <
     * min_ts_floor with ValueError. Set/cleared by facade __init__/reopen
     * through PyTimelog_init's _min_ts_floor (below): the facade makes no
     * store after the open, where another thread's close() and reopen()
     * could put it on the next engine (F-446). The private
     * _set_min_ts_floor() still stores it, with no lock and no open counted.
     * Read on the append hot path BEFORE core_lock, so both fields are
     * atomic: the writer stores min_ts_floor then has_min_ts_floor (release);
     * a reader that loads has_min_ts_floor set (acquire), then min_ts_floor,
     * sees the bound stored with that flag or a later store. A reopen that
     * clears the floor stores 0 before the flag, so a write racing it can
     * see the flag still set with a bound of 0 that no open set (F-467).
     * Lifecycle/reopen races are outside the public serialization contract
     * below.
     *
     * PyTimelog_init takes the facade's floor as _min_ts_floor and publishes
     * it in the core_lock hold that publishes the engine, so extend()'s first
     * commit, which compares the floor under core_lock, finds the new engine
     * with its floor (F-298: extend() refuses a reopen with another min_ts
     * that its check or first commit sees). append() and bulk_append() read
     * the floor before core_lock: one can store into the new engine checked
     * against the floor it read before (F-459). A raw
     * open without it does NOT reset these: fresh tp_alloc memory is already
     * zeroed (no guard), and resetting would briefly expose a no-guard window
     * if an append raced a reopen. A class between the facade and the binding
     * that drops the keyword makes the facade's open such a raw one: the log
     * keeps the floor it had, none on a first open (F-458).
     */
    _Atomic(int) has_min_ts_floor;
    _Atomic(long long) min_ts_floor;

    /**
     * Backpressure policy.
     * Controls behavior when TL_EBUSY is returned.
     */
    _Atomic(tl_py_busy_policy_t) busy_policy;

    /**
     * The configured sealed_wait_ms (F-003). The engine is opened with
     * sealed_wait_ms = 0, so no write call waits inside it; a write that
     * returns TL_EBUSY waits up to bp_wait_ms in tl_wait_backpressure()
     * instead, under the op token, detached and without core_lock
     * (tl_py_unlock_after_write). Written and read under core_lock.
     */
    uint32_t bp_wait_ms;

    /**
     * Cumulative count of write-path TL_EBUSY events, regardless of
     * busy_policy ('silent'/'flush' otherwise leave backpressure invisible
     * to operators). Relaxed atomic; read via the busy_events property.
     */
    _Atomic(uint64_t) busy_events;

#ifdef TL_PY_MODULE_TEST_HOOKS
    _Atomic(uint64_t) test_core_lock_ops;   /**< test builds: core_lock acquisitions (Timelog._lock_stats) */
    _Atomic(uint64_t) test_core_lock_noted; /**< test builds: most payloads registered in one core_lock hold */
#endif

} PyTimelog;

/*===========================================================================
 * Type Object
 *===========================================================================*/

PyObject* TlPy_CreateTimelogType(PyObject* module);
int TlPyTimelog_Check(PyObject* op, const tl_py_module_state_t* st);

tl_py_engine_ctx_t* tl_py_engine_ctx_new(tl_timelog_t* tl);
void tl_py_engine_ctx_incref(tl_py_engine_ctx_t* ctx);
void tl_py_engine_ctx_decref(tl_py_engine_ctx_t* ctx);
void tl_py_engine_ctx_close(tl_py_engine_ctx_t* ctx, int allow_threads);

/**
 * Internal helper: acquire core lock and re-check closed state.
 * Returns 0 on success, -1 with exception set on closed.
 */
int tl_py_lock_checked(PyTimelog* self);

/*===========================================================================
 * Macros for Method Implementation
 *===========================================================================*/

/**
 * Check if timelog is closed and raise TimelogError if so.
 * Returns NULL on closed (for use in PyObject* returning methods).
 */
#define CHECK_CLOSED(self) \
    do { \
        if (atomic_load_explicit(&(self)->closed, memory_order_acquire) || \
            atomic_load_explicit(&(self)->tl, memory_order_acquire) == NULL) { \
            return TlPy_RaiseFromObjectFmt((PyObject*)(self), TL_ESTATE, \
                                           "Timelog is closed"); \
        } \
    } while (0)

/**
 * Check if timelog is closed and return -1 if so.
 * For use in methods returning int (like tp_init).
 */
#define CHECK_CLOSED_INT(self) \
    do { \
        if (atomic_load_explicit(&(self)->closed, memory_order_acquire) || \
            atomic_load_explicit(&(self)->tl, memory_order_acquire) == NULL) { \
            TlPy_RaiseFromObjectFmt((PyObject*)(self), TL_ESTATE, \
                                    "Timelog is closed"); \
            return -1; \
        } \
    } while (0)

#ifdef TL_PY_MODULE_TEST_HOOKS
#define TL_PY_NOTE_CORE_LOCK(self) \
    atomic_fetch_add_explicit(&(self)->test_core_lock_ops, 1, memory_order_relaxed)
/* Test seam (F-001): TL_PY_TEST_WAIT_HOLD_US keeps a free-threaded waiter that
 * just took the lock holding it that long, detached, as if it were preempted
 * between taking and releasing it. Read on every wait. */
#define TL_PY_TEST_WAIT_HOLD() tl_py_test_hold_env("TL_PY_TEST_WAIT_HOLD_US")
#else
#define TL_PY_NOTE_CORE_LOCK(self) ((void)0)
#define TL_PY_TEST_WAIT_HOLD() ((void)0)
#endif

/**
 * Wait until `lock` (core_lock or op_lock) is free, without keeping it.
 *
 * Free-threaded builds (F-001): wait detached. A waiter blocked attached holds
 * up every stop-the-world (gc.collect(), interpreter exit) for as long as the
 * holder keeps the lock, and an op_lock holder is detached in a long engine
 * call. The lock is released before re-attaching, so no thread re-attaches
 * owning it (a daemon frozen at re-attach during finalization would keep it).
 * GIL builds: wait attached, keeping the GIL. Every holder releases its lock
 * before it re-attaches, so the wait ends; and the waiter runs as soon as the
 * lock is free, before the releasing thread gets the GIL back, so it cannot be
 * starved (a detached wait starves or convoys behind the GIL: V-FIX-2,
 * FIXSTACK-2).
 */
#ifdef Py_GIL_DISABLED
#define TL_PY_WAIT_FREE(lock) \
    do { \
        Py_BEGIN_ALLOW_THREADS \
        PyThread_acquire_lock((lock), 1); \
        TL_PY_TEST_WAIT_HOLD(); \
        PyThread_release_lock((lock)); \
        Py_END_ALLOW_THREADS \
    } while (0)
#else
#define TL_PY_WAIT_FREE(lock) \
    do { \
        PyThread_acquire_lock((lock), 1); \
        PyThread_release_lock((lock)); \
    } while (0)
#endif

/**
 * Take core_lock. No-op if lock is NULL. Free-threaded builds never block on
 * it attached (TL_PY_WAIT_FREE); GIL builds keep the plain blocking acquire,
 * since no holder keeps core_lock across a detach.
 */
#ifdef Py_GIL_DISABLED
#define TL_PY_LOCK(self) \
    do { \
        if ((self)->core_lock) { \
            while (!PyThread_acquire_lock((self)->core_lock, 0)) { \
                TL_PY_WAIT_FREE((self)->core_lock); \
            } \
            TL_PY_NOTE_CORE_LOCK(self); \
        } \
    } while (0)
#else
#define TL_PY_LOCK(self) \
    do { \
        if ((self)->core_lock) { \
            PyThread_acquire_lock((self)->core_lock, 1); \
            TL_PY_NOTE_CORE_LOCK(self); \
        } \
    } while (0)
#endif

#define TL_PY_UNLOCK(self) \
    do { \
        if ((self)->core_lock) { \
            PyThread_release_lock((self)->core_lock); \
        } \
    } while (0)

/**
 * Non-blocking core_lock acquire. Evaluates to nonzero on success.
 * GIL builds only, for tp_traverse: a collection holds the GIL and must not
 * wait for core_lock. Free-threaded builds traverse without the lock (F-001):
 * a detached waiter can take core_lock while the world is stopped.
 */
#define TL_PY_TRYLOCK(self) \
    ((self)->core_lock \
         ? (PyThread_acquire_lock((self)->core_lock, 0) == 1) \
         : 1)

#endif /* TL_PY_TIMELOG_H */
