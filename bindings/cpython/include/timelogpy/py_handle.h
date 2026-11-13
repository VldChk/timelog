/**
 * @file py_handle.h
 * @brief Python handle and lifetime management subsystem
 *
 * This module provides the handle encoding/decoding and lifetime management
 * for storing CPython objects as tl_handle_t values in Timelog.
 *
 * Key responsibilities:
 * - Encode PyObject* to tl_handle_t and decode back
 * - Track active snapshot pins to prevent premature release
 * - Queue retired objects for deferred DECREF via lock-free stack
 * - Drain retired objects on the owning interpreter once no reader opened
 *   between an object's first insert and its record's physical removal is
 *   still open (the interval gate, see pin_epoch below)
 * - Track live handles (multiset) to release all objects on close()
 *
 * Thread safety:
 * - on_drop callback: called on any engine thread that drops records (the
 *   worker, a flush() or maint_step() caller, or the writer inside a write
 *   that seals), with no thread state assumed: NO Python C-API
 * - drain: called on the owning interpreter with an attached Python thread state
 * - pins: a list of live pins (stamped by pin_epoch) under pin_lock, plus an
 *   atomic count of open readers that close() and reopen() consult
 *
 * Holder rule (pin_lock, live_lock): a section under either lock is pure C. It
 * runs no Python (no Py_DECREF, warning or Python allocator), never detaches or
 * re-attaches its thread state, takes no critical section and no other lock.
 * Waiters wait attached (py_compat.h, F-167): until the holder releases, a
 * waiter holds up every stop-the-world, so keep the sections short.
 * Lock order: core_lock -> pin_lock (a reader's pin entry, in the hold that
 * acquires its snapshot), core_lock -> live_lock (a write's registration of at
 * most TL_PY_NOTE_CHUNK payloads, in the hold of its engine insert, F-173) and
 * core_lock -> op_lock (taken at the start of a long call; an op_lock holder
 * takes no binding lock, so it is a leaf). pin_lock and live_lock are leaves.
 *
 * See: docs/internals/components/python-binding-architecture.md
 *      docs/errors-and-retry-semantics.md
 */

#ifndef TL_PY_HANDLE_H
#define TL_PY_HANDLE_H

#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include "timelog/timelog.h"
#include "timelogpy/py_compat.h"

#include <stdatomic.h>
#include <stdint.h>

typedef struct tl_py_live_entry tl_py_live_entry_t;

/*===========================================================================
 * Compile-Time Safety
 *===========================================================================*/

/**
 * Verify that pointers fit in tl_handle_t.
 * Required for safe PyObject* <-> tl_handle_t round-trip.
 */
_Static_assert(sizeof(void*) <= sizeof(tl_handle_t),
               "Pointer size exceeds tl_handle_t width");

/*===========================================================================
 * Handle Encoding/Decoding
 *
 * Guarantee: decode(encode(obj)) == obj for all valid PyObject* pointers.
 *===========================================================================*/

/**
 * Encode a PyObject pointer as a tl_handle_t.
 *
 * @param obj  Valid PyObject pointer (must not be NULL)
 * @return     Handle encoding the pointer
 */
static inline tl_handle_t tl_py_handle_encode(PyObject* obj) {
    return (tl_handle_t)(uintptr_t)obj;
}

/**
 * Decode a tl_handle_t back to a PyObject pointer.
 *
 * @param h  Handle previously created by tl_py_handle_encode
 * @return   Original PyObject pointer
 */
static inline PyObject* tl_py_handle_decode(tl_handle_t h) {
    return (PyObject*)(uintptr_t)h;
}

/*===========================================================================
 * Drop Node (Lock-Free Stack Element)
 *
 * Used to queue retired PyObjects for deferred DECREF.
 * Allocated in on_drop callback, freed in drain.
 *===========================================================================*/

/* One per removed record while its payload waits: 24 bytes, a 32-byte malloc
 * chunk on 64-bit glibc (F-170: the CP1 node carried the insert epoch too, 48).
 * The drain looks the epoch up per chunk instead: a blocked node is gated
 * again when its pin exits. */
typedef struct tl_py_drop_node {
    struct tl_py_drop_node* next;   /**< Intrusive list link */
    PyObject*               obj;    /**< Object to DECREF */
    uint64_t                stamp;  /**< pin_epoch when on_drop pushed the node */
} tl_py_drop_node_t;
_Static_assert(sizeof(tl_py_drop_node_t) == 2 * sizeof(void*) + sizeof(uint64_t),
               "F-170: the retired node is two pointers and a stamp: 24 bytes on 64-bit, 32 per retained record");

/**
 * One live snapshot pin. Heap node, created by tl_py_pins_enter() and
 * destroyed by tl_py_pins_exit_and_maybe_drain(). All fields: pin_lock.
 * ponytail: one malloc per pin; embed the node in the holder if it ever shows up in a profile.
 */
typedef struct tl_py_pin {
    struct tl_py_pin*  prev;     /**< next older live pin */
    struct tl_py_pin*  next;     /**< next younger live pin */
    uint64_t           stamp;    /**< pin_epoch value assigned at entry (unique, increasing) */
    tl_py_drop_node_t* blocked;  /**< retired nodes whose release this pin currently blocks */
    tl_py_drop_node_t* blocked_tail;  /**< last of them: the exit hands the list back in O(1) */
} tl_py_pin_t;

/*===========================================================================
 * Handle Context (Per-Timelog State)
 *
 * Manages the lifetime of PyObjects stored in a Timelog instance.
 * Created during PyTimelog initialization, destroyed on close.
 *===========================================================================*/

typedef struct tl_py_handle_ctx {
    /**
     * Lifetime reference count for heap-allocated contexts.
     * PyTimelog, iterators, and PageSpan release hooks each hold refs.
     */
    _Atomic(uint64_t) refcnt;

    /**
     * True when this context was allocated by tl_py_handle_ctx_new().
     */
    uint8_t heap_allocated;

    /**
     * Interpreter that owns all PyObject references tracked by this context.
     * Drain/live-release paths must only DECREF while running on this
     * interpreter's attached Python thread state.
     */
    PyInterpreterState* interp;

    /**
     * Lock-free MPSC stack of retired objects awaiting DECREF.
     * Producers: any engine thread that drops records (on_drop callback)
     * Consumer: Python thread (drain function)
     */
    _Atomic(tl_py_drop_node_t*) retired_head;

    /**
     * Count of open readers. close() refuses and reopen() raises while it is
     * nonzero, the finalizer defers the engine close, teardown warns. The
     * drain does not consult it: the interval gate below decides.
     */
    _Atomic(uint64_t) pins;

    /**
     * Configuration: max objects to drain per call (0 = unlimited). A limited
     * drain also gates at most max(limit, 4096) claimed nodes per call.
     * Set during init, immutable after.
     */
    uint32_t drain_batch_limit;

    /**
     * Metrics: total objects retired (enqueued by on_drop).
     * Written by the on_drop callback's threads, read by Python thread.
     */
    _Atomic(uint64_t) retired_count;

    /**
     * Metrics: total objects drained (DECREF'd).
     * Written and read by Python thread only.
     */
    _Atomic(uint64_t) drained_count;

    /**
     * Metrics: allocation failures in on_drop callback. Each keeps a removed
     * payload alive until close(), whose release_all frees it: no UAF.
     */
    _Atomic(uint64_t) alloc_failures;

    /**
     * Reentrancy guard for drain path.
     * Prevents nested tl_py_drain_retired() calls via __del__ reentry.
     */
    atomic_flag drain_guard;
    _Atomic(int) drain_again;   /**< a drain found the guard taken: the holder takes another pass (cp12-a-1) */

    /**
     * Guards the pin list, the blocked lists hanging off pins and pin_epoch
     * increments. The drainer takes it to gate the nodes it claimed;
     * Py_DECREF always runs after unlocking.
     */
    tl_py_mutex_t pin_lock;

    /**
     * Interval gate (replaces "drain only when pins == 0").
     *
     * pin_epoch: +1 on every pin entry (under pin_lock); read lock-free by
     * on_drop (node stamp) and by writers (insert epoch).
     * A retired node may be released unless a LIVE pin P satisfies
     *     ins < P.stamp <= node.stamp
     * (ins: the pin_epoch of its payload's first live insert), i.e. P's
     * snapshot was taken after the record was inserted and before its removal
     * was published. Blocked nodes hang off the youngest such pin; when it
     * exits they go back to the retired stack and the drain gates them again.
     * Only pins still live can block them then: a pin entered after a node was
     * stamped never can.
     */
    _Atomic(uint64_t) pin_epoch;
    struct tl_py_pin* pin_head;   /**< oldest live pin; pin_lock */
    struct tl_py_pin* pin_tail;   /**< youngest live pin; pin_lock */

    /* The drainer's own lists (written only under drain_guard; atomic so the
     * drain's fast path may peek without it): */
    _Atomic(tl_py_drop_node_t*) pending;    /**< claimed, not gated yet (a limited drain's rest) */
    _Atomic(tl_py_drop_node_t*) ready_head; /**< gated releasable, not yet DECREF'd (a limited drain's rest) */
    tl_py_drop_node_t* ready_tail;

    /**
     * Live handle tracking (multiset by pointer identity): one entry per
     * distinct payload with its record count, in first-insert order
     * (F-105), so close() can DECREF every remaining reference and
     * tp_traverse can report them. Sized from the live payloads (F-095):
     * a rebuild drops the entries of payloads whose count fell to 0.
     *
     * MUTATION is protected by `live_lock`; no Py_DECREF runs under it (a
     * __del__ that touched the same context would otherwise deadlock).
     *
     * READING happens WITHOUT the lock: tp_traverse is a single
     * registered lock-free walk (it must never park or allocate — a
     * frozen thread during a free-threaded stop-the-world collection can
     * hold live_lock or even the libc arena lock forever; the v1.2 FT
     * deadlock). The table lives in a single allocation published via an
     * atomic pointer (`live_tab`); a replaced table is freed at once when
     * no walker is registered, else it waits on `retired_tables` for a
     * rebuild that sees none, for release_all or for ctx teardown. See
     * `traverse_readers` below for the lifetime handshake.
     */
    _Atomic(struct tl_py_live_table*) live_tab;
    struct tl_py_live_table* retired_tables;
    size_t                  live_len;   /**< distinct live payloads */
    /**
     * Count of in-flight lock-free tp_traverse walkers. While nonzero,
     * drains DEFER their Py_DECREFs to their next call (the leftovers stay
     * on ready_head), release_all and tl_py_live_unnote_n wait, and a
     * rebuild keeps the table it replaced, so neither a borrowed obj
     * pointer a walker observed nor the table it walks can be freed
     * mid-visit. Walkers never park, so the counter is transient by
     * construction.
     */
    _Atomic(size_t)         traverse_readers;

    /**
     * Lock protecting the live-handle table (entries, index, len, retired
     * tables). Mandatory under free-threaded
     * builds; with a GIL it is never contended. Held ONLY around
     * bounded sections that mutate or scan the table (holder rule
     * above); never across Py_DECREF, warnings, weakref callbacks, or
     * any code that may execute Python.
     *
     * Lifetime invariant: no thread may be inside a live_lock-
     * protected section without holding a refcount on this ctx.
     * Refcount-zero destruction is guaranteed to happen only after
     * all such sections have unwound.
     */
    tl_py_mutex_t live_lock;

#ifdef TL_PY_MODULE_TEST_HOOKS
    uint32_t test_drain_hold_us;  /**< TL_PY_TEST_DRAIN_HOLD_US: pin_lock hold in the drain gate (F-001 seam) */
    _Atomic(uint64_t) test_pushes;  /**< retired-stack pushes, for Timelog._lock_stats() (F-212) */
    _Atomic(uint64_t) test_walked;  /**< live-table slots tp_traverse examined (F-105) */
    _Atomic(uint64_t) test_rebuilds;  /**< rebuilds that replaced a table, for Timelog._lock_stats() */
    _Atomic(uint64_t) test_shrinks;   /**< of them, to a smaller index */
    _Atomic(uint64_t) test_kept;      /**< rebuilds that kept what they replaced: a walker was registered */
#endif
} tl_py_handle_ctx_t;

/*===========================================================================
 * Lifecycle API
 *===========================================================================*/

/**
 * Initialize a handle context.
 *
 * @param ctx               Context to initialize (must be valid pointer)
 * @param drain_batch_limit Max objects per drain (0 = unlimited)
 * @return TL_OK on success
 */
tl_status_t tl_py_handle_ctx_init(tl_py_handle_ctx_t* ctx,
                                   uint32_t drain_batch_limit);

/**
 * Allocate and initialize a refcounted handle context.
 *
 * @param drain_batch_limit Max objects per drain (0 = unlimited)
 * @return New context with refcount 1, or NULL with MemoryError set
 */
tl_py_handle_ctx_t* tl_py_handle_ctx_new(uint32_t drain_batch_limit);

/**
 * Increment/decrement a refcounted handle context.
 */
void tl_py_handle_ctx_incref(tl_py_handle_ctx_t* ctx);
void tl_py_handle_ctx_decref(tl_py_handle_ctx_t* ctx);

#ifdef TL_PY_MODULE_TEST_HOOKS
/** Test seams (test builds only): sleep for the microseconds in env var `name`, if set. Pure C. */
void tl_py_test_hold_env(const char* name);
/** Test builds: the seam holds begun so far in this process (Timelog._test_holds()). */
uint64_t tl_py_test_holds_begun(void);
#endif

/**
 * Destroy a handle context.
 *
 * PRECONDITION: pins must be 0 and retired queue should be empty.
 * Call tl_py_drain_retired(ctx, 1) before destruction to clean up.
 *
 * @param ctx Context to destroy
 */
void tl_py_handle_ctx_destroy(tl_py_handle_ctx_t* ctx);

/*===========================================================================
 * Pin Tracking API
 *
 * Used to track active snapshots/iterators. A retired object is released
 * once no live pin can still see it (see pin_epoch above): a pin entered
 * after the record's insert and before its removal was published blocks it.
 *
 * Soundness invariant: pin entry and tl_snapshot_acquire happen in ONE
 * core_lock hold, and every insert samples its epoch no later than inside
 * the core_lock hold of the insert. Acquiring the snapshot after unlocking
 * would let a record appended in between carry ins >= P.stamp, so its
 * removal could be released while that snapshot still yields it.
 *===========================================================================*/

/**
 * Enter a pinned region (before snapshot acquire).
 *
 * PRECONDITION: the caller holds core_lock and acquires the snapshot in the
 * same hold (the soundness invariant above).
 *
 * @param ctx Handle context
 */
tl_py_pin_t* tl_py_pins_enter(tl_py_handle_ctx_t* ctx);  /* NULL = out of memory, no pin taken */

/**
 * Exit a pinned region (after snapshot release). Hands what this pin was
 * blocking back to the retired stack in O(1), so the drain gates it again
 * against the pins still live, then drains (every exit is a drain
 * opportunity).
 *
 * PRECONDITION: Caller runs on the owning interpreter with an attached
 * Python thread state (drain may run).
 *
 * @param ctx Handle context
 */
void tl_py_pins_exit_and_maybe_drain(tl_py_handle_ctx_t* ctx, tl_py_pin_t* pin);

/**
 * Get current pin count (for diagnostics/assertions).
 *
 * @param ctx Handle context
 * @return Current pin count
 */
uint64_t tl_py_pins_count(const tl_py_handle_ctx_t* ctx);

/*===========================================================================
 * On-Drop Callback
 *
 * Called on any engine thread that physically removes records: the worker,
 * a flush() or maint_step() caller, or the writer inside a write that seals.
 * Does NOT acquire GIL or call Python C-API. Enqueues to lock-free stack.
 *===========================================================================*/

/**
 * Callback invoked when a record is physically dropped.
 *
 * @param on_drop_ctx  The tl_py_handle_ctx_t* (from tl_config_t.on_drop_ctx)
 * @param ts           Timestamp of dropped record
 * @param handle       Handle of dropped record (encodes PyObject*)
 */
void tl_py_on_drop_handle(void* on_drop_ctx, tl_ts_t ts, tl_handle_t handle);

/*===========================================================================
 * Drain API
 *
 * Performs deferred DECREF on retired objects. Must be called on the owning
 * interpreter with an attached Python thread state.
 *===========================================================================*/

/**
 * Drain retired objects, performing DECREF for each.
 *
 * PRECONDITION: Caller runs on the owning interpreter with an attached
 * Python thread state.
 *
 * Behavior:
 * - force=0: releases, up to drain_batch_limit objects (0 = all), the
 *   retired objects that no live pin can still see; the rest stay blocked
 *   on the pin that sees them. Immortal objects are released at once (their
 *   Py_DECREF does nothing). A limited drain gates at most
 *   max(drain_batch_limit, 4096) claimed objects per call; the rest wait,
 *   claimed, for the next call.
 * - force=1: releases everything, blocked objects included (teardown only)
 *
 * @param ctx   Handle context
 * @param force If true, ignore live pins (use only on close)
 * @return Number of objects drained
 */
size_t tl_py_drain_retired(tl_py_handle_ctx_t* ctx, int force);

/*===========================================================================
 * Live Handle Tracking (Multiset)
 *
 * Tracking of inserted handles so close() can DECREF all remaining objects
 * even if they were never tombstoned/compacted. Exact: a write registers its
 * payloads before its engine insert, and a table that cannot grow fails the
 * write with nothing stored (F-092, F-158).
 *===========================================================================*/

/** Most payloads a write registers in one live_lock hold (F-211). */
#define TL_PY_NOTE_CHUNK 4096

/**
 * Register n inserted payloads (increments their counts) under ONE live_lock
 * hold, all or nothing; the table grows only by the entries they can add
 * (F-208). The 32-bit index holds at least 2^31 distinct live payloads: a
 * rebuild for more fails with TL_ENOMEM (MemoryError, "out of memory", and
 * this call registers nothing), while a table already larger keeps taking
 * payloads up to its 2/3 load. A write of at most
 * TL_PY_NOTE_CHUNK payloads calls it inside the
 * core_lock hold of its engine insert, before the insert (lock order
 * core_lock -> live_lock, F-092, F-173); a larger write calls it chunk by
 * chunk before taking core_lock (F-211). grow == 0: if the payloads need a
 * rebuild (O(the table)): no room for them, or, after deletes, a table under
 * 1/16 live that this write shrinks (F-095), register none and return
 * TL_EBUSY; the writer then releases core_lock, rebuilds the table with
 * tl_py_live_reserve() and tries again with grow == 1. Must be called on the
 * owning interpreter with an attached Python thread state.
 *
 * @return TL_OK, TL_EBUSY (grow == 0 only), or TL_ENOMEM when the table
 *         cannot grow. On failure nothing is registered.
 */
tl_status_t tl_py_live_note_n(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n,
                              uint64_t ins_epoch, int grow);

/**
 * Rebuild the live table if a write of objs[0..n) needs it (no room, or a
 * shrink after deletes), so that they fit without one. Pure C under
 * live_lock; called with no other lock held.
 */
tl_status_t tl_py_live_reserve(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n);

#ifdef TL_PY_MODULE_TEST_HOOKS
/** Test builds: the live table's capacity (Timelog._lock_stats). */
size_t tl_py_test_live_cap(tl_py_handle_ctx_t* ctx);
/** Test builds: the next live-table growth fails as if its malloc did (F-158). */
void tl_py_test_fail_next_live_growth(void);
/** Test builds: while on, every malloc of py_handle.c fails (F-008). */
void tl_py_test_fail_allocations(int on);
/** Test builds: the mallocs py_handle.c has made so far in this process, failed ones included (F-008). */
uint64_t tl_py_test_malloc_calls(void);
/** Test builds (F-261): 1 when the armed fault seam fails this call (an engine allocation, a malloc of py_handle.c,
 *  an iterator step). */
int tl_py_test_fault(void);
/** Test builds: arm the seam at permille with a seed (0 disarms); returns the faults fired since the last arm. */
uint64_t tl_py_test_faults_arm(uint64_t seed, unsigned permille);
/** Test builds: the allocator each log gets at open, asking tl_py_test_fault. */
extern const tl_allocator_t tl_py_test_fault_allocator;
#endif

/**
 * Current pin epoch. Writers MUST sample it no later than inside the
 * core_lock section of the engine insert (never after the unlock) and pass
 * it to tl_py_live_note_n(): a pin with stamp <= the sample finished its own
 * core_lock section (pin entry + snapshot acquisition) before the insert and
 * provably cannot see the record. tl_py_prenote_and_lock samples it inside
 * that section for a write of at most TL_PY_NOTE_CHUNK payloads, and before
 * it for a larger one (F-211): earlier is conservative.
 */
static inline uint64_t tl_py_pin_epoch_now(tl_py_handle_ctx_t* ctx) {
    return ctx != NULL
        ? atomic_load_explicit(&ctx->pin_epoch, memory_order_seq_cst) : 0;
}

/**
 * Record that a handle was physically dropped: O(1), one live_lock hold,
 * no rebuild (a drop that leaves the table under 1/16 live leaves the
 * shrink to the next write, CP6C-A-2). A payload whose count reaches 0
 * leaves a hole that a walker may still be reading through: the caller
 * waits until traverse_readers is 0 before its Py_DECREF, as the drain
 * and tl_py_live_unnote_n do. Must be called on the owning interpreter
 * with an attached Python thread state.
 */
void tl_py_live_note_drop(tl_py_handle_ctx_t* ctx, PyObject* obj);

/**
 * Undo n registrations made by tl_py_live_note_n for payloads the engine
 * rejected, then wait out any in-flight lock-free tp_traverse walker, so the
 * caller may Py_DECREF them. Same preconditions as tl_py_live_note_drop.
 */
void tl_py_live_unnote_n(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n);

/**
 * Release all remaining tracked objects (DECREF counts) and free the table:
 * detached under live_lock, released with no lock held, and nothing is
 * allocated (F-008). Must be called on the owning interpreter with an
 * attached Python thread state.
 */
void tl_py_live_release_all(tl_py_handle_ctx_t* ctx);

/**
 * GC traversal helper: visit all Python objects currently referenced by ctx.
 *
 * Single registered lock-free walk: never parks, never allocates, calls no
 * Python C-API, and is valid WITHOUT an attached thread state (it runs
 * during late-finalization GC too). Borrowed-pointer lifetime is guaranteed
 * by the traverse_readers handshake (drains defer Py_DECREFs, release_all
 * waits). The caller must hold a ctx refcount across the call, or (free-
 * threaded PyTimelog_traverse) run under stop-the-world, which keeps the
 * attached-only ctx teardown from running.
 */
int tl_py_handle_ctx_traverse(tl_py_handle_ctx_t* ctx, visitproc visit, void* arg);

/*===========================================================================
 * Metrics API
 *===========================================================================*/

/**
 * Get count of objects currently in retired queue.
 *
 * Note: This is approximate (retired_count - drained_count).
 *
 * @param ctx Handle context
 * @return Approximate queue length
 */
uint64_t tl_py_retired_queue_len(const tl_py_handle_ctx_t* ctx);

/**
 * Get count of allocation failures in on_drop. Each keeps a removed payload
 * alive until close().
 *
 * @param ctx Handle context
 * @return Allocation failure count
 */
uint64_t tl_py_alloc_failures(const tl_py_handle_ctx_t* ctx);

#endif /* TL_PY_HANDLE_H */
