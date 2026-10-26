/**
 * @file py_handle.c
 * @brief Python handle and lifetime management subsystem implementation
 *
 * Implements the mechanism for storing CPython objects as
 * tl_handle_t values with correct lifetime management.
 *
 * Key design decisions:
 * - Lock-free Treiber stack for retired object queue (MPSC pattern)
 * - Interval gate: a retired object waits only for the live pins that can
 *   still see it (snapshot taken after its insert, before its removal)
 * - on_drop callback does NOT acquire GIL or call Python C-API
 * - All Py_DECREF happens in drain() on the owning interpreter's attached
 *   Python thread state
 *
 * Memory ordering model:
 * - pin_epoch: seq_cst fetch_add on pin entry (under pin_lock), so a node
 *   stamped below a pin's stamp was pushed before that pin's snapshot
 * - pin list, blocked lists: under pin_lock
 * - pending and ready lists: the drainer's, ordered between drainers by
 *   drain_guard (acquire test-and-set, release clear)
 * - Stack push CAS: ACQ_REL (make node fields visible and chain producers)
 * - Stack exchange (drain): ACQ_REL (see all pushed nodes)
 */

#include "timelogpy/py_handle.h"

#include <assert.h>   /* assert for debug checks */
#include <inttypes.h> /* PRIu64 for portable uint64_t formatting */
#include <stdio.h>    /* fprintf, stderr */
#include <stdlib.h>   /* malloc, free - NOT Python allocators in on_drop */

#ifdef MS_WINDOWS
#  include <windows.h>
static void tl_py_cpu_yield(void) { Sleep(0); }
#else
#  include <sched.h>
static void tl_py_cpu_yield(void) { sched_yield(); }
#endif

/* Contended path of TL_PY_MUTEX_LOCK (py_compat.h): spin on a plain load, so
 * waiters do not bounce the cache line, and yield, so a preempted holder gets
 * the CPU back. The thread state stays attached throughout (F-167). */
void tl_py_mutex_wait(tl_py_mutex_t* m)
{
    do {
        while (atomic_load_explicit(&m->held, memory_order_relaxed) != 0) {
            tl_py_cpu_yield();
        }
    } while (atomic_exchange_explicit(&m->held, 1, memory_order_acquire) != 0);
}

#ifdef TL_PY_MODULE_TEST_HOOKS
/* Test seam (F-001; test builds only, never wheels): TL_PY_TEST_DRAIN_HOLD_US
 * makes the drain hold pin_lock that long in its gate, as if the drainer were
 * preempted there. Read once per context, in tl_py_handle_ctx_init. */
#  include <time.h>
#  ifdef MS_WINDOWS
static void tl_py_test_hold(uint32_t us) { if (us != 0) { Sleep((DWORD)((us + 999) / 1000)); } }
#  else
static void tl_py_test_hold(uint32_t us)
{
    if (us != 0) {
        struct timespec ts = { (time_t)(us / 1000000), (long)(us % 1000000) * 1000L };
        nanosleep(&ts, NULL);
    }
}
#  endif

void tl_py_test_hold_env(const char* name)
{
    const char* hold = getenv(name);
    tl_py_test_hold(hold != NULL ? (uint32_t)strtoul(hold, NULL, 10) : 0);
}

/* Test seam (F-158): the next live-table growth fails as if its calloc did. */
static atomic_int tl_py_test_fail_growth;

void tl_py_test_fail_next_live_growth(void)
{
    atomic_store_explicit(&tl_py_test_fail_growth, 1, memory_order_relaxed);
}

/* Acquisitions and the longest hold of each binding mutex, for
 * Timelog._lock_stats(). Written only by the holder. A hold is timed in the
 * holder's CPU time where the platform has a thread clock, so a holder the OS
 * preempts does not look like a long hold (benchmarks/lock_probes.py compares
 * holds across sizes). */
static uint64_t tl_py_test_now_ns(void)
{
    struct timespec ts;
#  ifdef CLOCK_THREAD_CPUTIME_ID
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
#  else
    timespec_get(&ts, TIME_UTC);
#  endif
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

void tl_py_mutex_note_lock(tl_py_mutex_t* m)
{
    atomic_fetch_add_explicit(&m->ops, 1, memory_order_relaxed);
    m->since_ns = tl_py_test_now_ns();
}

void tl_py_mutex_note_unlock(tl_py_mutex_t* m)
{
    uint64_t held = tl_py_test_now_ns() - m->since_ns;
    if (held > atomic_load_explicit(&m->max_hold_ns, memory_order_relaxed)) {
        atomic_store_explicit(&m->max_hold_ns, held, memory_order_relaxed);
    }
}
#endif

/*===========================================================================
 * Live Handle Tracking (multiset)
 *===========================================================================*/

/* Hash table entry states */
#define TL_PY_LIVE_EMPTY     0
#define TL_PY_LIVE_FULL      1
#define TL_PY_LIVE_TOMBSTONE 2

/* Entry publication contract (enables the lock-free tp_traverse fallback):
 *   - publish:   obj/count stores, THEN state -> FULL with release
 *   - retire:    state -> TOMBSTONE with release, THEN obj/count clears
 *   - count updates on existing entries are atomic RMW
 *   - retire stores and the lock-free reader's state loads are seq_cst so
 *     they order against the seq_cst traverse_readers gates (a reader that
 *     registers after a drain's gate observed zero is SC-ordered after the
 *     TOMBSTONE store and must skip the entry)
 * A reader that observes state==FULL therefore always sees a valid obj
 * whose strong reference cannot be released concurrently: removals require
 * live_lock, and every DECREF path gates on traverse_readers (drains defer,
 * release_all waits). Under-observation (missing an in-flight insert, or
 * seeing a TOMBSTONE for a not-yet-DECREF'd drop) only over-retains for one
 * GC cycle — never the unsound over-report direction. */
struct tl_py_live_entry {
    PyObject* _Atomic obj;
    _Atomic(uint64_t) count;
    uint64_t          epoch;   /* pin_epoch at the FIRST insert of this entry; live_lock */
    _Atomic(uint8_t)  state;
};

/* Single-allocation table, published via ctx->live_tab (release store).
 * Resized-out tables are chained on ctx->retired_tables and freed only at
 * ctx teardown, so a lock-free traverse can keep walking a stale table
 * safely. Memory cost is bounded by the doubling schedule (< 1x current). */
struct tl_py_live_table {
    struct tl_py_live_table* next_retired;
    size_t                   cap;
    struct tl_py_live_entry  e[];
};
typedef struct tl_py_live_table tl_py_live_table_t;

/*
 * The interpreter owning the currently-attached Python thread state, or NULL
 * if none is attached. On 3.13+ this asks the right free-threaded question
 * ("is a thread state attached?", via PyThreadState_GetUnchecked) rather than
 * "is the GIL held?" (PyGILState_Check), which does not track attachment under
 * Py_GIL_DISABLED. On 3.12 (no free-threaded build) the two are equivalent.
 * Used both to capture ctx->interp and to probe it, so the two never diverge.
 */
static PyInterpreterState* tl_py_current_interp_or_null(void)
{
    if (!Py_IsInitialized()) {
        return NULL;
    }
#if PY_VERSION_HEX >= 0x030D0000
    PyThreadState* ts = PyThreadState_GetUnchecked();
    return (ts != NULL) ? PyThreadState_GetInterpreter(ts) : NULL;
#else
    return PyGILState_Check() ? PyInterpreterState_Get() : NULL;
#endif
}

static int tl_py_attached_to_interp(const tl_py_handle_ctx_t* ctx)
{
    if (ctx == NULL) {
        return 0;
    }
    PyInterpreterState* cur = tl_py_current_interp_or_null();
    return cur != NULL && cur == ctx->interp;
}

/* Whether retired objects wait for a drain: pushed, claimed or left over (not
 * counting those blocked on live pins). Relaxed peeks; cast away const:
 * atomic_load does not modify. */
static int tl_py_drain_lists_nonempty(const tl_py_handle_ctx_t* ctx)
{
    tl_py_handle_ctx_t* c = (tl_py_handle_ctx_t*)ctx;
    return atomic_load_explicit(&c->retired_head, memory_order_relaxed) != NULL ||
           atomic_load_explicit(&c->pending, memory_order_relaxed) != NULL ||
           atomic_load_explicit(&c->ready_head, memory_order_relaxed) != NULL;
}

static void tl_py_handle_ctx_warn_unsafe_destroy(const tl_py_handle_ctx_t* ctx,
                                                 const char* reason)
{
    int remaining = tl_py_drain_lists_nonempty(ctx);
    uint64_t pins = atomic_load_explicit(
        (_Atomic(uint64_t)*)&ctx->pins, memory_order_relaxed);

    /* Pending Python-handle bookkeeping during interpreter finalization is
     * normal for documented no-context-manager usage (module-global log, no
     * close(), process exiting). There is no safe owning-interpreter drain at
     * that point, and the OS reclaims the process heap, so finalization stays
     * silent. Outside finalization, the same state is actionable and warns. */
    if (TL_PY_IS_FINALIZING()) {
        /* The process (or interpreter) is going away: the OS reclaims all
         * memory, so pending retired nodes / live handles are NOT leaks.
         * A populated retired queue here is the NORMAL outcome of the
         * documented retention pattern (cutoff+flush, worker compacts,
         * process exits) — warning on it paged users' log alerting
         * (v1.3 usability lab, three personas independently). Exit is
         * silent, full stop, matching docs/operations.md. */
        return;
    }

    if (remaining || ctx->live_len != 0 || pins != 0) {
        fprintf(stderr,
            "timelog: handle context destroyed outside interpreter "
            "finalization with %zu tracked object(s), %s pending deferred "
            "release(s), %" PRIu64 " active buffer pin(s) (%s). "
            "Call close() for deterministic release.\n",
            ctx->live_len,
            remaining ? "some" : "no",
            pins,
            reason);
    }
}

static size_t tl_py_live_hash_ptr(const void* ptr)
{
    uintptr_t x = (uintptr_t)ptr;
    /* Simple mix; sufficient for pointer keys */
    x ^= x >> 17;
    x *= (uintptr_t)0xed5ad4bbU;
    x ^= x >> 11;
    x *= (uintptr_t)0xac4c1b51U;
    x ^= x >> 15;
    return (size_t)x;
}

static tl_status_t tl_py_live_rehash(tl_py_handle_ctx_t* ctx, size_t new_cap)
{
    tl_py_live_table_t* old_tab = atomic_load_explicit(&ctx->live_tab,
                                                       memory_order_relaxed);

#ifdef TL_PY_MODULE_TEST_HOOKS
    if (atomic_exchange_explicit(&tl_py_test_fail_growth, 0, memory_order_relaxed)) {
        return TL_ENOMEM;
    }
#endif
    tl_py_live_table_t* tab = (tl_py_live_table_t*)calloc(
        1, sizeof(*tab) + new_cap * sizeof(tab->e[0]));
    if (tab == NULL) {
        return TL_ENOMEM;
    }
    tab->cap = new_cap;

    size_t new_len = 0;
    if (old_tab != NULL) {
        for (size_t i = 0; i < old_tab->cap; i++) {
            if (atomic_load_explicit(&old_tab->e[i].state,
                                     memory_order_relaxed)
                    == TL_PY_LIVE_FULL) {
                /* Reinsert into the not-yet-published table: plain-order
                 * stores are fine, the release below publishes them all. */
                PyObject* obj = old_tab->e[i].obj;
                uint64_t count = atomic_load_explicit(&old_tab->e[i].count,
                                                      memory_order_relaxed);
                size_t mask = new_cap - 1;
                size_t idx = tl_py_live_hash_ptr(obj) & mask;
                for (;;) {
                    tl_py_live_entry_t* e = &tab->e[idx];
                    if (atomic_load_explicit(&e->state,
                                             memory_order_relaxed)
                            == TL_PY_LIVE_EMPTY) {
                        e->obj = obj;
                        e->epoch = old_tab->e[i].epoch;
                        atomic_store_explicit(&e->count, count,
                                              memory_order_relaxed);
                        atomic_store_explicit(&e->state, TL_PY_LIVE_FULL,
                                              memory_order_relaxed);
                        new_len++;
                        break;
                    }
                    idx = (idx + 1) & mask;
                }
            }
        }
        /* A lock-free traverse may still be walking old_tab: never free it
         * here. Chain it; freed at ctx teardown. */
        old_tab->next_retired = ctx->retired_tables;
        ctx->retired_tables = old_tab;
    }

    ctx->live_len = new_len;
    ctx->live_tombstones = 0;
    atomic_store_explicit(&ctx->live_tab, tab, memory_order_release);

    return TL_OK;
}

/*
 * Push a [head..tail] sublist onto the lock-free retired stack (Treiber,
 * multi-producer). Used both by tl_py_on_drop_handle() (a single node, where
 * head==tail) and by the reader exit (the pin's blocked list, F-171 c).
 *
 * The CAS is ACQ_REL, not plain RELEASE: the acquire half makes each producer
 * synchronize-with the producer that published the head it links behind, so
 * all live nodes form a single happens-before chain that the draining consumer
 * (an ACQ_REL exchange) joins. A release-only CAS would leave deeper nodes
 * reachable only via the C11 release-sequence-through-RMW rule, which C++20
 * weakened and which ThreadSanitizer does not model -- surfacing a
 * (benign-under-strict-C11 but fragile) malloc/free race on node memory.
 * Weak CAS is fine since we loop on failure.
 */
static void
tl_py_retired_push(tl_py_handle_ctx_t* ctx,
                   tl_py_drop_node_t* head,
                   tl_py_drop_node_t* tail)
{
    if (head == NULL) {
        return;
    }

    tl_py_drop_node_t* current_head;
    do {
        current_head = atomic_load_explicit(
            &ctx->retired_head, memory_order_acquire);
        tail->next = current_head;
    } while (!atomic_compare_exchange_weak_explicit(
                &ctx->retired_head,
                &current_head,
                head,
                memory_order_acq_rel,
                memory_order_acquire));
}

static void
tl_py_end_drain(tl_py_handle_ctx_t* ctx)
{
    atomic_flag_clear_explicit(&ctx->drain_guard, memory_order_release);
}

/* Room for `needed` more entries at a load factor <= ~0.7 (tombstones
 * included). grow == 0: TL_EBUSY instead of the rehash (O(live)), so a writer
 * holding core_lock can grow the table after releasing it (F-173). */
static tl_status_t tl_py_live_ensure(tl_py_handle_ctx_t* ctx, size_t needed, int grow)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_relaxed);
    size_t cap = (tab != NULL) ? tab->cap : 0;
    if (cap != 0 && (ctx->live_len + ctx->live_tombstones + needed) * 10 <= cap * 7) {
        return TL_OK;
    }
    if (!grow) {
        return TL_EBUSY;
    }
    size_t new_cap = (cap != 0) ? cap : 32;
    tl_status_t st = TL_OK;
    do {   /* double at least once; a rehash drops the tombstones */
        if (new_cap > SIZE_MAX / 128) {
            st = TL_EOVERFLOW;
            break;
        }
        new_cap *= 2;
    } while ((ctx->live_len + needed) * 10 > new_cap * 7);
    if (st == TL_OK) {
        st = tl_py_live_rehash(ctx, new_cap);
    }
    if (st != TL_OK) {
        atomic_store_explicit(&ctx->live_tracking_failed, 1, memory_order_release);
    }
    return st;
}
/*===========================================================================
 * Compile-Time Validation
 *===========================================================================*/

/* LOAD-BEARING: the binding requires C11 atomics (MSVC wheels compile with
 * /experimental:c11atomics). This is the single guard enforcing it; keep it
 * even if this file is refactored, or MSVC builds without the flag fail
 * later and less legibly at the first _Atomic use. */
#if defined(__STDC_NO_ATOMICS__)
    #error "Compiler does not support C11 atomics"
#endif

/*===========================================================================
 * Lifecycle Implementation
 *===========================================================================*/

tl_status_t tl_py_handle_ctx_init(tl_py_handle_ctx_t* ctx,
                                   uint32_t drain_batch_limit)
{
    if (ctx == NULL) {
        return TL_EINVAL;
    }

    /* Initialize atomics */
    atomic_init(&ctx->refcnt, 1);
    ctx->heap_allocated = 0;
    ctx->interp = tl_py_current_interp_or_null();
    atomic_init(&ctx->retired_head, NULL);
    atomic_init(&ctx->pins, 0);
    atomic_init(&ctx->retired_count, 0);
    atomic_init(&ctx->drained_count, 0);
    atomic_init(&ctx->alloc_failures, 0);
    atomic_flag_clear_explicit(&ctx->drain_guard, memory_order_release);
    atomic_init(&ctx->pin_epoch, 0);
    ctx->pin_head = NULL;
    ctx->pin_tail = NULL;
    atomic_init(&ctx->pending, NULL);
    atomic_init(&ctx->ready_head, NULL);
    ctx->ready_tail = NULL;

    /* Store configuration (immutable after init) */
    ctx->drain_batch_limit = drain_batch_limit;
    atomic_init(&ctx->live_tab, NULL);
    ctx->retired_tables = NULL;
    ctx->live_len = 0;
    ctx->live_tombstones = 0;
    atomic_init(&ctx->traverse_readers, 0);
    atomic_init(&ctx->live_tracking_failed, 0);
#ifdef TL_PY_MODULE_TEST_HOOKS
    {
        const char* hold = getenv("TL_PY_TEST_DRAIN_HOLD_US");
        ctx->test_drain_hold_us = hold != NULL ? (uint32_t)strtoul(hold, NULL, 10) : 0;
    }
#endif

    tl_py_mutex_init(&ctx->pin_lock);
    tl_py_mutex_init(&ctx->live_lock);
    return TL_OK;
}

tl_py_handle_ctx_t* tl_py_handle_ctx_new(uint32_t drain_batch_limit)
{
    tl_py_handle_ctx_t* ctx = PyMem_Malloc(sizeof(*ctx));
    if (ctx == NULL) {
        PyErr_NoMemory();
        return NULL;
    }

    if (tl_py_handle_ctx_init(ctx, drain_batch_limit) != TL_OK) {
        PyMem_Free(ctx);
        PyErr_NoMemory();
        return NULL;
    }

    ctx->heap_allocated = 1;
    return ctx;
}

void tl_py_handle_ctx_incref(tl_py_handle_ctx_t* ctx)
{
    if (ctx == NULL) {
        return;
    }
#ifdef TL_PY_MODULE_TEST_HOOKS
    /* Test seam (F-174): TL_PY_TEST_INCREF_HOLD_US waits that long before the
     * increment, widening a caller's load-to-incref window. Read on every
     * call, so a test can switch it on mid-run. */
    tl_py_test_hold_env("TL_PY_TEST_INCREF_HOLD_US");
#endif
    atomic_fetch_add_explicit(&ctx->refcnt, 1, memory_order_relaxed);
}

void tl_py_handle_ctx_decref(tl_py_handle_ctx_t* ctx)
{
    if (ctx == NULL) {
        return;
    }

    uint64_t old_refcnt = atomic_fetch_sub_explicit(
        &ctx->refcnt, 1, memory_order_acq_rel);

#ifndef NDEBUG
    assert(old_refcnt > 0 && "handle context refcount underflow");
#endif

    if (old_refcnt != 1) {
        return;
    }

    /*
     * Final destruction should happen from an attached Python thread. If that
     * contract is violated, avoid Python C-API calls and leak Python refs
     * rather than risking a crash.
     */
    if (tl_py_attached_to_interp(ctx) &&
        tl_py_pins_count(ctx) == 0) {
        (void)tl_py_drain_retired(ctx, 1);
        tl_py_live_release_all(ctx);
    } else {
        const char* reason = "no attached Python thread state";
        if (tl_py_current_interp_or_null() != NULL) {
            reason = "wrong interpreter or active pins";
        }
        tl_py_handle_ctx_warn_unsafe_destroy(
            ctx,
            reason);
    }

    int heap_allocated = ctx->heap_allocated;
    tl_py_handle_ctx_destroy(ctx);
    if (heap_allocated) {
        PyMem_Free(ctx);
    }
}

void tl_py_handle_ctx_destroy(tl_py_handle_ctx_t* ctx)
{
    if (ctx == NULL) {
        return;
    }

    /* Warn on leaked resources (cannot DECREF without owning thread state). */
#ifndef NDEBUG
    if (!TL_PY_IS_FINALIZING()) {
        if (tl_py_drain_lists_nonempty(ctx)) {
            fprintf(stderr,
                "WARNING: tl_py_handle_ctx_destroy called with non-empty queue. "
                "Objects will leak.\n");
        }

        uint64_t pins = atomic_load_explicit(&ctx->pins, memory_order_relaxed);
        if (pins != 0) {
            fprintf(stderr,
                "WARNING: tl_py_handle_ctx_destroy called with pins=%" PRIu64 ". "
                "This indicates a snapshot/iterator leak.\n",
                pins);
        }

        if (ctx->live_len != 0) {
            fprintf(stderr,
                "WARNING: tl_py_handle_ctx_destroy called with %zu live objects. "
                "Did you forget to call tl_py_live_release_all()?\n",
                ctx->live_len);
        }
    }
#endif

    {
        tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                       memory_order_relaxed);
        free(tab);
        atomic_store_explicit(&ctx->live_tab, NULL, memory_order_relaxed);
        tl_py_live_table_t* r = ctx->retired_tables;
        while (r != NULL) {
            tl_py_live_table_t* next = r->next_retired;
            free(r);
            r = next;
        }
        ctx->retired_tables = NULL;
    }
    ctx->live_len = 0;
    ctx->live_tombstones = 0;
    atomic_store_explicit(&ctx->live_tracking_failed, 0,
                          memory_order_relaxed);
}

/*===========================================================================
 * Pin Tracking Implementation
 *
 * Memory ordering rationale:
 * - pin_epoch seq_cst: orders a pin's stamp against on_drop's node stamp
 * - pins count: open readers, consulted by close() and reopen() to defer or
 *   refuse (relaxed increment, release decrement, acquire read: F-177)
 *
 * Python thread-state requirement:
 * - pins_exit_and_maybe_drain must run on the owning interpreter with an
 *   attached thread state (it may call drain and DECREF Python objects).
 *===========================================================================*/

tl_py_pin_t* tl_py_pins_enter(tl_py_handle_ctx_t* ctx)
{
    /* libc malloc: runs under core_lock, must not touch Python state. */
    tl_py_pin_t* pin = (tl_py_pin_t*)malloc(sizeof(*pin));
    if (pin == NULL) {
        return NULL;
    }
    pin->next = NULL;
    pin->blocked = NULL;
    pin->blocked_tail = NULL;

    TL_PY_MUTEX_LOCK(&ctx->pin_lock);
    /* seq_cst: orders this entry against on_drop's stamp load, so a node
     * stamped below pin->stamp was pushed (hence unpublished) before the
     * snapshot this pin is about to take. */
    pin->stamp = atomic_fetch_add_explicit(&ctx->pin_epoch, 1,
                                           memory_order_seq_cst) + 1;
    pin->prev = ctx->pin_tail;
    if (ctx->pin_tail != NULL) {
        ctx->pin_tail->next = pin;
    } else {
        ctx->pin_head = pin;
    }
    ctx->pin_tail = pin;
    atomic_fetch_add_explicit(&ctx->pins, 1, memory_order_relaxed);
    TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);
    return pin;
}

void tl_py_pins_exit_and_maybe_drain(tl_py_handle_ctx_t* ctx, tl_py_pin_t* pin)
{
#ifndef NDEBUG
    assert((tl_py_attached_to_interp(ctx) ||
            TL_PY_IS_FINALIZING()) &&
           "tl_py_pins_exit_and_maybe_drain requires owning interpreter");
#endif

    TL_PY_MUTEX_LOCK(&ctx->pin_lock);
    if (pin->prev != NULL) {
        pin->prev->next = pin->next;
    } else {
        ctx->pin_head = pin->next;
    }
    if (pin->next != NULL) {
        pin->next->prev = pin->prev;
    } else {
        ctx->pin_tail = pin->prev;
    }

    /* What this pin was blocking goes back to the retired stack in O(1), and
     * the drain gates it again (F-171 c): only pins still live can block it,
     * since a pin entered after a node was stamped never can. Pushed before
     * the count drops, so whoever sees pins == 0 sees no node off a pin. */
    tl_py_retired_push(ctx, pin->blocked, pin->blocked_tail);

    uint64_t old_pins = atomic_fetch_sub_explicit(
        &ctx->pins, 1, memory_order_release);
#ifndef NDEBUG
    assert(old_pins > 0 &&
           "Pin underflow: exit called without matching enter");
#else
    (void)old_pins;
#endif
    TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);
    free(pin);

    /* EVERY pin exit is a drain opportunity (not only the last one). */
    if (tl_py_attached_to_interp(ctx)) {
        (void)tl_py_drain_retired(ctx, 0);
    }
}

uint64_t tl_py_pins_count(const tl_py_handle_ctx_t* ctx)
{
    /* Acquire pairs with the release decrement in pins_exit (F-177): a caller
     * that reads 0 and then frees the engine (close) or the context (reopen)
     * is ordered after the leaving reader's last use of them, e.g. the
     * tl_snapshot_release that reads tl->alloc. Cast away const: atomic_load
     * does not modify semantic state. */
    return atomic_load_explicit(
        (_Atomic(uint64_t)*)&ctx->pins,
        memory_order_acquire);
}

/*===========================================================================
 * On-Drop Callback Implementation
 *
 * CRITICAL CONSTRAINTS:
 * - Called from any thread invoking flush or compaction (NOT necessarily a Python thread)
 * - Does NOT hold the GIL
 * - Must NOT call any Python C-API functions
 * - Must NOT call back into Timelog APIs
 * - Must NOT block for extended periods
 *
 * Note: This is NOT async-signal-safe (uses malloc). It is only safe to
 * call from Timelog's flush or maintenance thread context.
 *
 * Implementation uses Treiber stack (lock-free LIFO):
 * 1. Allocate node with libc malloc (NOT Python allocator)
 * 2. Initialize node fields
 * 3. CAS loop to push onto stack head
 *===========================================================================*/

void tl_py_on_drop_handle(void* on_drop_ctx, tl_ts_t ts, tl_handle_t handle)
{
    (void)ts;  /* Fixed by the core on_drop contract; not stored. */

    if (on_drop_ctx == NULL) {
        /* Misconfiguration: callback registered without context. Silent fail. */
        return;
    }

    tl_py_handle_ctx_t* ctx = (tl_py_handle_ctx_t*)on_drop_ctx;

    /* libc malloc -- no GIL held, cannot use Python allocators. */
    tl_py_drop_node_t* node = (tl_py_drop_node_t*)malloc(sizeof(*node));
    if (node == NULL) {
        /* Leak the object rather than risk UAF without GIL. */
        atomic_fetch_add_explicit(&ctx->alloc_failures, 1, memory_order_relaxed);
        return;
    }

    /* Initialize fields before CAS publication. */
    node->obj = tl_py_handle_decode(handle);
    /* The record is already unpublished (on_drop fires after the publish),
     * so every pin entered from now on gets a stamp above this value. */
    node->stamp = atomic_load_explicit(&ctx->pin_epoch, memory_order_seq_cst);

    /* Single-node push (head == tail); ACQ_REL rationale in tl_py_retired_push. */
    tl_py_retired_push(ctx, node, node);

    /* Metrics counter (relaxed). */
    atomic_fetch_add_explicit(&ctx->retired_count, 1, memory_order_relaxed);
}

/*===========================================================================
 * Drain Implementation
 *
 * PRECONDITION: Caller runs on the owning interpreter with an attached
 * Python thread state.
 * Performs deferred Py_DECREF for retired objects on that thread.
 *===========================================================================*/

/* obj's live-table entry, or NULL. Caller holds live_lock. */
static tl_py_live_entry_t* tl_py_live_find_locked(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_relaxed);
    if (tab == NULL || tab->cap == 0) {
        return NULL;
    }
    size_t mask = tab->cap - 1;
    for (size_t idx = tl_py_live_hash_ptr(obj) & mask;; idx = (idx + 1) & mask) {
        tl_py_live_entry_t* e = &tab->e[idx];
        uint8_t state = atomic_load_explicit(&e->state, memory_order_relaxed);
        if (state == TL_PY_LIVE_EMPTY) {
            return NULL;
        }
        if (state == TL_PY_LIVE_FULL && e->obj == obj) {
            return e;
        }
    }
}

/* Epoch at which obj's live-table entry was first inserted; 0 ("assume
 * oldest") when there is no entry (tracking failure). Caller holds live_lock. */
static uint64_t tl_py_live_first_epoch_locked(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
    tl_py_live_entry_t* e = tl_py_live_find_locked(ctx, obj);
    return e != NULL ? e->epoch : 0;
}

#define TL_PY_GATE_CHUNK 4096   /* max nodes gated per pin_lock hold */

/* A claimed node while its chunk is gated. The node keeps no insert epoch
 * (F-170: 24 bytes), so the chunk looks the epochs up once and keeps them here. */
typedef struct {
    uint64_t           stamp;
    uint64_t           ins;
    tl_py_drop_node_t* node;
} tl_py_gate_slot_t;

static int tl_py_slot_newer_first(const void* a, const void* b)
{
    uint64_t x = ((const tl_py_gate_slot_t*)a)->stamp;
    uint64_t y = ((const tl_py_gate_slot_t*)b)->stamp;
    return (x < y) - (x > y);
}

static void tl_py_list_add(tl_py_drop_node_t** head, tl_py_drop_node_t** tail,
                           tl_py_drop_node_t* n)
{
    n->next = NULL;
    if (*tail != NULL) {
        (*tail)->next = n;
    } else {
        *head = n;
    }
    *tail = n;
}

/* Appends a whole list, O(its length): teardown only. */
static void tl_py_list_add_all(tl_py_drop_node_t** head, tl_py_drop_node_t** tail,
                               tl_py_drop_node_t* list)
{
    while (list != NULL) {
        tl_py_drop_node_t* next = list->next;
        tl_py_list_add(head, tail, list);
        list = next;
    }
}

size_t tl_py_drain_retired(tl_py_handle_ctx_t* ctx, int force)
{
#ifndef NDEBUG
    assert(tl_py_attached_to_interp(ctx) &&
           "tl_py_drain_retired requires owning interpreter");
#endif

    /* Fast path: nothing pushed, nothing claimed, nothing left over. */
    if (!force && !tl_py_drain_lists_nonempty(ctx)) {
        return 0;
    }
    /* One drainer at a time; also stops re-entry from a payload __del__.
     * pending and ready are the drainer's: nobody else writes them. */
    if (atomic_flag_test_and_set_explicit(&ctx->drain_guard,
                                          memory_order_acquire)) {
        return 0;
    }

    /* The previous call's leftovers go first. */
    tl_py_drop_node_t* rel_head = atomic_load_explicit(&ctx->ready_head,
                                                       memory_order_relaxed);
    tl_py_drop_node_t* rel_tail = ctx->ready_tail;
    tl_py_drop_node_t* todo = atomic_load_explicit(&ctx->pending,
                                                   memory_order_relaxed);
    atomic_store_explicit(&ctx->ready_head, NULL, memory_order_relaxed);
    ctx->ready_tail = NULL;

    if (force) {
        /* Teardown: everything goes, what live pins still block included. */
        tl_py_list_add_all(&rel_head, &rel_tail, todo);
        todo = NULL;
        tl_py_list_add_all(&rel_head, &rel_tail, atomic_exchange_explicit(
            &ctx->retired_head, NULL, memory_order_acq_rel));
        TL_PY_MUTEX_LOCK(&ctx->pin_lock);
        for (tl_py_pin_t* p = ctx->pin_head; p != NULL; p = p->next) {
            if (p->blocked != NULL) {
                if (rel_tail != NULL) { rel_tail->next = p->blocked; } else { rel_head = p->blocked; }
                rel_tail = p->blocked_tail;
                p->blocked = NULL;
                p->blocked_tail = NULL;
            }
        }
        TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);
    } else {
        /* 1. Claim what was pushed so far, once the previous claim is gated.
         *    No lock: a node's fate is decided against the pins live when its
         *    chunk is gated, and a pin entered after the node was stamped can
         *    never need it. */
        if (todo == NULL) {
            todo = atomic_exchange_explicit(&ctx->retired_head, NULL,
                                            memory_order_acq_rel);
        }

        /* 2. Gate, one chunk per pin_lock hold. A limited drain gates once the
         *    previous calls' releasable leftovers are gone, and then at most
         *    max(limit, chunk) nodes; the rest stay claimed for later calls
         *    (F-171 b). So a call costs O(limit), and one call in every
         *    max(limit, chunk) / limit O(max(limit, chunk)). */
        size_t limit = ctx->drain_batch_limit;
        size_t budget = limit == 0 ? SIZE_MAX
                      : rel_head != NULL ? 0
                      : limit > TL_PY_GATE_CHUNK ? limit : TL_PY_GATE_CHUNK;
        tl_py_gate_slot_t* slots = NULL;
        while (todo != NULL && budget != 0) {
            size_t want = budget < TL_PY_GATE_CHUNK ? budget : TL_PY_GATE_CHUNK;
            if (slots == NULL) {
                /* No later chunk is larger than the first. libc malloc, as
                 * for the nodes; out of memory leaves the nodes claimed. */
                size_t m = 0;
                for (tl_py_drop_node_t* t = todo; t != NULL && m < want; t = t->next) {
                    m++;
                }
                slots = (tl_py_gate_slot_t*)malloc(m * sizeof(*slots));
                if (slots == NULL) {
                    break;
                }
            }

            /* 2a. Take the chunk. An immortal payload needs no gate: its
             *     Py_DECREF does nothing, so no reader can lose it (F-170:
             *     None, small ints, constants stored many times). */
            size_t k = 0;
            for (size_t i = 0; i < want && todo != NULL; i++) {
                tl_py_drop_node_t* n = todo;
                todo = n->next;
                if (_Py_IsImmortal(n->obj)) {
                    tl_py_list_add(&rel_head, &rel_tail, n);
                } else {
                    slots[k].stamp = n->stamp;
                    slots[k].node = n;
                    k++;
                }
            }
            budget -= want;
            if (k == 0) {
                continue;
            }

            /* 2b. Insert epochs, one live_lock hold per chunk, never under
             *     pin_lock. The epoch is per payload object, not per record: a
             *     payload stored many times carries the epoch of its first live
             *     insert, so a reader opened since then keeps every removed
             *     record of that object (F-170). */
            TL_PY_MUTEX_LOCK(&ctx->live_lock);
            for (size_t i = 0; i < k; i++) {
                slots[i].ins = tl_py_live_first_epoch_locked(ctx, slots[i].node->obj);
            }
            TL_PY_MUTEX_UNLOCK(&ctx->live_lock);

            /* 2c. Newest stamp first, so the pin search below only steps back:
             *     O(chunk + pins) per hold. Claimed stamps are not monotone:
             *     producers race, and a closing reader's nodes come back among
             *     fresh ones. */
            size_t sorted = 1;
            while (sorted < k && slots[sorted - 1].stamp >= slots[sorted].stamp) {
                sorted++;
            }
            if (sorted < k) {
                qsort(slots, k, sizeof(*slots), tl_py_slot_newer_first);
            }

            /* 2d. Gate: the youngest live pin entered before a node was stamped
             *     blocks it if that pin's snapshot came after the payload's
             *     insert; every older pin came earlier still. */
            TL_PY_MUTEX_LOCK(&ctx->pin_lock);
#ifdef TL_PY_MODULE_TEST_HOOKS
            tl_py_test_hold(ctx->test_drain_hold_us);
#endif
            tl_py_pin_t* p = ctx->pin_tail;
            size_t steps = 0;   /* pin-list steps of this hold: at most the live pins (F-171 a, F-212) */
            for (size_t i = 0; i < k; i++) {
                while (p != NULL && p->stamp > slots[i].stamp) {
                    p = p->prev;
                    steps++;
                }
                if (p != NULL && p->stamp > slots[i].ins) {
                    /* p's snapshot may hold the record */
                    tl_py_list_add(&p->blocked, &p->blocked_tail, slots[i].node);
                } else {
                    tl_py_list_add(&rel_head, &rel_tail, slots[i].node);
                }
            }
            TL_PY_MUTEX_NOTE_STEPS(&ctx->pin_lock, steps);
            TL_PY_MUTEX_UNLOCK(&ctx->pin_lock);
        }
        free(slots);
    }

    /* 3. Release, with no lock held (Py_DECREF may run arbitrary Python). */
    size_t count = 0;
    uint32_t batch_limit = force ? 0 : ctx->drain_batch_limit;
    while (rel_head != NULL) {
        if (batch_limit != 0 && count >= batch_limit) {
            break;
        }
        /* A lock-free tp_traverse walker may hold a borrowed pointer to the
         * object we are about to release: defer (non-force) or wait (force). */
        if (atomic_load_explicit(&ctx->traverse_readers,
                                 memory_order_acquire) != 0) {
            if (!force) {
                break;
            }
            while (atomic_load_explicit(&ctx->traverse_readers,
                                        memory_order_acquire) != 0) {
                tl_py_cpu_yield();
            }
        }

        tl_py_drop_node_t* node = rel_head;
        rel_head = node->next;

        tl_py_live_note_drop(ctx, node->obj);

        /* Second reader gate, after the table drop and before the DECREF
         * (same handshake as before the gate change). */
        while (atomic_load_explicit(&ctx->traverse_readers,
                                    memory_order_seq_cst) != 0) {
            tl_py_cpu_yield();
        }

        Py_DECREF(node->obj);
        free(node);
        count++;
    }

    /* Batch limit / walker deferral: the leftovers, and what was claimed but
     * not gated, wait for the next call. O(1): no re-walk of the backlog. */
    if (rel_head != NULL) {
        ctx->ready_tail = rel_tail;
    }
    atomic_store_explicit(&ctx->ready_head, rel_head, memory_order_relaxed);
    atomic_store_explicit(&ctx->pending, todo, memory_order_relaxed);

    if (count != 0) {
        atomic_fetch_add_explicit(&ctx->drained_count, count,
                                  memory_order_relaxed);
    }
    tl_py_end_drain(ctx);
    return count;
}

/*===========================================================================
 * Live Handle Tracking (multiset) Implementation
 *
 * The _locked helpers contain the pure table operations; callers must hold
 * ctx->live_lock. The public _note_* wrappers take the lock around them.
 *
 * Hard rule: no Py_DECREF, warning, weakref callback or any other code
 * that may execute Python may run while live_lock is held — otherwise a
 * __del__ that touches the same context would deadlock or reenter the
 * table mid-mutation. release_all and traverse therefore build a local
 * array of strong references under the lock, then drop the lock before
 * Py_DECREF or visit() touches each entry.
 *===========================================================================*/

/* The caller made room (tl_py_live_ensure). */
static void tl_py_live_insert_locked(tl_py_handle_ctx_t* ctx, PyObject* obj,
                                     uint64_t ins_epoch)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_relaxed);
    size_t mask = tab->cap - 1;
    size_t idx = tl_py_live_hash_ptr(obj) & mask;
    size_t first_tombstone = (size_t)-1;

    for (;;) {
        tl_py_live_entry_t* e = &tab->e[idx];
        uint8_t state = atomic_load_explicit(&e->state, memory_order_relaxed);
        if (state == TL_PY_LIVE_EMPTY) {
            if (first_tombstone != (size_t)-1) {
                e = &tab->e[first_tombstone];
                ctx->live_tombstones--;
            }
            /* Publication order for lock-free readers: obj and count are
             * visible BEFORE state flips to FULL (release). */
            e->obj = obj;
            e->epoch = ins_epoch;
            atomic_store_explicit(&e->count, 1, memory_order_relaxed);
            atomic_store_explicit(&e->state, TL_PY_LIVE_FULL,
                                  memory_order_release);
            ctx->live_len++;
            return;
        }
        if (state == TL_PY_LIVE_TOMBSTONE) {
            if (first_tombstone == (size_t)-1) {
                first_tombstone = idx;
            }
        } else if (e->obj == obj) {
            if (ins_epoch < e->epoch) {
                e->epoch = ins_epoch;   /* keep the oldest (most conservative) */
            }
            atomic_fetch_add_explicit(&e->count, 1, memory_order_relaxed);
            return;
        }
        idx = (idx + 1) & mask;
    }
}

static void tl_py_live_drop_locked(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_relaxed);
    if (tab == NULL || tab->cap == 0) {
        return;
    }
    size_t mask = tab->cap - 1;
    size_t idx = tl_py_live_hash_ptr(obj) & mask;

    for (;;) {
        tl_py_live_entry_t* e = &tab->e[idx];
        uint8_t state = atomic_load_explicit(&e->state, memory_order_relaxed);
        if (state == TL_PY_LIVE_EMPTY) {
            return;
        }
        if (state == TL_PY_LIVE_FULL && e->obj == obj) {
            uint64_t count = atomic_load_explicit(&e->count,
                                                  memory_order_relaxed);
            if (count > 1) {
                atomic_store_explicit(&e->count, count - 1,
                                      memory_order_relaxed);
                return;
            }
            /* Retire order for lock-free readers: state leaves FULL
             * (release) BEFORE obj/count are cleared, so a reader that saw
             * FULL never observes a wiped obj. The object itself stays
             * alive past this call: its Py_DECREF is deferred until after
             * live_lock is released. */
            atomic_store_explicit(&e->state, TL_PY_LIVE_TOMBSTONE,
                                  memory_order_seq_cst);
            e->obj = NULL;
            atomic_store_explicit(&e->count, 0, memory_order_relaxed);
            ctx->live_len--;
            ctx->live_tombstones++;
            return;
        }
        idx = (idx + 1) & mask;
    }
}

/* Room for every entry objs[0..n) can add (F-208): n when that fits as it is,
 * else the payloads without an entry yet, a pointer equal to its predecessor
 * skipped (an upper bound: a repeat further apart counts again). A batch of
 * one shared payload or of None needs one entry, not n. Caller holds live_lock. */
static tl_status_t tl_py_live_ensure_for(tl_py_handle_ctx_t* ctx, PyObject* const* objs,
                                         size_t n, int grow)
{
    if (tl_py_live_ensure(ctx, n, 0) == TL_OK) {
        return TL_OK;
    }
    size_t fresh = 0;
    for (size_t i = 0; i < n; i++) {
        fresh += (i == 0 || objs[i] != objs[i - 1]) && tl_py_live_find_locked(ctx, objs[i]) == NULL;
    }
    return tl_py_live_ensure(ctx, fresh, grow);
}

tl_status_t tl_py_live_note_n(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n,
                              uint64_t ins_epoch, int grow)
{
#ifndef NDEBUG
    assert(tl_py_attached_to_interp(ctx) &&
           "tl_py_live_note_n requires owning interpreter");
#endif

    if (ctx == NULL) {
        return TL_EINVAL;
    }

    TL_PY_MUTEX_LOCK(&ctx->live_lock);
    tl_status_t st = tl_py_live_ensure_for(ctx, objs, n, grow);   /* room for all: no insert fails */
    for (size_t i = 0; st == TL_OK && i < n; i++) {
        tl_py_live_insert_locked(ctx, objs[i], ins_epoch);
    }
    TL_PY_MUTEX_NOTE_STEPS(&ctx->live_lock, st == TL_OK ? n : 0);
    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);
    return st;
}

tl_status_t tl_py_live_reserve(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n)
{
    TL_PY_MUTEX_LOCK(&ctx->live_lock);
    tl_status_t st = tl_py_live_ensure_for(ctx, objs, n, 1);
    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);
    return st;
}

#ifdef TL_PY_MODULE_TEST_HOOKS
size_t tl_py_test_live_cap(tl_py_handle_ctx_t* ctx)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_acquire);
    return tab != NULL ? tab->cap : 0;
}
#endif

void tl_py_live_note_drop(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
#ifndef NDEBUG
    assert(tl_py_attached_to_interp(ctx) &&
           "tl_py_live_note_drop requires owning interpreter");
#endif

    if (ctx == NULL || obj == NULL) {
        return;
    }

    TL_PY_MUTEX_LOCK(&ctx->live_lock);
    tl_py_live_drop_locked(ctx, obj);
    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);
}

void tl_py_live_unnote_n(tl_py_handle_ctx_t* ctx, PyObject* const* objs, size_t n)
{
    if (ctx == NULL) {
        return;
    }
    for (size_t i = 0; i < n; i++) {
        tl_py_live_note_drop(ctx, objs[i]);
    }
    /* Same wait as the drain's release step: a walker that saw
     * an entry before the drop may still hold the borrowed pointer. */
    while (atomic_load_explicit(&ctx->traverse_readers,
                                memory_order_seq_cst) != 0) {
        tl_py_cpu_yield();
    }
}

void tl_py_live_release_all(tl_py_handle_ctx_t* ctx)
{
#ifndef NDEBUG
    assert(tl_py_attached_to_interp(ctx) &&
           "tl_py_live_release_all requires owning interpreter");
#endif

    if (ctx == NULL) {
        return;
    }

    PyObject** refs = NULL;
    size_t total = 0;

    /* Phase 1: collect strong refs under live_lock; clear the table.
     * The table allocation itself is NOT freed here (a lock-free traverse
     * may be walking it); it is reused, and finally freed at ctx teardown. */
    TL_PY_MUTEX_LOCK(&ctx->live_lock);
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_relaxed);
    if (tab == NULL) {
        TL_PY_MUTEX_UNLOCK(&ctx->live_lock);
        return;
    }

#ifndef NDEBUG
    if (atomic_load_explicit(&ctx->live_tracking_failed,
                             memory_order_acquire)) {
        fprintf(stderr,
            "WARNING: live handle tracking encountered allocation failures; "
            "some objects may leak.\n");
    }
#endif

    /* Two-pass: count the multiset total (live_len counts distinct
     * entries; total refs = sum of e->count over FULL entries). */
    size_t needed = 0;
    for (size_t i = 0; i < tab->cap; i++) {
        if (atomic_load_explicit(&tab->e[i].state, memory_order_relaxed)
                == TL_PY_LIVE_FULL) {
            needed += (size_t)atomic_load_explicit(&tab->e[i].count,
                                                   memory_order_relaxed);
        }
    }

    if (needed > 0) {
        /* libc malloc, not PyMem_*: the latter can acquire CPython's
         * internal allocator lock and reach back into Python state, which
         * is forbidden while we still hold live_lock. */
        refs = (PyObject**)malloc(needed * sizeof(PyObject*));
        if (refs == NULL) {
            /* OOM. We must not Py_DECREF under live_lock, so the only safe
             * option is to drop the entries here and let the payloads leak
             * until interpreter teardown. The ctx is being destroyed
             * anyway; the alternative is deadlock or UAF via __del__. */
            atomic_store_explicit(&ctx->live_tracking_failed, 1,
                                  memory_order_release);
            for (size_t i = 0; i < tab->cap; i++) {
                tl_py_live_entry_t* e = &tab->e[i];
                atomic_store_explicit(&e->state, TL_PY_LIVE_EMPTY,
                                      memory_order_seq_cst);
                e->obj = NULL;
                atomic_store_explicit(&e->count, 0, memory_order_relaxed);
            }
            ctx->live_len = 0;
            ctx->live_tombstones = 0;
            TL_PY_MUTEX_UNLOCK(&ctx->live_lock);
#ifndef NDEBUG
            fprintf(stderr,
                "WARNING: tl_py_live_release_all OOM during snapshot; "
                "deliberately leaked tracked PyObjects.\n");
#endif
            return;
        }
    }

    for (size_t i = 0; i < tab->cap; i++) {
        tl_py_live_entry_t* e = &tab->e[i];
        if (atomic_load_explicit(&e->state, memory_order_relaxed)
                == TL_PY_LIVE_FULL) {
            uint64_t c = atomic_load_explicit(&e->count,
                                              memory_order_relaxed);
            for (; c > 0; c--) {
                refs[total++] = e->obj;
            }
            /* Retire order: state leaves FULL before obj is wiped. */
            atomic_store_explicit(&e->state, TL_PY_LIVE_EMPTY,
                                  memory_order_seq_cst);
            e->obj = NULL;
            atomic_store_explicit(&e->count, 0, memory_order_relaxed);
        }
    }

    ctx->live_len = 0;
    ctx->live_tombstones = 0;
    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);

    /* Wait out any in-flight lock-free tp_traverse walker before releasing
     * the refs it may be borrowing. Walkers never park, so this is a short
     * bounded spin (close paths are allowed to wait; traverse is not). */
    while (atomic_load_explicit(&ctx->traverse_readers,
                                memory_order_seq_cst) != 0) {
        tl_py_cpu_yield();
    }

    /* Phase 2: Py_DECREF outside live_lock. __del__ may reenter Python
     * freely now that no internal lock is held. */
    for (size_t i = 0; i < total; i++) {
        Py_DECREF(refs[i]);
    }
    free(refs);
}

int tl_py_handle_ctx_traverse(tl_py_handle_ctx_t* ctx, visitproc visit, void* arg)
{
    if (ctx == NULL || visit == NULL) {
        return 0;
    }

    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab,
                                                   memory_order_acquire);
    if (tab == NULL) {
        return 0;
    }

    /* tp_traverse must NEVER park and must NEVER allocate. During a
     * free-threaded stop-the-world collection, any lock here — live_lock
     * OR the libc allocator's arena lock inside malloc — can be held by a
     * FROZEN thread (e.g. a writer parked mid-handoff in
     * tstate_wait_attach): the GC parking on it while its holder waits for
     * the GC to finish is the v1.2 production deadlock this function used
     * to cause.
     */
    /* Single path: the registered lock-free walk. No locks (a frozen
     * holder during a stop-the-world collection can never release), no
     * malloc (a frozen thread can hold the allocator's arena lock — the
     * same deadlock through libc), no INCREF, no Python C-API; also valid
     * without an attached thread state (late-finalization GC).
     *
     * Lifetime of the borrowed obj pointers: while traverse_readers != 0,
     * drains defer their Py_DECREFs and release_all waits, so nothing a
     * FULL entry names can be freed before we unregister. Registration is
     * seq_cst and so are the retire-side state stores and our state loads,
     * so a walker that registers after a drain's reader-gate observed zero
     * is ordered after the corresponding TOMBSTONE store and skips the
     * entry. The table is reloaded AFTER registration so a concurrent
     * rehash cannot strand us on a view whose releases predate it. */
    atomic_fetch_add_explicit(&ctx->traverse_readers, 1,
                              memory_order_seq_cst);
    tab = atomic_load_explicit(&ctx->live_tab, memory_order_acquire);
    int rc = 0;
    if (tab != NULL) {
        for (size_t i = 0; i < tab->cap; i++) {
            tl_py_live_entry_t* e = &tab->e[i];
            if (atomic_load_explicit(&e->state, memory_order_seq_cst)
                    != TL_PY_LIVE_FULL) {
                continue;
            }
            PyObject* obj = atomic_load_explicit(&e->obj,
                                                 memory_order_relaxed);
            if (obj == NULL) {
                continue;
            }
            uint64_t c = atomic_load_explicit(&e->count,
                                              memory_order_relaxed);
            for (; c > 0; c--) {
                rc = visit(obj, arg);
                if (rc != 0) {
                    break;
                }
            }
            if (rc != 0) {
                break;
            }
        }
    }
    atomic_fetch_sub_explicit(&ctx->traverse_readers, 1,
                              memory_order_seq_cst);
    if (rc != 0) {
        return rc;
    }

    /*
     * The retired Treiber stack is deliberately NOT walked here. Walking it
     * would read node->next non-atomically while a concurrent
     * tl_py_drain_retired() on another thread atomically claims the list and
     * free()s the nodes: a use-after-free whenever tp_traverse runs while
     * other threads do. In CPython 3.14.3 a free-threaded release build calls
     * tp_traverse only with the world stopped (the collector,
     * gc.get_referents(), gc.get_referrers()), but a Py_DEBUG build also
     * calls it from PyObject_GC_Track without a stop, and other versions
     * promise neither.
     *
     * This loses nothing for GC correctness: an object enters the retired
     * stack via on_drop_handle but is removed from the live table only later,
     * during drain (tl_py_live_note_drop). So every retired-but-not-drained
     * object that was successfully live-tracked is still reported by the
     * Phase-1 live-table walk above. Objects that were never tracked (insert
     * OOM) are already best-effort and may leak — acceptable, and not a
     * UAF.
     */
    return 0;
}

/*===========================================================================
 * Metrics Implementation
 *===========================================================================*/

uint64_t tl_py_retired_queue_len(const tl_py_handle_ctx_t* ctx)
{
    /* Approximate: retired minus drained, relaxed loads; nodes claimed, pending
     * or blocked on a pin all count. */
    uint64_t retired = atomic_load_explicit(
        (_Atomic(uint64_t)*)&ctx->retired_count,
        memory_order_relaxed);
    uint64_t drained = atomic_load_explicit(
        (_Atomic(uint64_t)*)&ctx->drained_count,
        memory_order_relaxed);

    /* Defensive underflow protection. */
    if (drained > retired) {
        return 0;
    }

    return retired - drained;
}

uint64_t tl_py_alloc_failures(const tl_py_handle_ctx_t* ctx)
{
    return atomic_load_explicit(
        (_Atomic(uint64_t)*)&ctx->alloc_failures,
        memory_order_relaxed);
}
