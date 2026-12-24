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
 *   drain_guard (test-and-set, clear); its hand-off to a second pass,
 *   drain_again, is seq_cst (tl_py_begin_drain)
 * - Stack push CAS: ACQ_REL (make node fields visible and chain producers)
 * - Stack exchange (drain): ACQ_REL (see all pushed nodes)
 */

#include "timelogpy/py_handle.h"
#include "timelogpy/py_module_state.h"   /* TL_PY_PRESERVE_EXC_* */

#include <assert.h>   /* assert for debug checks */
#include <inttypes.h> /* PRIu64 for portable uint64_t formatting */
#include <stdio.h>    /* fprintf, stderr */
#include <stdlib.h>   /* malloc, free - NOT Python allocators in on_drop */
#include <string.h>   /* memset */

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
/* Holds begun in this process, every seam's: a test waits for the hold it
 * needs instead of sleeping (CP3-C-7). Counted before the sleep. */
static _Atomic(uint64_t) tl_py_test_holds;

static void tl_py_test_hold(uint32_t us)
{
    if (us == 0) {
        return;
    }
    atomic_fetch_add_explicit(&tl_py_test_holds, 1, memory_order_relaxed);
#  ifdef MS_WINDOWS
    Sleep((DWORD)((us + 999) / 1000));
#  else
    struct timespec ts = { (time_t)(us / 1000000), (long)(us % 1000000) * 1000L };
    nanosleep(&ts, NULL);
#  endif
}

uint64_t tl_py_test_holds_begun(void)
{
    return atomic_load_explicit(&tl_py_test_holds, memory_order_relaxed);
}

void tl_py_test_hold_env(const char* name)
{
    const char* hold = getenv(name);
    tl_py_test_hold(hold != NULL ? (uint32_t)strtoul(hold, NULL, 10) : 0);
}

/* Test seam (F-158): the next live-table growth fails as if its malloc did. */
static atomic_int tl_py_test_fail_growth;

void tl_py_test_fail_next_live_growth(void)
{
    atomic_store_explicit(&tl_py_test_fail_growth, 1, memory_order_relaxed);
}

/* Test seam (F-008): while armed, every malloc of this file fails; every call is counted. */
static atomic_int tl_py_test_fail_allocs;
static _Atomic(uint64_t) tl_py_test_mallocs;

void tl_py_test_fail_allocations(int on)
{
    atomic_store_explicit(&tl_py_test_fail_allocs, on, memory_order_relaxed);
}

uint64_t tl_py_test_malloc_calls(void)
{
    return atomic_load_explicit(&tl_py_test_mallocs, memory_order_relaxed);
}

/* Test seam (F-261): while armed, a seeded share (permille) of the calls fails, each counted. Each allocation of a
 * log's engine (py_timelog.c installs the allocator below at open), each malloc of this file and each iterator step
 * asks: the engine's iteration allocates nothing, so the step is where a read can meet an engine error. */
static _Atomic(uint64_t) tl_py_test_fault_state;
static _Atomic(uint64_t) tl_py_test_fault_fired;
static atomic_uint tl_py_test_fault_permille;

int tl_py_test_fault(void)
{
    unsigned pm = atomic_load_explicit(&tl_py_test_fault_permille, memory_order_relaxed);
    if (pm == 0) {
        return 0;
    }
    uint64_t x = atomic_fetch_add_explicit(&tl_py_test_fault_state, 0x9E3779B97F4A7C15u, memory_order_relaxed);
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9u;   /* splitmix64 */
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBu;
    if ((x ^ (x >> 31)) % 1000 >= pm) {
        return 0;
    }
    atomic_fetch_add_explicit(&tl_py_test_fault_fired, 1, memory_order_relaxed);
    return 1;
}

uint64_t tl_py_test_faults_arm(uint64_t seed, unsigned permille)
{
    atomic_store_explicit(&tl_py_test_fault_permille, 0, memory_order_relaxed);
    atomic_store_explicit(&tl_py_test_fault_state, seed, memory_order_relaxed);
    uint64_t fired = atomic_exchange_explicit(&tl_py_test_fault_fired, 0, memory_order_relaxed);
    atomic_store_explicit(&tl_py_test_fault_permille, permille, memory_order_relaxed);
    return fired;
}

static void* tl_py_test_fault_malloc(void* ctx, size_t n)
{
    (void)ctx;
    return tl_py_test_fault() ? NULL : malloc(n);
}

static void* tl_py_test_fault_realloc(void* ctx, void* p, size_t n)
{
    (void)ctx;
    return tl_py_test_fault() ? NULL : realloc(p, n);
}

static void tl_py_test_fault_free(void* ctx, void* p)
{
    (void)ctx;
    free(p);
}

const tl_allocator_t tl_py_test_fault_allocator = {
    NULL, tl_py_test_fault_malloc, NULL, tl_py_test_fault_realloc, tl_py_test_fault_free};

static void* tl_py_test_malloc(size_t n)
{
    atomic_fetch_add_explicit(&tl_py_test_mallocs, 1, memory_order_relaxed);
    return atomic_load_explicit(&tl_py_test_fail_allocs, memory_order_relaxed) || tl_py_test_fault() ? NULL
                                                                                                    : malloc(n);
}
#  define malloc(n) tl_py_test_malloc(n)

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

/* The live table (F-095, F-105): CPython's dict layout. Entries, one per
 * distinct live payload, sit in first-insert order; an open-addressing index
 * (linear probing, at most 2/3 full) maps a payload to its entry. A payload
 * whose count falls to 0 leaves a hole (obj NULL) and a dummy index slot
 * until the next rebuild, which copies the live entries in order and is sized
 * from the live count: holes vanish, and the table follows the live payloads,
 * not every address ever stored. Only a write rebuilds: one that finds no
 * room, or the first write after deletes left the table under 1/16 live
 * (tl_py_live_ensure); a drop is O(1). One allocation: header, entries, index.
 *
 * Writers hold live_lock. The lock-free walker (tl_py_handle_ctx_traverse)
 * reads e[0..used) and nothing else:
 *   - append:  obj/count/epoch stored, THEN used + 1 (release); the walker
 *              loads used (acquire) and reads below it
 *   - hole:    obj -> NULL (seq_cst), and the walker loads obj seq_cst: a
 *              walker that registers after a drain's traverse_readers gate saw
 *              zero is ordered after the hole and skips it
 *   - rebuild: the new table is filled, then published (seq_cst); the old one
 *              is freed at once when no walker is registered, else kept on
 *              retired_tables until a rebuild sees none, release_all or
 *              teardown
 * A walker that sees obj != NULL sees a reference nobody can release under it:
 * removals need live_lock, and every Py_DECREF path gates on traverse_readers
 * (drains defer, release_all waits). Missing an in-flight insert, or seeing a
 * hole whose Py_DECREF is still to come, only over-retains for one GC cycle. */
#define TL_PY_LIVE_EMPTY   0u   /* index slot: free */
#define TL_PY_LIVE_DUMMY   1u   /* index slot: its entry became a hole; any other value s: entry s - 2 */
#define TL_PY_LIVE_MIN_CAP 64   /* index slots of the smallest table */
/* Most distinct live payloads: entry numbers fit the 32-bit index slots. */
#define TL_PY_LIVE_MAX     ((size_t)1 << 31)

struct tl_py_live_entry {
    PyObject* _Atomic obj;     /* NULL: a hole */
    _Atomic(uint64_t) count;   /* records that hold obj */
    uint64_t          epoch;   /* pin_epoch at obj's first insert (F-152) */
};
_Static_assert(sizeof(struct tl_py_live_entry) <= 24,
               "F-194: an entry is a payload, its count and its F-152 epoch, 24 bytes on 64-bit (an earlier fix kept the "
               "epoch in a 32-byte slot of every table: 25 to 45 B more per distinct payload)");

struct tl_py_live_table {
    struct tl_py_live_table* next_retired;
    size_t                   cap;    /* index slots, a power of two */
    _Atomic(size_t)          used;   /* entries appended, holes included */
    struct tl_py_live_entry  e[];    /* tl_py_live_usable(cap) entries, then cap uint32_t index slots */
};
typedef struct tl_py_live_table tl_py_live_table_t;

static size_t tl_py_live_usable(size_t cap)
{
    return cap / 3 * 2;
}

static uint32_t* tl_py_live_index(tl_py_live_table_t* tab)
{
    return (uint32_t*)(tab->e + tl_py_live_usable(tab->cap));
}

static void tl_py_live_free_tables(tl_py_live_table_t* tab)
{
    while (tab != NULL) {
        tl_py_live_table_t* next = tab->next_retired;
        free(tab);
        tab = next;
    }
}

/*
 * The interpreter owning the currently-attached Python thread state, or NULL
 * if none is attached. This asks "is a thread state attached?", never "is the
 * GIL held?" (PyGILState_Check): that one does not track attachment under
 * Py_GIL_DISABLED, and CPython 3.12 to 3.14 switch it off for the whole
 * process once a subinterpreter is created, after which it answers 1 from
 * every thread (F-309: on 3.12 PyInterpreterState_Get() then died with no
 * thread state). 3.12 has the call under its private name.
 * Used both to capture ctx->interp and to probe it, so the two never diverge.
 */
static PyInterpreterState* tl_py_current_interp_or_null(void)
{
    if (!Py_IsInitialized()) {
        return NULL;
    }
#if PY_VERSION_HEX >= 0x030D0000
    PyThreadState* ts = PyThreadState_GetUnchecked();
#else
    PyThreadState* ts = _PyThreadState_UncheckedGet();
#endif
    return (ts != NULL) ? PyThreadState_GetInterpreter(ts) : NULL;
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

/* A new table sized from the live count (F-095): room for `needed` more
 * entries and a third of the live ones, at least TL_PY_LIVE_MIN_CAP index
 * slots. The live entries move over in order (F-105), the holes stay behind.
 * Caller holds live_lock. */
static tl_status_t tl_py_live_rebuild(tl_py_handle_ctx_t* ctx, size_t needed)
{
    size_t live = ctx->live_len;
    if (live > TL_PY_LIVE_MAX || needed > TL_PY_LIVE_MAX - live) {
        return TL_ENOMEM;
    }
    uint64_t cap = TL_PY_LIVE_MIN_CAP;
    while (cap < 2 * (uint64_t)(live + needed)) {
        cap *= 2;
    }
    uint64_t bytes = sizeof(tl_py_live_table_t) + cap / 3 * 2 * sizeof(tl_py_live_entry_t) + cap * sizeof(uint32_t);
#ifdef TL_PY_MODULE_TEST_HOOKS
    if (needed > 0 && atomic_exchange_explicit(&tl_py_test_fail_growth, 0, memory_order_relaxed)) {
        return TL_ENOMEM;
    }
#endif
    /* libc malloc under live_lock; only the index needs zeroes, the entries
     * are written as they are appended (untouched pages cost no memory). */
    tl_py_live_table_t* tab = bytes <= SIZE_MAX ? (tl_py_live_table_t*)malloc((size_t)bytes) : NULL;
    if (tab == NULL) {
        return TL_ENOMEM;
    }
    tab->next_retired = NULL;
    tab->cap = (size_t)cap;
    uint32_t* index = tl_py_live_index(tab);
    memset(index, 0, tab->cap * sizeof(*index));

    size_t n = 0;
    tl_py_live_table_t* old = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    if (old != NULL) {
        size_t mask = tab->cap - 1;
        size_t used = atomic_load_explicit(&old->used, memory_order_relaxed);
        for (size_t i = 0; i < used; i++) {
            PyObject* obj = atomic_load_explicit(&old->e[i].obj, memory_order_relaxed);
            if (obj == NULL) {
                continue;   /* a hole */
            }
            atomic_init(&tab->e[n].obj, obj);
            atomic_init(&tab->e[n].count, atomic_load_explicit(&old->e[i].count, memory_order_relaxed));
            tab->e[n].epoch = old->e[i].epoch;
            size_t pos = tl_py_live_hash_ptr(obj) & mask;
            while (index[pos] != TL_PY_LIVE_EMPTY) {   /* distinct payloads: nothing to compare */
                pos = (pos + 1) & mask;
            }
            index[pos] = (uint32_t)(n + 2);
            n++;
        }
        old->next_retired = ctx->retired_tables;
        ctx->retired_tables = old;
#ifdef TL_PY_MODULE_TEST_HOOKS
        atomic_fetch_add_explicit(&ctx->test_rebuilds, 1, memory_order_relaxed);
        atomic_fetch_add_explicit(&ctx->test_shrinks, tab->cap < old->cap, memory_order_relaxed);
#endif
    }
    assert(n == live);
    atomic_init(&tab->used, n);

    /* Publish, then free what no walker can be on: a walker registers, then
     * reloads the table (a Dekker pair, both sides seq_cst), so with zero
     * registered nobody holds an old table now or can reach one later. */
    atomic_store_explicit(&ctx->live_tab, tab, memory_order_seq_cst);
    if (atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) == 0) {
        tl_py_live_free_tables(ctx->retired_tables);
        ctx->retired_tables = NULL;
    }
#ifdef TL_PY_MODULE_TEST_HOOKS
    atomic_fetch_add_explicit(&ctx->test_kept, ctx->retired_tables != NULL, memory_order_relaxed);
#endif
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
#ifdef TL_PY_MODULE_TEST_HOOKS
    atomic_fetch_add_explicit(&ctx->test_pushes, 1, memory_order_relaxed);   /* a reader exit pushes once */
#endif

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
    atomic_flag_clear_explicit(&ctx->drain_guard, memory_order_seq_cst);
}

/* 1 when this call takes drain_guard. One drainer at a time; this also stops
 * re-entry from a payload __del__. A caller that finds it taken may hold nodes
 * pushed after the running drain claimed the stack, as a closing reader's
 * hand-back (cp12-a-1): it asks for another pass, then tries once more in case
 * the holder has ended. The four operations are seq_cst, so either that try
 * sees the guard clear or the holder's exchange in tl_py_drain_retired sees
 * drain_again. A holder whose re-take fails asks the new holder the same way. */
static int
tl_py_begin_drain(tl_py_handle_ctx_t* ctx)
{
    if (atomic_flag_test_and_set_explicit(&ctx->drain_guard,
                                          memory_order_acquire)) {
        atomic_store_explicit(&ctx->drain_again, 1, memory_order_seq_cst);
        return !atomic_flag_test_and_set_explicit(&ctx->drain_guard, memory_order_seq_cst);
    }
    return 1;
}

/* Room for `needed` more entries, in a table not too sparse: one whose live
 * payloads, these included, would fill under 1/16 of the index counts as a
 * table without room (F-095), so the write after a mass delete shrinks it and
 * no drop does: a drain, a reader's exit and close() never rebuild under
 * live_lock (CP6C-A-2). A rebuild sizes the index to at least twice the live
 * entries it is made for, so it is never too sparse for that write. grow ==
 * 0: TL_EBUSY instead of the rebuild (O(live)), so a writer holding core_lock
 * rebuilds after releasing it (F-173). Caller holds live_lock. */
static tl_status_t tl_py_live_ensure(tl_py_handle_ctx_t* ctx, size_t needed, int grow)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    int room = tab != NULL &&
               needed <= tl_py_live_usable(tab->cap) - atomic_load_explicit(&tab->used, memory_order_relaxed);
    int sparse = room && tab->cap > TL_PY_LIVE_MIN_CAP && ctx->live_len + needed < tab->cap / 16;
    if (room && !sparse) {
        return TL_OK;
    }
    if (!grow) {
        return TL_EBUSY;
    }
    tl_status_t st = tl_py_live_rebuild(ctx, needed);
    return sparse ? TL_OK : st;   /* a shrink out of memory keeps the table, which has room */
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
    atomic_init(&ctx->drain_again, 0);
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
    atomic_init(&ctx->traverse_readers, 0);
#ifdef TL_PY_MODULE_TEST_HOOKS
    {
        const char* hold = getenv("TL_PY_TEST_DRAIN_HOLD_US");
        ctx->test_drain_hold_us = hold != NULL ? (uint32_t)strtoul(hold, NULL, 10) : 0;
    }
    atomic_init(&ctx->test_pushes, 0);
    atomic_init(&ctx->test_walked, 0);
    atomic_init(&ctx->test_rebuilds, 0);
    atomic_init(&ctx->test_shrinks, 0);
    atomic_init(&ctx->test_kept, 0);
#endif

    tl_py_mutex_init(&ctx->pin_lock);
    tl_py_mutex_init(&ctx->live_lock);
    return TL_OK;
}

tl_py_handle_ctx_t* tl_py_handle_ctx_new(uint32_t drain_batch_limit)
{
    /* The RAW domain: the last decref may run with no thread state attached
     * (F-117), where PyMem_Free crashes in pymalloc. */
    tl_py_handle_ctx_t* ctx = PyMem_RawMalloc(sizeof(*ctx));
    if (ctx == NULL) {
        PyErr_NoMemory();
        return NULL;
    }

    if (tl_py_handle_ctx_init(ctx, drain_batch_limit) != TL_OK) {
        PyMem_RawFree(ctx);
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
        PyMem_RawFree(ctx);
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

    free(atomic_load_explicit(&ctx->live_tab, memory_order_relaxed));
    atomic_store_explicit(&ctx->live_tab, NULL, memory_order_relaxed);
    tl_py_live_free_tables(ctx->retired_tables);
    ctx->retired_tables = NULL;
    ctx->live_len = 0;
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
 * - Called on any engine thread that drops records: the worker, a flush() or
 *   maint_step() caller, or the writer inside a write that seals the
 *   memtable (NOT necessarily a Python thread)
 * - Runs attached (a write: the writer's thread state, and its core_lock)
 *   or detached (worker, flush, backpressure wait): depends on neither
 * - Must NOT call any Python C-API functions
 * - Must NOT call back into Timelog APIs
 * - Must NOT block for extended periods
 *
 * Note: This is NOT async-signal-safe (uses malloc). It is only safe to
 * call from the engine's drop paths above.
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

    /* libc malloc -- the thread may be detached: no Python allocator. */
    tl_py_drop_node_t* node = (tl_py_drop_node_t*)malloc(sizeof(*node));
    if (node == NULL) {
        /* Keep the payload until close() rather than risk a UAF without an
         * attached thread state: the live table still holds its reference. */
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

/* The index slot of obj's entry, or the free slot where its entry would go.
 * A free slot always exists: at most 2/3 of the slots are in use. Caller
 * holds live_lock. */
static size_t tl_py_live_probe(tl_py_live_table_t* tab, PyObject* obj)
{
    const uint32_t* index = tl_py_live_index(tab);
    size_t mask = tab->cap - 1;
    for (size_t pos = tl_py_live_hash_ptr(obj) & mask;; pos = (pos + 1) & mask) {
        uint32_t s = index[pos];
        if (s == TL_PY_LIVE_EMPTY ||
            (s != TL_PY_LIVE_DUMMY && atomic_load_explicit(&tab->e[s - 2].obj, memory_order_relaxed) == obj)) {
            return pos;
        }
    }
}

/* obj's live-table entry, or NULL. Caller holds live_lock. */
static tl_py_live_entry_t* tl_py_live_find_locked(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    if (tab == NULL) {
        return NULL;
    }
    uint32_t s = tl_py_live_index(tab)[tl_py_live_probe(tab, obj)];
    return s != TL_PY_LIVE_EMPTY ? &tab->e[s - 2] : NULL;
}

/* Epoch at which obj's live-table entry was first inserted; 0 ("assume
 * oldest") when there is no entry. Caller holds live_lock. */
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

/* One pass of a drain, with drain_guard held: pending and ready are the
 * drainer's, nobody else writes them. */
static size_t tl_py_drain_pass(tl_py_handle_ctx_t* ctx, int force)
{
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

    /* 3. Release, with no lock held (Py_DECREF may run arbitrary Python). The
     * caller's pending exception is set aside meanwhile, as in
     * tl_py_live_release_all (F-310): a log released by a failed call is torn
     * down under that call's error, and a payload's deallocator that clears
     * or sets the error indicator must not change it. */
    size_t count = 0;
    uint32_t batch_limit = force ? 0 : ctx->drain_batch_limit;
    TL_PY_PRESERVE_EXC_BEGIN;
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
    TL_PY_PRESERVE_EXC_END;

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
    return count;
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
    if (!tl_py_begin_drain(ctx)) {
        return 0;
    }
    /* Another pass while a caller found the guard taken (cp12-a-1).
     * ponytail: a limited drain takes no extra pass, so it keeps its bound per
     * call; what it leaves waits for the next call, as its leftovers do. */
    size_t count = 0;
    do {
        count += tl_py_drain_pass(ctx, force);
        tl_py_end_drain(ctx);
    } while ((force || ctx->drain_batch_limit == 0) &&
             atomic_exchange_explicit(&ctx->drain_again, 0, memory_order_seq_cst) &&
             tl_py_begin_drain(ctx));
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
 * table mid-mutation. release_all detaches the table under the lock and
 * releases its payloads after unlocking; traverse takes no lock at all.
 *===========================================================================*/

/* The caller made room (tl_py_live_ensure). */
static void tl_py_live_insert_locked(tl_py_handle_ctx_t* ctx, PyObject* obj,
                                     uint64_t ins_epoch)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    uint32_t* index = tl_py_live_index(tab);
    size_t pos = tl_py_live_probe(tab, obj);
    if (index[pos] != TL_PY_LIVE_EMPTY) {
        tl_py_live_entry_t* e = &tab->e[index[pos] - 2];
        if (ins_epoch < e->epoch) {
            e->epoch = ins_epoch;   /* keep the oldest (most conservative) */
        }
        atomic_store_explicit(&e->count, atomic_load_explicit(&e->count, memory_order_relaxed) + 1,
                              memory_order_relaxed);
        return;
    }
    size_t i = atomic_load_explicit(&tab->used, memory_order_relaxed);
    tl_py_live_entry_t* e = &tab->e[i];
    atomic_store_explicit(&e->obj, obj, memory_order_relaxed);
    atomic_store_explicit(&e->count, 1, memory_order_relaxed);
    e->epoch = ins_epoch;
    index[pos] = (uint32_t)(i + 2);
    atomic_store_explicit(&tab->used, i + 1, memory_order_release);   /* e[i] to the walker */
    ctx->live_len++;
}

static void tl_py_live_drop_locked(tl_py_handle_ctx_t* ctx, PyObject* obj)
{
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    if (tab == NULL) {
        return;
    }
    uint32_t* index = tl_py_live_index(tab);
    size_t pos = tl_py_live_probe(tab, obj);
    if (index[pos] == TL_PY_LIVE_EMPTY) {
        return;
    }
    tl_py_live_entry_t* e = &tab->e[index[pos] - 2];
    uint64_t count = atomic_load_explicit(&e->count, memory_order_relaxed);
    if (count > 1) {
        atomic_store_explicit(&e->count, count - 1, memory_order_relaxed);
        return;
    }
    /* A hole. The payload stays alive past this call: its Py_DECREF comes
     * after live_lock is released, and after the walkers (traverse_readers). */
    atomic_store_explicit(&e->obj, NULL, memory_order_seq_cst);
    index[pos] = TL_PY_LIVE_DUMMY;
    ctx->live_len--;   /* O(1): the next write shrinks a table this leaves too sparse (tl_py_live_ensure) */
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
#ifdef TL_PY_MODULE_TEST_HOOKS
    /* Test seam (F-211): while TL_PY_TEST_NOTE_HOLD_US is set, a registration
     * that may grow the table ends with a hold that long, detached: each chunk
     * of a write of more than TL_PY_NOTE_CHUNK payloads, which registers them
     * before it takes core_lock (py_timelog.c), so a test can run close() and
     * reopen() in that window on any build. Set it only around such a write: a
     * smaller write's second try registers under core_lock. Read on every
     * call; unset, nothing detaches. */
    if (grow && getenv("TL_PY_TEST_NOTE_HOLD_US") != NULL) {
        Py_BEGIN_ALLOW_THREADS
        tl_py_test_hold_env("TL_PY_TEST_NOTE_HOLD_US");
        Py_END_ALLOW_THREADS
    }
#endif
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
    /* A walker's handshake, not live_lock (Timelog._lock_stats() counts
     * live_lock): a rebuild frees no table this one can still read. */
    atomic_fetch_add_explicit(&ctx->traverse_readers, 1, memory_order_seq_cst);
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_seq_cst);
    size_t cap = tab != NULL ? tab->cap : 0;
    atomic_fetch_sub_explicit(&ctx->traverse_readers, 1, memory_order_seq_cst);
    return cap;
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

    /* F-008: detach the tables under live_lock, then release each payload
     * once per record straight from its entry and free them: no scratch
     * array, so nothing to allocate and nothing to leak. */
    TL_PY_MUTEX_LOCK(&ctx->live_lock);
    tl_py_live_table_t* tab = atomic_load_explicit(&ctx->live_tab, memory_order_relaxed);
    tl_py_live_table_t* retired = ctx->retired_tables;
    atomic_store_explicit(&ctx->live_tab, NULL, memory_order_seq_cst);
    ctx->retired_tables = NULL;
    ctx->live_len = 0;
    TL_PY_MUTEX_UNLOCK(&ctx->live_lock);

    /* A lock-free walker may still be on a detached table and borrow its
     * payloads: wait it out. Walkers never park, so the spin is short. */
    while (atomic_load_explicit(&ctx->traverse_readers, memory_order_seq_cst) != 0) {
        tl_py_cpu_yield();
    }
    tl_py_live_free_tables(retired);
    if (tab == NULL) {
        return;
    }

    /* No lock held: a __del__ may run Python freely. */
    size_t used = atomic_load_explicit(&tab->used, memory_order_relaxed);
    TL_PY_PRESERVE_EXC_BEGIN;
    for (size_t i = 0; i < used; i++) {
        PyObject* obj = atomic_load_explicit(&tab->e[i].obj, memory_order_relaxed);
        uint64_t c = obj != NULL ? atomic_load_explicit(&tab->e[i].count, memory_order_relaxed) : 0;
        for (; c > 0; c--) {
            Py_DECREF(obj);
        }
    }
    TL_PY_PRESERVE_EXC_END;
    free(tab);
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
     * drains defer their Py_DECREFs, release_all waits and a rebuild frees
     * no old table, so nothing an entry names can be freed before we
     * unregister. Registration, the hole stores and our obj loads are
     * seq_cst, so a walker that registers after a drain's reader gate
     * observed zero is ordered after the hole and skips it. The table is
     * reloaded AFTER registration (seq_cst: the rebuild's side of the pair
     * is its store, then its traverse_readers load).
     *
     * F-105: the entries are walked in first-insert order, so the collector
     * visits the payloads about in their allocation order, and only the
     * entries in use: no empty index slot. */
    atomic_fetch_add_explicit(&ctx->traverse_readers, 1,
                              memory_order_seq_cst);
    tab = atomic_load_explicit(&ctx->live_tab, memory_order_seq_cst);
    int rc = 0;
    if (tab != NULL) {
        size_t used = atomic_load_explicit(&tab->used, memory_order_acquire);
        for (size_t i = 0; i < used && rc == 0; i++) {
            PyObject* obj = atomic_load_explicit(&tab->e[i].obj, memory_order_seq_cst);
#ifdef TL_PY_MODULE_TEST_HOOKS
            atomic_fetch_add_explicit(&ctx->test_walked, 1, memory_order_relaxed);   /* a slot examined (F-105) */
#endif
            uint64_t c = obj != NULL ? atomic_load_explicit(&tab->e[i].count, memory_order_relaxed) : 0;
            for (; c > 0 && rc == 0; c--) {
                rc = visit(obj, arg);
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
     * object is still reported by the live-table walk above: a write
     * registers its payloads before its engine insert (F-092, F-158).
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
