/**
 * @file test_py_handle.c
 * @brief Unit tests for Python handle context
 *
 * Tests the lock-free queue, pin tracking, and drain logic
 * without requiring a running Timelog instance.
 *
 * Note: These tests require Python to be initialized for Py_DECREF calls.
 */

#include "py_test_harness.h"

#include "timelogpy/py_handle.h"
#include "timelog/timelog.h"

#include <time.h>   /* clock_gettime, timespec_get on Windows */

/*===========================================================================
 * Tests
 *===========================================================================*/

typedef struct {
    PyObject_HEAD
    tl_py_handle_ctx_t* ctx;
} ReentrantObj;

static void Reentrant_dealloc(ReentrantObj* self)
{
    if (self->ctx != NULL) {
        /* Re-enter drain while already draining */
        (void)tl_py_drain_retired(self->ctx, 0);
    }
    Py_TYPE(self)->tp_free((PyObject*)self);
}

static PyTypeObject Reentrant_Type = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "timelog._test.ReentrantObj",
    .tp_basicsize = sizeof(ReentrantObj),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_dealloc = (destructor)Reentrant_dealloc,
    .tp_new = PyType_GenericNew,
};

TEST(ctx_init_destroy)
{
    tl_py_handle_ctx_t ctx;

    tl_status_t st = tl_py_handle_ctx_init(&ctx, 0);
    ASSERT_EQ(st, TL_OK);
    ASSERT_EQ(tl_py_pins_count(&ctx), 0);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);
    ASSERT_EQ(tl_py_alloc_failures(&ctx), 0);

    tl_py_handle_ctx_destroy(&ctx);
}

TEST(ctx_init_null_fails)
{
    tl_status_t st = tl_py_handle_ctx_init(NULL, 0);
    ASSERT_EQ(st, TL_EINVAL);
}

TEST(ctx_new_refcount_incref_decref)
{
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);
    ASSERT_EQ(atomic_load_explicit(&ctx->refcnt, memory_order_acquire), 1);

    tl_py_handle_ctx_incref(ctx);
    ASSERT_EQ(atomic_load_explicit(&ctx->refcnt, memory_order_acquire), 2);

    tl_py_handle_ctx_decref(ctx);
    ASSERT_EQ(atomic_load_explicit(&ctx->refcnt, memory_order_acquire), 1);

    tl_py_handle_ctx_decref(ctx);
}

TEST(ctx_last_decref_drains_retired_queue)
{
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);

    PyObject* obj = PyDict_New();
    ASSERT(obj != NULL);
    Py_INCREF(obj);  /* Simulating engine-owned ref. */
    Py_ssize_t refcnt_with_engine_ref = Py_REFCNT(obj);

    tl_py_on_drop_handle(ctx, 1000, tl_py_handle_encode(obj));
    ASSERT_EQ(tl_py_retired_queue_len(ctx), 1);

    tl_py_handle_ctx_decref(ctx);
    ASSERT_EQ(Py_REFCNT(obj), refcnt_with_engine_ref - 1);

    Py_DECREF(obj);
}

TEST(ctx_last_decref_releases_live_table)
{
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);

    PyObject* obj = PyDict_New();
    ASSERT(obj != NULL);
    Py_INCREF(obj);  /* Simulating engine-owned ref. */
    Py_ssize_t refcnt_with_engine_ref = Py_REFCNT(obj);

    ASSERT_EQ(tl_py_live_note_n(ctx, &obj, 1, tl_py_pin_epoch_now(ctx), 1), TL_OK);
    ASSERT_EQ(ctx->live_len, 1);

    tl_py_handle_ctx_decref(ctx);
    ASSERT_EQ(Py_REFCNT(obj), refcnt_with_engine_ref - 1);

    Py_DECREF(obj);
}

/* F-173: tl_py_live_note_n registers all n payloads or none. With grow == 0, payloads that do not fit the table
 * return TL_EBUSY with nothing registered: the writer grows the table with core_lock released and registers them
 * again, so a partial registration would count those payloads twice and release them twice. */
TEST(f173_note_n_all_or_nothing)
{
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);
    PyObject* objs[100];
    for (int i = 0; i < 100; i++) {
        objs[i] = PyDict_New();
        ASSERT(objs[i] != NULL);
        Py_INCREF(objs[i]);  /* the log's reference */
    }

    ASSERT_EQ(tl_py_live_note_n(ctx, objs, 1, 0, 0), TL_EBUSY);  /* no table yet */
    ASSERT_EQ(tl_py_live_reserve(ctx, objs, 1), TL_OK);
    ASSERT_EQ(tl_py_live_note_n(ctx, objs, 1, 0, 0), TL_OK);
    ASSERT_EQ(tl_py_live_note_n(ctx, objs + 1, 99, 0, 0), TL_EBUSY);  /* 99 more do not fit the first table */
    ASSERT_EQ(ctx->live_len, 1);
    ASSERT_EQ(tl_py_live_reserve(ctx, objs + 1, 99), TL_OK);
    ASSERT_EQ(tl_py_live_note_n(ctx, objs + 1, 99, 0, 0), TL_OK);
    ASSERT_EQ(ctx->live_len, 100);

    Py_ssize_t before = Py_REFCNT(objs[99]);
    tl_py_handle_ctx_decref(ctx);  /* releases the log's reference of each payload once */
    ASSERT_EQ(Py_REFCNT(objs[99]), before - 1);
    for (int i = 0; i < 100; i++) {
        Py_DECREF(objs[i]);
    }
}

TEST(pins_enter_exit)
{
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    ASSERT_EQ(tl_py_pins_count(&ctx), 0);

    tl_py_pin_t* p1 = tl_py_pins_enter(&ctx);
    ASSERT(p1 != NULL);
    ASSERT_EQ(tl_py_pins_count(&ctx), 1);

    tl_py_pin_t* p2 = tl_py_pins_enter(&ctx);
    ASSERT(p2 != NULL);
    ASSERT_EQ(tl_py_pins_count(&ctx), 2);

    tl_py_pins_exit_and_maybe_drain(&ctx, p2);
    ASSERT_EQ(tl_py_pins_count(&ctx), 1);

    tl_py_pins_exit_and_maybe_drain(&ctx, p1);
    ASSERT_EQ(tl_py_pins_count(&ctx), 0);

    tl_py_handle_ctx_destroy(&ctx);
}

TEST(handle_encode_decode_roundtrip)
{
    /* Use Py_None as test object (always available) */
    PyObject* obj = Py_None;

    tl_handle_t h = tl_py_handle_encode(obj);
    PyObject* decoded = tl_py_handle_decode(h);

    ASSERT(decoded == obj);
}

TEST(on_drop_enqueues)
{
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    /*
     * Create a test object.
     * IMPORTANT: Use PyDict_New() instead of PyLong_FromLong() because
     * Python 3.12+ makes small integers "immortal" - their refcount never
     * changes, making Py_INCREF/Py_DECREF no-ops. Dicts are always new.
     */
    PyObject* obj = PyDict_New();
    ASSERT(obj != NULL);

    /* Increment refcount (simulating append) */
    Py_INCREF(obj);
    Py_ssize_t initial_refcnt = Py_REFCNT(obj);

    /* Simulate on_drop callback */
    tl_handle_t h = tl_py_handle_encode(obj);
    tl_py_on_drop_handle(&ctx, 1000, h);

    /* Object should be queued but not DECREF'd yet */
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 1);
    ASSERT_EQ(Py_REFCNT(obj), initial_refcnt);

    /* Drain the queue */
    size_t drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 1);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    /* Refcount should be decremented */
    ASSERT_EQ(Py_REFCNT(obj), initial_refcnt - 1);

    /* Clean up */
    Py_DECREF(obj);
    tl_py_handle_ctx_destroy(&ctx);
}

TEST(drain_reentrancy_guard)
{
    /* A limited drain leaves claimed nodes in pending; each payload's dealloc
     * drains again, nested in the outer drain. Only the guard keeps the nested
     * call off the outer call's lists: without it a node is freed twice. */
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 1);

    if (PyType_Ready(&Reentrant_Type) < 0) {
        PyErr_Print();
        tests_failed++;
        return;
    }

    enum { N = 5000 };   /* more than one gate chunk of 4096 */
    for (int i = 0; i < N; i++) {
        ReentrantObj* obj = (ReentrantObj*)Reentrant_Type.tp_alloc(&Reentrant_Type, 0);
        ASSERT(obj != NULL);
        obj->ctx = &ctx;
        /* the sole reference is the engine-owned ref */
        tl_py_on_drop_handle(&ctx, 1000 + i, tl_py_handle_encode((PyObject*)obj));
    }

    size_t drained = 0;
    for (int i = 0; i < N; i++) {
        drained += tl_py_drain_retired(&ctx, 0);   /* one per call */
    }
    ASSERT_EQ(drained, N);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    tl_py_handle_ctx_destroy(&ctx);
}

/* A payload whose release closes a reader: its dealloc exits the pin. */
typedef struct {
    PyObject_HEAD
    tl_py_handle_ctx_t* ctx;
    tl_py_pin_t* pin;
} ExitObj;

static void Exit_dealloc(ExitObj* self)
{
    tl_py_pins_exit_and_maybe_drain(self->ctx, self->pin);
    Py_TYPE(self)->tp_free((PyObject*)self);
}

static PyTypeObject Exit_Type = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "timelog._test.ExitObj",
    .tp_basicsize = sizeof(ExitObj),
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_dealloc = (destructor)Exit_dealloc,
};

TEST(f252_a_reader_exit_inside_a_drain_strands_nothing)
{
    /* F-252 (cp12-a-1): a reader closes while a drain that has already claimed
     * the stack runs. Its exit hands the nodes it blocked back, and its own
     * drain finds the guard taken. The running drain must take another pass,
     * or the nodes stay queued after both calls return. Here the exit runs
     * inside the drain, from a payload's dealloc, so the order is fixed. */
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    ASSERT(PyType_Ready(&Exit_Type) == 0);

    enum { N = 100 };
    tl_py_pin_t* pin = tl_py_pins_enter(&ctx);
    ASSERT(pin != NULL);
    for (int i = 0; i < N; i++) {          /* removed while the reader can yield them */
        PyObject* obj = PyDict_New();
        ASSERT(obj != NULL);
        tl_py_on_drop_handle(&ctx, i, tl_py_handle_encode(obj));
    }
    ASSERT_EQ(tl_py_drain_retired(&ctx, 0), 0);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), N);

    ExitObj* e = (ExitObj*)Exit_Type.tp_alloc(&Exit_Type, 0);   /* inserted after the pin: releasable */
    ASSERT(e != NULL);
    e->ctx = &ctx;
    e->pin = pin;
    PyObject* eo = (PyObject*)e;
    ASSERT_EQ(tl_py_live_note_n(&ctx, &eo, 1, tl_py_pin_epoch_now(&ctx), 1), TL_OK);
    tl_py_on_drop_handle(&ctx, N, tl_py_handle_encode(eo));

    size_t drained = tl_py_drain_retired(&ctx, 0);   /* stored first: ASSERT_EQ reads its argument twice */
    ASSERT_EQ(drained, N + 1);   /* e, then the reader's N */
    ASSERT_EQ(tl_py_pins_count(&ctx), 0);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    tl_py_live_release_all(&ctx);
    tl_py_handle_ctx_destroy(&ctx);
}

TEST(drain_blocked_by_pins)
{
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    /* Use dict (non-immortal) - see on_drop_enqueues comment */
    PyObject* obj = PyDict_New();
    ASSERT(obj != NULL);
    Py_INCREF(obj);  /* Simulating append */

    /* Enter pinned region (simulating active iterator) */
    tl_py_pin_t* pin = tl_py_pins_enter(&ctx);
    ASSERT(pin != NULL);

    /* Enqueue via on_drop */
    tl_handle_t h = tl_py_handle_encode(obj);
    tl_py_on_drop_handle(&ctx, 2000, h);

    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 1);

    /* Try to drain - should be blocked by pins */
    size_t drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 0);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 1);

    /* Exit pin - should trigger drain */
    tl_py_pins_exit_and_maybe_drain(&ctx, pin);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    /* Clean up */
    Py_DECREF(obj);
    tl_py_handle_ctx_destroy(&ctx);
}

TEST(force_drain_ignores_pins)
{
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    /* Use dict (non-immortal) - see on_drop_enqueues comment */
    PyObject* obj = PyDict_New();
    ASSERT(obj != NULL);
    Py_INCREF(obj);

    /* Enter pinned region */
    tl_py_pin_t* pin = tl_py_pins_enter(&ctx);
    ASSERT(pin != NULL);

    /* Enqueue */
    tl_handle_t h = tl_py_handle_encode(obj);
    tl_py_on_drop_handle(&ctx, 3000, h);

    /* Force drain should work despite pins */
    size_t drained = tl_py_drain_retired(&ctx, 1);  /* force=1 */
    ASSERT_EQ(drained, 1);

    /* Exit pin */
    tl_py_pins_exit_and_maybe_drain(&ctx, pin);

    Py_DECREF(obj);
    tl_py_handle_ctx_destroy(&ctx);
}

TEST(batch_limit)
{
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 2);  /* batch limit = 2 */

    /* Create and enqueue 5 objects (dicts, non-immortal) */
    PyObject* objs[5];
    for (int i = 0; i < 5; i++) {
        objs[i] = PyDict_New();
        ASSERT(objs[i] != NULL);
        Py_INCREF(objs[i]);

        tl_handle_t h = tl_py_handle_encode(objs[i]);
        tl_py_on_drop_handle(&ctx, (tl_ts_t)(i * 1000), h);
    }

    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 5);

    /* First drain: should drain 2 */
    size_t drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 2);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 3);

    /* Second drain: should drain 2 */
    drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 2);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 1);

    /* Third drain: should drain 1 */
    drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 1);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    /* Clean up */
    for (int i = 0; i < 5; i++) {
        Py_DECREF(objs[i]);
    }
    tl_py_handle_ctx_destroy(&ctx);
}

TEST(multiple_on_drop_concurrent_simulation)
{
    /*
     * Simulate what happens when multiple on_drop calls occur.
     * In real usage, these would be from the maintenance thread.
     * Here we just verify the queue handles multiple pushes correctly.
     */
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    const int count = 100;
    PyObject* objs[100];

    /* Use dicts (non-immortal) - see on_drop_enqueues comment */
    for (int i = 0; i < count; i++) {
        objs[i] = PyDict_New();
        ASSERT(objs[i] != NULL);
        Py_INCREF(objs[i]);

        tl_handle_t h = tl_py_handle_encode(objs[i]);
        tl_py_on_drop_handle(&ctx, (tl_ts_t)i, h);
    }

    ASSERT_EQ(tl_py_retired_queue_len(&ctx), (uint64_t)count);

    /* Drain all */
    size_t drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, (size_t)count);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    for (int i = 0; i < count; i++) {
        Py_DECREF(objs[i]);
    }
    tl_py_handle_ctx_destroy(&ctx);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/


/* F-171 (a): the gate keeps its pin cursor across nodes and restarts from the newest pin only when a stamp rises.
 * Racing on_drop pushers can leave rising stamps on the claimed list; without the restart a node is checked
 * against pins older than its stamp and released while a newer reader can still yield it. */
TEST(f171_cursor_restarts_on_rising_stamps)
{
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    PyObject* a = PyDict_New();
    PyObject* b = PyDict_New();
    ASSERT(a != NULL && b != NULL);
    Py_INCREF(a);  /* the log's references */
    Py_INCREF(b);
    ASSERT_EQ(tl_py_live_note_n(&ctx, &a, 1, 0, 1), TL_OK);  /* inserted before every pin */
    ASSERT_EQ(tl_py_live_note_n(&ctx, &b, 1, 0, 1), TL_OK);

    tl_py_pin_t* p0 = tl_py_pins_enter(&ctx);
    tl_py_on_drop_handle(&ctx, 1, tl_py_handle_encode(a));  /* p0 may still yield a */
    tl_py_pin_t* p1 = tl_py_pins_enter(&ctx);
    tl_py_on_drop_handle(&ctx, 2, tl_py_handle_encode(b));  /* p0 and p1 may yield b */

    /* The stack is b -> a; reorder it to a -> b, the rising order two racing pushers can leave. */
    tl_py_drop_node_t* nb = atomic_load(&ctx.retired_head);
    tl_py_drop_node_t* na = nb->next;
    ASSERT(na != NULL && na->stamp < nb->stamp);
    na->next = nb;
    nb->next = NULL;
    atomic_store(&ctx.retired_head, na);

    ASSERT_EQ(tl_py_drain_retired(&ctx, 0), 0);  /* both blocked */
    ASSERT_EQ(Py_REFCNT(a), 2);
    ASSERT_EQ(Py_REFCNT(b), 2);

    tl_py_pins_exit_and_maybe_drain(&ctx, p0);  /* a has no older reader left; p1 still sees b */
    ASSERT_EQ(Py_REFCNT(a), 1);
    ASSERT_EQ(Py_REFCNT(b), 2);

    tl_py_pins_exit_and_maybe_drain(&ctx, p1);
    ASSERT_EQ(Py_REFCNT(b), 1);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    tl_py_live_release_all(&ctx);
    Py_DECREF(a);
    Py_DECREF(b);
    tl_py_handle_ctx_destroy(&ctx);
}

/* F-170 (plan-b-3): one payload object backs records r1 and r2; r1 is removed before reader P opens, r2 after, and
 * one drain claims both. P can still yield r2, so x keeps r2's reference until P exits. Releasing r2 at once because
 * x has another live record (the planned "carry") drops x's last reference from the log while P can yield it. */
TEST(f170_shared_payload_removed_before_and_after_a_reader)
{
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    PyObject* x = PyDict_New();   /* mortal: immortal payloads need no gate */
    ASSERT(x != NULL);
    Py_INCREF(x);                 /* the log's references for r1 and r2 */
    Py_INCREF(x);
    ASSERT_EQ(tl_py_live_note_n(&ctx, &x, 1, tl_py_pin_epoch_now(&ctx), 1), TL_OK);   /* r1 */
    ASSERT_EQ(tl_py_live_note_n(&ctx, &x, 1, tl_py_pin_epoch_now(&ctx), 1), TL_OK);   /* r2 */

    tl_py_on_drop_handle(&ctx, 1, tl_py_handle_encode(x));   /* r1 removed */
    tl_py_pin_t* p = tl_py_pins_enter(&ctx);                 /* P opens: it can yield r2 */
    ASSERT(p != NULL);
    tl_py_on_drop_handle(&ctx, 2, tl_py_handle_encode(x));   /* r2 removed */

    ASSERT_EQ(tl_py_drain_retired(&ctx, 0), 1);              /* one drain claims both; only r1 goes */
    ASSERT_EQ(Py_REFCNT(x), 2);                              /* ours and r2's */
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 1);

    tl_py_pins_exit_and_maybe_drain(&ctx, p);                /* nobody can yield r2 any more */
    ASSERT_EQ(Py_REFCNT(x), 1);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

    tl_py_live_release_all(&ctx);
    Py_DECREF(x);
    tl_py_handle_ctx_destroy(&ctx);
}

/*===========================================================================
 * The live table: compact and in first-insert order (F-095, F-105), its
 * teardown (F-008), the context's own allocation (F-117 item 4)
 *===========================================================================*/

/* F-095: payloads at ever new addresses (references to a large pool of long-lived objects) through a constant window
 * of live records. 1.4.0's table counted dropped slots toward its load and doubled, so its size followed every address
 * ever stored, and it kept each replaced table until the context died. A rebuild sized from the live count compacts
 * instead: 10,000 live payloads stay within 64k index slots, and a replaced table is freed at once (no walker here).
 * The addresses are never dereferenced: the table only hashes and compares them, and all are dropped before teardown. */
TEST(f095_address_churn_keeps_the_live_table_compact)
{
    enum { WINDOW = 10000, TOTAL = 1000000 };
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    size_t worst = 0;
    for (size_t i = 0; i < TOTAL; i++) {
        PyObject* p = (PyObject*)(uintptr_t)(0x100000 + 64 * i);
        ASSERT_EQ(tl_py_live_note_n(&ctx, &p, 1, 0, 1), TL_OK);
        if (i >= WINDOW) {
            tl_py_live_note_drop(&ctx, (PyObject*)(uintptr_t)(0x100000 + 64 * (i - WINDOW)));
        }
        size_t cap = tl_py_test_live_cap(&ctx);
        worst = cap > worst ? cap : worst;
        if (ctx.retired_tables != NULL || cap > 65536) {
            printf("\n    after %zu distinct payloads (%zu live): %zu index slots, a replaced table %s",
                   i + 1, ctx.live_len, cap, ctx.retired_tables != NULL ? "kept" : "freed");
        }
        ASSERT(ctx.retired_tables == NULL);
        ASSERT(cap <= 65536);
    }
    ASSERT_EQ(ctx.live_len, WINDOW);
    for (size_t i = TOTAL - WINDOW; i < TOTAL; i++) {
        tl_py_live_note_drop(&ctx, (PyObject*)(uintptr_t)(0x100000 + 64 * i));
    }
    ASSERT_EQ(ctx.live_len, 0);
    printf("(largest table %zu slots) ", worst);
    tl_py_handle_ctx_destroy(&ctx);
}

/* F-095 (CP6C-A-2): deletes shrink the table, at the next write. A drop only leaves a hole, O(1); the write that then
 * finds fewer live payloads than 1/16 of the index rebuilds the table smaller, and a writer holding core_lock (grow ==
 * 0) gets TL_EBUSY first, so it shrinks the table in tl_py_live_reserve with core_lock released (F-173). bind-u9
 * rebuilt it inside the drop, under live_lock: an O(table) hold in whatever drain made the last hole, a reader's exit
 * or close() included. The addresses are never dereferenced. */
TEST(f095_a_write_after_a_mass_delete_shrinks_the_table)
{
    enum { N = 10000, KEEP = 5 };
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    for (size_t i = 0; i < N; i++) {
        PyObject* p = (PyObject*)(uintptr_t)(0x100000 + 64 * i);
        ASSERT_EQ(tl_py_live_note_n(&ctx, &p, 1, 0, 1), TL_OK);
    }
    size_t full = tl_py_test_live_cap(&ctx);
    for (size_t i = KEEP; i < N; i++) {
        tl_py_live_note_drop(&ctx, (PyObject*)(uintptr_t)(0x100000 + 64 * i));
    }
    size_t dropped = tl_py_test_live_cap(&ctx);
    if (dropped != full) {
        printf("\n    a drop rebuilt the table under live_lock: %zu -> %zu index slots", full, dropped);
    }
    ASSERT_EQ(dropped, full);

    PyObject* p = (PyObject*)(uintptr_t)(0x100000 + 64 * N);
    tl_status_t st = tl_py_live_note_n(&ctx, &p, 1, 0, 0);   /* a writer holding core_lock */
    if (st != TL_EBUSY) {
        size_t cap = tl_py_test_live_cap(&ctx);
        printf("\n    after deleting all but %d of %d payloads, a write under core_lock %s (%zu index slots)", KEEP, N,
               cap < full ? "rebuilt the table there (F-173)" : "found room: the table never shrinks", cap);
    }
    ASSERT_EQ(st, TL_EBUSY);
    ASSERT_EQ(ctx.live_len, KEEP);   /* nothing registered */
    ASSERT_EQ(tl_py_live_reserve(&ctx, &p, 1), TL_OK);   /* the writer, core_lock released */
    size_t shrunk = tl_py_test_live_cap(&ctx);
    ASSERT(shrunk <= 64);
    ASSERT_EQ(tl_py_live_note_n(&ctx, &p, 1, 0, 0), TL_OK);
    ASSERT_EQ(ctx.live_len, KEEP + 1);
    printf("(index %zu -> %zu slots at the write) ", full, shrunk);

    for (size_t i = 0; i < KEEP; i++) {
        tl_py_live_note_drop(&ctx, (PyObject*)(uintptr_t)(0x100000 + 64 * i));
    }
    tl_py_live_note_drop(&ctx, p);
    ASSERT_EQ(ctx.live_len, 0);
    tl_py_handle_ctx_destroy(&ctx);
}

/* What one tp_traverse visits, in order. */
typedef struct {
    PyObject** seen;
    size_t n;
    size_t cap;
} visit_log_t;

static int record_visit(PyObject* obj, void* arg)
{
    visit_log_t* v = (visit_log_t*)arg;
    if (v->n < v->cap) {
        v->seen[v->n] = obj;
    }
    v->n++;
    return 0;
}

enum { F105_POOL = 400, F105_VISITS = 1 << 16 };

/* The multiset a live table must hold: distinct payloads in first-insert order, each with its record count. A payload
 * whose count falls to 0 leaves; inserted again, it goes to the end. */
typedef struct {
    PyObject* obj[F105_POOL];
    uint64_t count[F105_POOL];
    size_t n;
} f105_model_t;

static uint64_t f105_rng = 88172645463325252ULL;

static uint64_t f105_next(void)
{
    f105_rng ^= f105_rng << 13;
    f105_rng ^= f105_rng >> 7;
    f105_rng ^= f105_rng << 17;
    return f105_rng;
}

static tl_status_t f105_insert(tl_py_handle_ctx_t* ctx, f105_model_t* m, PyObject* o)
{
    tl_status_t st = tl_py_live_note_n(ctx, &o, 1, 0, 1);
    size_t i = 0;
    while (i < m->n && m->obj[i] != o) {
        i++;
    }
    if (i == m->n) {
        m->obj[m->n] = o;
        m->count[m->n++] = 0;
    }
    m->count[i]++;
    return st;
}

static void f105_drop(tl_py_handle_ctx_t* ctx, f105_model_t* m, size_t i)
{
    tl_py_live_note_drop(ctx, m->obj[i]);
    if (--m->count[i] == 0) {
        for (size_t j = i + 1; j < m->n; j++) {
            m->obj[j - 1] = m->obj[j];
            m->count[j - 1] = m->count[j];
        }
        m->n--;
    }
}

/* 0 when one traverse visits each live payload once per record, in first-insert order; else prints the difference. */
static int f105_check(tl_py_handle_ctx_t* ctx, const f105_model_t* m, PyObject** buf, const char* phase)
{
    visit_log_t v = {buf, 0, F105_VISITS};
    (void)tl_py_handle_ctx_traverse(ctx, record_visit, &v);
    size_t k = 0;
    for (size_t i = 0; i < m->n; i++) {
        for (uint64_t c = 0; c < m->count[i]; c++, k++) {
            if (k >= v.n || k >= F105_VISITS || buf[k] != m->obj[i]) {
                printf("\n    %s: visit %zu of %zu is not live payload %zu of %zu in first-insert order",
                       phase, k, v.n, i, m->n);
                return -1;
            }
        }
    }
    if (v.n != k || ctx->live_len != m->n) {
        printf("\n    %s: %zu visits and %zu entries, expected %zu and %zu", phase, v.n, ctx->live_len, k, m->n);
        return -1;
    }
    return 0;
}

/* F-105: tp_traverse visited the payloads in pointer-hash order and walked every slot of the hash table, empty ones
 * included; CPython 3.14 pays heavily for visiting old objects out of allocation order (1M bulk-loaded dicts: a
 * collection took 11x an ordered list). The table keeps its entries in first-insert order, so one traverse visits each
 * live payload once per record in that order, across growth, compaction and shrink rebuilds, with shared payloads,
 * drops and re-inserts interleaved; and it examines no slot beyond the entries (test-build counter test_walked). */
TEST(f105_traverse_visits_live_payloads_in_first_insert_order)
{
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    PyObject* pool[F105_POOL];
    for (int i = 0; i < F105_POOL; i++) {
        pool[i] = PyDict_New();
        ASSERT(pool[i] != NULL);
    }
    f105_model_t* m = (f105_model_t*)calloc(1, sizeof(*m));
    PyObject** buf = (PyObject**)malloc(F105_VISITS * sizeof(*buf));
    ASSERT(m != NULL && buf != NULL);

    for (int i = 0; i < 300; i++) {   /* growth rebuilds */
        ASSERT_EQ(f105_insert(&ctx, m, pool[i]), TL_OK);
    }
    int bad = f105_check(&ctx, m, buf, "after 300 inserts");
    ASSERT_EQ(bad, 0);
    size_t grown = tl_py_test_live_cap(&ctx);

    for (int k = 0; k < 6000; k++) {   /* shared payloads, drops, re-inserts: holes, compactions */
        uint64_t r = f105_next();
        if (r % 5 < 3 || m->n == 0) {
            ASSERT_EQ(f105_insert(&ctx, m, pool[(r >> 8) % F105_POOL]), TL_OK);
        } else {
            f105_drop(&ctx, m, (size_t)((r >> 8) % m->n));
        }
        if (k % 500 == 499) {
            bad = f105_check(&ctx, m, buf, "churn");
            ASSERT_EQ(bad, 0);
        }
    }

    while (m->n > 5) {   /* holes: the next write shrinks the table */
        f105_drop(&ctx, m, (size_t)(f105_next() % m->n));
    }
    bad = f105_check(&ctx, m, buf, "after the drops");
    ASSERT_EQ(bad, 0);

    size_t shrunk = 0;
    for (int i = 0; i < F105_POOL && m->n < 205; i++) {   /* fresh payloads: rebuilds drop the holes */
        size_t j = 0;
        while (j < m->n && m->obj[j] != pool[i]) {
            j++;
        }
        if (j == m->n) {
            ASSERT_EQ(f105_insert(&ctx, m, pool[i]), TL_OK);
            if (shrunk == 0) {   /* the first write after the drops: a shrink rebuild */
                shrunk = tl_py_test_live_cap(&ctx);
                bad = f105_check(&ctx, m, buf, "after the shrink");
                ASSERT_EQ(bad, 0);
            }
        }
    }
    if (!(shrunk < grown)) {
        printf("\n    the write after the drops did not shrink the table: %zu index slots, %zu before", shrunk, grown);
    }
    ASSERT(shrunk < grown);
    bad = f105_check(&ctx, m, buf, "after the fresh inserts");
    ASSERT_EQ(bad, 0);
    atomic_store(&ctx.test_walked, 0);
    visit_log_t v = {buf, 0, F105_VISITS};
    (void)tl_py_handle_ctx_traverse(&ctx, record_visit, &v);
    uint64_t walked = atomic_load(&ctx.test_walked);
    if (walked != m->n) {   /* the rebuilds left no hole: every slot the walk examines holds a live payload */
        printf("\n    one traverse examined %llu slots for %zu live payloads", (unsigned long long)walked, m->n);
    }
    ASSERT_EQ(walked, m->n);
    printf("(index %zu -> %zu -> %zu slots) ", grown, shrunk, tl_py_test_live_cap(&ctx));

    while (m->n > 0) {
        f105_drop(&ctx, m, 0);
    }
    tl_py_handle_ctx_destroy(&ctx);
    for (int i = 0; i < F105_POOL; i++) {
        Py_DECREF(pool[i]);
    }
    free(buf);
    free(m);
}

/* F-008: the context's teardown released the live table's payloads from a scratch array of one slot per stored
 * record; when that malloc failed it emptied the table without a single Py_DECREF and every payload leaked, silently
 * in release builds. The table is detached and walked in place: with every allocation of py_handle.c failing, 1,000
 * distinct payloads and one payload stored 1,000 times all come back to their base reference counts. */
TEST(f008_live_release_all_exact_refcounts_under_alloc_failure)
{
    enum { N = 1000 };
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);
    PyObject* shared = PyDict_New();
    ASSERT(shared != NULL);
    Py_ssize_t shared_base = Py_REFCNT(shared);
    PyObject* objs[N];
    Py_ssize_t base[N];
    for (int i = 0; i < N; i++) {
        objs[i] = PyDict_New();
        ASSERT(objs[i] != NULL);
        base[i] = Py_REFCNT(objs[i]);
        Py_INCREF(objs[i]);   /* the log's references */
        Py_INCREF(shared);
        ASSERT_EQ(tl_py_live_note_n(ctx, &objs[i], 1, 0, 1), TL_OK);
        ASSERT_EQ(tl_py_live_note_n(ctx, &shared, 1, 0, 1), TL_OK);
    }

    tl_py_test_fail_allocations(1);
    tl_py_handle_ctx_decref(ctx);   /* the last reference: the live table goes */
    tl_py_test_fail_allocations(0);

    int kept = 0;
    for (int i = 0; i < N; i++) {
        kept += Py_REFCNT(objs[i]) != base[i];
    }
    if (kept != 0 || Py_REFCNT(shared) != shared_base) {
        printf("\n    %d of %d payloads kept a reference; the shared one %lld",
               kept, N, (long long)(Py_REFCNT(shared) - shared_base));
    }
    ASSERT_EQ(kept, 0);
    ASSERT_EQ(Py_REFCNT(shared), shared_base);
    for (int i = 0; i < N; i++) {
        Py_DECREF(objs[i]);
    }
    Py_DECREF(shared);
}

/* F-008 (CP6C-C-3): close() releases the payloads without allocating, also when the engine removed most of them and
 * no drain ran yet: the last decref's forced drain drops them from the table, then release_all frees it. bind-u9's
 * drops shrank the table under 1/16 live, so that drain built smaller tables for release_all to free right after (2 to
 * 5 mallocs, 5.9 MB, with 1M payloads). Counted: py_handle.c's mallocs in the last decref (test builds). */
TEST(f008_teardown_with_removed_payloads_allocates_nothing)
{
    enum { N = 20000, KEEP = 100 };
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);
    PyObject** objs = (PyObject**)malloc(N * sizeof(*objs));
    ASSERT(objs != NULL);
    for (int i = 0; i < N; i++) {
        objs[i] = PyDict_New();
        ASSERT(objs[i] != NULL);
        Py_INCREF(objs[i]);   /* the log's reference */
        ASSERT_EQ(tl_py_live_note_n(ctx, &objs[i], 1, 0, 1), TL_OK);
    }
    for (int i = 0; i < N - KEEP; i++) {   /* removed by the engine; nobody drained them */
        tl_py_on_drop_handle(ctx, (tl_ts_t)i, tl_py_handle_encode(objs[i]));
    }
    ASSERT_EQ(tl_py_retired_queue_len(ctx), (uint64_t)(N - KEEP));
    uint64_t before = tl_py_test_malloc_calls();
    tl_py_handle_ctx_decref(ctx);   /* the last reference, as close() drops it */
    uint64_t mallocs = tl_py_test_malloc_calls() - before;
    int kept = 0;
    for (int i = 0; i < N; i++) {
        kept += Py_REFCNT(objs[i]) != 1;
        Py_DECREF(objs[i]);
    }
    free(objs);
    if (mallocs != 0 || kept != 0) {
        printf("\n    the teardown of %d payloads, %d removed and undrained: %llu mallocs, %d references kept",
               N, N - KEEP, (unsigned long long)mallocs, kept);
    }
    ASSERT_EQ(kept, 0);
    ASSERT_EQ(mallocs, 0);
}

/* F-095, F-008 (CP6C-A-1, C-2): lock-free walkers, as tp_traverse runs where nothing stops the world (a Py_DEBUG
 * build's PyObject_GC_Track, Timelog._lock_stats()), against a writer whose rebuilds grow, compact and shrink the
 * table and whose release_all ends every round. A rebuild frees the table it replaced at once only when no walker is
 * registered (the walker registers, then reloads the table: a Dekker pair), and release_all waits out the walkers
 * before it frees the detached tables; break either and a walker reads a freed table (ASan: heap-use-after-free, the
 * c-asan leg). Each round's rebuild and release_all start while a walker is visiting entries, whose visit is slowed
 * so it is still inside when they run. The payloads are float objects the test keeps alive; the walkers never touch
 * them. Bounded to about one second. */
typedef struct {
    tl_py_handle_ctx_t* ctx;
    atomic_int stop;
    atomic_int running;
    atomic_int inside[2];       /* walker i is visiting entries */
    _Atomic(uint64_t) walks;
} f095_walk_t;

typedef struct {
    f095_walk_t* w;
    int id;
} f095_walker_arg_t;

static int f095_slow_visit(PyObject* obj, void* arg)
{
    (void)obj;   /* never dereferenced */
    atomic_store_explicit((atomic_int*)arg, 1, memory_order_relaxed);
    for (volatile int i = 0; i < 64; i++) {
    }
    return 0;
}

static void f095_walker(void* p)
{
    f095_walker_arg_t* a = (f095_walker_arg_t*)p;
    f095_walk_t* w = a->w;
    while (!atomic_load(&w->stop)) {
        (void)tl_py_handle_ctx_traverse(w->ctx, f095_slow_visit, &w->inside[a->id]);
        atomic_store(&w->inside[a->id], 0);
        (void)tl_py_test_live_cap(w->ctx);
        atomic_fetch_add_explicit(&w->walks, 1, memory_order_relaxed);
        for (volatile int i = 0; i < 20000; i++) {   /* a gap, unregistered: the writer's walker waits end */
        }
    }
    atomic_fetch_sub(&w->running, 1);
}

static int f095_wait_inside(f095_walk_t* w)
{
    for (long spin = 0; spin < (1L << 28); spin++) {
        if (atomic_load(&w->inside[0]) || atomic_load(&w->inside[1])) {
            return 1;
        }
    }
    return 0;
}

static double f095_now(void)
{
    struct timespec ts;
#ifdef _WIN32
    timespec_get(&ts, TIME_UTC);
#else
    clock_gettime(CLOCK_REALTIME, &ts);   /* timespec_get is macOS 10.15+ (F-369) */
#endif
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static uint64_t f095_rng(uint64_t* s)
{
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

TEST(f095_lock_free_walkers_race_rebuilds_and_release_all)
{
    enum { POOL = 1500, EXTRA = 4096, BATCH = 64 };
    tl_py_handle_ctx_t ctx;
    ASSERT_EQ(tl_py_handle_ctx_init(&ctx, 0), TL_OK);
    PyObject** pool = (PyObject**)malloc(POOL * sizeof(*pool));
    Py_ssize_t* base = (Py_ssize_t*)malloc(POOL * sizeof(*base));
    uint32_t* count = (uint32_t*)calloc(POOL, sizeof(*count));
    PyObject** extra = (PyObject**)malloc(EXTRA * sizeof(*extra));
    ASSERT(pool != NULL && base != NULL && count != NULL && extra != NULL);
    for (int i = 0; i < POOL; i++) {
        pool[i] = PyFloat_FromDouble(i + 0.5);
        ASSERT(pool[i] != NULL);
        base[i] = Py_REFCNT(pool[i]);
    }
    for (int i = 0; i < EXTRA; i++) {   /* never registered, never dereferenced: room a rebuild must make */
        extra[i] = (PyObject*)(uintptr_t)(0x100000 + 64 * (uintptr_t)i);
    }

    f095_walk_t w = {.ctx = &ctx};
    atomic_init(&w.stop, 0);
    atomic_init(&w.running, 0);
    atomic_init(&w.inside[0], 0);
    atomic_init(&w.inside[1], 0);
    atomic_init(&w.walks, 0);
    f095_walker_arg_t args[2] = {{&w, 0}, {&w, 1}};
    int started = 0;
    for (int t = 0; t < 2; t++) {   /* no ASSERT until the walkers are gone: they read this frame */
        atomic_fetch_add(&w.running, 1);
        if (PyThread_start_new_thread(f095_walker, &args[t]) == PYTHREAD_INVALID_THREAD_ID) {
            atomic_fetch_sub(&w.running, 1);
        } else {
            started++;
        }
    }

    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    size_t rounds = 0, kept = 0, released = 0, failed = started == 2 ? 0 : 1;
    for (double end = f095_now() + 1.0; f095_now() < end && failed == 0; rounds++) {
        /* failed ends the churn at once: a table that doubles at every rebuild reached 24 GiB here in row F-095's run. */
        for (int op = 0; op < 40 && failed == 0; op++) {   /* the writer's churn: batches with repeats, drops, rollbacks */
            failed += tl_py_test_live_cap(&ctx) > 65536;
            uint64_t r = f095_rng(&rng);
            if (r % 4 != 0) {
                PyObject* batch[BATCH];
                size_t idx[BATCH], n = 1 + (size_t)((r >> 8) % BATCH);
                for (size_t j = 0; j < n; j++) {
                    idx[j] = j > 0 && f095_rng(&rng) % 4 == 0 ? idx[j - 1] : (size_t)(f095_rng(&rng) % POOL);
                    batch[j] = pool[idx[j]];
                    Py_INCREF(batch[j]);   /* the log's reference */
                }
                tl_status_t st = tl_py_live_note_n(&ctx, batch, n, 0, 0);
                if (st == TL_EBUSY) {   /* as a write does: grow or shrink with core_lock released, retry */
                    st = tl_py_live_reserve(&ctx, batch, n);
                    st = st == TL_OK ? tl_py_live_note_n(&ctx, batch, n, 0, 1) : st;
                }
                failed += st != TL_OK;
                for (size_t j = 0; j < n; j++) {
                    count[idx[j]]++;
                }
                if (f095_rng(&rng) % 8 == 0) {   /* rolled back, as a write the engine rejects */
                    tl_py_live_unnote_n(&ctx, batch, n);
                    for (size_t j = 0; j < n; j++) {
                        count[idx[j]]--;
                        Py_DECREF(batch[j]);
                    }
                }
            } else {
                for (int k = 0; k < 48; k++) {
                    size_t i = (size_t)(f095_rng(&rng) % POOL);
                    if (count[i] > 0) {
                        tl_py_live_note_drop(&ctx, pool[i]);
                        count[i]--;
                        Py_DECREF(pool[i]);
                    }
                }
            }
        }
        if (f095_wait_inside(&w)) {   /* a rebuild while a walker is on the table it replaces */
            size_t room = tl_py_test_live_cap(&ctx) / 3 * 2 - ctx.live_len + 1;
            failed += room > EXTRA || tl_py_live_reserve(&ctx, extra, room) != TL_OK;
            kept += ctx.retired_tables != NULL;   /* the replaced table waits for the walker */
        }
        released += f095_wait_inside(&w);   /* close() while a walker is on the table it frees */
        tl_py_live_release_all(&ctx);
        memset(count, 0, POOL * sizeof(*count));
    }
    atomic_store(&w.stop, 1);
    while (atomic_load(&w.running) != 0) {
    }

    tl_py_handle_ctx_destroy(&ctx);
    int moved = 0;
    for (int i = 0; i < POOL; i++) {
        moved += Py_REFCNT(pool[i]) != base[i];
        Py_DECREF(pool[i]);
    }
    uint64_t walks = atomic_load(&w.walks);
    free(extra);
    free(count);
    free(base);
    free(pool);
    printf("(%zu rounds, %llu walks, %zu rebuilds and %zu releases with a walker inside) ", rounds,
           (unsigned long long)walks, kept, released);
    ASSERT_EQ(started, 2);
    ASSERT_EQ(failed, 0);
    ASSERT_EQ(moved, 0);
    if (kept == 0 || released == 0) {
        printf("\n    trigger not reached: no rebuild kept a table for a walker, or no release_all met one");
    }
    ASSERT(kept > 0 && released > 0);
}

/* F-117 (item 4): the last decref without an attached thread state takes the branch documented as calling no Python
 * C-API, yet it freed the context with PyMem_Free, whose MEM domain needs an attached thread state. The context lives
 * in the RAW domain now: a hook on the MEM domain sees no free while the thread state is detached. */
static PyMemAllocatorEx f117_mem;
static int f117_detached_frees;

static void* f117_malloc(void* c, size_t n) { (void)c; return f117_mem.malloc(f117_mem.ctx, n); }
static void* f117_calloc(void* c, size_t n, size_t s) { (void)c; return f117_mem.calloc(f117_mem.ctx, n, s); }
static void* f117_realloc(void* c, void* p, size_t n) { (void)c; return f117_mem.realloc(f117_mem.ctx, p, n); }

static void f117_free(void* c, void* p)
{
    (void)c;
#if PY_VERSION_HEX >= 0x030D0000
    int detached = PyThreadState_GetUnchecked() == NULL;
#else
    int detached = _PyThreadState_UncheckedGet() == NULL;
#endif
    if (detached) {
        f117_detached_frees++;   /* and leaked: pymalloc's free crashes without a thread state */
        return;
    }
    f117_mem.free(f117_mem.ctx, p);
}

TEST(f117_detached_last_decref_calls_no_python_allocator)
{
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(ctx != NULL);
    PyMemAllocatorEx hook = {NULL, f117_malloc, f117_calloc, f117_realloc, f117_free};
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &f117_mem);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &hook);
    f117_detached_frees = 0;
    Py_BEGIN_ALLOW_THREADS
    tl_py_handle_ctx_decref(ctx);   /* no attached thread state: the unsafe-destroy branch */
    Py_END_ALLOW_THREADS
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &f117_mem);
    ASSERT_EQ(f117_detached_frees, 0);
}

/* F-309: on 3.12 the handle code took PyGILState_Check() for "a thread state is attached". CPython 3.12 switches
 * that check off for the whole process when a subinterpreter is created (new_interpreter, Python/pylifecycle.c), and
 * it then answers 1 from every thread: the probe went on to PyInterpreterState_Get(), a fatal error with no thread
 * state. So the last decref without a thread state, which is guarded to leak, killed the process. Last in the suite:
 * the switch stays off once thrown. */
TEST(f309_detached_last_decref_after_a_subinterpreter_was_created)
{
    PyObject* obj = PyList_New(0);
    tl_py_handle_ctx_t* ctx = tl_py_handle_ctx_new(0);
    ASSERT(obj != NULL && ctx != NULL);
    Py_INCREF(obj);                                  /* the reference the context tracks */
    ASSERT_EQ(tl_py_live_note_n(ctx, &obj, 1, tl_py_pin_epoch_now(ctx), 1), TL_OK);
    Py_ssize_t held = Py_REFCNT(obj);

    PyThreadState* main_ts = PyThreadState_Get();
    PyThreadState* sub = Py_NewInterpreter();
    ASSERT(sub != NULL);
    PyThreadState_Swap(main_ts);

    Py_BEGIN_ALLOW_THREADS
    tl_py_handle_ctx_decref(ctx);   /* no attached thread state: the branch that leaks, never the Python C-API */
    Py_END_ALLOW_THREADS
    ASSERT_EQ(Py_REFCNT(obj), held);                 /* leaked as documented, not released without a thread state */

    PyThreadState_Swap(sub);
    Py_EndInterpreter(sub);
    PyThreadState_Swap(main_ts);
    Py_DECREF(obj);                                  /* the leaked reference, taken back here */
    Py_DECREF(obj);
}

/**
 * Run all py_handle tests. Returns number of failures.
 * Python must already be initialized before calling this.
 */
int run_py_handle_tests(void)
{
    /* Reset counters for this suite */
    tests_run = 0;
    tests_failed = 0;

    run_ctx_init_destroy();
    run_ctx_init_null_fails();
    run_ctx_new_refcount_incref_decref();
    run_ctx_last_decref_drains_retired_queue();
    run_ctx_last_decref_releases_live_table();
    run_f173_note_n_all_or_nothing();
    run_pins_enter_exit();
    run_handle_encode_decode_roundtrip();
    run_on_drop_enqueues();
    run_drain_reentrancy_guard();
    run_f252_a_reader_exit_inside_a_drain_strands_nothing();
    run_drain_blocked_by_pins();
    run_force_drain_ignores_pins();
    run_batch_limit();
    run_multiple_on_drop_concurrent_simulation();
    run_f171_cursor_restarts_on_rising_stamps();
    run_f170_shared_payload_removed_before_and_after_a_reader();
    run_f095_address_churn_keeps_the_live_table_compact();
    run_f095_a_write_after_a_mass_delete_shrinks_the_table();
    run_f105_traverse_visits_live_payloads_in_first_insert_order();
    run_f008_live_release_all_exact_refcounts_under_alloc_failure();
    run_f008_teardown_with_removed_payloads_allocates_nothing();
    run_f095_lock_free_walkers_race_rebuilds_and_release_all();
    run_f117_detached_last_decref_calls_no_python_allocator();
    run_f309_detached_last_decref_after_a_subinterpreter_was_created();

    return tests_failed;
}

#ifndef TEST_PY_MAIN
/* Standalone executable entry point */
int main(int argc, char* argv[])
{
    (void)argc;
    (void)argv;

    tlpy_init_python();

    printf("Running py_handle tests...\n");
    (void)run_py_handle_tests();

    return tlpy_test_report();
}
#endif /* TEST_PY_MAIN */
