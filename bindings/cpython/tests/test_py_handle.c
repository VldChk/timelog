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
    tl_py_handle_ctx_t ctx;
    tl_py_handle_ctx_init(&ctx, 0);

    if (PyType_Ready(&Reentrant_Type) < 0) {
        PyErr_Print();
        tests_failed++;
        return;
    }

    ReentrantObj* obj = (ReentrantObj*)Reentrant_Type.tp_alloc(&Reentrant_Type, 0);
    ASSERT(obj != NULL);
    obj->ctx = &ctx;

    /* Use the sole reference as the engine-owned ref */
    tl_handle_t h = tl_py_handle_encode((PyObject*)obj);
    tl_py_on_drop_handle(&ctx, 1000, h);

    size_t drained = tl_py_drain_retired(&ctx, 0);
    ASSERT_EQ(drained, 1);
    ASSERT_EQ(tl_py_retired_queue_len(&ctx), 0);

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
    run_drain_blocked_by_pins();
    run_force_drain_ignores_pins();
    run_batch_limit();
    run_multiple_on_drop_concurrent_simulation();
    run_f171_cursor_restarts_on_rising_stamps();
    run_f170_shared_payload_removed_before_and_after_a_reader();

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
