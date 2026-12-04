/**
 * @file test_py_timelog.c
 * @brief Unit tests for PyTimelog CPython extension
 *
 * TDD-driven tests for the PyTimelog wrapper type.
 * Tests run with Python initialized on an attached Python thread state.
 */

#include "py_test_harness.h"

#include "timelogpy/py_timelog.h"
#include "timelogpy/py_handle.h"
#include "timelogpy/py_errors.h"
#include "timelogpy/py_module_state.h"
#include "timelog/timelog.h"
#include "query/tl_snapshot.h"   /* F-135 test corrupts a flushed page */
#include "internal/tl_timelog_internal.h"   /* F-137 reads the engine config */

static PyObject* test_module = NULL;
static PyObject* test_timelog_type = NULL;
static PyObject* test_timelog_error = NULL;
static PyObject* test_timelog_busy_error = NULL;

static int tlpy_init_test_module(void)
{
    PyObject* modules = NULL;

    test_module = TlPy_Test_CreateModule();
    if (test_module == NULL) {
        return -1;
    }

    if (TlPy_Test_ExecModule(test_module) < 0) {
        return -1;
    }

    modules = PyImport_GetModuleDict();
    if (modules != NULL && PyDict_DelItemString(modules, "timelog._timelog") < 0) {
        PyErr_Clear();
    }

    test_timelog_type = PyObject_GetAttrString(test_module, "Timelog");
    if (test_timelog_type == NULL) {
        return -1;
    }

    test_timelog_error = PyObject_GetAttrString(test_module, "TimelogError");
    test_timelog_busy_error = PyObject_GetAttrString(test_module, "TimelogBusyError");
    if (test_timelog_error == NULL || test_timelog_busy_error == NULL) {
        return -1;
    }

    return 0;
}

static void tlpy_clear_test_module(void)
{
    PyObject* modules = PyImport_GetModuleDict();

    if (modules != NULL) {
        if (PyDict_DelItemString(modules, "timelog._timelog") < 0) {
            PyErr_Clear();
        }
    }

    Py_CLEAR(test_timelog_busy_error);
    Py_CLEAR(test_timelog_error);
    Py_CLEAR(test_timelog_type);
    Py_CLEAR(test_module);
}

/*===========================================================================
 * Helper: Create a PyTimelog instance with default config
 *===========================================================================*/

static PyTimelog* create_timelog_default(void)
{
    PyObject* args = PyTuple_New(0);
    if (args == NULL) return NULL;

    PyObject* kwargs = PyDict_New();
    if (kwargs == NULL) {
        Py_DECREF(args);
        return NULL;
    }

    PyTimelog* self = (PyTimelog*)PyObject_Call(test_timelog_type, args, kwargs);

    Py_DECREF(args);
    Py_DECREF(kwargs);
    return self;
}

/*===========================================================================
 * Helper: Create a PyTimelog instance with custom config
 *===========================================================================*/

static PyTimelog* create_timelog_custom(const char* maint_mode,
                                         const char* busy_policy)
{
    PyObject* args = PyTuple_New(0);
    if (args == NULL) return NULL;

    PyObject* kwargs = PyDict_New();
    if (kwargs == NULL) {
        Py_DECREF(args);
        return NULL;
    }

    if (maint_mode != NULL) {
        PyObject* val = PyUnicode_FromString(maint_mode);
        PyDict_SetItemString(kwargs, "maintenance", val);
        Py_DECREF(val);
    }

    if (busy_policy != NULL) {
        PyObject* val = PyUnicode_FromString(busy_policy);
        PyDict_SetItemString(kwargs, "busy_policy", val);
        Py_DECREF(val);
    }

    PyTimelog* self = (PyTimelog*)PyObject_Call(test_timelog_type, args, kwargs);

    Py_DECREF(args);
    Py_DECREF(kwargs);
    return self;
}

/*===========================================================================
 * Helper: Close and deallocate PyTimelog
 *===========================================================================*/

static void close_and_dealloc(PyTimelog* self)
{
    if (self == NULL) return;

    /* Call close method */
    PyObject* close_method = PyObject_GetAttrString((PyObject*)self, "close");
    if (close_method != NULL) {
        PyObject* result = PyObject_CallNoArgs(close_method);
        Py_XDECREF(result);
        Py_DECREF(close_method);
    }
    PyErr_Clear();  /* Ignore any errors from close */

    /* Deallocate */
    Py_DECREF(self);
}

/*===========================================================================
 * Test Suite: Lifecycle
 *===========================================================================*/

TEST(init_defaults)
{
    /* Default config creates valid instance */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);
    ASSERT(tl->tl != NULL);
    ASSERT_EQ(tl->closed, 0);

    close_and_dealloc(tl);
}

TEST(init_custom_config)
{
    /* Create with background maintenance mode */
    PyTimelog* tl = create_timelog_custom("background", "raise");
    ASSERT_NOT_NULL(tl);
    ASSERT(tl->tl != NULL);
    ASSERT_EQ(tl->closed, 0);
    ASSERT_EQ(tl->maint_mode, TL_MAINT_BACKGROUND);
    ASSERT_EQ(tl->busy_policy, TL_PY_BUSY_RAISE);

    close_and_dealloc(tl);
}

TEST(engine_ctx_finalizer_deferred_by_active_pin)
{
    /*
     * Simulate the iterator/PageSpan lifetime contract directly: if a
     * Timelog dies while a snapshot pin exists, PyTimelog finalization must
     * detach but not close the core engine. The holder's last engine_ctx
     * decref is then responsible for tl_close().
     */
    PyTimelog* tl = create_timelog_custom("disabled", "raise");
    ASSERT_NOT_NULL(tl);
    ASSERT_NOT_NULL(tl->engine_ctx);
    ASSERT_NOT_NULL(tl->handle_ctx);

    tl_py_engine_ctx_t* engine_ctx = tl->engine_ctx;
    tl_py_handle_ctx_t* handle_ctx = tl->handle_ctx;
    tl_py_engine_ctx_incref(engine_ctx);
    tl_py_handle_ctx_incref(handle_ctx);
    tl_py_pin_t* pin = tl_py_pins_enter(handle_ctx);
    ASSERT(pin != NULL);

    ASSERT_EQ(atomic_load_explicit(&engine_ctx->refcnt, memory_order_acquire), 2);

    Py_DECREF((PyObject*)tl);

    ASSERT_NOT_NULL(engine_ctx->tl);
    ASSERT_EQ(atomic_load_explicit(&engine_ctx->refcnt, memory_order_acquire), 1);

    tl_py_pins_exit_and_maybe_drain(handle_ctx, pin);
    tl_py_handle_ctx_decref(handle_ctx);
    tl_py_engine_ctx_decref(engine_ctx);
}

/* F-137: every constructor kwarg reaches the engine, once flat (adaptive_*
 * and the compaction kwargs) and once grouped (adaptive=, compaction=). Each
 * value is distinct and non-default, so a kwarg dropped or stored into another
 * field fails. The old test passed 0 for most kwargs and asserted only that
 * the log opened: six mapping mutants passed it. */
#define F137_COMMON \
    "'time_unit': 'us', 'maintenance': 'disabled', 'busy_policy': 'silent', " \
    "'memtable_max_bytes': 3145728, 'target_page_bytes': 32784, 'sealed_max_runs': 7, " \
    "'drain_batch_limit': 11, 'ooo_budget_bytes': 307208, 'sealed_wait_ms': 13, " \
    "'maintenance_wakeup_ms': 17, 'max_delta_segments': 19, 'window_size': 5003, " \
    "'window_origin': -7, 'delete_debt_threshold': 0.375, "

static const char* const k_f137_flat = "{" F137_COMMON
    "'compaction_target_bytes': 1048599, 'max_compaction_inputs': 29, "
    "'max_compaction_windows': 31, 'adaptive_target_records': 37, "
    "'adaptive_min_window': 41, 'adaptive_max_window': 43000, "
    "'adaptive_hysteresis_pct': 47, 'adaptive_window_quantum': 53, 'adaptive_alpha': 0.625, "
    "'adaptive_warmup_flushes': 59, 'adaptive_stale_flushes': 61, "
    "'adaptive_failure_backoff_threshold': 67, 'adaptive_failure_backoff_pct': 71}";

static const char* const k_f137_grouped = "{" F137_COMMON
    "'compaction': {'target_bytes': 1048599, 'max_inputs': 29, 'max_windows': 31}, "
    "'adaptive': {'target_records': 37, 'min_window': 41, 'max_window': 43000, "
    "'hysteresis_pct': 47, 'window_quantum': 53, 'alpha': 0.625, 'warmup_flushes': 59, "
    "'stale_flushes': 61, 'failure_backoff_threshold': 67, 'failure_backoff_pct': 71}}";

/* Timelog(**kwargs) for a dict literal; NULL with an exception on failure. */
static PyTimelog* f137_open(const char* kwargs_literal)
{
    PyObject* globals = PyDict_New();
    PyObject* kwargs = globals ? PyRun_String(kwargs_literal, Py_eval_input, globals, globals) : NULL;
    PyObject* args = PyTuple_New(0);
    PyTimelog* tl = (kwargs != NULL && args != NULL)
        ? (PyTimelog*)PyObject_Call(test_timelog_type, args, kwargs) : NULL;
    Py_XDECREF(args);
    Py_XDECREF(kwargs);
    Py_XDECREF(globals);
    return tl;
}

/* 0 if the engine and the binding hold every value above, else the line of
 * the first one that differs. */
static int f137_mismatch(PyTimelog* tl)
{
    const tl_timelog_t* engine = tl->tl;
    const tl_config_t* c = &engine->config;
    const tl_py_handle_ctx_t* h = atomic_load_explicit(&tl->handle_ctx, memory_order_acquire);
#define F137_EXPECT(cond) do { if (!(cond)) return __LINE__; } while (0)
    F137_EXPECT(c->time_unit == TL_TIME_US);
    F137_EXPECT(c->maintenance_mode == TL_MAINT_DISABLED && tl->maint_mode == TL_MAINT_DISABLED);
    F137_EXPECT(tl->busy_policy == TL_PY_BUSY_SILENT);
    F137_EXPECT(c->memtable_max_bytes == 3145728);
    F137_EXPECT(c->target_page_bytes == 32784);
    F137_EXPECT(c->sealed_max_runs == 7);
    F137_EXPECT(h != NULL && h->drain_batch_limit == 11);
    F137_EXPECT(c->ooo_budget_bytes == 307208);
    F137_EXPECT(c->sealed_wait_ms == 0 && tl->bp_wait_ms == 13);   /* F-003: the binding waits */
    F137_EXPECT(c->maintenance_wakeup_ms == 17);
    F137_EXPECT(c->max_delta_segments == 19);
    F137_EXPECT(c->window_size == 5003);
    F137_EXPECT(c->window_origin == -7);
    F137_EXPECT(c->delete_debt_threshold == 0.375);
    F137_EXPECT(c->compaction_target_bytes == 1048599);
    F137_EXPECT(c->max_compaction_inputs == 29);
    F137_EXPECT(c->max_compaction_windows == 31);
    F137_EXPECT(c->adaptive.target_records == 37);
    F137_EXPECT(c->adaptive.min_window == 41);
    F137_EXPECT(c->adaptive.max_window == 43000);
    F137_EXPECT(c->adaptive.hysteresis_pct == 47);
    F137_EXPECT(c->adaptive.window_quantum == 53);
    F137_EXPECT(c->adaptive.alpha == 0.625);
    F137_EXPECT(c->adaptive.warmup_flushes == 59);
    F137_EXPECT(c->adaptive.stale_flushes == 61);
    F137_EXPECT(c->adaptive.failure_backoff_threshold == 67);
    F137_EXPECT(c->adaptive.failure_backoff_pct == 71);
#undef F137_EXPECT
    return 0;
}

TEST(f137_every_kwarg_reaches_the_engine)
{
    PyTimelog* flat = f137_open(k_f137_flat);
    ASSERT_NOT_NULL(flat);
    int flat_line = f137_mismatch(flat);
    close_and_dealloc(flat);
    ASSERT_EQ(0, flat_line);

    PyTimelog* grouped = f137_open(k_f137_grouped);
    ASSERT_NOT_NULL(grouped);
    int grouped_line = f137_mismatch(grouped);
    close_and_dealloc(grouped);
    ASSERT_EQ(0, grouped_line);
}

/* tp_init through the type's __init__: PyTimelog_init takes PyTimelog*, so a
 * call through the initproc pointer is undefined behaviour, which Clang's
 * UBSan (-fsanitize=function) reports and the no-recover build aborts on. */
static int call_init(PyTimelog* tl, PyObject* args, PyObject* kwargs)
{
    PyObject* init = PyObject_GetAttrString((PyObject*)tl, "__init__");
    PyObject* r = init != NULL ? PyObject_Call(init, args, kwargs) : NULL;
    Py_XDECREF(init);
    Py_XDECREF(r);
    return r != NULL ? 0 : -1;
}

TEST(reinit_fails)
{
    /* Re-init on open instance fails with TypeError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* args = PyTuple_New(0);
    PyObject* kwargs = PyDict_New();

    int result = call_init(tl, args, kwargs);
    ASSERT_EQ(result, -1);
    ASSERT_EXCEPTION(PyExc_TypeError);

    Py_DECREF(args);
    Py_DECREF(kwargs);
    close_and_dealloc(tl);
}

TEST(init_ignores_shadowed_sys_modules_entry)
{
    PyObject* modules = PyImport_GetModuleDict();
    PyObject* fake_module = PyModule_New("timelog._timelog");
    PyObject* args = PyTuple_New(0);
    PyObject* kwargs = PyDict_New();
    PyObject* tl = NULL;

    ASSERT_NOT_NULL(modules);
    ASSERT_NOT_NULL(fake_module);
    ASSERT_NOT_NULL(args);
    ASSERT_NOT_NULL(kwargs);
    ASSERT(PyDict_SetItemString(modules, "timelog._timelog", fake_module) == 0);

    tl = PyObject_Call(test_timelog_type, args, kwargs);
    ASSERT_NOT_NULL(tl);

    Py_DECREF(tl);
    ASSERT(PyDict_DelItemString(modules, "timelog._timelog") == 0);
    Py_DECREF(kwargs);
    Py_DECREF(args);
    Py_DECREF(fake_module);
}

TEST(close_idempotent)
{
    /* Close is idempotent - can be called multiple times */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    ASSERT_NOT_NULL(close_method);

    /* First close */
    PyObject* result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    ASSERT_EQ(tl->closed, 1);
    ASSERT_NULL(tl->tl);

    /* Second close - should not crash */
    result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(close_method);
    Py_DECREF(tl);
}

TEST(reopen_reuses_core_lock)
{
    /* Reopen is implemented as __init__ on a closed instance. The per-object
     * core_lock must be preserved across that transition; losing the pointer
     * leaks a PyThread lock and breaks the "lock freed only in dealloc"
     * contract. The op token's op_lock (F-002) follows the same rule. */
    PyTimelog* tl = create_timelog_custom("disabled", "raise");
    ASSERT_NOT_NULL(tl);
    ASSERT_NOT_NULL(tl->core_lock);
    ASSERT_NOT_NULL(tl->op_lock);
    PyThread_type_lock first_lock = tl->core_lock;
    PyThread_type_lock first_op_lock = tl->op_lock;

    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    ASSERT_NOT_NULL(close_method);
    PyObject* result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);
    Py_DECREF(close_method);

    ASSERT_NULL(tl->tl);
    ASSERT_EQ(tl->closed, 1);
    ASSERT(tl->core_lock == first_lock);
    ASSERT(tl->op_lock == first_op_lock);

    PyObject* args = PyTuple_New(0);
    PyObject* kwargs = PyDict_New();
    ASSERT_NOT_NULL(args);
    ASSERT_NOT_NULL(kwargs);

    PyObject* maint = PyUnicode_FromString("disabled");
    ASSERT_NOT_NULL(maint);
    ASSERT(PyDict_SetItemString(kwargs, "maintenance", maint) == 0);
    Py_DECREF(maint);

    int init_result = call_init(tl, args, kwargs);
    ASSERT_EQ(init_result, 0);
    ASSERT_NOT_NULL(tl->tl);
    ASSERT_EQ(tl->closed, 0);
    ASSERT(tl->core_lock == first_lock);
    ASSERT(tl->op_lock == first_op_lock);

    Py_DECREF(kwargs);
    Py_DECREF(args);
    close_and_dealloc(tl);
}

TEST(f174_new_allocates_core_lock_and_op_lock)
{
    /* CP3-A-5 (F-174): both locks exist from __new__ on. Allocated by the
     * first __init__, a close() on an object leaked from __new__ that raced it
     * could read core_lock NULL to lock and set to unlock: it released a lock
     * nobody held. */
    PyTypeObject* type = (PyTypeObject*)test_timelog_type;
    PyObject* args = PyTuple_New(0);
    ASSERT_NOT_NULL(args);
    PyTimelog* tl = (PyTimelog*)type->tp_new(type, args, NULL);
    Py_DECREF(args);
    ASSERT_NOT_NULL(tl);
    ASSERT_NOT_NULL(tl->core_lock);
    ASSERT_NOT_NULL(tl->op_lock);
    Py_DECREF(tl);
}

TEST(close_sets_state)
{
    /* Close sets tl=NULL and closed=1 */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);
    ASSERT(tl->tl != NULL);
    ASSERT_EQ(tl->closed, 0);

    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* result = PyObject_CallNoArgs(close_method);
    Py_XDECREF(result);
    Py_DECREF(close_method);

    ASSERT_NULL(tl->tl);
    ASSERT_EQ(tl->closed, 1);

    Py_DECREF(tl);
}

TEST(close_refuses_with_pins)
{
    /* Close raises TimelogError if pins > 0 */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Simulate active snapshot by incrementing pins */
    tl_py_pin_t* pin = tl_py_pins_enter(tl->handle_ctx);
    ASSERT(pin != NULL);
    ASSERT_EQ(tl_py_pins_count(tl->handle_ctx), 1);

    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* result = PyObject_CallNoArgs(close_method);

    /* Should fail */
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(test_timelog_error);

    /* Engine should still be open */
    ASSERT(tl->tl != NULL);
    ASSERT_EQ(tl->closed, 0);

    /* Release pin and close properly */
    tl_py_pins_exit_and_maybe_drain(tl->handle_ctx, pin);
    result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(close_method);
    Py_DECREF(tl);
}

TEST(dealloc_handles_unclosed)
{
    /* Dealloc on unclosed instance doesn't crash */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Don't close, just dealloc */
    Py_DECREF(tl);

    /* If we get here without crash, test passes */
}

TEST(gc_collects_timelog_cycle)
{
    PyObject* gc_mod = PyImport_ImportModule("gc");
    ASSERT_NOT_NULL(gc_mod);
    PyObject* weakref_mod = PyImport_ImportModule("weakref");
    ASSERT_NOT_NULL(weakref_mod);

    PyTimelog* tl = create_timelog_custom("disabled", "raise");
    ASSERT_NOT_NULL(tl);

    PyObject* weakref_fn = PyObject_GetAttrString(weakref_mod, "ref");
    ASSERT_NOT_NULL(weakref_fn);
    PyObject* wr = PyObject_CallFunctionObjArgs(weakref_fn, (PyObject*)tl, NULL);
    ASSERT_NOT_NULL(wr);

    /* Create cycle: timelog -> stored object(list) -> timelog */
    PyObject* holder = PyList_New(1);
    ASSERT_NOT_NULL(holder);
    Py_INCREF((PyObject*)tl);
    PyList_SET_ITEM(holder, 0, (PyObject*)tl);  /* Steals reference */

    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    ASSERT_NOT_NULL(append_method);
    PyObject* append_res = PyObject_CallFunction(append_method, "LO", 1LL, holder);
    ASSERT_NOT_NULL(append_res);
    Py_DECREF(append_res);
    Py_DECREF(append_method);
    Py_DECREF(holder);

    /* Drop external strong reference; only the cycle remains. */
    Py_DECREF((PyObject*)tl);

    for (int i = 0; i < 3; i++) {
        PyObject* collect_res = PyObject_CallMethod(gc_mod, "collect", NULL);
        ASSERT_NOT_NULL(collect_res);
        Py_DECREF(collect_res);
    }

    PyObject* target = PyObject_CallNoArgs(wr);
    ASSERT_NOT_NULL(target);
    ASSERT(target == Py_None);
    Py_DECREF(target);

    Py_DECREF(wr);
    Py_DECREF(weakref_fn);
    Py_DECREF(weakref_mod);
    Py_DECREF(gc_mod);
}

/*===========================================================================
 * Test Suite: Append
 *===========================================================================*/

TEST(append_incref)
{
    /*
     * Append increments refcount.
     *
     * IMPORTANT: Use a dict, not a small int. Small integers (-5 to 256)
     * are immortal in Python 3.12+ and their refcount doesn't change.
     */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Use dict - guaranteed non-immortal, fresh object */
    PyObject* obj = PyDict_New();
    ASSERT_NOT_NULL(obj);
    Py_ssize_t initial_refcnt = Py_REFCNT(obj);
    ASSERT_EQ(initial_refcnt, 1);  /* Freshly created dict has refcnt=1 */

    /* Call append(1000, obj) */
    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    ASSERT_NOT_NULL(append_method);

    PyObject* ts = PyLong_FromLongLong(1000);
    PyObject* args = PyTuple_Pack(2, ts, obj);
    PyObject* result = PyObject_Call(append_method, args, NULL);

    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    /* Release args tuple BEFORE checking refcount.
     * PyTuple_Pack INCREFs obj, so we must DECREF args first to get
     * the "net" refcount change from append.
     */
    Py_DECREF(args);
    Py_DECREF(ts);
    Py_DECREF(append_method);

    /* Refcount should be incremented by 1 (engine owns one ref) */
    ASSERT_EQ(Py_REFCNT(obj), initial_refcnt + 1);

    Py_DECREF(obj);
    close_and_dealloc(tl);
}

TEST(append_invalid_ts_type)
{
    /* Append with invalid ts type raises TypeError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    PyObject* ts = PyUnicode_FromString("not_an_int");
    PyObject* obj = PyLong_FromLong(42);
    PyObject* args = PyTuple_Pack(2, ts, obj);

    PyObject* result = PyObject_Call(append_method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_TypeError);

    Py_DECREF(args);
    Py_DECREF(obj);
    Py_DECREF(ts);
    Py_DECREF(append_method);
    close_and_dealloc(tl);
}

TEST(append_after_close)
{
    /* Append after close raises TimelogError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Close the timelog */
    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* close_result = PyObject_CallNoArgs(close_method);
    Py_XDECREF(close_result);
    Py_DECREF(close_method);

    /* Try to append */
    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    PyObject* ts = PyLong_FromLongLong(1000);
    PyObject* obj = PyLong_FromLong(42);
    PyObject* args = PyTuple_Pack(2, ts, obj);

    PyObject* result = PyObject_Call(append_method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(test_timelog_error);

    Py_DECREF(args);
    Py_DECREF(obj);
    Py_DECREF(ts);
    Py_DECREF(append_method);
    Py_DECREF(tl);
}

/*===========================================================================
 * Test Suite: Extend
 *===========================================================================*/

TEST(extend_empty)
{
    /* Extend with empty iterable is no-op */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* extend_method = PyObject_GetAttrString((PyObject*)tl, "extend");
    PyObject* empty_list = PyList_New(0);
    PyObject* args = PyTuple_Pack(1, empty_list);

    PyObject* result = PyObject_Call(extend_method, args, NULL);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(args);
    Py_DECREF(empty_list);
    Py_DECREF(extend_method);
    close_and_dealloc(tl);
}

TEST(extend_mostly_ordered_kw)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* extend_method = PyObject_GetAttrString((PyObject*)tl, "extend");
    PyObject* empty_list = PyList_New(0);
    PyObject* args = PyTuple_Pack(1, empty_list);
    PyObject* kwargs = PyDict_New();
    PyDict_SetItemString(kwargs, "mostly_ordered", Py_True);

    PyObject* result = PyObject_Call(extend_method, args, kwargs);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(kwargs);
    Py_DECREF(args);
    Py_DECREF(empty_list);
    Py_DECREF(extend_method);
    close_and_dealloc(tl);
}

TEST(bulk_append_basic)
{
    /* bulk_append(array.array('q', [1,2,3]), [10,20,30]) inserts 3 records;
     * a length-mismatched call raises ValueError and inserts nothing. */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* array_mod = PyImport_ImportModule("array");
    ASSERT_NOT_NULL(array_mod);
    PyObject* ts_list = Py_BuildValue("[LLL]", 1LL, 2LL, 3LL);
    ASSERT_NOT_NULL(ts_list);
    PyObject* ts_arr = PyObject_CallMethod(array_mod, "array", "sO",
                                           "q", ts_list);
    ASSERT_NOT_NULL(ts_arr);
    PyObject* objs = Py_BuildValue("[iii]", 10, 20, 30);
    ASSERT_NOT_NULL(objs);

    PyObject* result = PyObject_CallMethod((PyObject*)tl, "bulk_append",
                                           "OO", ts_arr, objs);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    /* Count via range(0, 100). */
    PyObject* it = PyObject_CallMethod((PyObject*)tl, "range",
                                       "LL", 0LL, 100LL);
    ASSERT_NOT_NULL(it);
    PyObject* iter = PyObject_GetIter(it);
    ASSERT_NOT_NULL(iter);
    Py_ssize_t count = 0;
    PyObject* item;
    while ((item = PyIter_Next(iter)) != NULL) {
        count++;
        Py_DECREF(item);
    }
    ASSERT(!PyErr_Occurred());
    ASSERT_EQ(count, 3);
    Py_DECREF(iter);
    PyObject* it_closed = PyObject_CallMethod(it, "close", NULL);
    ASSERT_NOT_NULL(it_closed);
    Py_DECREF(it_closed);
    Py_DECREF(it);

    /* Negative: length mismatch -> ValueError, nothing inserted. */
    PyObject* objs_short = Py_BuildValue("[i]", 99);
    ASSERT_NOT_NULL(objs_short);
    PyObject* bad = PyObject_CallMethod((PyObject*)tl, "bulk_append",
                                        "OO", ts_arr, objs_short);
    ASSERT(bad == NULL);
    ASSERT(PyErr_ExceptionMatches(PyExc_ValueError));
    PyErr_Clear();

    /* Re-count: the failed call must not have inserted anything. */
    PyObject* it2 = PyObject_CallMethod((PyObject*)tl, "range",
                                        "LL", 0LL, 100LL);
    ASSERT_NOT_NULL(it2);
    PyObject* iter2 = PyObject_GetIter(it2);
    ASSERT_NOT_NULL(iter2);
    Py_ssize_t count2 = 0;
    PyObject* item2;
    while ((item2 = PyIter_Next(iter2)) != NULL) {
        count2++;
        Py_DECREF(item2);
    }
    ASSERT(!PyErr_Occurred());
    ASSERT_EQ(count2, 3);
    Py_DECREF(iter2);
    PyObject* it2_closed = PyObject_CallMethod(it2, "close", NULL);
    ASSERT_NOT_NULL(it2_closed);
    Py_DECREF(it2_closed);
    Py_DECREF(it2);

    Py_DECREF(objs_short);
    Py_DECREF(objs);
    Py_DECREF(ts_arr);
    Py_DECREF(ts_list);
    Py_DECREF(array_mod);
    close_and_dealloc(tl);
}

TEST(extend_appends_all)
{
    /* Extend appends all items */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /*
     * Use dicts, not small ints. Small integers are immortal in Python 3.12+.
     * Fresh dicts have refcnt=1.
     */
    PyObject* obj1 = PyDict_New();
    PyObject* obj2 = PyDict_New();
    PyObject* obj3 = PyDict_New();
    ASSERT_NOT_NULL(obj1);
    ASSERT_NOT_NULL(obj2);
    ASSERT_NOT_NULL(obj3);

    /* Fresh dicts start at refcnt=1 */
    ASSERT_EQ(Py_REFCNT(obj1), 1);
    ASSERT_EQ(Py_REFCNT(obj2), 1);
    ASSERT_EQ(Py_REFCNT(obj3), 1);

    /*
     * Create list of (ts, obj) tuples.
     * PyTuple_Pack increfs its arguments, so after this:
     * obj1,2,3 refcnt = 2 (our ref + tuple's ref)
     */
    PyObject* list = PyList_New(3);
    PyList_SET_ITEM(list, 0, PyTuple_Pack(2, PyLong_FromLongLong(1000), obj1));
    PyList_SET_ITEM(list, 1, PyTuple_Pack(2, PyLong_FromLongLong(2000), obj2));
    PyList_SET_ITEM(list, 2, PyTuple_Pack(2, PyLong_FromLongLong(3000), obj3));

    /* After PyTuple_Pack: our ref (1) + tuple ref (1) = 2 */
    ASSERT_EQ(Py_REFCNT(obj1), 2);
    ASSERT_EQ(Py_REFCNT(obj2), 2);
    ASSERT_EQ(Py_REFCNT(obj3), 2);

    PyObject* extend_method = PyObject_GetAttrString((PyObject*)tl, "extend");
    PyObject* args = PyTuple_Pack(1, list);

    PyObject* result = PyObject_Call(extend_method, args, NULL);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    /*
     * After extend: our ref (1) + tuple ref (1) + engine ref (1) = 3
     */
    ASSERT_EQ(Py_REFCNT(obj1), 3);
    ASSERT_EQ(Py_REFCNT(obj2), 3);
    ASSERT_EQ(Py_REFCNT(obj3), 3);

    Py_DECREF(args);
    Py_DECREF(list);  /* This decrefs tuples, which decref obj1,2,3 */
    Py_DECREF(extend_method);

    /* After list cleanup: our ref (1) + engine ref (1) = 2 */
    ASSERT_EQ(Py_REFCNT(obj1), 2);
    ASSERT_EQ(Py_REFCNT(obj2), 2);
    ASSERT_EQ(Py_REFCNT(obj3), 2);

    Py_DECREF(obj1);
    Py_DECREF(obj2);
    Py_DECREF(obj3);
    close_and_dealloc(tl);
}

TEST(extend_generator_streaming)
{
    /* Extend should accept non-sequence iterables (generator) without materializing */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* extend_method = PyObject_GetAttrString((PyObject*)tl, "extend");
    ASSERT_NOT_NULL(extend_method);

    PyObject* globals = PyDict_New();
    ASSERT_NOT_NULL(globals);
    if (PyDict_SetItemString(globals, "__builtins__", PyEval_GetBuiltins()) < 0) {
        Py_DECREF(globals);
        Py_DECREF(extend_method);
        close_and_dealloc(tl);
        ASSERT(0);
    }

    PyObject* gen = PyRun_String(
        "((i, object()) for i in range(0, 1500))",
        Py_eval_input,
        globals,
        globals);
    ASSERT_NOT_NULL(gen);

    PyObject* args = PyTuple_Pack(1, gen);
    PyObject* result = PyObject_Call(extend_method, args, NULL);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(args);

    /* Generator should be exhausted */
    PyObject* next_item = PyIter_Next(gen);
    ASSERT_NULL(next_item);
    ASSERT(PyErr_Occurred() == NULL);

    Py_DECREF(gen);
    Py_DECREF(globals);
    Py_DECREF(extend_method);
    close_and_dealloc(tl);
}

/*===========================================================================
 * Test Suite: Delete
 *===========================================================================*/

TEST(delete_range_valid)
{
    /* delete_range with valid range succeeds */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_range");
    PyObject* t1 = PyLong_FromLongLong(100);
    PyObject* t2 = PyLong_FromLongLong(200);
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(delete_range_t1_equal_t2)
{
    /* delete_range with t1 == t2 is allowed (empty range, no-op) */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_range");
    PyObject* t1 = PyLong_FromLongLong(100);
    PyObject* t2 = PyLong_FromLongLong(100);  /* Same as t1 */
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NOT_NULL(result);  /* Should succeed */
    Py_DECREF(result);

    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(delete_range_t1_gt_t2)
{
    /* delete_range with t1 > t2 raises ValueError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_range");
    PyObject* t1 = PyLong_FromLongLong(200);  /* Greater than t2 */
    PyObject* t2 = PyLong_FromLongLong(100);
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_ValueError);

    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(delete_before_valid)
{
    /* delete_before with valid cutoff succeeds */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_before");
    PyObject* cutoff = PyLong_FromLongLong(1000);
    PyObject* args = PyTuple_Pack(1, cutoff);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    Py_DECREF(args);
    Py_DECREF(cutoff);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(delete_after_close)
{
    /* delete after close raises TimelogError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Close */
    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* close_result = PyObject_CallNoArgs(close_method);
    Py_XDECREF(close_result);
    Py_DECREF(close_method);

    /* Try delete_range */
    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_range");
    PyObject* t1 = PyLong_FromLongLong(100);
    PyObject* t2 = PyLong_FromLongLong(200);
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(test_timelog_error);

    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    Py_DECREF(tl);
}

/*===========================================================================
 * Test Suite: Flush/Compact
 *===========================================================================*/

TEST(flush_succeeds)
{
    /* flush succeeds */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Append something first */
    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    PyObject* ts = PyLong_FromLongLong(1000);
    PyObject* obj = PyLong_FromLong(42);
    PyObject* append_args = PyTuple_Pack(2, ts, obj);
    PyObject* append_result = PyObject_Call(append_method, append_args, NULL);
    Py_XDECREF(append_result);
    Py_DECREF(append_args);
    Py_DECREF(obj);
    Py_DECREF(ts);
    Py_DECREF(append_method);

    /* Flush */
    PyObject* flush_method = PyObject_GetAttrString((PyObject*)tl, "flush");
    PyObject* result = PyObject_CallNoArgs(flush_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);
    Py_DECREF(flush_method);

    close_and_dealloc(tl);
}

TEST(compact_succeeds)
{
    /* compact succeeds */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* compact_method = PyObject_GetAttrString((PyObject*)tl, "compact");
    PyObject* result = PyObject_CallNoArgs(compact_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);
    Py_DECREF(compact_method);

    close_and_dealloc(tl);
}

TEST(flush_after_close)
{
    /* flush after close raises TimelogError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Close */
    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* close_result = PyObject_CallNoArgs(close_method);
    Py_XDECREF(close_result);
    Py_DECREF(close_method);

    /* Try flush */
    PyObject* flush_method = PyObject_GetAttrString((PyObject*)tl, "flush");
    PyObject* result = PyObject_CallNoArgs(flush_method);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(test_timelog_error);

    Py_DECREF(flush_method);
    Py_DECREF(tl);
}

/*===========================================================================
 * Test Suite: Maintenance
 *===========================================================================*/

TEST(start_maintenance_background)
{
    /* start_maintenance in background mode succeeds */
    PyTimelog* tl = create_timelog_custom("background", "raise");
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "start_maintenance");
    PyObject* result = PyObject_CallNoArgs(method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    /* Stop maintenance before close */
    PyObject* stop_method = PyObject_GetAttrString((PyObject*)tl, "stop_maintenance");
    PyObject* stop_result = PyObject_CallNoArgs(stop_method);
    Py_XDECREF(stop_result);
    Py_DECREF(stop_method);
    Py_DECREF(method);

    close_and_dealloc(tl);
}

TEST(close_releases_tracked_objects)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* obj = PyDict_New();
    ASSERT_NOT_NULL(obj);

    Py_ssize_t rc_before = Py_REFCNT(obj);

    PyObject* append_method = PyObject_GetAttrString((PyObject*)tl, "append");
    ASSERT_NOT_NULL(append_method);
    PyObject* result = PyObject_CallFunction(append_method, "LO", 1LL, obj);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);

    ASSERT_EQ(Py_REFCNT(obj), rc_before + 1);

    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    ASSERT_NOT_NULL(close_method);
    result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(result);
    Py_DECREF(result);
    Py_DECREF(close_method);

    ASSERT_EQ(Py_REFCNT(obj), rc_before);

    Py_DECREF(obj);
    Py_DECREF(append_method);
    Py_DECREF(tl);
}

/* F-158: a write whose live-table growth fails raises MemoryError before the
 * engine insert (F-092), so it stores nothing and keeps no reference, and
 * close() has no degradation to warn about. 1.4.0 stored the batch and leaked
 * its payloads; until F-158, close() still warned after the clean failure. */
static const char k_f158_setup[] =
    "import array, sys, warnings\n"
    "prior = [object() for _ in range(3)]\n"
    "prior_base = [sys.getrefcount(p) for p in prior]\n"
    "for i in range(3):\n"
    "    log.append(i, prior[i])\n"
    "payloads = [object() for _ in range(5000)]\n"
    "base = [sys.getrefcount(p) for p in payloads]\n";

static const char k_f158_check[] =
    "try:\n"
    "    log.bulk_append(array.array('q', range(100, 5100)), payloads)\n"
    "    raised = False\n"
    "except MemoryError:\n"
    "    raised = True\n"
    "assert raised, 'trigger not reached: the bulk_append did not raise MemoryError'\n"
    "n = log.stats()['storage']['records_estimate']\n"
    "assert n == 3, f'the failed bulk_append stored records: {n} instead of 3'\n"
    "assert [sys.getrefcount(p) for p in payloads] == base, 'the failed bulk_append kept payload references'\n"
    "with warnings.catch_warnings(record=True) as caught:\n"
    "    warnings.simplefilter('always')\n"
    "    log.close()\n"
    "warned = [str(w.message) for w in caught if issubclass(w.category, ResourceWarning)]\n"
    "assert not warned, f'close() warned after a clean MemoryError (F-158): {warned}'\n"
    "assert [sys.getrefcount(p) for p in prior] == prior_base, 'close() did not release the stored payloads'\n";

TEST(f158_failed_table_growth_stores_nothing_and_close_does_not_warn)
{
    PyTimelog* tl = create_timelog_custom("disabled", NULL);
    ASSERT_NOT_NULL(tl);
    PyObject* g = PyDict_New();
    PyObject* r = NULL;
    if (g != NULL && PyDict_SetItemString(g, "__builtins__", PyEval_GetBuiltins()) == 0 &&
        PyDict_SetItemString(g, "log", (PyObject*)tl) == 0) {
        r = PyRun_String(k_f158_setup, Py_file_input, g, g);   /* the table exists: 3 payloads */
    }
    if (r != NULL) {
        Py_DECREF(r);
        tl_py_test_fail_next_live_growth();   /* 5000 new payloads must grow it */
        r = PyRun_String(k_f158_check, Py_file_input, g, g);
    }
    Py_XDECREF(r);
    PyObject* failed = PyErr_GetRaisedException();   /* a failed assert, kept across the cleanup */
    Py_XDECREF(g);
    close_and_dealloc(tl);
    PyErr_SetRaisedException(failed);
}

TEST(stats_empty)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "stats");
    ASSERT_NOT_NULL(method);
    PyObject* result = PyObject_CallNoArgs(method);
    ASSERT_NOT_NULL(result);

    ASSERT(PyDict_Check(result));
    PyObject* storage = PyDict_GetItemString(result, "storage");
    ASSERT(storage != NULL && PyDict_Check(storage));

    Py_DECREF(result);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(delete_before_out_of_range)
{
    /* delete_before should reject out-of-range timestamps */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "delete_before");
    PyObject* cutoff = PyLong_FromString("9223372036854775808", NULL, 10);
    ASSERT_NOT_NULL(cutoff);
    PyObject* args = PyTuple_Pack(1, cutoff);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_OverflowError);

    Py_DECREF(args);
    Py_DECREF(cutoff);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(range_t1_gt_t2)
{
    /* range with t1 > t2 raises ValueError */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "range");
    PyObject* t1 = PyLong_FromLongLong(200);
    PyObject* t2 = PyLong_FromLongLong(100);
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_ValueError);

    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(range_t1_equal_t2_empty)
{
    /* range with t1 == t2 returns an empty iterator */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "range");
    PyObject* t1 = PyLong_FromLongLong(100);
    PyObject* t2 = PyLong_FromLongLong(100);
    PyObject* args = PyTuple_Pack(2, t1, t2);

    PyObject* iter = PyObject_Call(method, args, NULL);
    ASSERT_NOT_NULL(iter);

    PyObject* item = PyIter_Next(iter);
    ASSERT_NULL(item);
    ASSERT(PyErr_Occurred() == NULL);

    Py_DECREF(iter);
    Py_DECREF(args);
    Py_DECREF(t2);
    Py_DECREF(t1);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(maint_step_disabled_empty)
{
    PyTimelog* tl = create_timelog_custom("disabled", "raise");
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "maint_step");
    ASSERT_NOT_NULL(method);
    PyObject* result = PyObject_CallNoArgs(method);
    ASSERT_NOT_NULL(result);

    ASSERT(PyBool_Check(result));
    ASSERT(result == Py_False);

    Py_DECREF(result);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

extern tl_atomic_u32 tl_test_flush_fail_status;   /* the core's failpoint (TL_TEST_HOOKS) */

/* stats()[group][key], or -1 (exception cleared). */
static long long f028_stat(PyTimelog* tl, const char* group, const char* key)
{
    PyObject* stats = PyObject_CallMethod((PyObject*)tl, "stats", NULL);
    PyObject* g = stats ? PyDict_GetItemString(stats, group) : NULL;
    PyObject* v = g ? PyDict_GetItemString(g, key) : NULL;
    long long n = v ? PyLong_AsLongLong(v) : -1;
    Py_XDECREF(stats);
    PyErr_Clear();
    return n;
}

/* Appends ascending records until a run waits in the sealed queue: 0, or -1. */
static int f028_seal_one(PyTimelog* tl)
{
    for (long long ts = 0; ts < 100000; ts++) {
        PyObject* r = PyObject_CallMethod((PyObject*)tl, "append", "LO", ts, Py_None);
        if (r == NULL) {
            PyErr_Clear();
            return -1;
        }
        Py_DECREF(r);
        if (f028_stat(tl, "memtable", "sealed_runs") >= 1) {
            return 0;
        }
    }
    return -1;
}

/* F-028 (cp2a-c-6): a failing flush reaches Python. maint_step() raises the
 * step's error (TimelogBusyError for TL_EBUSY) and the run stays queued; the
 * background worker counts its failures in
 * stats()['operational']['maintenance_failures']. */
TEST(f028_failing_flush_reaches_python)
{
    PyTimelog* manual = f137_open("{'maintenance': 'disabled', 'memtable_max_bytes': 512}");
    ASSERT_NOT_NULL(manual);
    int manual_sealed = f028_seal_one(manual);
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_EBUSY);
    PyObject* failed = PyObject_CallMethod((PyObject*)manual, "maint_step", NULL);
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_OK);
    ASSERT_NULL(failed);
    ASSERT_EXCEPTION(test_timelog_busy_error);
    long long queued = f028_stat(manual, "memtable", "sealed_runs");
    PyObject* ok = PyObject_CallMethod((PyObject*)manual, "maint_step", NULL);
    close_and_dealloc(manual);
    ASSERT_EQ(0, manual_sealed);
    ASSERT(queued == 1);
    ASSERT(ok == Py_True);
    Py_DECREF(ok);

    PyTimelog* bg = f137_open("{'busy_policy': 'silent', 'memtable_max_bytes': 512}");
    ASSERT_NOT_NULL(bg);
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_EINVAL);
    int bg_sealed = f028_seal_one(bg);
    long long failures = 0;
    for (int i = 0; i < 500 && failures < 1; i++) {
        tl_sleep_ms(10);   /* until the worker counts a failure (5 s) */
        failures = f028_stat(bg, "operational", "maintenance_failures");
    }
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_OK);
    close_and_dealloc(bg);
    ASSERT_EQ(0, bg_sealed);
    ASSERT(failures >= 1);
}

/* F-209 (CP4-V-1): the stage, with the worker stopped so that no write waits:
 * one sealed run fills the queue (sealed_max_runs=1), then `limit` out-of-order
 * runs and a head of one chunk whose flush the run limit refuses. */
static const char k_f209_setup[] =
    "import array\n"
    "log.stop_maintenance()\n"
    "ts = 0\n"
    "while log.stats()['memtable']['sealed_runs'] == 0:\n"
    "    log.append(ts, None)\n"
    "    ts += 1\n"
    "top = 10**12\n"
    "log.append(top, None)                        # the active run's last record: what follows is out of order\n"
    "for _ in range(limit + 1):\n"
    "    try:\n"
    "        log.bulk_append(array.array('q', range(top - chunk, top)), [None] * chunk)\n"
    "    except Busy:                             # stored: the queue is full and no worker runs\n"
    "        pass\n"
    "    top -= chunk\n";

static const char k_f209_write[] =
    "op = log.stats()['operational']\n"
    "w0, s0, b0 = op['backpressure_waits'], op['seals_total'], log.busy_events\n"
    "log.start_maintenance()                      # its flushes fail until the write below has begun its wait\n"
    "try:\n"
    "    log.append(top - 1, None)                # out of order: head flush refused, and the queue is full\n"
    "    raised = False\n"
    "except Busy:\n"
    "    raised = True\n"
    "op = log.stats()['operational']\n"
    "waits, seals, busy = op['backpressure_waits'] - w0, op['seals_total'] - s0, log.busy_events - b0\n"
    "stored = len(log.point(top - 1)) == 1\n"
    "assert waits == 1 and seals == 1, f'trigger not reached: the write did not wait and seal ({waits}, {seals})'\n"
    "assert raised and busy == 1 and stored, (f'an insert-side TL_EBUSY became success after a relieved wait '\n"
    "    f'(F-209): raised={raised}, busy_events +{busy}, stored={stored}')\n";

typedef struct {
    tl_timelog_t* engine;
    uint64_t      base;
    tl_atomic_u32 done;
} f209_release_t;

/* Lets the worker's flushes land once the write has begun its wait (counted),
 * or when the test gives up. Pure C: no Python on this thread. */
static void* f209_release(void* arg)
{
    f209_release_t* r = (f209_release_t*)arg;
    while (tl_atomic_load_relaxed_u64(&r->engine->backpressure_waits) == r->base &&
           tl_atomic_load_acquire_u32(&r->done) == 0) {
        tl_sleep_ms(1);
    }
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_OK);
    return NULL;
}

/* F-209 (CP4-V-1): an out-of-order write whose head flush the run limit refuses
 * (the insert's own TL_EBUSY) while the sealed queue is full waits for the
 * worker (sealed_wait_ms), which frees a slot, and seals; it still raises
 * TimelogBusyError and counts one busy event, as in 1.4.0. cp4-fix-a's
 * tl_wait_backpressure returned TL_OK after that seal. The worker's flushes
 * fail (the core failpoint) until the wait has begun: no timing. */
TEST(f209_an_insert_side_ebusy_stays_busy_after_a_relieved_wait)
{
    PyTimelog* tl = f137_open("{'busy_policy': 'raise', 'sealed_max_runs': 1, 'sealed_wait_ms': 30000, "
                              "'memtable_max_bytes': 512}");
    ASSERT_NOT_NULL(tl);
    tl_timelog_t* engine = tl->tl;
    const tl_memtable_t* mt = &engine->memtable;
    PyObject* g = PyDict_New();
    PyObject* r = NULL;
    if (g != NULL && PyDict_SetItemString(g, "__builtins__", PyEval_GetBuiltins()) == 0 &&
        PyDict_SetItemString(g, "log", (PyObject*)tl) == 0 &&
        PyDict_SetItemString(g, "Busy", test_timelog_busy_error) == 0) {
        PyObject* limit = PyLong_FromSize_t(mt->ooo_run_limit);
        PyObject* chunk = PyLong_FromSize_t(mt->ooo_chunk_records);
        if (limit != NULL && chunk != NULL && PyDict_SetItemString(g, "limit", limit) == 0 &&
            PyDict_SetItemString(g, "chunk", chunk) == 0) {
            r = PyRun_String(k_f209_setup, Py_file_input, g, g);
        }
        Py_XDECREF(limit);
        Py_XDECREF(chunk);
    }
    /* The worker is stopped: the stage is stable to read. */
    bool staged = r != NULL && mt->sealed_len >= mt->sealed_max_runs &&
                  tl_ooorunset_count(mt->ooo_runs) >= mt->ooo_run_limit &&
                  tl_recvec_len(&mt->ooo_head) >= mt->ooo_chunk_records;
    tl_thread_t th;
    bool started = false;
    f209_release_t rel = { .engine = engine,
                           .base = tl_atomic_load_relaxed_u64(&engine->backpressure_waits) };
    tl_atomic_init_u32(&rel.done, 0);
    if (staged) {
        Py_DECREF(r);
        tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_EBUSY);
        started = tl_thread_create(&th, f209_release, &rel) == TL_OK;
        r = started ? PyRun_String(k_f209_write, Py_file_input, g, g) : NULL;
    }
    tl_atomic_store_release_u32(&rel.done, 1);
    if (started) {
        tl_thread_join(&th, NULL);
    }
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_OK);
    Py_XDECREF(r);
    PyObject* failed = PyErr_GetRaisedException();   /* a failed assert, kept across the cleanup */
    Py_XDECREF(g);
    close_and_dealloc(tl);
    PyErr_SetRaisedException(failed);
    ASSERT(staged || failed != NULL);   /* trigger not reached: no full queue at the run limit */
    ASSERT(started || failed != NULL);
}

TEST(min_max_ts_empty)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* min_method = PyObject_GetAttrString((PyObject*)tl, "min_ts");
    PyObject* max_method = PyObject_GetAttrString((PyObject*)tl, "max_ts");
    ASSERT_NOT_NULL(min_method);
    ASSERT_NOT_NULL(max_method);

    PyObject* min_res = PyObject_CallNoArgs(min_method);
    PyObject* max_res = PyObject_CallNoArgs(max_method);
    ASSERT_NOT_NULL(min_res);
    ASSERT_NOT_NULL(max_res);

    ASSERT(min_res == Py_None);
    ASSERT(max_res == Py_None);

    Py_DECREF(min_res);
    Py_DECREF(max_res);
    Py_DECREF(min_method);
    Py_DECREF(max_method);
    close_and_dealloc(tl);
}

TEST(next_prev_ts_empty)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* next_method = PyObject_GetAttrString((PyObject*)tl, "next_ts");
    PyObject* prev_method = PyObject_GetAttrString((PyObject*)tl, "prev_ts");
    ASSERT_NOT_NULL(next_method);
    ASSERT_NOT_NULL(prev_method);

    PyObject* next_res = PyObject_CallFunction(next_method, "L", 0LL);
    PyObject* prev_res = PyObject_CallFunction(prev_method, "L", 0LL);
    ASSERT_NOT_NULL(next_res);
    ASSERT_NOT_NULL(prev_res);

    ASSERT(next_res == Py_None);
    ASSERT(prev_res == Py_None);

    Py_DECREF(next_res);
    Py_DECREF(prev_res);
    Py_DECREF(next_method);
    Py_DECREF(prev_method);
    close_and_dealloc(tl);
}

TEST(next_prev_ts_out_of_range)
{
    /* next_ts / prev_ts should reject out-of-range timestamps */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* next_method = PyObject_GetAttrString((PyObject*)tl, "next_ts");
    PyObject* prev_method = PyObject_GetAttrString((PyObject*)tl, "prev_ts");
    ASSERT_NOT_NULL(next_method);
    ASSERT_NOT_NULL(prev_method);

    PyObject* big = PyLong_FromString("9223372036854775808", NULL, 10);
    ASSERT_NOT_NULL(big);

    PyObject* args = PyTuple_Pack(1, big);
    PyObject* next_res = PyObject_Call(next_method, args, NULL);
    ASSERT_NULL(next_res);
    ASSERT_EXCEPTION(PyExc_OverflowError);

    PyObject* prev_res = PyObject_Call(prev_method, args, NULL);
    ASSERT_NULL(prev_res);
    ASSERT_EXCEPTION(PyExc_OverflowError);

    Py_DECREF(args);
    Py_DECREF(big);
    Py_DECREF(next_method);
    Py_DECREF(prev_method);
    close_and_dealloc(tl);
}

TEST(validate_empty)
{
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "validate");
    ASSERT_NOT_NULL(method);
    PyObject* result = PyObject_CallNoArgs(method);
    ASSERT_NOT_NULL(result);
    ASSERT(result == Py_None);

    Py_DECREF(result);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

/* F-135: validate() returned None in Release builds (tl_validate was a no-op
 * there) and raised SystemError in Debug builds, not TimelogError. */
TEST(f135_validate_raises_timelog_error)
{
    PyTimelog* tl = create_timelog_custom("disabled", NULL);
    ASSERT_NOT_NULL(tl);
    for (long long ts = 100; ts < 110; ts++) {
        PyObject* r = PyObject_CallMethod((PyObject*)tl, "append", "LO", ts, Py_None);
        ASSERT_NOT_NULL(r);
        Py_DECREF(r);
    }
    PyObject* flushed = PyObject_CallMethod((PyObject*)tl, "flush", NULL);
    ASSERT_NOT_NULL(flushed);
    Py_DECREF(flushed);

    /* Corrupt the flushed page in place through a core snapshot (shared with
     * the snapshot validate() takes), then restore it. */
    tl_snapshot_t* snap = NULL;
    ASSERT(tl_snapshot_acquire(tl->tl, &snap) == TL_OK);
    const tl_manifest_t* m = tl_snapshot_manifest(snap);
    if (tl_manifest_l0_count(m) != 1) {
        tl_snapshot_release(snap);
        ASSERT(!"trigger not reached: one flushed L0 segment");
    }
    tl_page_t* page = tl_manifest_l0_get(m, 0)->catalog.pages[0].page;
    tl_ts_t first = page->ts[0];
    page->ts[0] = page->ts[page->count - 1];   /* page unsorted */
    PyObject* res = PyObject_CallMethod((PyObject*)tl, "validate", NULL);
    page->ts[0] = first;
    tl_snapshot_release(snap);

    ASSERT_NULL(res);
    ASSERT_EXCEPTION(test_timelog_error);

    res = PyObject_CallMethod((PyObject*)tl, "validate", NULL);
    ASSERT(res == Py_None);
    Py_DECREF(res);
    close_and_dealloc(tl);
}

TEST(start_maintenance_disabled_fails)
{
    /* start_maintenance in disabled mode raises TimelogError */
    PyTimelog* tl = create_timelog_custom("disabled", "raise");
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "start_maintenance");
    PyObject* result = PyObject_CallNoArgs(method);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(test_timelog_error);

    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(stop_maintenance_idempotent)
{
    /* stop_maintenance is idempotent */
    PyTimelog* tl = create_timelog_custom("background", "raise");
    ASSERT_NOT_NULL(tl);

    /* Start maintenance */
    PyObject* start_method = PyObject_GetAttrString((PyObject*)tl, "start_maintenance");
    PyObject* start_result = PyObject_CallNoArgs(start_method);
    Py_XDECREF(start_result);
    Py_DECREF(start_method);

    /* Stop twice */
    PyObject* stop_method = PyObject_GetAttrString((PyObject*)tl, "stop_maintenance");

    PyObject* result1 = PyObject_CallNoArgs(stop_method);
    ASSERT_NOT_NULL(result1);
    Py_DECREF(result1);

    PyObject* result2 = PyObject_CallNoArgs(stop_method);
    ASSERT_NOT_NULL(result2);
    Py_DECREF(result2);

    Py_DECREF(stop_method);
    close_and_dealloc(tl);
}

/*===========================================================================
 * Test Suite: Backpressure / Busy Policy
 *===========================================================================*/

TEST(busy_policy_silent)
{
    /* With SILENT policy, success is returned even on EBUSY */
    PyTimelog* tl = create_timelog_custom("disabled", "silent");
    ASSERT_NOT_NULL(tl);
    ASSERT_EQ(tl->busy_policy, TL_PY_BUSY_SILENT);

    close_and_dealloc(tl);
}

TEST(busy_policy_flush)
{
    /* With FLUSH policy, flush is called on EBUSY */
    PyTimelog* tl = create_timelog_custom("disabled", "flush");
    ASSERT_NOT_NULL(tl);
    ASSERT_EQ(tl->busy_policy, TL_PY_BUSY_FLUSH);

    close_and_dealloc(tl);
}

/*===========================================================================
 * Test Suite: Overflow Validation (since/until)
 *===========================================================================*/

TEST(since_overflow_validation)
{
    /* since() should reject out-of-range timestamps */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "since");
    ASSERT_NOT_NULL(method);

    PyObject* big = PyLong_FromString("9223372036854775808", NULL, 10);
    ASSERT_NOT_NULL(big);
    PyObject* args = PyTuple_Pack(1, big);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_OverflowError);

    Py_DECREF(args);
    Py_DECREF(big);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

TEST(until_overflow_validation)
{
    /* until() should reject out-of-range timestamps */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* method = PyObject_GetAttrString((PyObject*)tl, "until");
    ASSERT_NOT_NULL(method);

    PyObject* big = PyLong_FromString("9223372036854775808", NULL, 10);
    ASSERT_NOT_NULL(big);
    PyObject* args = PyTuple_Pack(1, big);

    PyObject* result = PyObject_Call(method, args, NULL);
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_OverflowError);

    Py_DECREF(args);
    Py_DECREF(big);
    Py_DECREF(method);
    close_and_dealloc(tl);
}

/*===========================================================================
 * Test Suite: Generator Error Propagation
 *===========================================================================*/

TEST(extend_generator_error_propagates)
{
    /*
     * Spec: If a generator raises an exception during extend(),
     * the exception should propagate and records yielded before
     * the error should be committed (not rolled back).
     */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* extend_method = PyObject_GetAttrString((PyObject*)tl, "extend");
    ASSERT_NOT_NULL(extend_method);

    /* Create a generator that yields 2 items then raises ValueError */
    PyObject* globals = PyDict_New();
    ASSERT_NOT_NULL(globals);
    if (PyDict_SetItemString(globals, "__builtins__", PyEval_GetBuiltins()) < 0) {
        Py_DECREF(globals);
        Py_DECREF(extend_method);
        close_and_dealloc(tl);
        ASSERT(0);
    }

    /* Define a generator function that raises after 2 yields */
    PyObject* code_result = PyRun_String(
        "def _err_gen():\n"
        "    yield (1, object())\n"
        "    yield (2, object())\n"
        "    raise ValueError('generator error')\n",
        Py_file_input,
        globals,
        globals);
    ASSERT_NOT_NULL(code_result);
    Py_DECREF(code_result);

    PyObject* gen = PyRun_String("_err_gen()", Py_eval_input, globals, globals);
    ASSERT_NOT_NULL(gen);

    PyObject* args = PyTuple_Pack(1, gen);
    PyObject* result = PyObject_Call(extend_method, args, NULL);

    /* extend() should propagate the ValueError */
    ASSERT_NULL(result);
    ASSERT_EXCEPTION(PyExc_ValueError);

    Py_DECREF(args);
    Py_DECREF(gen);
    Py_DECREF(globals);
    Py_DECREF(extend_method);
    close_and_dealloc(tl);
}

/*===========================================================================
 * Test Suite: Closed-State Exception Type
 *===========================================================================*/

TEST(closed_state_raises_timelog_error)
{
    /*
     * Spec (P1-03): Closed-state checks should raise TimelogError,
     * not RuntimeError, for consistent domain error handling.
     */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Close it */
    PyObject* close_method = PyObject_GetAttrString((PyObject*)tl, "close");
    PyObject* close_result = PyObject_CallNoArgs(close_method);
    ASSERT_NOT_NULL(close_result);
    Py_DECREF(close_result);
    Py_DECREF(close_method);

    /* flush() on closed should raise TimelogError */
    PyObject* flush_method = PyObject_GetAttrString((PyObject*)tl, "flush");
    PyObject* flush_result = PyObject_CallNoArgs(flush_method);
    ASSERT_NULL(flush_result);
    ASSERT_EXCEPTION(test_timelog_error);
    Py_DECREF(flush_method);

    /* stats() on closed should raise TimelogError */
    PyObject* stats_method = PyObject_GetAttrString((PyObject*)tl, "stats");
    PyObject* stats_result = PyObject_CallNoArgs(stats_method);
    ASSERT_NULL(stats_result);
    ASSERT_EXCEPTION(test_timelog_error);
    Py_DECREF(stats_method);

    Py_DECREF(tl);
}

/*===========================================================================
 * Test Suite: Context Manager
 *===========================================================================*/

TEST(context_manager_enter)
{
    /* __enter__ returns self */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    PyObject* enter_method = PyObject_GetAttrString((PyObject*)tl, "__enter__");
    PyObject* result = PyObject_CallNoArgs(enter_method);
    ASSERT_NOT_NULL(result);
    ASSERT(result == (PyObject*)tl);

    Py_DECREF(result);
    Py_DECREF(enter_method);
    close_and_dealloc(tl);
}

TEST(context_manager_exit)
{
    /* __exit__ calls close */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);
    ASSERT_EQ(tl->closed, 0);

    /* Call __exit__(None, None, None) */
    PyObject* exit_method = PyObject_GetAttrString((PyObject*)tl, "__exit__");
    PyObject* args = PyTuple_Pack(3, Py_None, Py_None, Py_None);
    PyObject* result = PyObject_Call(exit_method, args, NULL);
    ASSERT_NOT_NULL(result);
    ASSERT(result == Py_False);  /* Should return False */

    ASSERT_EQ(tl->closed, 1);

    Py_DECREF(result);
    Py_DECREF(args);
    Py_DECREF(exit_method);
    Py_DECREF(tl);
}

TEST(context_manager_exit_with_exception)
{
    /* __exit__ with exception still closes */
    PyTimelog* tl = create_timelog_default();
    ASSERT_NOT_NULL(tl);

    /* Simulate exception context */
    PyObject* exit_method = PyObject_GetAttrString((PyObject*)tl, "__exit__");
    PyObject* exc_type = PyExc_RuntimeError;
    PyObject* exc_val = PyUnicode_FromString("test error");
    PyObject* args = PyTuple_Pack(3, exc_type, exc_val, Py_None);

    PyObject* result = PyObject_Call(exit_method, args, NULL);
    ASSERT_NOT_NULL(result);
    ASSERT(result == Py_False);  /* Don't suppress exception */

    ASSERT_EQ(tl->closed, 1);

    Py_DECREF(result);
    Py_DECREF(exc_val);
    Py_DECREF(args);
    Py_DECREF(exit_method);
    Py_DECREF(tl);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

int main(int argc, char* argv[])
{
    (void)argc;
    (void)argv;

    /* Initialize Python */
    tlpy_init_python();

    if (tlpy_init_test_module() < 0) {
        fprintf(stderr, "Failed to initialize error types\n");
        return 1;
    }

    printf("Running py_timelog tests...\n");

    /* Lifecycle tests */
    printf("\n[Lifecycle]\n");
    run_init_defaults();
    run_init_custom_config();
    run_engine_ctx_finalizer_deferred_by_active_pin();
    run_f137_every_kwarg_reaches_the_engine();
    run_reinit_fails();
    run_init_ignores_shadowed_sys_modules_entry();
    run_close_idempotent();
    run_reopen_reuses_core_lock();
    run_f174_new_allocates_core_lock_and_op_lock();
    run_close_releases_tracked_objects();
    run_f158_failed_table_growth_stores_nothing_and_close_does_not_warn();
    run_close_sets_state();
    run_close_refuses_with_pins();
    run_dealloc_handles_unclosed();
    run_gc_collects_timelog_cycle();

    /* Append tests */
    printf("\n[Append]\n");
    run_append_incref();
    run_append_invalid_ts_type();
    run_append_after_close();

    /* Extend tests */
    printf("\n[Extend]\n");
    run_extend_empty();
    run_extend_mostly_ordered_kw();
    run_bulk_append_basic();
    run_extend_appends_all();
    run_extend_generator_streaming();

    /* Delete tests */
    printf("\n[Delete]\n");
    run_delete_range_valid();
    run_delete_range_t1_equal_t2();
    run_delete_range_t1_gt_t2();
    run_delete_before_valid();
    run_delete_before_out_of_range();
    run_delete_after_close();
    run_range_t1_gt_t2();
    run_range_t1_equal_t2_empty();

    /* Flush/Compact tests */
    printf("\n[Flush/Compact]\n");
    run_flush_succeeds();
    run_compact_succeeds();
    run_flush_after_close();

    /* Maintenance tests */
    printf("\n[Maintenance]\n");
    run_start_maintenance_background();
    run_start_maintenance_disabled_fails();
    run_stop_maintenance_idempotent();
    run_maint_step_disabled_empty();
    run_f028_failing_flush_reaches_python();
    run_f209_an_insert_side_ebusy_stays_busy_after_a_relieved_wait();

    /* Backpressure tests */
    printf("\n[Backpressure]\n");
    run_busy_policy_silent();
    run_busy_policy_flush();

    /* Diagnostics tests */
    printf("\n[Diagnostics]\n");
    run_stats_empty();
    run_min_max_ts_empty();
    run_next_prev_ts_empty();
    run_next_prev_ts_out_of_range();
    run_validate_empty();
    run_f135_validate_raises_timelog_error();

    /* Overflow validation tests */
    printf("\n[Overflow Validation]\n");
    run_since_overflow_validation();
    run_until_overflow_validation();

    /* Generator error propagation tests */
    printf("\n[Generator Error]\n");
    run_extend_generator_error_propagates();

    /* Closed-state exception type tests */
    printf("\n[Closed-State Exception]\n");
    run_closed_state_raises_timelog_error();

    /* Context manager tests */
    printf("\n[Context Manager]\n");
    run_context_manager_enter();
    run_context_manager_exit();
    run_context_manager_exit_with_exception();

    tlpy_clear_test_module();

    return tlpy_test_report();
}
