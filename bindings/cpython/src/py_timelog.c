/**
 * @file py_timelog.c
 * @brief PyTimelog CPython extension implementation
 *
 * Implementation of the PyTimelog type which wraps tl_timelog_t*.
 * Coordinates lifetimes between the Python object graph and core snapshots.
 *
 * CRITICAL SEMANTICS:
 * - TL_EBUSY from write operations means record/tombstone WAS inserted
 * - Do NOT rollback INCREF on TL_EBUSY
 * - Do NOT retry on TL_EBUSY (would create duplicates)
 *
 * Thread Safety:
 * - Writes may come from several threads: core_lock and the op token give
 *   each engine call its turn, as the engine's single-writer rule needs
 * - CPython entry points require an attached thread state; on free-threaded
 *   builds there may be no process-wide GIL.
 * - Engine entries take core_lock for short attached sections; mutable
 *   Python-object fields use per-object critical sections / atomics where they
 *   can race.
 * - Thread state is detached, releasing a GIL where present, around long
 *   core calls: flush, compact, maint_step, stop_maintenance, explicit
 *   close() — after preserving Python lifetimes. The long calls hold the op
 *   token instead of core_lock (F-002): reads go on, writes and lifecycle
 *   calls wait for the token (tl_py_lock_writable). The lazy range count
 *   of len(it) and repr(it) stays attached (GIL fairness; v1.3).
 *   Finalizer/dealloc cleanup keeps the thread state attached.
 * - Write operations stay attached, except the backpressure wait of a write
 *   that returned TL_EBUSY: the engine is opened with sealed_wait_ms = 0 and
 *   the wait runs in tl_wait_backpressure under the op token, detached and
 *   without core_lock (tl_py_unlock_after_write, F-003).
 */

#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include "timelogpy/py_timelog.h"
#include "timelogpy/py_iter.h"
#include "timelogpy/py_span_iter.h"  /* PageSpan factory */
#include "timelogpy/py_handle.h"
#include "timelogpy/py_errors.h"
#include "timelogpy/py_module_state.h"
#include "timelogpy/py_compat.h"
#include "timelog/timelog.h"

#include <limits.h>
#include <time.h>   /* clock_gettime, timespec_get on Windows: the auto-timestamp (F-369) */
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <assert.h>

/* The fork guard (F-030). A fork() child may inherit a log whose op token or
 * engine mutex a parent thread held at the fork, and no one releases it
 * there. Each child counts the process's fork count up, so a log made before
 * the fork reads forked in it: close() and dropping it do nothing, and every
 * other call that would lock it raises before it locks. */
#ifdef HAVE_FORK
#include <pthread.h>
static _Atomic(uint32_t) tl_py_fork_gen;
static pthread_once_t tl_py_fork_once = PTHREAD_ONCE_INIT;
static void tl_py_atfork_child(void) { atomic_fetch_add_explicit(&tl_py_fork_gen, 1, memory_order_relaxed); }
static void tl_py_fork_register(void) { (void)pthread_atfork(NULL, NULL, tl_py_atfork_child); }
#define TL_PY_FORK_ARM() ((void)pthread_once(&tl_py_fork_once, tl_py_fork_register))
#define TL_PY_FORK_GEN() atomic_load_explicit(&tl_py_fork_gen, memory_order_relaxed)
#else
#define TL_PY_FORK_ARM() ((void)0)
#define TL_PY_FORK_GEN() 0u
#endif
#define TL_PY_FORKED(self) ((self)->fork_gen != TL_PY_FORK_GEN())
#define TL_PY_FORK_MSG "this log was inherited through fork(): the child may only close() or drop it; " \
                       "nothing was stored; open a new Timelog in the child"

/*===========================================================================
 * Forward Declarations
 *===========================================================================*/

static PyObject* PyTimelog_close(PyTimelog* self, PyObject* Py_UNUSED(args));

static PyObject* PyTimelog_stats(PyTimelog* self, PyObject* Py_UNUSED(args));
static PyObject* PyTimelog_maint_step(PyTimelog* self, PyObject* Py_UNUSED(args));
static PyObject* PyTimelog_min_ts(PyTimelog* self, PyObject* Py_UNUSED(args));
static PyObject* PyTimelog_max_ts(PyTimelog* self, PyObject* Py_UNUSED(args));
static PyObject* PyTimelog_bulk_append(PyTimelog* self, PyObject* args,
                                       PyObject* kwds);
static PyObject* PyTimelog_next_ts(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs);
static PyObject* PyTimelog_prev_ts(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs);
static PyObject* PyTimelog_validate(PyTimelog* self, PyObject* Py_UNUSED(args));
static void PyTimelog_finalize(PyObject* self_obj);
static long long tl_py_floor_now(PyTimelog* self);
typedef tl_status_t (*tl_py_core_call_fn)(tl_timelog_t*);
static int tl_py_core_call_strict(PyTimelog* self,
                                  tl_py_core_call_fn fn,
                                  tl_status_t* out_status);
static tl_status_t tl_py_core_call_best_effort(PyTimelog* self,
                                                tl_py_core_call_fn fn);

/* Internal non-throwing close helper */
static uint64_t pytimelog_close_no_raise(PyTimelog* self, int from_finalizer, int detach);
static void tl_py_timelog_drop_handle_ctx(PyTimelog* self);
static void tl_py_timelog_drop_engine_ctx(PyTimelog* self);

#define TL_PY_RAISE_STATUS(self, status) \
    TlPy_RaiseFromObject((PyObject*)(self), (status))

#define TL_PY_RAISE_STATUS_FMT(self, status, ...) \
    TlPy_RaiseFromObjectFmt((PyObject*)(self), (status), __VA_ARGS__)

/* F-154: tl_maint_start returns TL_EINTERNAL only when the OS refuses the
 * worker thread, and so does tl_open in background mode (its lock setup
 * cannot fail on glibc). A TimelogError that names the cause and the way
 * out, not SystemError("internal error"). */
static PyObject* tl_py_raise_no_worker(PyTimelog* self)
{
    return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
        "could not start the background maintenance thread (OS thread "
        "limit?); use maintenance=\"disabled\" for many instances");
}

static void tl_py_timelog_drop_handle_ctx(PyTimelog* self)
{
    if (self == NULL) {
        return;
    }
    /* tp_dealloc and tp_clear only: the object is unreachable, so no method
     * can be taking a reference and no core_lock is needed. A reachable log
     * detaches the context under core_lock (close(), reopen(): F-174). */
    tl_py_handle_ctx_t* ctx =
        atomic_exchange_explicit(&self->handle_ctx, NULL, memory_order_acq_rel);
    if (ctx == NULL) {
        return;
    }
    tl_py_handle_ctx_decref(ctx);
}

tl_py_engine_ctx_t* tl_py_engine_ctx_new(tl_timelog_t* tl)
{
    tl_py_engine_ctx_t* ctx = PyMem_Malloc(sizeof(*ctx));
    if (ctx == NULL) {
        PyErr_NoMemory();
        return NULL;
    }

    atomic_init(&ctx->refcnt, 1);
    ctx->tl = tl;
    return ctx;
}

void tl_py_engine_ctx_incref(tl_py_engine_ctx_t* ctx)
{
    if (ctx == NULL) {
        return;
    }
    atomic_fetch_add_explicit(&ctx->refcnt, 1, memory_order_relaxed);
}

void tl_py_engine_ctx_close(tl_py_engine_ctx_t* ctx, int allow_threads)
{
    if (ctx == NULL || ctx->tl == NULL) {
        return;
    }

    tl_timelog_t* tl = ctx->tl;
    ctx->tl = NULL;

    if (allow_threads) {
        Py_BEGIN_ALLOW_THREADS
        tl_close(tl);
        Py_END_ALLOW_THREADS
    } else {
        tl_close(tl);
    }
}

void tl_py_engine_ctx_decref(tl_py_engine_ctx_t* ctx)
{
    if (ctx == NULL) {
        return;
    }

    uint64_t old_refcnt = atomic_fetch_sub_explicit(
        &ctx->refcnt, 1, memory_order_acq_rel);

#ifndef NDEBUG
    assert(old_refcnt > 0 && "engine context refcount underflow");
#endif

    if (old_refcnt != 1) {
        return;
    }

    /*
     * During interpreter finalization this may join the core maintenance
     * worker without releasing the current Python thread state. The core
     * worker must remain Python-agnostic and must never call Python C-API.
     */
    tl_py_engine_ctx_close(ctx, !TL_PY_IS_FINALIZING());
    PyMem_Free(ctx);
}

static void tl_py_timelog_drop_engine_ctx(PyTimelog* self)
{
    if (self == NULL || self->engine_ctx == NULL) {
        return;
    }

    tl_py_engine_ctx_t* ctx = self->engine_ctx;
    self->engine_ctx = NULL;
    tl_py_engine_ctx_decref(ctx);
}

/*===========================================================================
 * Config Parsing Helpers
 *===========================================================================*/

/**
 * Parse time_unit string to tl_time_unit_t.
 *
 * IMPORTANT: Don't override engine default when omitted.
 * Engine defaults to TL_TIME_MS.
 *
 * @param s         Input string (may be NULL)
 * @param out       Output time unit
 * @param was_set   Output: 1 if explicitly set, 0 if using default
 * @return 0 on success, -1 on error (exception set)
 */
static int parse_time_unit(const char* s, tl_time_unit_t* out, int* was_set)
{
    *was_set = 0;
    if (s == NULL) {
        return 0;  /* Leave at engine default (TL_TIME_MS) */
    }
    *was_set = 1;
    if (strcmp(s, "s") == 0)  { *out = TL_TIME_S;  return 0; }
    if (strcmp(s, "ms") == 0) { *out = TL_TIME_MS; return 0; }
    if (strcmp(s, "us") == 0) { *out = TL_TIME_US; return 0; }
    if (strcmp(s, "ns") == 0) { *out = TL_TIME_NS; return 0; }
    PyErr_Format(PyExc_ValueError,
        "Invalid time_unit: '%s' (expected 's', 'ms', 'us', or 'ns')", s);
    return -1;
}

/**
 * Parse maintenance mode string to tl_maint_mode_t.
 */
static int parse_maint_mode(const char* s, tl_maint_mode_t* out)
{
    if (s == NULL) {
        *out = TL_MAINT_BACKGROUND;
        return 0;
    }
    if (strcmp(s, "disabled") == 0) {
        *out = TL_MAINT_DISABLED;
        return 0;
    }
    if (strcmp(s, "background") == 0) {
        *out = TL_MAINT_BACKGROUND;
        return 0;
    }
    PyErr_Format(PyExc_ValueError,
        "Invalid maintenance mode: '%s' (expected 'disabled' or 'background')", s);
    return -1;
}

/**
 * Parse busy_policy string to tl_py_busy_policy_t.
 */
static int parse_busy_policy(const char* s, tl_py_busy_policy_t* out)
{
    if (s == NULL || strcmp(s, "raise") == 0) {
        *out = TL_PY_BUSY_RAISE;
        return 0;
    }
    if (strcmp(s, "silent") == 0) {
        *out = TL_PY_BUSY_SILENT;
        return 0;
    }
    if (strcmp(s, "flush") == 0) {
        *out = TL_PY_BUSY_FLUSH;
        return 0;
    }
    PyErr_Format(PyExc_ValueError,
        "Invalid busy_policy: '%s' (expected 'raise', 'silent', or 'flush')", s);
    return -1;
}

static int
tl_py_dict_has_key_string(PyObject* dict, const char* key, int* out)
{
    PyObject* val = NULL;
    if (tl_py_dict_get_string_ref(dict, key, &val) < 0) {
        return -1;
    }
    *out = val != NULL;
    Py_XDECREF(val);
    return 0;
}

/**
 * Validate timestamp range (defense-in-depth).
 *
 * The timestamp parsers already enforce the LLONG range; this
 * future-proofs if TL_TS_* diverge from LLONG limits.
 */
static int tl_py_validate_ts(long long v, const char* name)
{
    if (v < TL_TS_MIN || v > TL_TS_MAX) {
        PyErr_Format(PyExc_OverflowError,
            "%s %lld out of int64 range", name, v);
        return -1;
    }
    return 0;
}

/**
 * A record's timestamp: in int64 and below TL_TS_MAX (D5). No half-open delete
 * reaches a record at TL_TS_MAX, so tl_append refuses it; this raises first, with
 * a message that names the limit. Query bounds keep tl_py_validate_ts.
 */
static int tl_py_validate_record_ts(long long v)
{
    if (tl_py_validate_ts(v, "timestamp") < 0) {
        return -1;
    }
    if (v == TL_TS_MAX) {
        PyErr_Format(PyExc_ValueError,
            "timestamp %lld is TL_TS_MAX, which no record may have: no delete "
            "could reach it; the largest record timestamp is %lld",
            v, (long long)TL_TS_MAX - 1);
        return -1;
    }
    return 0;
}

/* The ms value of 9999-12-31T23:59:59.999, datetime.max: ms data never
 * passes it; us since 1970 do from 1978 on, ns from 1970-01-03 on. */
#define TL_PY_UNIT_BOUND 253402300799999LL

/* F-338: the warning's stacklevel for the caller's line: 1 names the frame that called the C method, and each
 * frame of the facade (module timelog) above it adds one. -1 with an error set. */
static int tl_py_caller_level(void)
{
    int level = 1;   /* the frame that called the C method */
    PyFrameObject* f = (PyFrameObject*)Py_XNewRef(PyEval_GetFrame());
    while (f != NULL) {
        PyObject* g = PyFrame_GetGlobals(f);
        PyObject* name = NULL;
        int rc = tl_py_dict_get_string_ref(g, "__name__", &name);
        int ours = rc > 0 && PyUnicode_Check(name) && PyUnicode_CompareWithASCIIString(name, "timelog") == 0;
        Py_XDECREF(name);
        Py_DECREF(g);
        if (rc < 0 || !ours) {
            Py_DECREF(f);
            return rc < 0 ? -1 : level;
        }
        PyFrameObject* back = PyFrame_GetBack(f);
        Py_DECREF(f);
        if (back == NULL && PyErr_Occurred()) {
            return -1;   /* the caller's frame object could not be made: its MemoryError */
        }
        f = back;
        level++;
    }
    return level;
}

/**
 * F-216: one UserWarning per open log when time_unit was not passed and an
 * explicit timestamp looks like us or ns since 1970. Armed until it fires; it
 * changes nothing. TL_TS_MAX - 1 is the far future sentinel that the ValueError
 * of TL_TS_MAX advises, not a unit mistake, so it neither warns nor spends the
 * warning. Call with no internal lock held: the warning may run Python code.
 * -1 when it raises (-W error). A stacklevel of 0 names the caller's line
 * past the facade's frames (F-338): the deletes are called from one or two.
 */
static inline int tl_py_unit_check(PyTimelog* self, long long ts, int stacklevel)
{
    if (ts <= TL_PY_UNIT_BOUND || ts == (long long)TL_TS_MAX - 1 ||
        !atomic_load_explicit(&self->unit_hint, memory_order_relaxed)) {
        return 0;
    }
    if (stacklevel == 0 && (stacklevel = tl_py_caller_level()) < 0) {
        return -1;   /* the walk's error: the hint stays armed */
    }
    if (!atomic_exchange_explicit(&self->unit_hint, 0, memory_order_relaxed)) {
        return 0;
    }
    int ns = ts >= 100000000000000000LL;
    return PyErr_WarnFormat(PyExc_UserWarning, stacklevel,
        "Timelog: timestamp %lld looks like %s since 1970, but time_unit was "
        "not passed, so the log assumes 'ms'. If so, pass time_unit='%s'. "
        "Passing any time_unit silences this. The unit sets the append(obj) "
        "clock, the labels, and the window before the first compaction.",
        ts, ns ? "nanoseconds" : "microseconds", ns ? "ns" : "us");
}

/**
 * Coerce a timestamp argument matching the facade _coerce_ts EXACTLY:
 * reject bool -> TypeError("timestamp must be int (bool not allowed)");
 * coerce via __index__ (PyNumber_Index) so float/str/None -> TypeError; and on
 * out-of-int64 raise OverflowError with the facade's exact message. The one
 * policy for every timestamp argument of the C methods (F-015): append,
 * extend, page_spans and tl_py_parse_ts_args. Returns 0 (*out set) or -1 w/ exc.
 */
static int tl_py_coerce_ts(PyObject* x, long long* out)
{
    if (PyBool_Check(x)) {
        PyErr_SetString(PyExc_TypeError,
            "timestamp must be int (bool not allowed)");
        return -1;
    }
    PyObject* idx = PyNumber_Index(x);   /* == operator.index(x) */
    if (idx == NULL) {
        /* Teaching errors for the two most common wrong inputs, matching
         * the facade's _coerce_ts so the C-folded append() and the
         * FASTCALL query/delete methods read identically to
         * __setitem__/at() (v1.3 usability lab: the most-used write
         * method gave the bare CPython index error). */
        if (PyErr_ExceptionMatches(PyExc_TypeError)) {
            if (PyFloat_Check(x)) {
                PyErr_Clear();
                PyErr_Format(PyExc_TypeError,
                    "timestamps are integers in the log's time_unit, not "
                    "float (%R); use int(x), or a finer time_unit", x);
            } else if (strcmp(Py_TYPE(x)->tp_name, "datetime.datetime") == 0) {
                PyErr_Clear();
                PyErr_SetString(PyExc_TypeError,
                    "timestamps are integers in the log's time_unit; for a "
                    "datetime use int(dt.timestamp() * 1000) with "
                    "time_unit='ms' (UTC-aware recommended)");
            } else if (strcmp(Py_TYPE(x)->tp_name, "datetime.date") == 0) {
                /* F-377: a date has no timestamp(); the facade gives the same text */
                PyErr_Clear();
                PyErr_SetString(PyExc_TypeError,
                    "timestamps are integers in the log's time_unit; for a "
                    "date use int(datetime.datetime.combine(d, datetime.time(), "
                    "datetime.timezone.utc).timestamp() * 1000) with "
                    "time_unit='ms' (midnight UTC)");
            }
        }
        return -1;
    }
    long long v = PyLong_AsLongLong(idx);
    if (v == -1 && PyErr_Occurred()) {
        if (PyErr_ExceptionMatches(PyExc_OverflowError)) {
            PyErr_Clear();
            /* F-327: an int beyond a double is not printed, as in the facade: past sys.get_int_max_str_digits()
             * digits %S raises ValueError, and with that limit off it imports _pylong. One within a double has 309
             * digits. */
            if (PyLong_AsDouble(idx) == -1.0 && PyErr_Occurred()) {
                PyErr_Clear();
                PyErr_Format(PyExc_OverflowError,
                    "timestamp is outside int64 range [%lld, %lld]",
                    (long long)TL_TS_MIN, (long long)TL_TS_MAX);
            } else {
                PyErr_Format(PyExc_OverflowError,
                    "timestamp %S is outside int64 range [%lld, %lld]",
                    idx, (long long)TL_TS_MIN, (long long)TL_TS_MAX);
            }
        }
        Py_DECREF(idx);
        return -1;
    }
    Py_DECREF(idx);
    *out = v;
    return 0;
}

/**
 * Parse the METH_FASTCALL argument vector shared by the timestamp query and
 * delete methods: exact-arity TypeError, tl_py_coerce_ts coercion,
 * tl_py_validate_ts range check, and (for 2-argument methods)
 * the t1 <= t2 ordering check. `name` is the Python method name used in the
 * arity TypeError; arg1/arg2 are the per-method ARGUMENT names embedded in
 * the validate_ts OverflowError ('t', 'ts', 'cutoff', 't1'/'t2'). Pass
 * arg2/out2 as NULL for 1-argument methods.
 *
 * NOTE: deliberately does NOT touch closed state — the callers' CHECK_CLOSED
 * asymmetry (present in delete_range, delete_before, next_ts, prev_ts,
 * min_ts, max_ts; absent in since, until, equal, point, range, where
 * make_iter enforces it) stays at the call sites.
 */
static int
tl_py_parse_ts_args(const char* name, PyObject *const *args, Py_ssize_t nargs,
                    const char* arg1, long long* out1,
                    const char* arg2, long long* out2)
{
    Py_ssize_t expected = (out2 != NULL) ? 2 : 1;
    Py_ssize_t n = PyVectorcall_NARGS(nargs);
    if (n != expected) {
        PyErr_Format(PyExc_TypeError,
            "%s() takes exactly %zd argument%s (%zd given)",
            name, expected, expected == 2 ? "s" : "", n);
        return -1;
    }
    if (tl_py_coerce_ts(args[0], out1) < 0) {
        return -1;
    }
    if (out2 != NULL && tl_py_coerce_ts(args[1], out2) < 0) {
        return -1;
    }
    if (tl_py_validate_ts(*out1, arg1) < 0) {
        return -1;
    }
    if (out2 != NULL) {
        if (tl_py_validate_ts(*out2, arg2) < 0) {
            return -1;
        }
        /* t1 > t2 is invalid; t1 == t2 is an empty range (no-op). */
        if (*out1 > *out2) {
            PyErr_Format(PyExc_ValueError,
                "t1 (%lld) must be <= t2 (%lld)", *out1, *out2);
            return -1;
        }
    }
    return 0;
}

/**
 * Wall-clock auto-timestamp matching the facade _now_ts: time.time_ns() scaled
 * by the instance's time_unit. time.time_ns() reads CLOCK_REALTIME, and so does
 * clock_gettime() here; Windows, which lacks it, reads C11's
 * timespec_get(TIME_UTC). macOS has timespec_get only from 10.15, and the
 * cp312 and cp313 x86_64 wheels admit 10.13 (F-369). The clock is
 * non-negative, so integer division == floor (matching Python's //).
 */
static long long tl_py_floor_div_ll(long long value, long long divisor)
{
    long long q = value / divisor;
    long long r = value % divisor;
    return (r != 0 && value < 0) ? q - 1 : q;
}

static int tl_py_now_ts(const PyTimelog* self, long long* out)
{
    struct timespec tsp = {0, 0};
#ifdef _WIN32
    int ok = timespec_get(&tsp, TIME_UTC) == TIME_UTC;
#else
    int ok = clock_gettime(CLOCK_REALTIME, &tsp) == 0;
#endif
    if (!ok) {
        PyErr_SetString(PyExc_RuntimeError, "failed to read system clock");
        return -1;
    }

    long long sec = (long long)tsp.tv_sec;
    long long ns;
    if (sec > 0 &&
        sec > (LLONG_MAX - (long long)tsp.tv_nsec) / 1000000000LL) {
        PyErr_SetString(PyExc_OverflowError,
            "auto timestamp is outside int64 range");
        return -1;
    }
    if (sec < 0 &&
        sec < (LLONG_MIN + (long long)tsp.tv_nsec) / 1000000000LL) {
        PyErr_SetString(PyExc_OverflowError,
            "auto timestamp is outside int64 range");
        return -1;
    }
    ns = sec * 1000000000LL + (long long)tsp.tv_nsec;

    switch (atomic_load_explicit(&self->time_unit, memory_order_acquire)) {
        case TL_TIME_S:  *out = tl_py_floor_div_ll(ns, 1000000000LL); break;
        case TL_TIME_MS: *out = tl_py_floor_div_ll(ns, 1000000LL); break;
        case TL_TIME_US: *out = tl_py_floor_div_ll(ns, 1000LL); break;
        case TL_TIME_NS: default: *out = ns; break;
    }
    return 0;
}

/*
 * Raise TimelogBusyError for a write that is stored. If it cannot be built,
 * its MemoryError would say the write stored nothing (F-263): the write
 * returns as stored instead, its busy event counted. Built here, not by
 * PyErr_Format, whose failed build notes the MemoryError, which CPython may
 * share (F-264). Returns 0, or -1 with the busy error set.
 */
static int tl_py_raise_busy(PyTimelog* self, const char* msg)
{
    tl_py_module_state_t* st = TlPy_StateFromObject((PyObject*)self);
    PyObject* exc = st != NULL ? PyObject_CallFunction(st->exc_timelog_busy_error, "s", msg) : NULL;
    if (exc == NULL) {
        PyErr_Clear();
        return 0;
    }
    PyErr_SetObject((PyObject*)Py_TYPE(exc), exc);
    Py_DECREF(exc);
    return -1;
}

/* extend()'s note, as error_stream writes it. tl_py_is_extend_note matches it whole: a caller's own note that only
 * starts alike stays (dur-e-5). */
#define TL_PY_EXTEND_NOTE_TAIL \
    " record(s) from this iterable were committed before this error; later records were not inserted"

static int tl_py_is_extend_note(const char* s)
{
    size_t digits = strncmp(s, "extend(): ", 10) == 0 ? strspn(s + 10, "0123456789") : 0;
    return digits > 0 && strcmp(s + 10 + digits, TL_PY_EXTEND_NOTE_TAIL) == 0;
}

/* True when the caller's reference is the only one, so a change to obj reaches no other code (F-270). A
 * free-threaded build before 3.14 cannot tell: every object counts as shared there. */
static int tl_py_unshared(PyObject* obj)
{
#ifndef Py_GIL_DISABLED
    return Py_REFCNT(obj) == 1;
#elif PY_VERSION_HEX >= 0x030E0000
    return PyUnstable_Object_IsUniquelyReferenced(obj);
#else
    (void)obj;
    return 0;
#endif
}

#if defined(Py_GIL_DISABLED) && PY_VERSION_HEX >= 0x030E0000
/* copy.copy(x) for an exception x, in the steps CPython 3.13 to 3.15 take, but with no list (dur-s-1): copy.copy
 * calls _reconstruct(x, None, *rv), a list display, and free-threaded CPython's PyList_New crashes when that list's item
 * array fails and the list free list is empty, as any collection leaves it (F-295). It differs from copy.copy in two
 * places only: it skips the atomic, container and metaclass tests, which no exception's type passes, so a metaclass's
 * own __hash__ or __eq__ does not run there; and an rv that is not iterable raises tuple()'s TypeError message. */
static PyObject* tl_py_copy_steps(PyObject* mod, PyObject* x)
{
    PyObject* cls = (PyObject*)Py_TYPE(x);
    PyObject* f = NULL;
    PyObject* rv = NULL;
    if (PyObject_GetOptionalAttrString(cls, "__copy__", &f) < 0) {
        return NULL;
    }
    if (f != NULL && f != Py_None) {   /* copier(x) */
        rv = PyObject_CallOneArg(f, x);
        Py_DECREF(f);
        return rv;
    }
    Py_XDECREF(f);
    PyObject* table = PyObject_GetAttrString(mod, "dispatch_table");   /* copy's global: copyreg's dict */
    f = table != NULL ? PyObject_CallMethod(table, "get", "O", cls) : NULL;
    Py_XDECREF(table);
    if (f != NULL && f != Py_None) {   /* reductor(x) */
        rv = PyObject_CallOneArg(f, x);
    } else if (f != NULL) {
        Py_CLEAR(f);
        int r = PyObject_GetOptionalAttrString(x, "__reduce_ex__", &f);
        if (r > 0 && f != Py_None) {   /* reductor(4) */
            rv = PyObject_CallFunction(f, "i", 4);
        } else if (r == 0 || f == Py_None) {
            Py_CLEAR(f);
            r = PyObject_GetOptionalAttrString(x, "__reduce__", &f);
            r = r > 0 ? PyObject_IsTrue(f) : r;   /* if reductor: */
            if (r > 0) {
                rv = PyObject_CallNoArgs(f);
            } else if (r == 0) {
                PyObject* error = PyObject_GetAttrString(mod, "Error");
                if (error != NULL) {
                    PyErr_Format(error, "un(shallow)copyable object of type %S", cls);
                    Py_DECREF(error);
                }
            }
        }
    }
    Py_XDECREF(f);
    PyObject* str = (PyObject*)Py_TYPE(Py_GetConstantBorrowed(Py_CONSTANT_EMPTY_STR));   /* no static type's address */
    int s = rv != NULL ? PyObject_IsInstance(rv, str) : -1;
    if (s != 0) {   /* isinstance(rv, str): x is its own copy */
        Py_XDECREF(rv);
        return s > 0 ? Py_NewRef(x) : NULL;
    }
    PyObject* rec = PyObject_GetAttrString(mod, "_reconstruct");   /* loaded before rv is unpacked, as copy.copy does */
    PyObject* t = rec != NULL ? tl_py_sequence_tuple(rv) : NULL;
    PyObject* head = t != NULL ? PyTuple_Pack(2, x, Py_None) : NULL;
    PyObject* args = head != NULL ? PySequence_Concat(head, t) : NULL;   /* (x, None, *rv), a tuple */
    PyObject* c = args != NULL ? PyObject_Call(rec, args, NULL) : NULL;
    Py_XDECREF(args);
    Py_XDECREF(head);
    Py_XDECREF(t);
    Py_XDECREF(rec);
    Py_DECREF(rv);
    return c;
}
#endif

/* copy.copy(exc) when it is a new object of exc's type that only this code holds, else NULL (F-270, F-273), with the
 * error the copy raised, if any, still set: a Ctrl-C its bytecode takes, or a signal handler's error (F-274, F-275).
 * The module comes from the module state: an import here, near the stack's end, can leave CPython's import lock held,
 * and the process then hangs at its exit (F-289). Free-threaded builds build no list here (dur-s-1): 3.14 and later
 * take copy.copy's steps in tl_py_copy_steps; 3.13t makes no copy, since every object counts as shared there
 * (tl_py_unshared), so a copy would be dropped (VF-DUR-R-3). Called with no error set. */
static PyObject* tl_py_copy(tl_py_module_state_t* st, PyObject* exc)
{
#if defined(Py_GIL_DISABLED) && PY_VERSION_HEX < 0x030E0000
    (void)st;
    (void)exc;
    return NULL;
#else
#ifdef Py_GIL_DISABLED
    /* The class's own copy code, a __copy__, a __reduce__ or its __init__, can build lists. Empty lists freed first fill
     * the list free list, whose lists 3.14 and 3.15 keep with the item pointer cleared, so such a build fails cleanly
     * unless a collection empties the free list first: that crash is CPython's (dur-s-1). */
    PyObject* warm[4];
    for (int i = 0; i < 4; i++) {
        warm[i] = PyList_New(0);
    }
    for (int i = 0; i < 4; i++) {
        Py_XDECREF(warm[i]);
    }
    PyErr_Clear();   /* a list not made is one fewer in the free list */
    /* The steps read exc's class after its code runs, which can give exc another class and free this one (F-317,
     * Codex 109.4): held here, as copy.copy's frame holds it. A heap type's count is deferred on 3.14t once it has
     * its unique id, so the release frees nothing and runs no code; a class the id pool could not grow for (memory
     * exhaustion) keeps a plain count, and its release can free it (F-395, b3-verify N-3). */
    PyObject* cls = Py_NewRef((PyObject*)Py_TYPE(exc));
    PyObject* c = st != NULL ? tl_py_copy_steps(st->copy_module, exc) : NULL;
    {
        TL_PY_PRESERVE_EXC_BEGIN;   /* a plain count's release can free the class, and its code runs (F-429) */
        Py_DECREF(cls);
        TL_PY_PRESERVE_EXC_END;
    }
#else
    PyObject* c = st != NULL ? PyObject_CallMethod(st->copy_module, "copy", "O", exc) : NULL;
#endif
    if (c != NULL && (c == exc || !Py_IS_TYPE(c, Py_TYPE(exc)) || !tl_py_unshared(c))) {
        Py_CLEAR(c);
    }
    return c;
#endif
}

/* e's notes, read where no code of e's type runs (dur-o-4): an exact list in e's own __dict__, under a type whose
 * attribute lookup and assignment are the generic ones and whose MRO defines no __notes__. Any other error's notes are
 * unknown: a property, a __getattr__ or a list subclass's __iter__ can answer otherwise near the stack's end, where a
 * loader's later read finds another call's note (dur-m-1); so are notes a failed read missed, as under memory
 * exhaustion. Returns 1 with *seq a tuple of the notes, or NULL when there are none; 0 when they are unknown. Sets no
 * error. */
static int tl_py_notes(PyObject* e, PyObject** seq)
{
    PyTypeObject* tp = Py_TYPE(e);
    PyObject* name = PyUnicode_InternFromString("__notes__");
    PyObject* notes = NULL;
    *seq = NULL;
    int known = name != NULL && tp->tp_getattro == PyObject_GenericGetAttr && tp->tp_setattro == PyObject_GenericSetAttr
                /* the whole MRO (dur-p-1): a base class's property runs code too, and a class's own dict misses it */
                && _PyType_Lookup(tp, name) == NULL && TL_PY_GET_OPTIONAL_ATTR(e, name, &notes) >= 0
                && (notes == NULL || (PyList_CheckExact(notes) && (*seq = PyList_AsTuple(notes)) != NULL));
    PyErr_Clear();
    Py_XDECREF(notes);
    Py_XDECREF(name);
    return known;
}

/* True when e's notes hold an extend() note, are unknown (tl_py_notes), or are more than the walk's visit budget has
 * left: each note counts as a visit, so a member with many notes ends the walk too (dur-k-6). */
static int tl_py_has_extend_note(PyObject* e, Py_ssize_t* visits)
{
    PyObject* seq = NULL;
    int found = !tl_py_notes(e, &seq) || (seq != NULL && (*visits -= PyTuple_GET_SIZE(seq)) < 0);
    for (Py_ssize_t i = 0; !found && seq != NULL && i < PyTuple_GET_SIZE(seq); i++) {
        PyObject* note = PyTuple_GET_ITEM(seq, i);
        const char* s = PyUnicode_Check(note) ? PyUnicode_AsUTF8(note) : NULL;
        PyErr_Clear();
        found = s != NULL && tl_py_is_extend_note(s);
    }
    Py_XDECREF(seq);
    return found;
}

/* The deepest exception group tl_py_foreign searches, and the most errors and notes one walk reads: a deeper or larger
 * group counts, so every build gives one answer, whatever its recursion guard allows (dur-h-5), and a group whose
 * tuples share a member, walked once per path as except* walks it, ends (dur-i-4), as does one whose members hold
 * many notes (dur-k-6). */
#define TL_PY_GROUP_DEPTH 100
#define TL_PY_GROUP_VISITS 1000000

/* Another call's outcome, which except* would take for this one's: another write's TimelogBusyError, or an exception
 * group that holds one, or an error with an extend() note or with unknown notes, at any depth (F-265, F-276, F-281,
 * dur-o-4). The group's own tuple is read, as except* reads it, so the walk ends, and no code of its types runs; a
 * group nested deeper than TL_PY_GROUP_DEPTH, one whose walk reads more than *visits errors and notes, or one the
 * recursion guard refuses, as near the stack's end, where its C frames could overrun the stack, counts. The one test of
 * the C writes and the facade's (F-282). */
static int tl_py_foreign(PyObject* exc, PyObject* busy, int depth, Py_ssize_t* visits)
{
    if (--*visits < 0) {
        return 1;
    }
    if (PyObject_TypeCheck(exc, (PyTypeObject*)busy) || (depth > 0 && tl_py_has_extend_note(exc, visits))) {
        return 1;
    }
    if (!PyObject_TypeCheck(exc, (PyTypeObject*)PyExc_BaseExceptionGroup)) {
        return 0;
    }
    if (depth == TL_PY_GROUP_DEPTH) {
        return 1;
    }
    if (Py_EnterRecursiveCall(" in an exception group walk")) {
        PyErr_Clear();   /* its RecursionError */
        return 1;
    }
    PyObject* excs = ((PyBaseExceptionGroupObject*)exc)->excs;   /* set at its creation, and no code runs here */
    int found = 0;
    for (Py_ssize_t i = 0; !found && excs != NULL && i < PyTuple_GET_SIZE(excs); i++) {
        found = tl_py_foreign(PyTuple_GET_ITEM(excs, i), busy, depth + 1, visits);
    }
    Py_LeaveRecursiveCall();
    return found;
}

/* err when its __notes__ reads back as notes, or as none when notes is NULL: a change that took. A setattr that fails
 * or does nothing, as a frozen dataclass, a property or a __setattr__ makes it, gives NULL (F-272). Steals err. */
static PyObject* tl_py_noted(PyObject* err, PyObject* notes)
{
    if (err == NULL) {
        return NULL;
    }
    if ((notes != NULL ? PyObject_SetAttrString(err, "__notes__", notes)
                       : PyObject_DelAttrString(err, "__notes__")) < 0) {
        PyErr_Clear();
    }
    PyObject* now = PyObject_GetAttrString(err, "__notes__");
    PyErr_Clear();
    if (now != notes) {
        Py_CLEAR(err);
    }
    Py_XDECREF(now);
    return err;
}

/* The error that takes notes in place of *exc: made, an error this code built for it (F-264's MemoryError, F-287's
 * TimelogError), with the notes, or with none when it cannot take them (D6); else what that build raised, the same way
 * when only this code holds it, as a fresh RecursionError near the stack's end; never what a copy raised, whose type's
 * code the write would run. CPython's shared MemoryError takes nothing: it comes as it is, in *exc's place (F-264).
 * So *exc never comes back with another call's note when its replacement cannot take the notes (VF-DUR-O-4). Sets no
 * error. */
static PyObject* tl_py_made(PyObject* made, PyObject* notes, PyObject** exc)
{
    int ours = made != NULL;   /* built here: only this code holds it, even where it counts as shared (dur-m-2) */
    PyObject* err = ours ? made : PyErr_GetRaisedException();
    if (err != NULL && !ours && !tl_py_unshared(err)) {
        Py_SETREF(*exc, err);
        return NULL;
    }
    if (err != NULL) {
        Py_XDECREF(tl_py_noted(Py_NewRef(err), notes));
    }
    return err;
}

/*
 * The error a write raises for exc, an error of code it called back into (its
 * input, a timestamp's __index__, an objects sequence, a buffer, a warning or
 * a signal handler), with own, extend()'s note of the rows stored, when not
 * NULL. It must not read as the write's own outcome:
 * - F-265: another write's TimelogBusyError (stored, never retry), or a group
 *   that holds one (F-276) or another extend()'s note (F-281), becomes
 *   TimelogError from it: this write stored nothing but the rows the note
 *   names. If that cannot be built, what its build raised says the same,
 *   with the call's note as tl_py_made gives it (FO-2).
 * - F-266: another extend()'s note goes; own comes last (F-007).
 * - F-270: timelog changes no object other code can hold, such as a Future's
 *   stored exception, which every caller of result() raises, or CPython's
 *   shared MemoryError (F-264). The error changes in place only when this code
 *   holds its only reference. Else a copy that only this code holds takes the
 *   notes and the original as its cause (F-273): copy.copy's, or a fresh
 *   MemoryError for a plain one. A change counts only when it reads back
 *   (F-272). When no error of its type takes the notes, or its notes cannot
 *   be read where no code of its type runs (tl_py_notes), TimelogError
 *   does, with none when it cannot take them, but CPython's shared
 *   MemoryError comes as it is, in exc's place (D6, tl_py_made).
 *   An Exception the copy raised is that TimelogError's __context__. Nothing
 *   changes when no note comes or goes.
 * - F-274: an error that is not an Exception, such as a KeyboardInterrupt or
 *   SystemExit, raised in the copy takes the error's place and the same steps
 *   once (F-275; sig: exc is that error, so what its copy raises goes on the
 *   TimelogError).
 * - sig TL_PY_MINE: exc is the error an extend()'s C stream raised and held
 *   alone, its own or its own copy, so it changes in place, though the
 *   facade's frame holds it now, and so may code that took it since, such
 *   as a sys.monitoring callback (F-425, tl_py_settle).
 * The notes go in a new list, never edited in place: a copy shares the list.
 * No internal lock is held: the copy runs Python code. Steals exc; returns
 * the error to raise.
 */
#define TL_PY_MINE 2
static PyObject* tl_py_renote(tl_py_module_state_t* st, PyObject* exc, PyObject* own, int sig)
{
    Py_ssize_t visits = TL_PY_GROUP_VISITS;
    if (st != NULL && tl_py_foreign(exc, st->exc_timelog_busy_error, 0, &visits)) {
        PyObject* err = PyObject_CallFunction(st->exc_timelog_error, "s",
            "another write's TimelogBusyError, or an exception group that holds one or another extend()'s note "
            "or is too deep or too large to search, raised in code this write called: "
            "this write stored nothing but the rows an extend() note names");
        if (err == NULL) {   /* what that build raised takes the call's note when only this code holds it (FO-2) */
            PyObject* raised = PyErr_GetRaisedException();
            PyObject* notes = own != NULL ? PyList_New(0) : NULL;   /* empty, then appended: no PyList_New(1) (F-295) */
            if (notes != NULL && PyList_Append(notes, own) < 0) {
                Py_CLEAR(notes);   /* none built: it is missing (D6) */
            }
            PyErr_SetRaisedException(raised);
            if ((err = tl_py_made(NULL, notes, &exc)) != NULL) {
                PyException_SetCause(err, exc);   /* steals exc */
                exc = err;
            }
            Py_XDECREF(notes);
            return exc;
        }
        PyException_SetCause(err, exc);   /* steals exc */
        exc = err;
    }
    /* The notes the error raised carries: its own but extend()'s, then the call's. Unknown notes may hold another
     * call's note, so such an error takes no note (F-272, dur-o-4): it is not written either, as code could run. */
    PyObject* seq = NULL;
    int known = tl_py_notes(exc, &seq);
    PyObject* keep = PyList_New(0);
    PyErr_Clear();
    /* Notes it cannot keep go, so another call's does not stay (D6: one can be missing). An error whose notes are
     * unknown takes none: TimelogError, or F-287's fallback, takes the call's, raised from it. */
    int change = !known || (seq != NULL && keep == NULL);
    for (Py_ssize_t i = 0; keep != NULL && seq != NULL && i < PyTuple_GET_SIZE(seq); i++) {
        PyObject* note = PyTuple_GET_ITEM(seq, i);
        const char* s = PyUnicode_Check(note) ? PyUnicode_AsUTF8(note) : NULL;
        PyErr_Clear();   /* a note UTF-8 cannot hold is kept */
        if (s != NULL && tl_py_is_extend_note(s)) {
            change = 1;
        } else if (PyList_Append(keep, note) < 0) {
            Py_CLEAR(keep);
            change = 1;
        }
    }
    if (own != NULL && keep != NULL && PyList_Append(keep, own) == 0) {
        change = 1;
    }
    PyErr_Clear();   /* no note added: it is missing (D6) */
    PyObject* err = NULL;   /* the error that takes keep, or loses its notes when there is none */
    PyObject* raised = NULL;   /* what the copy raised */
    if (change && Py_IS_TYPE(exc, (PyTypeObject*)PyExc_MemoryError)) {
        err = tl_py_made(PyObject_CallNoArgs(PyExc_MemoryError), keep, &exc);   /* F-264 */
    } else if (change) {
        if (known && (sig == TL_PY_MINE || tl_py_unshared(exc))) {
            err = Py_NewRef(exc);
        } else if (known) {
            err = tl_py_copy(st, exc);
            raised = err == NULL ? PyErr_GetRaisedException() : NULL;
        }
        if (raised != NULL && !sig && !PyErr_GivenExceptionMatches(raised, PyExc_Exception)) {   /* F-274 */
            PyObject* in = NULL;   /* the input's error, for a copy or TimelogError that comes in raised's place */
            if (tl_py_unshared(raised)) {
                PyException_SetContext(raised, exc);   /* steals exc */
            } else {
                in = exc;
            }
            exc = tl_py_renote(st, raised, own, 1);   /* steals raised; held, it gets a copy (F-275) */
            raised = NULL;
            PyObject* ctx = NULL;   /* what comes keeps a context of its own, such as what its copy raised */
            if (in != NULL && tl_py_unshared(exc) && (ctx = PyException_GetContext(exc)) == NULL) {
                PyException_SetContext(exc, in);   /* steals in: only this code holds what comes (dur-h-4) */
                in = NULL;
            }
            Py_XDECREF(ctx);
            Py_XDECREF(in);
        } else if ((err = tl_py_noted(err, keep)) == NULL && st != NULL) {
            err = tl_py_made(PyObject_CallFunction(st->exc_timelog_error, "s",
                "the error of code this write called, or a copy of it, could not take this call's notes: "
                "it is this error's __cause__"), keep, &exc);
            if (err != NULL && raised != NULL) {
                PyException_SetContext(err, Py_NewRef(raised));   /* the copy's error is kept, not lost (F-274) */
            }
        }
    }
    Py_XDECREF(raised);
    PyErr_Clear();
    if (err != NULL && err != exc) {
        PyException_SetCause(err, exc);   /* steals exc */
        exc = Py_NewRef(err);
    }
    Py_XDECREF(err);
    Py_XDECREF(keep);
    Py_XDECREF(seq);
    PyErr_Clear();
    return exc;
}

/* tl_py_renote for the error pending, with extend()'s note when committed > 0.
 * Returns NULL, the error set. */
static PyObject* tl_py_not_own(PyTimelog* self, size_t committed)
{
    PyObject* exc = PyErr_GetRaisedException();
    if (exc == NULL) {
        return NULL;
    }
    tl_py_module_state_t* st = TlPy_StateFromObject((PyObject*)self);
    PyObject* own = committed > 0
        ? PyUnicode_FromFormat("extend(): %zu" TL_PY_EXTEND_NOTE_TAIL, committed) : NULL;
    PyErr_Clear();   /* no module state: no busy error of ours to convert; no note built: it is missing (D6) */
    PyErr_SetRaisedException(tl_py_renote(st, exc, own, 0));
    Py_XDECREF(own);
    return NULL;
}

/**
 * Handle TL_EBUSY for write operations.
 *
 * Returns 0 to continue, -1 if an exception was raised.
 * Caller must NOT rollback references on TL_EBUSY.
 */
static int tl_py_handle_write_ebusy(PyTimelog* self, const char* msg)
{
    if (PyErr_Occurred()) {
        return -1;   /* a Ctrl-C in the write's wait (tl_py_unlock_after_write) */
    }
    /* Count every surfaced write-path EBUSY regardless of policy so
     * operators can alert on chronic backpressure even under 'silent'
     * or 'flush' (v1.3 usability lab: stats offered no trace). */
    atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);
    tl_py_busy_policy_t policy = atomic_load_explicit(&self->busy_policy, memory_order_relaxed);

    if (policy == TL_PY_BUSY_RAISE) {
        return tl_py_raise_busy(self, msg);
    }

    if (policy == TL_PY_BUSY_FLUSH) {
        tl_status_t flush_st = tl_py_core_call_best_effort(self, tl_flush);

        if (flush_st != TL_OK && flush_st != TL_EOF) {
#ifndef NDEBUG
            fprintf(stderr, "WARNING: flush after EBUSY failed: %d\n", flush_st);
#endif
        }
        if (PyErr_CheckSignals() < 0) {
            return -1;   /* a Ctrl-C during the flush, as in the wait above */
        }
    }

    return 0;
}

/**
 * Acquire core lock and re-check closed state.
 *
 * Returns 0 on success, -1 on closed (exception set).
 */
int tl_py_lock_checked(PyTimelog* self)
{
    if (TL_PY_FORKED(self)) {   /* a read in a fork child: before core_lock (F-030) */
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
        return -1;
    }
    TL_PY_LOCK(self);
    if (self->closed || self->tl == NULL) {
        TL_PY_UNLOCK(self);
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "Timelog is closed");
        return -1;
    }
    return 0;
}

/*
 * core_lock for a write or a lifecycle call (F-002): as tl_py_lock_checked,
 * then wait until no long engine call holds the op token, so writes and long
 * calls never overlap (the engine's single-writer rule). Readers take plain
 * core_lock and never wait for a long call. Returns 0 with core_lock held, or
 * -1 on a closed log with no lock held (the exception set if raise_closed).
 * Then *shut, when shut is not NULL, is the log's count of opens, read with
 * its closed state under core_lock: the open it found closed. A reopen counts
 * its open and clears that state in one hold, so no reader of the two under
 * core_lock sees one change without the other (F-424, F-434).
 */
static int tl_py_lock_writable_at(PyTimelog* self, int raise_closed, uint64_t* shut)
{
    if (TL_PY_FORKED(self)) {   /* a write or close() in a fork child: before core_lock and the op token (F-030) */
        if (raise_closed) {
            TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
        }
        return -1;
    }
    TL_PY_LOCK(self);
    for (;;) {
        if (self->closed || self->tl == NULL) {
            if (shut != NULL) {
                *shut = atomic_load_explicit(&self->opens, memory_order_relaxed);
            }
            TL_PY_UNLOCK(self);
            if (raise_closed) {
                TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "Timelog is closed");
            }
            return -1;
        }
        if (!atomic_load_explicit(&self->op_busy, memory_order_acquire)) {
            return 0;
        }
        TL_PY_UNLOCK(self);
        TL_PY_WAIT_FREE(self->op_lock);
        TL_PY_LOCK(self);
    }
}

static int tl_py_lock_writable(PyTimelog* self, int raise_closed)
{
    return tl_py_lock_writable_at(self, raise_closed, NULL);
}

/*
 * Take the op token, from a tl_py_lock_writable() hold, and release core_lock:
 * the caller's long engine call comes next, detached, ended by
 * tl_py_end_long_op() before it re-attaches. op_lock is free here, or held for
 * an instant by a waiter's TL_PY_WAIT_FREE.
 */
static void tl_py_begin_long_op_locked(PyTimelog* self)
{
    atomic_store_explicit(&self->op_busy, 1, memory_order_relaxed);
    PyThread_acquire_lock(self->op_lock, 1);
    TL_PY_UNLOCK(self);
}

/* Give the op token back. Detached, before re-attaching (no thread re-attaches
 * owning a binding lock). */
static void tl_py_end_long_op(PyTimelog* self)
{
    atomic_store_explicit(&self->op_busy, 0, memory_order_release);
    PyThread_release_lock(self->op_lock);
}

/*
 * Capture an OWNED reference to handle_ctx while core_lock is already held by
 * the caller. The owned ref keeps the context (and its live/retired tables)
 * alive across post-unlock bookkeeping even if a concurrent close() drops the
 * canonical reference. Returns NULL if the context has already been dropped.
 *
 * Pairs with tl_py_handle_ctx_decref(), which the caller MUST invoke once the
 * bookkeeping is complete (with no locks held — the final decref may run the
 * live-table teardown, which performs Py_DECREF).
 */
static tl_py_handle_ctx_t* tl_py_own_handle_ctx_locked(PyTimelog* self)
{
    tl_py_handle_ctx_t* h =
        atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
    if (h != NULL) {
        tl_py_handle_ctx_incref(h);
    }
    return h;
}

/*
 * Same, but acquires core_lock itself: the getters and tl_py_drain_owned.
 */
static tl_py_handle_ctx_t* tl_py_acquire_owned_handle_ctx(PyTimelog* self)
{
    if (TL_PY_FORKED(self)) {   /* none, as for a closed log (F-030) */
        return NULL;
    }
    TL_PY_LOCK(self);
    tl_py_handle_ctx_t* h = tl_py_own_handle_ctx_locked(self);
    TL_PY_UNLOCK(self);
    return h;
}

#ifndef Py_GIL_DISABLED
/*
 * Non-blocking variant for tp_traverse on GIL builds: a collection holds the
 * GIL and must never block on core_lock. No detached call holds core_lock
 * since F-002, so a miss is rare (defense in depth).
 * Returns NULL when the lock is contended; the caller under-reports for this
 * GC cycle (over-retention for one cycle, which is always sound).
 * Free-threaded builds traverse lock-free (F-001).
 */
static tl_py_handle_ctx_t* tl_py_try_acquire_owned_handle_ctx(PyTimelog* self)
{
    if (!TL_PY_TRYLOCK(self)) {
        return NULL;
    }
    tl_py_handle_ctx_t* h = tl_py_own_handle_ctx_locked(self);
    TL_PY_UNLOCK(self);
    return h;
}
#endif

/*
 * F-092, F-173: take core_lock for a write of n payloads (tl_py_lock_writable)
 * and, in the same hold, register them in the live table before the engine
 * call: one core_lock acquisition per write. The F-152 insert epoch is sampled
 * inside the hold (py_handle.h). Lock order core_lock -> live_lock. Payloads
 * that need a rebuild of the table (O(the table) under live_lock: no room, or
 * the shrink after deletes) make the write rebuild it first with core_lock
 * released, so no reader waits for the rebuild, and take core_lock a second
 * time.
 *
 * Success: returns 0 with core_lock HELD, *out_hctx an owned reference, and
 * every objs[i] registered in *out_hctx. The caller already owns one strong
 * reference per payload (the INCREF precedes this call), so the table never
 * reports a reference that does not exist. A delete can only retire a record
 * after it is committed, i.e. after it is registered: no drain can meet a
 * committed-but-unregistered payload. If the engine then rejects the write
 * the caller must tl_py_live_unnote_n() before rolling the INCREFs back;
 * TL_EBUSY is NOT a rejection (the records are in the log).
 *
 * Failure: returns -1 with an exception set, nothing registered, lock not
 * held (closed log, or the table could not grow: nothing was inserted).
 *
 * F-211: a write of more than TL_PY_NOTE_CHUNK payloads registers them before
 * it takes core_lock for the insert, TL_PY_NOTE_CHUNK per live_lock hold, so
 * a reader's core_lock wait and a drain's live_lock wait are bounded by a
 * chunk, not by the batch. Its insert epoch, sampled before the insert's
 * hold, is older than one sampled inside it: conservative (py_handle.h). A
 * log closed meanwhile, or reopened with a new handle context, gets the
 * registration rolled back with no lock held; then the write raises, or
 * registers again in the new context.
 */
static int
tl_py_prenote_large_and_lock(PyTimelog* self, PyObject* const* objs, size_t n,
                             tl_py_handle_ctx_t** out_hctx)
{
    for (;;) {
        tl_py_handle_ctx_t* hctx = tl_py_acquire_owned_handle_ctx(self);
        if (hctx == NULL) {
            (void)TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "%s",
                                         TL_PY_FORKED(self) ? TL_PY_FORK_MSG : "Timelog is closed");
            return -1;
        }
        uint64_t ins = tl_py_pin_epoch_now(hctx);
        size_t done = 0;
        tl_status_t st = TL_OK;
        while (st == TL_OK && done < n) {
            size_t k = n - done < TL_PY_NOTE_CHUNK ? n - done : TL_PY_NOTE_CHUNK;
#ifdef TL_PY_MODULE_TEST_HOOKS
            /* Test seam (F-211): TL_PY_TEST_NOTE_FAIL_CHUNK=c fails the c-th
             * chunk as a table that cannot grow does. Read on every chunk. */
            const char* fail = getenv("TL_PY_TEST_NOTE_FAIL_CHUNK");
            if (fail != NULL && strtoull(fail, NULL, 10) == done / TL_PY_NOTE_CHUNK + 1) {
                st = TL_ENOMEM;
                break;
            }
#endif
            st = tl_py_live_note_n(hctx, objs + done, k, ins, 1);   /* no core_lock: it may grow */
            done += st == TL_OK ? k : 0;
        }
        int rc = st == TL_OK ? tl_py_lock_writable(self, 1) : -1;
        if (rc == 0 && atomic_load_explicit(&self->handle_ctx, memory_order_acquire) == hctx) {
            *out_hctx = hctx;
            return 0;
        }
        if (rc == 0) {
            TL_PY_UNLOCK(self);   /* reopened meanwhile */
        }
        tl_py_live_unnote_n(hctx, objs, done);
        {
            TL_PY_PRESERVE_EXC_BEGIN;
            tl_py_handle_ctx_decref(hctx);   /* may run the context teardown */
            TL_PY_PRESERVE_EXC_END;
        }
        if (st != TL_OK) {
            (void)TL_PY_RAISE_STATUS(self, st);
            return -1;
        }
        if (rc < 0) {
            return -1;   /* closed: tl_py_lock_writable raised */
        }
    }
}

/* shut: as tl_py_lock_writable_at's, on the path of n <= TL_PY_NOTE_CHUNK, which an extend() stream's chunk of 1,024
 * takes (F-434). */
static int
tl_py_prenote_and_lock_at(PyTimelog* self, PyObject* const* objs, size_t n,
                          tl_py_handle_ctx_t** out_hctx, uint64_t* shut)
{
    if (n > TL_PY_NOTE_CHUNK) {
        return tl_py_prenote_large_and_lock(self, objs, n, out_hctx);
    }
    for (int grow = 0;; grow = 1) {   /* at most twice: grow == 1 never returns TL_EBUSY */
        if (tl_py_lock_writable_at(self, 1, shut) < 0) {
            return -1;
        }
        tl_py_handle_ctx_t* hctx = tl_py_own_handle_ctx_locked(self);
        tl_status_t st = tl_py_live_note_n(hctx, objs, n, tl_py_pin_epoch_now(hctx), grow);
        if (st == TL_OK) {
#ifdef TL_PY_MODULE_TEST_HOOKS
            tl_py_test_note_max(&self->test_core_lock_noted, n);
#endif
            *out_hctx = hctx;
            return 0;
        }
        TL_PY_UNLOCK(self);
        if (st == TL_EBUSY) {
            st = tl_py_live_reserve(hctx, objs, n);   /* the rebuild, outside core_lock */
        }
        {
            TL_PY_PRESERVE_EXC_BEGIN;
            tl_py_handle_ctx_decref(hctx);   /* may run the context teardown */
            TL_PY_PRESERVE_EXC_END;
        }
        if (st != TL_OK) {
            (void)TL_PY_RAISE_STATUS(self, st);
            return -1;
        }
    }
}

static int
tl_py_prenote_and_lock(PyTimelog* self, PyObject* const* objs, size_t n,
                       tl_py_handle_ctx_t** out_hctx)
{
    return tl_py_prenote_and_lock_at(self, objs, n, out_hctx, NULL);
}

/* F-336: the drain at the end of append(), bulk_append(), extend() and the deletes. A Ctrl-C pending there would raise
 * inside the first payload __del__ it runs, where CPython prints it and it is lost. With payloads queued it raises from
 * the write instead, which is stored; they wait for the next drain. -1 with the error set. */
static int tl_py_write_drain(tl_py_handle_ctx_t* hctx)
{
    if (tl_py_retired_queue_len(hctx) > 0 && PyErr_CheckSignals() < 0) {
        return -1;
    }
    tl_py_drain_retired(hctx, 0);
    return 0;
}

/*
 * Opportunistic post-core-call drain. Own a handle_ctx reference (so a
 * concurrent close() cannot free it mid-drain), drain retired Python refs
 * best-effort (force=0), then drop the reference. Runs with no lock held:
 * the drain may Py_DECREF, so it must never be called under core_lock.
 * A write's drain (F-336): -1 with a pending Ctrl-C raised, nothing freed.
 */
static int tl_py_drain_owned(PyTimelog* self)
{
    int rc = 0;
    tl_py_handle_ctx_t* dctx = tl_py_acquire_owned_handle_ctx(self);
    if (dctx != NULL) {
        rc = tl_py_write_drain(dctx);
        tl_py_handle_ctx_decref(dctx);
    }
    return rc;
}

/*
 * A long engine call (flush, compact, maint_step, stop_maintenance): detached,
 * under the op token and without core_lock, so other threads' reads go on
 * (F-002). Then the opportunistic drain, through the handle context owned in
 * the same core_lock hold. Returns 0 with *out_status set, or -1 with an
 * exception set (closed log, nothing called; or a signal's handler raised
 * after the call).
 */
static int
tl_py_core_call_strict(PyTimelog* self, tl_py_core_call_fn fn, tl_status_t* out_status)
{
    if (tl_py_lock_writable(self, 1) < 0) {
        return -1;
    }
    tl_timelog_t* tl = self->tl;
    tl_py_handle_ctx_t* hctx = tl_py_own_handle_ctx_locked(self);
    tl_py_begin_long_op_locked(self);

    Py_BEGIN_ALLOW_THREADS
    *out_status = fn(tl);
#ifdef TL_PY_MODULE_TEST_HOOKS
    /* Test seam (F-001, F-002): TL_PY_TEST_CALL_HOLD_US stretches the engine
     * call, detached, under the op token. Read on every call. */
    tl_py_test_hold_env("TL_PY_TEST_CALL_HOLD_US");
#endif
    tl_py_end_long_op(self);
    Py_END_ALLOW_THREADS

    /* A Ctrl-C that came while detached raises here: a payload's __del__ run
     * by the drain would swallow it. The nodes stay queued for the next drain. */
    int sig = PyErr_CheckSignals();
    if (hctx != NULL) {
        if (sig == 0) {
            tl_py_drain_retired(hctx, 0);
        }
        tl_py_handle_ctx_decref(hctx);
    }
    return sig;
}

/* The same call for busy_policy="flush": a closed log is TL_ESTATE, no
 * exception, and the writer that called it drains afterwards. */
static tl_status_t
tl_py_core_call_best_effort(PyTimelog* self, tl_py_core_call_fn fn)
{
    if (tl_py_lock_writable(self, 0) < 0) {
        return TL_ESTATE;
    }
    tl_timelog_t* tl = self->tl;
    tl_py_begin_long_op_locked(self);

    tl_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = fn(tl);
    tl_py_end_long_op(self);
    Py_END_ALLOW_THREADS
    return st;
}

/*
 * End a write's core_lock hold; st is the engine write's status (F-003). The
 * engine runs with sealed_wait_ms = 0, so a write whose seal found the sealed
 * queue full returns TL_EBUSY at once. The configured wait (bp_wait_ms) runs
 * here instead: tl_wait_backpressure, a write call, under the op token,
 * detached and without core_lock, so other threads run and read meanwhile.
 * It may call on_drop_handle on this thread (the seal it completes).
 * Returns TL_OK when the wait relieved the queue, else st (TL_EBUSY: the
 * write stands and the busy policy applies). An EBUSY of the insert itself
 * stays TL_EBUSY (F-209): at once, counting no wait, when it left no seal
 * pending, and after the seal when its seal found the queue full too.
 */
static tl_status_t
tl_py_unlock_after_write(PyTimelog* self, tl_status_t st)
{
    uint32_t wait_ms = self->bp_wait_ms;
    if (st != TL_EBUSY || wait_ms == 0) {
        TL_PY_UNLOCK(self);
        return st;
    }
    tl_timelog_t* tl = self->tl;
    tl_py_begin_long_op_locked(self);

    Py_BEGIN_ALLOW_THREADS
    st = tl_wait_backpressure(tl, wait_ms) == TL_OK ? TL_OK : TL_EBUSY;
    tl_py_end_long_op(self);
    Py_END_ALLOW_THREADS
    /* A Ctrl-C during the wait raises from the write through its busy path,
     * the record stored: the write's drain would run a payload's __del__
     * first, which takes the interrupt and loses it (cp11-c-2). That path
     * returns at the exception before it counts, so a wait that timed out
     * counts its busy event here (cp12f-a-3). */
    if (PyErr_CheckSignals() < 0) {
        if (st == TL_EBUSY) {
            atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);
        }
        return TL_EBUSY;
    }
    return st;
}

/*
 * Acquire a consistent snapshot with all lifetime guards taken atomically
 * under core_lock — without the lock, a concurrent close() could free
 * handle_ctx or engine_ctx in the window between checking the open state
 * and pinning them.
 *
 * Under the lock we:
 *   - own a reference on handle_ctx (so drain bookkeeping survives the
 *     unlock even if close() nulls self->handle_ctx);
 *   - own a reference on engine_ctx (so the core tl_timelog_t cannot be
 *     freed by a concurrent close's final engine_ctx_decref while our
 *     snapshot still points into it — tl_close asserts snapshot_count==0);
 *   - enter the pin (the interval gate keeps what this snapshot can yield);
 *   - acquire the snapshot itself.
 *
 * On success returns 0 and the caller owns (snap, hctx, ectx); it MUST
 * release them via tl_py_release_snapshot_pinned(). On failure returns -1
 * with a Python exception set and no guards held.
 */
static int tl_py_acquire_snapshot_pinned(PyTimelog* self,
                                         tl_snapshot_t** out_snap,
                                         tl_py_handle_ctx_t** out_hctx,
                                         tl_py_engine_ctx_t** out_ectx,
                                         tl_py_pin_t** out_pin)
{
    *out_snap = NULL;
    *out_hctx = NULL;
    *out_ectx = NULL;
    *out_pin = NULL;

    if (tl_py_lock_checked(self) < 0) {
        return -1;
    }

    /* Under core_lock: self->handle_ctx / engine_ctx / tl are all stable. */
    tl_py_handle_ctx_t* hctx =
        atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
    tl_py_engine_ctx_t* ectx = self->engine_ctx;
    tl_py_handle_ctx_incref(hctx);
    tl_py_engine_ctx_incref(ectx);
    tl_py_pin_t* pin = tl_py_pins_enter(hctx);

    tl_status_t st = (pin != NULL)
        ? tl_snapshot_acquire(self->tl, out_snap) : TL_ENOMEM;
    TL_PY_UNLOCK(self);

    if (st != TL_OK) {
        if (pin != NULL) {
            tl_py_pins_exit_and_maybe_drain(hctx, pin);
        }
        tl_py_engine_ctx_decref(ectx);
        tl_py_handle_ctx_decref(hctx);
        TL_PY_RAISE_STATUS(self, st);
        return -1;
    }

    *out_hctx = hctx;
    *out_ectx = ectx;
    *out_pin = pin;
    return 0;
}

static void tl_py_release_snapshot_pinned(tl_snapshot_t* snap,
                                          tl_py_handle_ctx_t* hctx,
                                          tl_py_engine_ctx_t* ectx,
                                          tl_py_pin_t* pin)
{
    /* Order: release the snapshot first (drops engine snapshot_count) so
     * that if our engine_ctx_decref below is the last ref and triggers
     * tl_close, snapshot_count is already 0. Then exit the pin (may drain),
     * then drop the ctx refs. None of this runs under core_lock. */
    if (snap != NULL) {
        tl_snapshot_release(snap);
    }
    tl_py_pins_exit_and_maybe_drain(hctx, pin);
    tl_py_engine_ctx_decref(ectx);
    tl_py_handle_ctx_decref(hctx);
}

/*===========================================================================
 * Optional numeric options (PyTimelog_init)
 *
 * F-011: an option carries whether the caller passed it; no value stands for
 * "omitted" (1.4.0 used the minimum int and -1.0, which swallowed those values
 * when they were passed). Each converter runs the getargs conversion ("n",
 * "L", "d", "s"); its error names no keyword parameter ("argument 1 must be
 * str", "Python int too large to convert to C ssize_t"), so the option's name
 * goes in front (F-125). The same converters read the values of the
 * adaptive={...} / compaction={...} dicts, whose options carry their dict
 * spelling.
 *===========================================================================*/

/* cp12-d-1, cp12f-a-1: PyArg_ParseTupleAndKeywords borrows from the kwargs dict
 * and looks each keyword up as it goes, while the converters run Python
 * (__index__, __float__) and the call runs more after. That code reaches the
 * dict through gc.get_objects(), or holds it, as _thread.start_new_thread
 * passes its own, or rewrites it from another thread, and can free a value the
 * parse handed out. So the three keyword entries (__init__, bulk_append,
 * page_spans) parse a private copy. It owns its values; it is filled without
 * running Python (exact str keys; PyDict_Copy calls a dict subclass's
 * __getitem__); untracked, no gc call returns it. Py_None for no keywords,
 * NULL with an exception set. */
static PyObject* tl_py_hold_kwargs(PyObject* kwds)
{
    if (kwds == NULL) {
        return Py_NewRef(Py_None);
    }
    PyObject* copy = PyDict_New();
    int rc = copy != NULL ? 0 : -1;
    TL_PY_OBJ_LOCK(kwds);
    Py_ssize_t pos = 0;
    PyObject *k, *v;
    while (rc == 0 && PyDict_Next(kwds, &pos, &k, &v)) {
        PyObject* key = PyUnicode_Check(k) ? PyUnicode_FromObject(k) : NULL;
        rc = key != NULL ? PyDict_SetItem(copy, key, v) : -1;
        Py_XDECREF(key);
    }
    TL_PY_OBJ_UNLOCK();
    if (rc < 0) {
        if (!PyErr_Occurred()) {
            PyErr_SetString(PyExc_TypeError, "keywords must be strings");
        }
        Py_XDECREF(copy);
        return NULL;
    }
    PyObject_GC_UnTrack(copy);
    return copy;
}

static void tl_py_release_held(PyObject* held)
{
    TL_PY_PRESERVE_EXC_BEGIN;
    Py_DECREF(held);
    TL_PY_PRESERVE_EXC_END;
}

typedef struct { Py_ssize_t v; int set; const char* name; } tl_py_opt_ssize_t;
typedef struct { long long v; int set; const char* name; } tl_py_opt_ll_t;
typedef struct { double v; int set; const char* name; } tl_py_opt_double_t;
typedef struct { const char* v; const char* name; } tl_py_opt_str_t;

/* A conversion failed: getargs' TypeError, ValueError or OverflowError again,
 * with the option's name; any other exception (from the caller's own __index__
 * or __float__) as it is. Returns 0, the converter's failure. */
static int tl_py_opt_failed(const char* name)
{
    PyObject* exc = PyErr_GetRaisedException();
    PyObject* type = (PyObject*)Py_TYPE(exc);
    if (type == PyExc_TypeError || type == PyExc_ValueError || type == PyExc_OverflowError) {
        PyErr_Format(type, "Timelog() %s: %S", name, exc);
        Py_DECREF(exc);
    } else {
        PyErr_SetRaisedException(exc);
    }
    return 0;
}

static int tl_py_opt_ssize(PyObject* o, void* out)
{
    tl_py_opt_ssize_t* p = out;
    p->set = PyArg_Parse(o, "n", &p->v);
    return p->set || tl_py_opt_failed(p->name);
}

static int tl_py_opt_ll(PyObject* o, void* out)
{
    tl_py_opt_ll_t* p = out;
    p->set = PyArg_Parse(o, "L", &p->v);
    return p->set || tl_py_opt_failed(p->name);
}

static int tl_py_opt_double(PyObject* o, void* out)
{
    tl_py_opt_double_t* p = out;
    p->set = PyArg_Parse(o, "d", &p->v);
    return p->set || tl_py_opt_failed(p->name);
}

static int tl_py_opt_str(PyObject* o, void* out)
{
    tl_py_opt_str_t* p = out;
    return PyArg_Parse(o, "s", &p->v) || tl_py_opt_failed(p->name);
}

/**
 * Read an optional key of a config dict through an option converter.
 * Returns 0 on success (an absent key leaves *out unchanged), -1 with an
 * exception set.
 */
static int
dict_get_opt(PyObject* dict, const char* key, int (*conv)(PyObject*, void*), void* out)
{
    PyObject* val = NULL;
    int found = tl_py_dict_get_string_ref(dict, key, &val);
    if (found <= 0) {
        return found;
    }
    int ok = conv(val, out);
    Py_DECREF(val);
    return ok ? 0 : -1;
}

/**
 * A config dict as the open reads it: a new dict with the caller's values
 * under exact str keys, each one of known_keys. kwds, the call's private copy
 * of its keywords, owns it under slot, a key no keyword has, beside the
 * caller's dict, which the call goes on holding (F-250): the return value is
 * borrowed. NULL with an exception set.
 *
 * A key is known when its whole text is a known name (F-301). The check was
 * strcmp on the key's UTF-8 and the read a dict lookup. The two disagree on a
 * key with a NUL in it and on a str subclass whose __hash__ or __eq__ is not
 * str's: such a key passed the check and its value was never read. Check and
 * read now go by the key's text, and two keys with one text are refused.
 *
 * Walks a private copy (F-004): PyDict_Copy holds the dict's critical section
 * on free-threaded builds and the copy owns its keys, so another thread
 * mutating the caller's dict cannot free a key under the walk.
 */
static PyObject*
dict_known_copy(PyObject* kwds, const char* slot, PyObject* dict, const char* dict_name,
                const char* const* known_keys, size_t nkeys)
{
    PyObject* copy = PyDict_Copy(dict);
    PyObject* out = copy != NULL ? PyDict_New() : NULL;
    int rc = out != NULL ? 0 : -1;
    PyObject *key, *value;
    Py_ssize_t pos = 0;
    while (rc == 0 && PyDict_Next(copy, &pos, &key, &value)) {
#ifdef TL_PY_MODULE_TEST_HOOKS
        /* Test seam (F-200): TL_PY_TEST_DICT_WALK_HOLD_US waits that long after
         * each key, as if the walking thread were preempted there. */
        tl_py_test_hold_env("TL_PY_TEST_DICT_WALK_HOLD_US");
#endif
        if (!PyUnicode_Check(key)) {
            PyErr_Format(PyExc_TypeError,
                "%s keys must be str", dict_name);
            rc = -1;
            break;
        }
        /* The whole text, by its length: no UTF-8, so no stop at a NUL and no
         * encoding error of a lone surrogate, and none of a subclass's code. */
        size_t i = 0;
        while (i < nkeys && PyUnicode_CompareWithASCIIString(key, known_keys[i]) != 0) {
            i++;
        }
        int twice = 0;
        if (i < nkeys && tl_py_dict_has_key_string(out, known_keys[i], &twice) < 0) {
            rc = -1;
            break;
        }
        if (i == nkeys || twice) {
            /* The key as an exact str: %R of a subclass would run its __repr__. */
            PyObject* text = PyUnicode_FromObject(key);
            if (text != NULL) {
                PyErr_Format(PyExc_ValueError,
                    twice ? "Key %R is in %s dict twice" : "Unknown key %R in %s dict",
                    text, dict_name);
                Py_DECREF(text);
            }
            rc = -1;
            break;
        }
        rc = PyDict_SetItemString(out, known_keys[i], value);
    }
    Py_XDECREF(copy);
    if (rc == 0) {
        /* kwds owns it from here, and stays untracked, as tl_py_hold_kwargs
         * left it (an insert of a container tracks a dict again): no gc call
         * returns it while a converter runs the caller's code (F-250). */
        rc = PyDict_SetItemString(kwds, slot, out);
        PyObject_GC_UnTrack(kwds);
    }
    Py_XDECREF(out);
    return rc == 0 ? out : NULL;
}

/*===========================================================================
 * Numeric config-override shapes (PyTimelog_init)
 *
 * Each helper is a no-op when the option was not passed, validates the range,
 * and stores into the tl_config_t field. Messages name the keyword; adaptive
 * and compaction values go by their dict key, the one spelling the facade
 * passes since it folds the deprecated flat keywords (F-124, F-125).
 * Stragglers with their own shapes (window_origin, the two doubles,
 * adaptive target_records) stay hand-written at the call site.
 *===========================================================================*/

/* size_t shape: >= 0, must fit in size_t on this platform. */
static int
apply_size_kwarg(tl_py_opt_ssize_t o, const char* name, size_t* dest)
{
    if (!o.set) {
        return 0;
    }
    if (o.v < 0) {
        PyErr_Format(PyExc_ValueError, "%s must be >= 0", name);
        return -1;
    }
    if ((size_t)o.v != (uint64_t)o.v) {
        PyErr_Format(PyExc_OverflowError,
                     "%s too large for this platform", name);
        return -1;
    }
    *dest = (size_t)o.v;
    return 0;
}

/* u32 shape: 0..UINT32_MAX. */
static int
apply_u32_kwarg(tl_py_opt_ssize_t o, const char* name, uint32_t* dest)
{
    if (!o.set) {
        return 0;
    }
    if (o.v < 0 || (uint64_t)o.v > UINT32_MAX) {
        PyErr_Format(PyExc_ValueError, "%s must be 0-4294967295", name);
        return -1;
    }
    *dest = (uint32_t)o.v;
    return 0;
}

/* ts shape: non-negative timestamp domain [0, INT64_MAX]. */
static int
apply_ts_kwarg(tl_py_opt_ll_t o, const char* name, tl_ts_t* dest)
{
    if (!o.set) {
        return 0;
    }
    if (o.v < 0 || o.v > (long long)TL_TS_MAX) {
        PyErr_Format(PyExc_ValueError, "%s must be in [0, INT64_MAX]", name);
        return -1;
    }
    *dest = (tl_ts_t)o.v;
    return 0;
}

/*===========================================================================
 * PyTimelog_init (tp_init)
 *===========================================================================*/

#ifdef TL_PY_MODULE_TEST_HOOKS
/* Test seam (F-003): TL_PY_TEST_DROP_HOLD_US stretches every drop callback,
 * so the worker's flush of a run that a delete covers takes that long.
 * Installed only when the variable is set when the log opens. */
static void tl_py_test_on_drop(void* ctx, tl_ts_t ts, tl_handle_t handle)
{
    tl_py_test_hold_env("TL_PY_TEST_DROP_HOLD_US");
    tl_py_on_drop_handle(ctx, ts, handle);
}
#endif

/* The body of __init__ / reopen(); PyTimelog_init admits one caller at a time.
 * Builds the new engine in locals and publishes it in one core_lock hold:
 * error paths free only locals, and no method sees a half-built log. */
static int
pytimelog_init_impl(PyTimelog* self, PyObject* args, PyObject* kwds)
{
    /* Re-init not allowed. */
    if (atomic_load_explicit(&self->tl, memory_order_acquire) != NULL) {
        PyErr_SetString(PyExc_TypeError, "Timelog already initialized");
        return -1;
    }

    /* Observably closed until the publication below: a subclass can leak
     * `self` from __new__ on a free-threaded build, and a method that sees it
     * during __init__ must fail closed. */
    atomic_store_explicit(&self->closed, 1, memory_order_release);

    if (TlPy_StateFromObject((PyObject*)self) == NULL) {
        return -1;
    }

    /* A log its finalizer closed while readers pinned it (then resurrected)
     * still owns its handle_ctx: refuse while those readers live, since they
     * pin payloads that only this object reports to the GC. Read, and with
     * no reader left detached, under core_lock, where close() detaches it
     * too (F-174). A closed log takes no new pins, so a zero stays zero. */
    TL_PY_LOCK(self);
    tl_py_handle_ctx_t* prev = atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
    uint64_t prev_pins = prev != NULL ? tl_py_pins_count(prev) : 0;
    if (prev_pins == 0) {
        atomic_store_explicit(&self->handle_ctx, NULL, memory_order_release);
    }
    TL_PY_UNLOCK(self);
    if (prev_pins != 0) {
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
            "Cannot reopen: %llu reader(s) of the previous engine are "
            "still open; close them first",
            (unsigned long long)prev_pins);
        return -1;
    }
    /* The kept context goes here (F-299): its payloads' finalizers run while
     * the log reads closed and the caller holds `initializing`, with no lock
     * held, so a close() from one finds a closed log and a reopen() the
     * guard. After the publication below, such a close() closed the new
     * engine inside this call, which then returned with the log closed. */
    tl_py_handle_ctx_decref(prev);   /* NULL-safe */

    static char* kwlist[] = {
        "_min_ts_floor",         /* O - int or None: the facade's floor (F-298). First: the parse looks a name
                                  * up until it has found every keyword given, so a later place costs each open
                                  * up to 29 lookups, each an allocation */
        "time_unit",             /* s - string */
        "maintenance",           /* s - string */
        "memtable_max_bytes",    /* n - Py_ssize_t */
        "target_page_bytes",     /* n - Py_ssize_t */
        "sealed_max_runs",       /* n - Py_ssize_t */
        "drain_batch_limit",     /* n - Py_ssize_t */
        "busy_policy",           /* s - string */
        "ooo_budget_bytes",      /* n - Py_ssize_t */
        "sealed_wait_ms",        /* n - Py_ssize_t */
        "maintenance_wakeup_ms", /* n - Py_ssize_t */
        "max_delta_segments",    /* n - Py_ssize_t */
        "window_size",           /* L - long long */
        "window_origin",         /* L - long long */
        "delete_debt_threshold", /* d - double */
        "compaction_target_bytes", /* n - Py_ssize_t */
        "max_compaction_inputs", /* n - Py_ssize_t */
        "max_compaction_windows",/* n - Py_ssize_t */
        "adaptive_target_records", /* n - Py_ssize_t */
        "adaptive_min_window",     /* L - long long */
        "adaptive_max_window",     /* L - long long */
        "adaptive_hysteresis_pct", /* n - Py_ssize_t */
        "adaptive_window_quantum", /* L - long long */
        "adaptive_alpha",          /* d - double */
        "adaptive_warmup_flushes", /* n - Py_ssize_t */
        "adaptive_stale_flushes",  /* n - Py_ssize_t */
        "adaptive_failure_backoff_threshold", /* n - Py_ssize_t */
        "adaptive_failure_backoff_pct",       /* n - Py_ssize_t */
        "adaptive",              /* O - dict */
        "compaction",            /* O - dict */
        NULL
    };

#define OPT(n) {.name = n}
    tl_py_opt_str_t time_unit_str = OPT("time_unit"), maint_str = OPT("maintenance"),
        busy_policy_str = OPT("busy_policy");
    tl_py_opt_ssize_t memtable_max_bytes = OPT("memtable_max_bytes"),
        target_page_bytes = OPT("target_page_bytes"), sealed_max_runs = OPT("sealed_max_runs"),
        drain_batch_limit = OPT("drain_batch_limit"), ooo_budget_bytes = OPT("ooo_budget_bytes"),
        sealed_wait_ms = OPT("sealed_wait_ms"), maintenance_wakeup_ms = OPT("maintenance_wakeup_ms"),
        max_delta_segments = OPT("max_delta_segments"),
        compaction_target_bytes = OPT("compaction['target_bytes']"),
        max_compaction_inputs = OPT("compaction['max_inputs']"),
        max_compaction_windows = OPT("compaction['max_windows']"),
        adaptive_target_records = OPT("adaptive['target_records']"),
        adaptive_hysteresis_pct = OPT("adaptive['hysteresis_pct']"),
        adaptive_warmup_flushes = OPT("adaptive['warmup_flushes']"),
        adaptive_stale_flushes = OPT("adaptive['stale_flushes']"),
        adaptive_failure_backoff_threshold = OPT("adaptive['failure_backoff_threshold']"),
        adaptive_failure_backoff_pct = OPT("adaptive['failure_backoff_pct']");
    tl_py_opt_ll_t window_size = OPT("window_size"), window_origin = OPT("window_origin"),
        adaptive_min_window = OPT("adaptive['min_window']"), adaptive_max_window = OPT("adaptive['max_window']"),
        adaptive_window_quantum = OPT("adaptive['window_quantum']");
    tl_py_opt_double_t delete_debt_threshold = OPT("delete_debt_threshold"), adaptive_alpha = OPT("adaptive['alpha']");
#undef OPT
    PyObject* adaptive_dict = NULL;
    PyObject* compaction_dict = NULL;
    PyObject* floor_obj = NULL;

    if (!PyArg_ParseTupleAndKeywords(args, kwds,
            "|$OO&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&O&OO:Timelog", kwlist,
            &floor_obj, tl_py_opt_str, &time_unit_str, tl_py_opt_str, &maint_str,
            tl_py_opt_ssize, &memtable_max_bytes, tl_py_opt_ssize, &target_page_bytes,
            tl_py_opt_ssize, &sealed_max_runs, tl_py_opt_ssize, &drain_batch_limit,
            tl_py_opt_str, &busy_policy_str,
            tl_py_opt_ssize, &ooo_budget_bytes, tl_py_opt_ssize, &sealed_wait_ms,
            tl_py_opt_ssize, &maintenance_wakeup_ms, tl_py_opt_ssize, &max_delta_segments,
            tl_py_opt_ll, &window_size, tl_py_opt_ll, &window_origin,
            tl_py_opt_double, &delete_debt_threshold,
            tl_py_opt_ssize, &compaction_target_bytes, tl_py_opt_ssize, &max_compaction_inputs,
            tl_py_opt_ssize, &max_compaction_windows, tl_py_opt_ssize, &adaptive_target_records,
            tl_py_opt_ll, &adaptive_min_window, tl_py_opt_ll, &adaptive_max_window,
            tl_py_opt_ssize, &adaptive_hysteresis_pct, tl_py_opt_ll, &adaptive_window_quantum,
            tl_py_opt_double, &adaptive_alpha,
            tl_py_opt_ssize, &adaptive_warmup_flushes, tl_py_opt_ssize, &adaptive_stale_flushes,
            tl_py_opt_ssize, &adaptive_failure_backoff_threshold,
            tl_py_opt_ssize, &adaptive_failure_backoff_pct,
            &adaptive_dict, &compaction_dict)) {
        return -1;
    }
    /* F-298: the facade's min_ts floor, published below with the engine, so a write that finds the new engine finds
     * its floor. An exact int or None: its conversion runs no code. A raw open passes none and leaves it alone. */
    int floor_given = floor_obj != NULL, floor_has = 0;
    long long floor_v = 0;
    if (floor_given && floor_obj != Py_None) {
        if (!PyLong_CheckExact(floor_obj)) {
            PyErr_SetString(PyExc_TypeError, "_min_ts_floor must be an int or None");
            return -1;
        }
        floor_v = PyLong_AsLongLong(floor_obj);
        if (floor_v == -1 && PyErr_Occurred()) {
            return -1;
        }
        floor_has = 1;
    }

    /*
     * Parse adaptive={...} dict kwarg.
     * Values from the dict override flat adaptive_* kwargs.
     * Passing both a flat kwarg and the same key in the dict is an error.
     */
    if (adaptive_dict != NULL && adaptive_dict != Py_None) {
        if (!PyDict_Check(adaptive_dict)) {
            PyErr_SetString(PyExc_TypeError,
                "adaptive must be a dict or None");
            return -1;
        }

        static const char* const adaptive_keys[] = {
            "target_records", "min_window", "max_window",
            "hysteresis_pct", "window_quantum", "alpha",
            "warmup_flushes", "stale_flushes",
            "failure_backoff_threshold", "failure_backoff_pct",
        };
        adaptive_dict = dict_known_copy(kwds, "adaptive, as read", adaptive_dict, "adaptive",
                                        adaptive_keys, 10);
        if (adaptive_dict == NULL)
            return -1;

        /* Conflict detection: flat kwarg vs dict key */
#define CHECK_ADAPTIVE_CONFLICT(flat_var, key_name)                     \
        do {                                                            \
            if ((flat_var).set) {                                       \
                int _present = 0;                                       \
                if (tl_py_dict_has_key_string(                          \
                        adaptive_dict, key_name, &_present) < 0) {      \
                    return -1;                                          \
                }                                                       \
                if (_present) {                                         \
                    PyErr_Format(PyExc_ValueError,                      \
                        "Cannot specify both adaptive_%s and "          \
                        "adaptive={'%s': ...}", key_name, key_name);    \
                    return -1;                                          \
                }                                                       \
            }                                                           \
        } while (0)

        CHECK_ADAPTIVE_CONFLICT(adaptive_target_records, "target_records");
        CHECK_ADAPTIVE_CONFLICT(adaptive_min_window, "min_window");
        CHECK_ADAPTIVE_CONFLICT(adaptive_max_window, "max_window");
        CHECK_ADAPTIVE_CONFLICT(adaptive_hysteresis_pct, "hysteresis_pct");
        CHECK_ADAPTIVE_CONFLICT(adaptive_window_quantum, "window_quantum");
        CHECK_ADAPTIVE_CONFLICT(adaptive_warmup_flushes, "warmup_flushes");
        CHECK_ADAPTIVE_CONFLICT(adaptive_stale_flushes, "stale_flushes");
        CHECK_ADAPTIVE_CONFLICT(adaptive_failure_backoff_threshold, "failure_backoff_threshold");
        CHECK_ADAPTIVE_CONFLICT(adaptive_failure_backoff_pct, "failure_backoff_pct");
        CHECK_ADAPTIVE_CONFLICT(adaptive_alpha, "alpha");
#undef CHECK_ADAPTIVE_CONFLICT

        /* Extract values from dict into the flat variables */
        if (dict_get_opt(adaptive_dict, "target_records", tl_py_opt_ssize, &adaptive_target_records) < 0 ||
            dict_get_opt(adaptive_dict, "min_window", tl_py_opt_ll, &adaptive_min_window) < 0 ||
            dict_get_opt(adaptive_dict, "max_window", tl_py_opt_ll, &adaptive_max_window) < 0 ||
            dict_get_opt(adaptive_dict, "hysteresis_pct", tl_py_opt_ssize, &adaptive_hysteresis_pct) < 0 ||
            dict_get_opt(adaptive_dict, "window_quantum", tl_py_opt_ll, &adaptive_window_quantum) < 0 ||
            dict_get_opt(adaptive_dict, "alpha", tl_py_opt_double, &adaptive_alpha) < 0 ||
            dict_get_opt(adaptive_dict, "warmup_flushes", tl_py_opt_ssize, &adaptive_warmup_flushes) < 0 ||
            dict_get_opt(adaptive_dict, "stale_flushes", tl_py_opt_ssize, &adaptive_stale_flushes) < 0 ||
            dict_get_opt(adaptive_dict, "failure_backoff_threshold", tl_py_opt_ssize,
                         &adaptive_failure_backoff_threshold) < 0 ||
            dict_get_opt(adaptive_dict, "failure_backoff_pct", tl_py_opt_ssize,
                         &adaptive_failure_backoff_pct) < 0) {
            return -1;
        }
    }

    /*
     * Parse compaction={...} dict kwarg.
     */
    if (compaction_dict != NULL && compaction_dict != Py_None) {
        if (!PyDict_Check(compaction_dict)) {
            PyErr_SetString(PyExc_TypeError,
                "compaction must be a dict or None");
            return -1;
        }

        static const char* const compaction_keys[] = {
            "target_bytes", "max_inputs", "max_windows",
        };
        compaction_dict = dict_known_copy(kwds, "compaction, as read", compaction_dict, "compaction",
                                          compaction_keys, 3);
        if (compaction_dict == NULL)
            return -1;

        /* Conflict detection */
#define CHECK_COMPACTION_CONFLICT(flat_var, key_name, flat_name)        \
        do {                                                              \
            if ((flat_var).set) {                                         \
                int _present = 0;                                         \
                if (tl_py_dict_has_key_string(                            \
                        compaction_dict, key_name, &_present) < 0) {      \
                    return -1;                                            \
                }                                                         \
                if (_present) {                                           \
                    PyErr_Format(PyExc_ValueError,                        \
                        "Cannot specify both %s and "                     \
                        "compaction={'%s': ...}", flat_name, key_name);   \
                    return -1;                                            \
                }                                                         \
            }                                                             \
        } while (0)

        CHECK_COMPACTION_CONFLICT(compaction_target_bytes,
            "target_bytes", "compaction_target_bytes");
        CHECK_COMPACTION_CONFLICT(max_compaction_inputs,
            "max_inputs", "max_compaction_inputs");
        CHECK_COMPACTION_CONFLICT(max_compaction_windows,
            "max_windows", "max_compaction_windows");
#undef CHECK_COMPACTION_CONFLICT

        /* Extract values */
        if (dict_get_opt(compaction_dict, "target_bytes", tl_py_opt_ssize, &compaction_target_bytes) < 0 ||
            dict_get_opt(compaction_dict, "max_inputs", tl_py_opt_ssize, &max_compaction_inputs) < 0 ||
            dict_get_opt(compaction_dict, "max_windows", tl_py_opt_ssize, &max_compaction_windows) < 0) {
            return -1;
        }
    }

    /* drain_batch_limit: 0 (unlimited) unless passed */
    uint32_t drain_limit = 0;
    if (apply_u32_kwarg(drain_batch_limit, "drain_batch_limit", &drain_limit) < 0) {
        return -1;
    }

    /* Build tl_config_t */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);

    /* Parse and apply time_unit */
    int time_unit_set;
    if (parse_time_unit(time_unit_str.v, &cfg.time_unit, &time_unit_set) < 0) {
        return -1;
    }

    /* Parse and apply maintenance mode */
    if (parse_maint_mode(maint_str.v, &cfg.maintenance_mode) < 0) {
        return -1;
    }

    /* Parse busy_policy (published with the engine below) */
    tl_py_busy_policy_t busy_policy;
    if (parse_busy_policy(busy_policy_str.v, &busy_policy) < 0) {
        return -1;
    }

    /* Apply numeric overrides with range/overflow validation, in the
     * pre-fold kwarg order. */
    if (apply_size_kwarg(memtable_max_bytes, "memtable_max_bytes",
                         &cfg.memtable_max_bytes) < 0 ||
        apply_size_kwarg(target_page_bytes, "target_page_bytes",
                         &cfg.target_page_bytes) < 0 ||
        apply_size_kwarg(sealed_max_runs, "sealed_max_runs",
                         &cfg.sealed_max_runs) < 0 ||
        apply_size_kwarg(ooo_budget_bytes, "ooo_budget_bytes",
                         &cfg.ooo_budget_bytes) < 0 ||
        apply_u32_kwarg(sealed_wait_ms, "sealed_wait_ms",
                        &cfg.sealed_wait_ms) < 0 ||
        apply_u32_kwarg(maintenance_wakeup_ms, "maintenance_wakeup_ms",
                        &cfg.maintenance_wakeup_ms) < 0 ||
        apply_size_kwarg(max_delta_segments, "max_delta_segments",
                         &cfg.max_delta_segments) < 0 ||
        apply_ts_kwarg(window_size, "window_size", &cfg.window_size) < 0) {
        return -1;
    }

    /* Straggler shape: window_origin spans the FULL int64 domain (may be
     * negative), unlike the [0, INT64_MAX] ts shape. */
    if (window_origin.set) {
        if (window_origin.v < (long long)TL_TS_MIN ||
            window_origin.v > (long long)TL_TS_MAX) {
            PyErr_SetString(PyExc_OverflowError,
                "window_origin out of int64 range");
            return -1;
        }
        cfg.window_origin = (tl_ts_t)window_origin.v;
    }

    if (delete_debt_threshold.set) {
        if (!isfinite(delete_debt_threshold.v)) {
            PyErr_SetString(PyExc_ValueError,
                "delete_debt_threshold must be finite");
            return -1;
        }
        if (delete_debt_threshold.v < 0.0 || delete_debt_threshold.v > 1.0) {
            PyErr_SetString(PyExc_ValueError,
                "delete_debt_threshold must be in [0.0, 1.0]");
            return -1;
        }
        cfg.delete_debt_threshold = delete_debt_threshold.v;
    }

    if (apply_size_kwarg(compaction_target_bytes, "compaction['target_bytes']",
                         &cfg.compaction_target_bytes) < 0 ||
        apply_u32_kwarg(max_compaction_inputs, "compaction['max_inputs']",
                        &cfg.max_compaction_inputs) < 0 ||
        apply_u32_kwarg(max_compaction_windows, "compaction['max_windows']",
                        &cfg.max_compaction_windows) < 0) {
        return -1;
    }

    /* Straggler shape: >= 0 only, into uint64 (no platform-overflow arm). */
    if (adaptive_target_records.set) {
        if (adaptive_target_records.v < 0) {
            PyErr_SetString(PyExc_ValueError,
                "adaptive['target_records'] must be >= 0");
            return -1;
        }
        cfg.adaptive.target_records = (uint64_t)adaptive_target_records.v;
    }

    if (apply_ts_kwarg(adaptive_min_window, "adaptive['min_window']",
                       &cfg.adaptive.min_window) < 0 ||
        apply_ts_kwarg(adaptive_max_window, "adaptive['max_window']",
                       &cfg.adaptive.max_window) < 0 ||
        apply_u32_kwarg(adaptive_hysteresis_pct, "adaptive['hysteresis_pct']",
                        &cfg.adaptive.hysteresis_pct) < 0 ||
        apply_ts_kwarg(adaptive_window_quantum, "adaptive['window_quantum']",
                       &cfg.adaptive.window_quantum) < 0) {
        return -1;
    }

    if (adaptive_alpha.set) {
        if (!isfinite(adaptive_alpha.v)) {
            PyErr_SetString(PyExc_ValueError,
                "adaptive['alpha'] must be finite");
            return -1;
        }
        if (adaptive_alpha.v < 0.0 || adaptive_alpha.v > 1.0) {
            PyErr_SetString(PyExc_ValueError,
                "adaptive['alpha'] must be in [0.0, 1.0]");
            return -1;
        }
        cfg.adaptive.alpha = adaptive_alpha.v;
    }

    if (apply_u32_kwarg(adaptive_warmup_flushes, "adaptive['warmup_flushes']",
                        &cfg.adaptive.warmup_flushes) < 0 ||
        apply_u32_kwarg(adaptive_stale_flushes, "adaptive['stale_flushes']",
                        &cfg.adaptive.stale_flushes) < 0 ||
        apply_u32_kwarg(adaptive_failure_backoff_threshold,
                        "adaptive['failure_backoff_threshold']",
                        &cfg.adaptive.failure_backoff_threshold) < 0 ||
        apply_u32_kwarg(adaptive_failure_backoff_pct,
                        "adaptive['failure_backoff_pct']",
                        &cfg.adaptive.failure_backoff_pct) < 0) {
        return -1;
    }

    if (TL_PY_FORKED(self)) {   /* an option's own code forked: the child refuses here too (F-030) */
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
        return -1;
    }
    /* The handle context only now, after all validation: drop callbacks
     * cannot fire before tl_open below. */
    tl_py_handle_ctx_t* hctx = tl_py_handle_ctx_new(drain_limit);
    if (hctx == NULL) {
        return -1;
    }
#ifdef TL_PY_MODULE_TEST_HOOKS
    /* Only when asked for at open: no other log's worker reads the environment. */
    cfg.on_drop_handle = getenv("TL_PY_TEST_DROP_HOLD_US") != NULL ? tl_py_test_on_drop
                                                                    : tl_py_on_drop_handle;
    cfg.allocator = tl_py_test_fault_allocator;   /* inert until Timelog._test_alloc_faults arms it (F-261) */
#else
    cfg.on_drop_handle = tl_py_on_drop_handle;
#endif
    cfg.on_drop_ctx = hctx;
    /* F-003: no write call waits inside the engine; tl_py_unlock_after_write
     * waits the configured time, detached, outside core_lock. */
    uint32_t bp_wait_ms = cfg.sealed_wait_ms;
    cfg.sealed_wait_ms = 0;

    /* tl_open() auto-starts maintenance in background mode. */
    tl_timelog_t* tl = NULL;
    tl_status_t st = tl_open(&cfg, &tl);
    if (st != TL_OK) {
        tl_py_handle_ctx_decref(hctx);
        if (st == TL_EINTERNAL && cfg.maintenance_mode == TL_MAINT_BACKGROUND) {
            tl_py_raise_no_worker(self);
        } else if (st == TL_EINVAL) {
            /* F-125: the rules of validate_config that the checks above leave
             * to the engine; keep the text in step with it. */
            TL_PY_RAISE_STATUS_FMT(self, TL_EINVAL,
                "Timelog(): invalid configuration: target_page_bytes, "
                "memtable_max_bytes and ooo_budget_bytes must be 0 or at least "
                "256, sealed_max_runs at most 65536, adaptive min_window "
                "<= max_window; with adaptive target_records > 0, "
                "hysteresis_pct <= 100");
        } else {
            TL_PY_RAISE_STATUS(self, st);
        }
        return -1;
    }
    tl_py_engine_ctx_t* ectx = tl_py_engine_ctx_new(tl);
    if (ectx == NULL) {
        tl_close(tl);
        TL_PY_PRESERVE_EXC_BEGIN;
        tl_py_handle_ctx_decref(hctx);
        TL_PY_PRESERVE_EXC_END;
        return -1;
    }

    /* Publish (F-005): one core_lock hold, so a method that takes core_lock
     * sees the closed log or the whole new engine; a lock-free reader that
     * sees closed == 0 sees the rest (release). The facade's min_ts floor goes
     * in the same hold (F-298): set after it, by _set_min_ts_floor(), a write
     * that landed between the two was checked against the old floor and
     * stored rows below the new one. A raw open passes none and leaves the
     * floor alone (resetting it would open a no-guard window). */
    TL_PY_LOCK(self);
    if (floor_given) {
        atomic_store_explicit(&self->min_ts_floor, floor_v, memory_order_release);
        atomic_store_explicit(&self->has_min_ts_floor, floor_has, memory_order_release);
    }
    atomic_store_explicit(&self->handle_ctx, hctx, memory_order_release);
    self->engine_ctx = ectx;
    atomic_store_explicit(&self->busy_policy, busy_policy, memory_order_relaxed);
    self->bp_wait_ms = bp_wait_ms;
    atomic_store_explicit(&self->maint_mode, cfg.maintenance_mode, memory_order_relaxed);
    atomic_store_explicit(&self->busy_events, 0, memory_order_relaxed);
    atomic_store_explicit(&self->time_unit, time_unit_set ? cfg.time_unit : TL_TIME_MS,
                          memory_order_release);
    atomic_store_explicit(&self->unit_hint, time_unit_set ? 0 : 1, memory_order_relaxed);
    atomic_store_explicit(&self->tl, tl, memory_order_release);
    atomic_fetch_add_explicit(&self->opens, 1, memory_order_release);   /* F-298 */
    atomic_store_explicit(&self->closed, 0, memory_order_release);
    TL_PY_UNLOCK(self);
    return 0;
}

/* core_lock and op_lock are per object, not per engine: allocated here, kept
 * by close() and reopen(), freed in tp_dealloc. Allocated by the first
 * __init__ instead, a close() racing it on an object leaked from __new__ could
 * read core_lock NULL to lock and set to unlock (CP3-A-5). */
static PyObject*
PyTimelog_new(PyTypeObject* type, PyObject* args, PyObject* kwds)
{
    PyTimelog* self = (PyTimelog*)PyType_GenericNew(type, args, kwds);
    if (self == NULL) {
        return NULL;
    }
    TL_PY_FORK_ARM();
    self->fork_gen = TL_PY_FORK_GEN();
    self->core_lock = PyThread_allocate_lock();
    self->op_lock = PyThread_allocate_lock();
    if (self->core_lock == NULL || self->op_lock == NULL) {
        Py_DECREF(self);   /* tp_dealloc frees the one that was allocated */
        return PyErr_NoMemory();
    }
    return (PyObject*)self;
}

static int
PyTimelog_init(PyTimelog* self, PyObject* args, PyObject* kwds)
{
    /* Before the flag below: a parent's thread inside __init__ or reopen() at the fork left it set. */
    if (TL_PY_FORKED(self)) {   /* no reopen() of a log a fork child inherited (F-030) */
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
        return -1;
    }
    /* One initializer at a time (F-005): argument conversion can run Python
     * (__index__, __float__) that re-enters __init__ / reopen(), and on a
     * free-threaded build two threads can reopen one closed log. A second
     * caller would build its own engine and overwrite the first one's. */
    uint8_t idle = 0;
    if (!atomic_compare_exchange_strong(&self->initializing, &idle, 1)) {
        TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "Timelog initialization already in progress");
        return -1;
    }
    PyObject* held = tl_py_hold_kwargs(kwds);
    int rc = held ? pytimelog_init_impl(self, args, kwds ? held : NULL) : -1;
    atomic_store_explicit(&self->initializing, 0, memory_order_release);
    if (held) {
        tl_py_release_held(held);
    }
    return rc;
}

/*===========================================================================
 * PyTimelog_close
 *===========================================================================*/

/**
 * Non-throwing close helper (close(), __exit__, tp_finalize, tp_clear).
 * Skips Python handle drain during interpreter finalization.
 * from_finalizer: open readers defer the engine close to the last of them
 * instead of refusing; detach: the engine close (a worker join) runs detached,
 * as a user call does (close(), __exit__), never a finalizer.
 */
static uint64_t
pytimelog_close_no_raise(PyTimelog* self, int from_finalizer, int detach)
{
    if (self == NULL) {
        return 0;
    }

    /* Idempotence guard (unlocked fast path). Gate only on the atomic
     * lifecycle fields; engine_ctx is a plain pointer written under
     * core_lock, so reading it unlocked here would be a data race. The
     * atomic closed/tl loads are sufficient — engine_ctx transitions to
     * NULL in lockstep with tl under core_lock, and the authoritative
     * re-check below runs under the lock. */
    if (atomic_load_explicit(&self->closed, memory_order_acquire) ||
        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {
        return 0;
    }
    int finalizing = TL_PY_IS_FINALIZING();
    int allow_threads = (!finalizing && detach);
    uint64_t pins = 0;
    int defer_engine_close = 0;
    tl_py_engine_ctx_t* engine_ctx = NULL;
    tl_py_handle_ctx_t* handle_ctx = NULL;

    /* Wait out another thread's long engine call: it runs on the engine
     * without core_lock (F-002). engine_ctx goes NULL in lockstep with tl. */
    if (tl_py_lock_writable(self, 0) < 0) {
        return 0;
    }
    handle_ctx = atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
    pins = handle_ctx != NULL ? tl_py_pins_count(handle_ctx) : 0;
    /*
     * Finalizer/GC paths must not destroy the core engine while active
     * snapshots exist. Sample pins while holding core_lock so an iterator
     * cannot acquire a snapshot between the sample and close detach.
     * Iterators/PageSpan owners hold engine_ctx refs and will close the
     * engine after releasing their snapshots. Explicit close() rejects pins
     * here while holding the same lock used by snapshot acquisition, so it
     * cannot accidentally detach the contexts after a stale unlocked sample.
     */
    if (!from_finalizer && pins != 0) {
        TL_PY_UNLOCK(self);
        return pins;
    }
    defer_engine_close = (pins != 0);
    atomic_store_explicit(&self->closed, 1, memory_order_release);
    atomic_store_explicit(&self->tl, NULL, memory_order_release);
    engine_ctx = self->engine_ctx;
    self->engine_ctx = NULL;
    /*
     * Detach handle_ctx UNDER core_lock as well. Mutation/maintenance paths
     * capture an owned reference under this same lock before doing post-commit
     * bookkeeping off the lock, so detaching here means a concurrent path
     * either captured a ref before us (keeping the context alive until it
     * decrefs) or sees the field already NULL and skips. Either way there is
     * no torn field read and no teardown racing in-flight bookkeeping.
     *
     * EXCEPT on the finalizer path with live pins (V-MEM-6): the readers
     * inherit the engine, but the payload references held by the context's
     * live table must stay reported to the cyclic GC, and tp_traverse of THIS
     * object is the only place that reports them. Detaching here made every
     * payload look externally referenced after the finalizer ran, so a
     * garbage cycle payload -> reader -> log was resurrected forever (log,
     * engine, worker thread and payloads leaked). Keep the canonical
     * reference; tp_clear or tp_dealloc drops it exactly once.
     */
    if (defer_engine_close) {
        handle_ctx = NULL;      /* not ours to release below */
    } else {
        atomic_store_explicit(&self->handle_ctx, NULL, memory_order_release);
    }
    TL_PY_UNLOCK(self);

    if (!defer_engine_close) {
        tl_py_engine_ctx_close(engine_ctx, allow_threads);
    }

    tl_py_engine_ctx_decref(engine_ctx);

    /* Degradation metrics read from our captured ref (field already NULL). */
    uint64_t alloc_failures = handle_ctx != NULL ?
        tl_py_alloc_failures(handle_ctx) : 0;

    /*
     * Drop the canonical handle_ctx reference. We deliberately do NOT drain
     * the retired stack or release the live table here: that teardown lives in
     * the refcount destructor (refcnt -> 0), which by construction runs only
     * once no other reference is outstanding. If a concurrent mutation or
     * maintenance path captured an owned ref (under core_lock, above), it keeps
     * the context alive until it finishes its bookkeeping and decrefs; whoever
     * drops the last reference triggers teardown with no concurrent access. In
     * the common single-threaded close, this decref IS the last reference, so
     * teardown happens synchronously here. PRESERVE_EXC because the destructor
     * may run Py_DECREF (object finalizers).
     */
    if (handle_ctx != NULL) {
        TL_PY_PRESERVE_EXC_BEGIN;
        tl_py_handle_ctx_decref(handle_ctx);
        TL_PY_PRESERVE_EXC_END;
    }

    if (!finalizing && alloc_failures > 0) {
        TL_PY_PRESERVE_EXC_BEGIN;
        if (PyErr_WarnFormat(PyExc_ResourceWarning, 1,
                             "Timelog close detected handle-tracking degradation "
                             "(alloc_failures=%llu)",
                             (unsigned long long)alloc_failures) < 0) {
            PyErr_Clear();
        }
        TL_PY_PRESERVE_EXC_END;
    }

    /*
     * Do NOT free core_lock here. close() runs while the PyTimelog is still
     * reachable from Python: a concurrent thread can pass the unlocked
     * preflight in a method, then this thread frees core_lock, then the
     * other thread's TL_PY_LOCK dereferences freed lock storage (UAF) — or
     * worse, TL_PY_LOCK becomes a silent no-op (core_lock==NULL) and the
     * method runs its locked section unsynchronized. core_lock is freed
     * only in tp_dealloc, when refcount has reached zero and no other thread
     * can reach the object. After close, methods still acquire the live
     * lock and bail on the atomic closed flag.
     */
    return 0;
}

static PyObject*
PyTimelog_close(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    if (TL_PY_FORKED(self)) {   /* a fork child: no lock, nothing freed, a log the parent closed too (F-030) */
        Py_RETURN_NONE;
    }
    if (atomic_load_explicit(&self->closed, memory_order_acquire) ||
        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {
        /* Closed, or never initialized. A finalizer-closed log may still own
         * its handle_ctx (V-MEM-6 fix); once its readers are gone close()
         * releases it. Under core_lock (F-174): methods take their reference
         * to the context under it, so they get the context or NULL, never
         * freed memory. A reopen that won the lock first leaves tl set; this
         * close() then came before it and does nothing. */
        tl_py_handle_ctx_t* left = NULL;
        TL_PY_LOCK(self);
        if (atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {
            atomic_store_explicit(&self->closed, 1, memory_order_release);
            left = atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
            if (left != NULL && tl_py_pins_count(left) == 0) {
                atomic_store_explicit(&self->handle_ctx, NULL, memory_order_release);
            } else {
                left = NULL;
            }
        }
        TL_PY_UNLOCK(self);
        tl_py_handle_ctx_decref(left);  /* NULL-safe; after unlocking */
        Py_RETURN_NONE;
    }

    /* Reject close with active pins to avoid inconsistent state. The helper
     * performs this check under core_lock so the handle context cannot be
     * detached between loading it and counting pins. */
    uint64_t pins = pytimelog_close_no_raise(self, 0, 1);
    if (pins != 0) {
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
            "Cannot close: %llu active reader(s) still pinned "
            "(iterators, PageSpans, or exported memoryviews); exhaust, "
            "del, or .close() them, then call close() again",
            (unsigned long long)pins);
    }

    Py_RETURN_NONE;
}

/*===========================================================================
 * PyTimelog_dealloc (tp_dealloc)
 *===========================================================================*/

/** tp_finalize (PEP 442): best-effort cleanup. */
static void
PyTimelog_finalize(PyObject* self_obj)
{
    PyTimelog* self = (PyTimelog*)self_obj;
    TL_PY_PRESERVE_EXC_BEGIN;
    pytimelog_close_no_raise(self, 1, 0);
    if (PyErr_Occurred()) {
        PyErr_WriteUnraisable(self_obj);
    }
    TL_PY_PRESERVE_EXC_END;
}

static void
PyTimelog_dealloc(PyTimelog* self)
{
    PyTypeObject* tp = Py_TYPE(self);

    /* Finalizer first, while the object is GC-tracked (re-track it when we
     * arrive from subtype_dealloc), untrack afterwards: a debug build of
     * CPython aborts when a finalizer runs on an untracked object (F-093). */
    if (!PyObject_GC_IsTracked((PyObject*)self)) {
        PyObject_GC_Track((PyObject*)self);
    }
    if (PyObject_CallFinalizerFromDealloc((PyObject*)self) < 0) {
        return;
    }
    PyObject_GC_UnTrack((PyObject*)self);

    PyObject_ClearWeakRefs((PyObject*)self);

    if (TL_PY_FORKED(self)) {   /* a fork child frees nothing of an inherited log: left to its exit (F-030) */
        tp->tp_free((PyObject*)self);
        Py_DECREF(tp);
        return;
    }
    if (self->core_lock) {
        PyThread_type_lock lk = self->core_lock;
        self->core_lock = NULL;
        PyThread_free_lock(lk);
    }
    if (self->op_lock) {
        PyThread_free_lock(self->op_lock);
        self->op_lock = NULL;
    }

    tl_py_timelog_drop_engine_ctx(self);
    tl_py_timelog_drop_handle_ctx(self);

    tp->tp_free((PyObject*)self);
    Py_DECREF(tp);
}

static int
PyTimelog_traverse(PyTimelog* self, visitproc visit, void* arg)
{
    Py_VISIT(Py_TYPE(self));

#ifdef Py_GIL_DISABLED
    /* No core_lock here (F-001): tp_traverse runs under stop-the-world, and
     * handle_ctx is only ever detached/freed by ATTACHED code, so a plain
     * atomic load is stable for the whole traversal AND across the collector's
     * passes (a try-lock is not, once core_lock is taken by detached threads).
     * No ctx refcount is needed for the same reason. */
    tl_py_handle_ctx_t* hctx =
        atomic_load_explicit(&self->handle_ctx, memory_order_acquire);
    if (hctx == NULL) {
        return 0;
    }
    return tl_py_handle_ctx_traverse(hctx, visit, arg);
#else
    /* MUST be the non-blocking acquire: tp_traverse parking on core_lock
     * during a stop-the-world collection is a deadlock (the holder may be a
     * frozen thread). NULL (contended or already closed) => under-report
     * this cycle, which only over-retains. */
    tl_py_handle_ctx_t* hctx = tl_py_try_acquire_owned_handle_ctx(self);
    if (hctx == NULL) {
        return 0;
    }

    int rc = tl_py_handle_ctx_traverse(hctx, visit, arg);
    tl_py_handle_ctx_decref(hctx);
    return rc;
#endif
}

static int
PyTimelog_clear(PyTimelog* self)
{
    /*
     * The finalizer's close, for a subclass whose __del__ replaced tp_finalize
     * (F-097): a garbage cycle through a payload without tp_clear (a tuple, a
     * bound method, the log itself) breaks only when the live table lets go,
     * and the engine must stop first. With live pins the engine close waits
     * for the readers, whose own context references keep the table alive.
     * tp_clear runs only on unreachable objects, so no method is in flight;
     * the worker join is the one tp_finalize already does in a collection.
     */
    if (TL_PY_FORKED(self)) {   /* a fork child: an inherited log's cycle stays, as its memory does (F-030) */
        return 0;
    }
    (void)pytimelog_close_no_raise(self, 1, 0);
    tl_py_timelog_drop_handle_ctx(self);
    return 0;
}

/*===========================================================================
 * PyTimelog_append
 *
 * CRITICAL: TL_EBUSY means record WAS inserted.
 * - Do NOT rollback INCREF on EBUSY
 * - Do NOT retry on EBUSY
 *===========================================================================*/

static PyObject*
PyTimelog_append(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs,
                 PyObject* kwnames)
{
    /* Folded facade append: 3 signatures (idea 3).
     *   append(obj)          -> auto-timestamp from the wall clock
     *   append(obj, ts=X)    -> explicit keyword timestamp
     *   append(ts, obj)      -> legacy 2-positional
     * Matches the (now-deleted) Python override, including: ts=None means
     * auto-timestamp; and the old exposed parameter names obj_or_ts /
     * obj_or_none remain accepted for compatibility. A non-None ts= kw with
     * the second positional/obj_or_none form raises TypeError (F-123: 1.4.0
     * ignored it); ts=None stays accepted there. */
    Py_ssize_t n = PyVectorcall_NARGS(nargs);
    Py_ssize_t nkw = (kwnames == NULL) ? 0 : PyTuple_GET_SIZE(kwnames);

    PyObject* obj_or_ts = NULL;     /* borrowed */
    PyObject* obj_or_none = NULL;   /* borrowed, NULL means sentinel */
    PyObject* ts_kw = NULL;         /* borrowed value of ts=, if present */

    if (n > 2) {
        PyErr_Format(PyExc_TypeError,
            "append() takes 1 or 2 positional arguments but %zd were given", n);
        return NULL;
    }
    if (n >= 1) {
        obj_or_ts = args[0];
    }
    if (n == 2) {
        obj_or_none = args[1];
    }

    for (Py_ssize_t i = 0; i < nkw; i++) {
        PyObject* name = PyTuple_GET_ITEM(kwnames, i);
        if (PyUnicode_CompareWithASCIIString(name, "ts") == 0) {
            if (ts_kw != NULL) {
                PyErr_SetString(PyExc_TypeError,
                    "append() got multiple values for keyword argument 'ts'");
                return NULL;
            }
            ts_kw = args[n + i];
        } else if (PyUnicode_CompareWithASCIIString(name, "obj_or_ts") == 0) {
            if (obj_or_ts != NULL) {
                PyErr_SetString(PyExc_TypeError,
                    "append() got multiple values for argument 'obj_or_ts'");
                return NULL;
            }
            obj_or_ts = args[n + i];
        } else if (PyUnicode_CompareWithASCIIString(name, "obj_or_none") == 0) {
            if (obj_or_none != NULL) {
                PyErr_SetString(PyExc_TypeError,
                    "append() got multiple values for argument 'obj_or_none'");
                return NULL;
            }
            obj_or_none = args[n + i];
        } else {
            PyErr_Format(PyExc_TypeError,
                "append() got an unexpected keyword argument '%S'", name);
            return NULL;
        }
    }

    long long ts_ll;
    PyObject* obj;
    int ts_given = 1;   /* not the append(obj) clock: the unit check reads it */
    if (obj_or_ts == NULL) {
        PyErr_SetString(PyExc_TypeError,
            "append() missing required argument 'obj_or_ts'");
        return NULL;
    }

    if (obj_or_none == NULL) {
        obj = obj_or_ts;
        if (ts_kw != NULL && ts_kw != Py_None) {   /* append(obj, ts=X) */
            if (tl_py_coerce_ts(ts_kw, &ts_ll) < 0) {
                return tl_py_not_own(self, 0);   /* its __index__ (F-265) */
            }
        } else {                                  /* append(obj) or append(obj, ts=None) */
            if (tl_py_now_ts(self, &ts_ll) < 0) {
                return NULL;
            }
            ts_given = 0;
        }
    } else {                                       /* append(ts, obj) */
        if (ts_kw != NULL && ts_kw != Py_None) {  /* F-123: a second timestamp */
            PyErr_SetString(PyExc_TypeError,
                "append() got multiple values for argument 'ts'");
            return NULL;
        }
        if (tl_py_coerce_ts(obj_or_ts, &ts_ll) < 0) {
            return tl_py_not_own(self, 0);
        }
        obj = obj_or_none;
    }

    /* min_ts floor guard (single source of truth).
     * Atomic acquire-load with flag-before-value ordering, paired with the
     * release stores in PyTimelog_init's publish (and _set_min_ts_floor, which
     * the facade no longer calls): the bound read is the one stored with the
     * flag or a later store, 0 when a reopen racing this append clears the
     * floor (py_timelog.h, F-467). A reopen after this read, by the unit
     * warning's hook or another thread, meets the check under core_lock
     * below (F-459). */
    if (atomic_load_explicit(&self->has_min_ts_floor, memory_order_acquire)) {
        long long floor = atomic_load_explicit(&self->min_ts_floor,
                                                memory_order_acquire);
        if (ts_ll < floor) {
            PyErr_Format(PyExc_ValueError,
                "timestamp %lld is below min_ts boundary (%lld)",
                ts_ll, floor);
            return NULL;
        }
    }

    /* int64 (defense-in-depth) and below TL_TS_MAX (D5) */
    if (tl_py_validate_record_ts(ts_ll) < 0) {
        return NULL;
    }

    /* Preserve the old facade ordering: Python argument binding/coercion and
     * the min_ts guard ran before super().append() observed closed state. */
    CHECK_CLOSED(self);

    if (ts_given && tl_py_unit_check(self, ts_ll, 1) < 0) {
        return tl_py_not_own(self, 0);   /* -W error or a warning hook: nothing stored */
    }

    /* INCREF object (engine-owned reference) */
    Py_INCREF(obj);

    /* Encode and append */
    tl_handle_t h = tl_py_handle_encode(obj);
    tl_ts_t ts = (tl_ts_t)ts_ll;
    tl_status_t st;
    /* Register obj BEFORE the engine call (F-092); hctx is an owned ref. */
    tl_py_handle_ctx_t* hctx = NULL;
    if (tl_py_prenote_and_lock(self, &obj, 1, &hctx) < 0) {
        Py_DECREF(obj);
        return NULL;
    }
    /* F-459: under core_lock, the floor published with the engine the row
     * goes into; one below it is refused, as above, with nothing stored. */
    long long floor_now = tl_py_floor_now(self);
    st = ts_ll < floor_now ? TL_EINVAL : tl_append(self->tl, ts, h);
    st = tl_py_unlock_after_write(self, st);

    if (st == TL_OK) {
        goto success;
    }

    if (st == TL_EBUSY) {
        /* Record IS in engine; do NOT rollback INCREF, un-register or retry. */
        if (tl_py_handle_write_ebusy(self,
                "Record inserted but backpressure occurred. "
                "Do not retry this write. "
                "Call flush() or wait for background maintenance to relieve.") < 0) {
            tl_py_handle_ctx_decref(hctx);
            return NULL;
        }
        goto success;
    }

    /* True failure, or a row below that floor - the engine holds nothing:
     * un-register, rollback INCREF, then raise, with no lock held */
    tl_py_live_unnote_n(hctx, &obj, 1);
    Py_DECREF(obj);
    tl_py_handle_ctx_decref(hctx);
    if (ts_ll < floor_now) {
        return PyErr_Format(PyExc_ValueError,
            "timestamp %lld is below min_ts boundary (%lld)", ts_ll, floor_now);
    }
    return TL_PY_RAISE_STATUS(self, st);

success:
    /* Opportunistic drain, then release our owned handle_ctx ref. */
    if (tl_py_write_drain(hctx) < 0) {
        tl_py_handle_ctx_decref(hctx);
        return NULL;   /* the record stands (F-336) */
    }
    tl_py_handle_ctx_decref(hctx);
    Py_RETURN_NONE;
}

/*===========================================================================
 * PyTimelog_extend
 *
 * CRITICAL: concrete caller-owned sequences are snapshotted before borrowed
 * item access. PySequence_Fast(list) would return the original list, which is
 * not safe under Py_GIL_DISABLED if another thread mutates it concurrently.
 *
 * CRITICAL: obj is borrowed from item/pair. INCREF obj BEFORE DECREF item/pair.
 *===========================================================================*/

/*
 * Finish one extend() batch commit after tl_append_batch returned and
 * core_lock was released. Consumes the owned hctx reference (always decrefs
 * it). Twin of tl_py_finish_tombstone_write below.
 *
 * On TL_OK / TL_EBUSY the records ARE in the log: every object is noted in
 * the live table BEFORE the busy policy runs, and EBUSY NEVER rolls back
 * INCREFs — the EBUSY-is-committed contract lives here, in one place. On any
 * other status the engine inserted nothing, so the batch's INCREFs are rolled
 * back and the status is raised (previously the chunk/tail paths returned
 * NULL without setting an exception -> SystemError).
 *
 * drain_now=1 drains the retired queue on success (the sequence path and the
 * streaming path's last chunk); full streaming chunks pass 0.
 *
 * Returns 0 on success, -1 with a Python exception set on failure. On -1 the
 * caller must NOT touch objs[0..n-1] again: they are either committed to the
 * engine (EBUSY policy raise, or with drain_now a Ctrl-C pending at the drain,
 * F-336) or already rolled back (true failure). st tells which: TL_OK and
 * TL_EBUSY committed.
 */
static int
tl_py_finish_batch_insert(PyTimelog* self, tl_py_handle_ctx_t* hctx,
                          PyObject** objs, size_t n, tl_status_t st,
                          int drain_now, int* deferred_busy)
{
    if (st == TL_OK || st == TL_EBUSY) {
        /* The payloads were registered before the engine call
         * (tl_py_prenote_and_lock); nothing to note here. */
        if (st == TL_EBUSY && deferred_busy != NULL && !PyErr_Occurred() &&
            atomic_load_explicit(&self->busy_policy, memory_order_relaxed) == TL_PY_BUSY_RAISE) {
            atomic_fetch_add_explicit(&self->busy_events, 1, memory_order_relaxed);
            *deferred_busy = 1;
        } else if (st == TL_EBUSY) {
            if (tl_py_handle_write_ebusy(self,
                    "Backpressure during batch insert. "
                    "All records were committed. "
                    "Do not retry this write. "
                    "Call flush() or wait for background maintenance to relieve.") < 0) {
                tl_py_handle_ctx_decref(hctx);
                return -1;
            }
        }

        if (drain_now && tl_py_write_drain(hctx) < 0) {
            tl_py_handle_ctx_decref(hctx);
            return -1;   /* F-336: a pending Ctrl-C; the records stand and the caller counts them */
        }
        tl_py_handle_ctx_decref(hctx);
        return 0;
    }

    /* True failure: un-register, rollback the batch's INCREFs and raise. */
    tl_py_live_unnote_n(hctx, objs, n);
    for (size_t i = 0; i < n; i++) {
        Py_DECREF(objs[i]);
    }
    tl_py_handle_ctx_decref(hctx);
    (void)TL_PY_RAISE_STATUS(self, st);
    return -1;
}

/*
 * Parse one extend() item into (ts, obj); *obj is a new reference. One
 * timestamp conversion per item, and its error propagates (F-099: 1.4.0
 * cleared it and converted again). floor is the min_ts floor the call read,
 * TL_TS_MIN for none. Returns 0, -1 with an exception set, or -2 with none
 * for a row below floor once a reopen changed the floor (F-298).
 */
static int
tl_py_parse_pair(PyTimelog* self, PyObject* item, long long floor, long long* ts, PyObject** obj)
{
    PyObject* pair = PyTuple_Check(item) ? Py_NewRef(item) : tl_py_sequence_tuple(item);   /* F-295 */
    if (pair == NULL) {
        return -1;
    }
    if (PyTuple_GET_SIZE(pair) != 2) {
        Py_DECREF(pair);
        PyErr_SetString(PyExc_ValueError, "extend() expects (ts, obj) pairs");
        return -1;
    }
    if (tl_py_coerce_ts(PyTuple_GET_ITEM(pair, 0), ts) < 0 ||
        tl_py_validate_record_ts(*ts) < 0) {
        Py_DECREF(pair);
        return -1;
    }
    /* F-327: the min_ts floor, as append() checks it; the facade's check alone left the raw extend() storing a row
     * below it (WP-13-RAW-FLOOR). One compare a row. Once a reopen changed the floor, such a row is the caller's
     * F-298 error, not a ValueError that names a floor the log no longer has (N1). */
    if (*ts < floor) {
        Py_DECREF(pair);
        if (tl_py_floor_now(self) != floor) {
            return -2;
        }
        PyErr_Format(PyExc_ValueError, "timestamp %lld is below min_ts boundary (%lld)", *ts, floor);
        return -1;
    }
    *obj = Py_NewRef(PyTuple_GET_ITEM(pair, 1));
    Py_DECREF(pair);
    return 0;
}

/* F-298: the min_ts floor as one number, TL_TS_MIN when there is none. */
static long long
tl_py_floor_now(PyTimelog* self)
{
    return atomic_load_explicit(&self->has_min_ts_floor, memory_order_acquire)
        ? atomic_load_explicit(&self->min_ts_floor, memory_order_acquire) : (long long)TL_TS_MIN;
}

/* F-298: under core_lock, at each commit of extend()'s stream. *opens is 0
 * until the call's first commit, which sets it to the log's count of opens.
 * Returns 1, and the chunk stores nothing, when the first commit finds another
 * floor than the one read at the stream's start, which the rows were checked
 * against, or a later commit another count: the log was closed and reopened
 * since, and the rows the call stored went with the closed log. */
static int
tl_py_reopened_locked(PyTimelog* self, uint64_t* opens, long long floor0)
{
    uint64_t now = atomic_load_explicit(&self->opens, memory_order_relaxed);
    if (*opens == 0) {
        *opens = now;
        return tl_py_floor_now(self) != floor0;
    }
    return now != *opens;
}

/* F-298: the error of an extend() that finds its log closed, or closed and
 * reopened, after its first commit. It takes no note: the log holds no row of
 * the call. Returns NULL with the error set. */
static PyObject*
tl_py_raise_closed_under_extend(PyTimelog* self, size_t committed)
{
    int reopened = !atomic_load_explicit(&self->closed, memory_order_acquire);
    return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
        "extend(): the log was %s during this call, which breaks the rule that close(), reopen() and "
        "configure() are serialized against every other use of the log: the %zu record(s) this call stored "
        "went with the closed log%s", reopened ? "closed and reopened" : "closed", committed,
        reopened ? ", and the reopened log holds none of this call's records" : "");
}

/* F-423: the facade's stake, a bytearray of TL_PY_STAKE_N uint64_t, where its extend() keeps what a reopen after the C
 * stream's checks makes false: the open the call's rows went to, the one a commit found closed, or, before the first
 * commit, the one the stream took its error in (F-445); the count of the rows stored; the count the error's note
 * gives, none after a reopen since the first commit, which an error that takes the error's place takes (_renote,
 * b4-verify N-1); and the address of the error when only the stream held it as it raised it, so its own note can come
 * off it in place (F-425, _settle). The open is zero otherwise, as after a reopen since the first commit: the error
 * stands, with no note (F-298); the rows and the address still go in. When the stream raises the lifecycle error
 * itself, it puts nothing. Code that reaches the facade's frame could resize it: one of another size takes nothing and
 * gives zero. */
#define TL_PY_STAKE_N 4

static void tl_py_stake_put(PyObject* stake, uint64_t opens, size_t committed, size_t note, uintptr_t mine)
{
    uint64_t v[TL_PY_STAKE_N] = {opens, (uint64_t)committed, (uint64_t)note, (uint64_t)mine};
    if (stake != NULL) {
        TL_PY_OBJ_LOCK(stake);
        if (PyByteArray_GET_SIZE(stake) == (Py_ssize_t)sizeof v) {
            memcpy(PyByteArray_AS_STRING(stake), v, sizeof v);
        }
        TL_PY_OBJ_UNLOCK();
    }
}

static int tl_py_stake_get(PyObject* stake, uint64_t v[TL_PY_STAKE_N])
{
    int ok = PyByteArray_CheckExact(stake);
    memset(v, 0, TL_PY_STAKE_N * sizeof(uint64_t));
    if (ok) {
        TL_PY_OBJ_LOCK(stake);
        if (PyByteArray_GET_SIZE(stake) == TL_PY_STAKE_N * (Py_ssize_t)sizeof(uint64_t)) {
            memcpy(v, PyByteArray_AS_STRING(stake), TL_PY_STAKE_N * sizeof(uint64_t));
        }
        TL_PY_OBJ_UNLOCK();
    }
    if (!ok) {
        PyErr_SetString(PyExc_TypeError, "the stake must be a bytearray");
    }
    return ok ? 0 : -1;
}

/* F-298, F-423, F-425: the error pending of an extend() whose log was closed and reopened after the error took its
 * note or stated its outcome: the note, "All records were committed" or "Timelog is closed" no longer holds. An
 * Exception gives way to the lifecycle rule's error, raised from it; CPython's shared MemoryError takes no cause
 * (F-264). A stop, such as KeyboardInterrupt or SystemExit, loses its note: an except Exception clause does not take
 * it. It loses it in place, and comes itself, when only this code holds it, or when mine says it is the error the C
 * stream raised and held alone (the facade's _settle, b4-verify N-4); else a copy that only this code holds comes with
 * no note, raised from it, as tl_py_renote has it, and its __cause__ keeps the note. Returns NULL, the error set. */
static PyObject* tl_py_settle(PyTimelog* self, size_t committed, int mine)
{
    if (!PyErr_ExceptionMatches(PyExc_Exception)) {
        if (!mine) {
            return tl_py_not_own(self, 0);
        }
        PyObject* exc = PyErr_GetRaisedException();
        tl_py_module_state_t* st = TlPy_StateFromObject((PyObject*)self);
        PyErr_Clear();   /* no module state: no busy error of ours to convert */
        PyErr_SetRaisedException(tl_py_renote(st, exc, NULL, TL_PY_MINE));
        return NULL;
    }
    PyObject* noted = PyErr_GetRaisedException();
    tl_py_raise_closed_under_extend(self, committed);
    PyObject* err = PyErr_GetRaisedException();
    if (!Py_IS_TYPE(err, (PyTypeObject*)PyExc_MemoryError)) {
        PyException_SetCause(err, Py_XNewRef(noted));
    }
    Py_XDECREF(noted);
    PyErr_SetRaisedException(err);
    return NULL;
}

/* extend()'s body; stake is the facade's (_extend), else NULL. */
static PyObject*
tl_py_extend(PyTimelog* self, PyObject* iterable, int mostly_ordered, PyObject* stake)
{
    /* Fast path for concrete sequences. Snapshot the outer list/tuple so later
     * borrowed item access is from our owned immutable tuple, not a mutable
     * caller list that another free-threaded thread can rewrite underneath us. */
    if (PyList_CheckExact(iterable) || PyTuple_CheckExact(iterable)) {
        long long floor0 = tl_py_floor_now(self);   /* F-298: one floor a call, as the stream's */
        int reopened = 0;   /* F-298: a row's code reopened the log */
        PyObject* seq = PySequence_Tuple(iterable);
        if (seq == NULL) {
            return NULL;
        }

        Py_ssize_t n = PyTuple_GET_SIZE(seq);
        if (n == 0) {
            Py_DECREF(seq);
            Py_RETURN_NONE;
        }

        if ((size_t)n > SIZE_MAX / sizeof(tl_record_t)) {
            Py_DECREF(seq);
            return PyErr_Format(PyExc_OverflowError, "batch size too large");
        }

        tl_record_t* records = (tl_record_t*)malloc((size_t)n * sizeof(tl_record_t));
        PyObject** objs = (PyObject**)malloc((size_t)n * sizeof(PyObject*));
        if (records == NULL || objs == NULL) {
            free(records);
            free(objs);
            Py_DECREF(seq);
            return PyErr_NoMemory();
        }
        memset(objs, 0, (size_t)n * sizeof(PyObject*));

        for (Py_ssize_t i = 0; i < n; i++) {
            long long ts_ll;
            PyObject* obj;
            /* item borrowed from our tuple; obj is a new reference */
            /* against the floor the call read: a reopen with another one meets the commit's check (F-298) */
            int prc = tl_py_parse_pair(self, PyTuple_GET_ITEM(seq, i), floor0, &ts_ll, &obj);
            if (prc < 0) {
                reopened = prc == -2;
                goto error_seq;
            }
            objs[i] = obj;
            records[i].ts = (tl_ts_t)ts_ll;
            records[i].handle = tl_py_handle_encode(obj);
            if (tl_py_unit_check(self, ts_ll, 1) < 0) {
                goto error_seq;   /* -W error: nothing stored */
            }
        }

        {
            uint32_t flags = mostly_ordered ? TL_APPEND_HINT_MOSTLY_IN_ORDER : 0;
            tl_status_t st;
            tl_py_handle_ctx_t* hctx = NULL;
            if (tl_py_prenote_and_lock(self, objs, (size_t)n, &hctx) < 0) {
                for (Py_ssize_t i = 0; i < n; i++) {
                    Py_DECREF(objs[i]);
                }
                free(records);
                free(objs);
                Py_DECREF(seq);
                return NULL;
            }
            uint64_t opens = 0;
            reopened = tl_py_reopened_locked(self, &opens, floor0);   /* F-298: a row's code reopened the log */
            st = reopened ? TL_ESTATE : tl_append_batch(self->tl, records, (size_t)n, flags);
            st = tl_py_unlock_after_write(self, st);

            /* Committed-or-rolled-back either way: objs must not be touched
             * again, so free the arrays and return directly (no error_seq). */
            int rc = tl_py_finish_batch_insert(self, hctx, objs, (size_t)n,
                                               st, /*drain_now=*/1, NULL);
            free(records);
            free(objs);
            Py_DECREF(seq);
            if (reopened) {   /* F-298: its own error, in place of the rolled-back batch's */
                PyErr_Clear();
                return tl_py_raise_closed_under_extend(self, 0);
            }
            if (rc < 0 && st != TL_OK && st != TL_EBUSY) {
                return NULL;   /* rolled back: nothing stored */
            }
            /* F-428: as the stream's end, a payload's __del__ in the drain or the tuple's release closed the log; also
             * after a busy error or a Ctrl-C at the drain, whose rows are stored (b4-verify N-6) */
            if (atomic_load_explicit(&self->closed, memory_order_acquire) ||
                atomic_load_explicit(&self->opens, memory_order_acquire) != opens) {
                return rc < 0 ? tl_py_settle(self, (size_t)n, 0) : tl_py_raise_closed_under_extend(self, (size_t)n);
            }
            if (rc < 0) {
                return NULL;
            }
            Py_RETURN_NONE;
        }

error_seq:
        for (Py_ssize_t i = 0; i < n; i++) {
            if (objs[i] != NULL) {
                Py_DECREF(objs[i]);
            }
        }
        free(records);
        free(objs);
        Py_DECREF(seq);
        if (reopened) {   /* F-298: no error is set; the call's own */
            return tl_py_raise_closed_under_extend(self, 0);
        }
        return tl_py_not_own(self, 0);   /* a row's __iter__ or __index__, a warning hook */
    }

    /* Streaming path for non-sequence iterables (generator-friendly). */
    PyObject* it = PyObject_GetIter(iterable);
    if (it == NULL) {
        return tl_py_not_own(self, 0);
    }

    const size_t chunk_cap = 1024;
    tl_record_t* records = (tl_record_t*)malloc(chunk_cap * sizeof(tl_record_t));
    PyObject** objs = (PyObject**)malloc(chunk_cap * sizeof(PyObject*));
    if (records == NULL || objs == NULL) {
        free(records);
        free(objs);
        Py_DECREF(it);
        return PyErr_NoMemory();
    }

    size_t n = 0;
    size_t committed = 0;   /* records of committed chunks, for the error note */
    int busy_seen = 0;
    uint32_t flags = mostly_ordered ? TL_APPEND_HINT_MOSTLY_IN_ORDER : 0;
    uint64_t opens = 0;     /* F-298: the open the first commit went to; 0 before it */
    int reopened = 0;       /* F-298: a commit found the log reopened and stored nothing */
    uint64_t shut = 0;      /* F-424, F-434: the open a commit found closed, read under core_lock */
    uint64_t taken = 0;     /* F-445: the open the stream took its error in, read before the release runs code */
    uint64_t cur0 = 0;      /* F-452: the log's open as error_stream starts, before the release runs code */
    PyObject* held = NULL;  /* F-453: the row the parse refused, released with the rest */
    /* F-298: the facade's check reads it at the first row too. The rows are checked against it: a reopen with
     * another floor meets the next commit's check, which names the rule, not a row's ValueError. */
    long long floor0 = tl_py_floor_now(self);

    for (;;) {
        PyObject* item = PyIter_Next(it); /* new ref or NULL */
        if (item == NULL) {
            /* F-267: also a Ctrl-C that came at the input's end, which can
             * free it whole (the facade's checked list) */
            if (PyErr_Occurred() || PyErr_CheckSignals() < 0) {
                goto error_stream;
            }
            break; /* end of iterator */
        }

        long long ts_ll;
        PyObject* obj;
        int prc = tl_py_parse_pair(self, item, floor0, &ts_ll, &obj);  /* obj: new reference */
        if (prc < 0) {
            held = item;   /* F-453: its release runs its objects' code, so it waits for error_stream's read */
            reopened = prc == -2;   /* F-298: then error_stream raises its own error */
            goto error_stream;
        }
        Py_DECREF(item);

        objs[n] = obj;
        records[n].ts = (tl_ts_t)ts_ll;
        records[n].handle = tl_py_handle_encode(obj);
        n++;
        if (tl_py_unit_check(self, ts_ll, 2) < 0) {   /* 2: past the facade's extend */
            goto error_stream;   /* -W error: this chunk stores nothing */
        }

        if (n == chunk_cap) {
            tl_status_t st;
            tl_py_handle_ctx_t* hctx = NULL;
            if (tl_py_prenote_and_lock_at(self, objs, n, &hctx, &shut) < 0) {
                goto error_lock;
            }
            reopened = tl_py_reopened_locked(self, &opens, floor0);   /* F-298: then this chunk stores nothing */
#ifdef TL_PY_MODULE_TEST_HOOKS
            /* Test seam (F-136): TL_PY_TEST_BATCH_FAIL_CHUNK=c answers TL_ENOMEM for the c-th chunk of the stream, with
             * nothing of it stored, as an engine out of memory does. */
            const char* fail = getenv("TL_PY_TEST_BATCH_FAIL_CHUNK");
            st = reopened ? TL_ESTATE
                 : fail != NULL && strtoull(fail, NULL, 10) == committed / chunk_cap + 1
                     ? TL_ENOMEM : tl_append_batch(self->tl, records, n, flags);
#else
            st = reopened ? TL_ESTATE : tl_append_batch(self->tl, records, n, flags);
#endif
            st = tl_py_unlock_after_write(self, st);

            if (tl_py_finish_batch_insert(self, hctx, objs, n, st,
                                          /*drain_now=*/0, &busy_seen) < 0) {
                /* This chunk is committed (EBUSY raise) or already rolled
                 * back (true failure); either way error_stream must not
                 * DECREF it again. */
                committed += (st == TL_OK || st == TL_EBUSY) ? n : 0;
                n = 0;
                goto error_stream;
            }
            committed += n;
            n = 0;
            /* F-267: a C input (the facade's checked rows) runs no bytecode, so
             * a Ctrl-C waited for the whole input. It stops at each chunk now,
             * and the note counts what is stored. A generator takes one in its
             * own bytecode at its next row, and is not left suspended. */
            if (!PyGen_Check(it) && PyErr_CheckSignals() < 0) {
                goto error_stream;
            }
            continue;
        }
    }

    /* Flush remaining chunk. It drains through its own handle context, so an
     * extend() of up to one chunk takes core_lock once (F-173). */
    if (n > 0) {
        tl_status_t st;
        tl_py_handle_ctx_t* hctx = NULL;
        if (tl_py_prenote_and_lock_at(self, objs, n, &hctx, &shut) < 0) {
            goto error_lock;
        }
        reopened = tl_py_reopened_locked(self, &opens, floor0);   /* F-298 */
        st = reopened ? TL_ESTATE : tl_append_batch(self->tl, records, n, flags);
        st = tl_py_unlock_after_write(self, st);

        if (tl_py_finish_batch_insert(self, hctx, objs, n, st,
                                      /*drain_now=*/1, &busy_seen) < 0) {
            committed += (st == TL_OK || st == TL_EBUSY) ? n : 0;
            n = 0;  /* committed or rolled back — see chunk path above */
            goto error_stream;
        }
        committed += n;
    } else if (tl_py_drain_owned(self) < 0) {   /* empty, or ended on a chunk boundary */
        goto error_stream;   /* F-336: a pending Ctrl-C; the rows stand, counted in the note */
    }

    free(records);
    free(objs);
    Py_DECREF(it);
    /* F-298: after the last commit the input's end, a payload's __del__ in the
     * drain, the input's release or another thread closed the log: the rows
     * went with it. */
    if (opens != 0 && (atomic_load_explicit(&self->closed, memory_order_acquire) ||
                       atomic_load_explicit(&self->opens, memory_order_acquire) != opens)) {
        return tl_py_raise_closed_under_extend(self, committed);
    }
    /* Every record of the stream is committed now, so the message is true, until a reopen: the facade checks (F-423). */
    if (busy_seen) {
        tl_py_stake_put(stake, opens, committed, committed, 0);
    }
    if (busy_seen && tl_py_raise_busy(self,
            "Backpressure during batch insert. "
            "All records were committed. "
            "Do not retry this write. "
            "Call flush() or wait for background maintenance to relieve.") < 0) {
        return NULL;
    }
    Py_RETURN_NONE;

error_lock:   /* F-424, F-434: a commit found the log closed; shut is that open, read under core_lock */
#ifdef TL_PY_MODULE_TEST_HOOKS
    /* Test seam (F-434): TL_PY_TEST_SHUT_HOLD_US holds the stream here that long, detached, as if preempted right after
     * its commit found the log closed, so another thread's reopen lands before the checks below. */
    Py_BEGIN_ALLOW_THREADS
    tl_py_test_hold_env("TL_PY_TEST_SHUT_HOLD_US");
    Py_END_ALLOW_THREADS
#endif
error_stream:
    /* F-450: with no row stored, opens is set only by a first commit that stored nothing: one the engine refused,
     * whose open was read under core_lock before its rollback released the chunk and so ran the payloads' code (the
     * error was taken in that open), or one that found another floor, which returns below before taken is used. */
    cur0 = atomic_load_explicit(&self->opens, memory_order_acquire);
    taken = opens != 0 ? opens : cur0;
    Py_XDECREF(held);   /* before the rows it had not stored, as the parse released it before F-453 */
    for (size_t i = 0; i < n; i++) {
        Py_DECREF(objs[i]);
    }
    free(records);
    free(objs);
    Py_DECREF(it);
    if (reopened) {   /* F-298: its own error, in place of the rolled-back chunk's */
        PyErr_Clear();
        return tl_py_raise_closed_under_extend(self, committed);
    }
    /* The stream raises its own TimelogBusyError only at the end, never here:
     * one here came from the input or a signal handler (F-265, F-266). After a
     * commit the error carries its note (F-007), unless the log was reopened
     * since the first commit: the rows went with the closed log, and the open
     * log holds none of them (F-298). */
    size_t note = committed;
    if (opens != 0 && atomic_load_explicit(&self->opens, memory_order_acquire) != opens) {
        note = 0;
    }
    (void)tl_py_not_own(self, note);
    /* The open whose reopen makes the error false: the one a commit found closed (F-424); before the first commit, the
     * one the stream took the error in (F-445); after it, the first commit's, when the log was still in that open as
     * this label started (F-452), else none: a reopen before the stream took the error leaves it, with no note. The
     * release above runs the payloads' code, and the note goes on a copy of an error other code holds, which runs its
     * class's code (Codex 110.4): either can close and reopen the log, and the call's own error then comes. A reopen
     * after this is the facade's to check, after its input's close (F-423). */
    uint64_t at = shut != 0 ? shut : committed == 0 ? taken : cur0 == opens ? opens : 0;
    if (at != 0 && atomic_load_explicit(&self->opens, memory_order_acquire) != at) {
        return tl_py_settle(self, committed, 0);
    }
    /* F-425: an error only the stream holds is its own, noted in place or its own copy: the facade's check can take
     * the note off it in place, by its address. */
    PyObject* exc = PyErr_GetRaisedException();
    uintptr_t mine = exc != NULL && tl_py_unshared(exc) ? (uintptr_t)exc : 0;
    PyErr_SetRaisedException(exc);
    tl_py_stake_put(stake, at, committed, note, mine);
    return NULL;
}

static PyObject*
PyTimelog_extend(PyTimelog* self, PyObject* args, PyObject* kwds)
{
    CHECK_CLOSED(self);

    PyObject* iterable = NULL;
    int mostly_ordered = 0;
    static char* kwlist[] = {"", "mostly_ordered", NULL};

    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|$p:extend", kwlist,
                                     &iterable, &mostly_ordered)) {
        return tl_py_not_own(self, 0);   /* mostly_ordered's __bool__ */
    }
    return tl_py_extend(self, iterable, mostly_ordered, NULL);
}

/* _extend(iterable, mostly_ordered, stake): the facade's extend(), which hands a bytearray(8 * TL_PY_STAKE_N) for the
 * stake (tl_py_stake_put) and compares it after it closes its input (_settle), the last check of the lifecycle rule
 * (F-423). */
static PyObject*
PyTimelog__extend(PyTimelog* self, PyObject* const* args, Py_ssize_t nargs)
{
    uint64_t v[TL_PY_STAKE_N];
    if (nargs != 3) {
        PyErr_Format(PyExc_TypeError, "_extend() takes exactly 3 arguments (%zd given)", nargs);
        return NULL;
    }
    if (tl_py_stake_get(args[2], v) < 0) {
        return NULL;
    }
    /* F-424: code the facade ran first, such as a sized input's __iter__ in its check, the objects' __len__ or
     * mostly_ordered's __bool__, closed the log. "Timelog is closed" leaves the stake as a commit that finds the log
     * closed does: the open it found closed, no rows, so the facade's check sees a reopen as it takes the error. */
    if (atomic_load_explicit(&self->closed, memory_order_acquire) ||
        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL) {
        uint64_t shut = 0;
        if (tl_py_lock_writable_at(self, 1, &shut) < 0) {
            tl_py_stake_put(args[2], shut, 0, 0, 0);
            return NULL;
        }
        TL_PY_UNLOCK(self);   /* reopened meanwhile: the stream checks the rule as it commits */
    }
    int mostly_ordered = PyObject_IsTrue(args[1]);
    if (mostly_ordered < 0) {
        return NULL;
    }
    return tl_py_extend(self, args[0], mostly_ordered, args[2]);
}

/*===========================================================================
 * PyTimelog_bulk_append
 *
 * Typed-buffer bulk append fast path:
 *   bulk_append(timestamps, objects, *, mostly_ordered=<instance default>)
 *
 * timestamps: contiguous 1-D buffer of NATIVE-endian int64 ('q'/'l',
 * itemsize 8). objects: concrete ordered sequence (list/tuple) of equal
 * length; str/bytes/iterators are rejected. Single all-or-nothing
 * tl_append_batch. TL_EBUSY => all records committed; never rolled back.
 *
 * Free-threaded safety: `objects` is snapshotted with PySequence_Tuple()
 * before any borrowed-item access, so concurrent mutation of a caller-owned
 * list cannot tear reads. For exact lists the copy is a single
 * critical-section snapshot (PyList_AsTuple under the list's per-object
 * lock on free-threaded builds); for other sequences PySequence_Tuple
 * falls back to itemwise iteration, which is memory-safe via owned
 * references but not an atomic point-in-time copy, through a list on
 * free-threaded builds (tl_py_sequence_tuple, F-295). All later item reads
 * go through our owned tuple.
 *===========================================================================*/

#if !defined(PY_BIG_ENDIAN) || !defined(PY_LITTLE_ENDIAN)
#  error "pyport.h byte-order macros are required (CPython >= 3.12)"
#endif

static int
tl_py_buffer_fmt_is_native_i64(const char* fmt)
{
    if (fmt == NULL) {
        return 0;
    }
    const char* p = fmt;
    if (*p == '@' || *p == '=') {
        p++;                          /* native order, explicitly */
    } else if (*p == '<' || *p == '>' || *p == '!') {
#if PY_BIG_ENDIAN
        if (*p == '<') {
            return -1;                /* little-endian buffer on BE host */
        }
#else
        if (*p == '>' || *p == '!') {
            return -1;                /* big-endian buffer on LE host */
        }
#endif
        p++;
    }
    if ((p[0] == 'q' || p[0] == 'l') && p[1] == '\0') {
        return 1;
    }
    return 0;
}

static PyObject*
bulk_append_impl(PyTimelog* self, PyObject* args, PyObject* kwds, int* stored)
{
    CHECK_CLOSED(self);

    /* Not hot: one call per multi-thousand-record batch, so the platform
     * parser replaces the former hand-rolled FASTCALL+kwnames loop. */
    PyObject* ts_obj = NULL;             /* borrowed */
    PyObject* objects = NULL;            /* borrowed */
    PyObject* mostly_ordered_obj = NULL; /* borrowed; NULL = not given */
    static char* kwlist[] = {"timestamps", "objects", "mostly_ordered", NULL};

    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OO|$O:bulk_append", kwlist,
                                     &ts_obj, &objects,
                                     &mostly_ordered_obj)) {
        return NULL;
    }

    /* Objects policy: a parallel array needs a stable order and per-item
     * payloads. Reject text/bytes (would insert characters) and anything
     * that is not a real sequence (sets, dicts, generators, iterators). */
    if (PyUnicode_Check(objects) || PyBytes_Check(objects) ||
        PyByteArray_Check(objects)) {
        PyErr_SetString(PyExc_TypeError,
            "bulk_append() objects must be a sequence of payload objects, "
            "not str/bytes");
        return NULL;
    }
    if (!PySequence_Check(objects)) {
        PyErr_SetString(PyExc_TypeError,
            "bulk_append() objects must be a concrete sequence "
            "(use extend() for streaming/iterator input)");
        return NULL;
    }

    /* Immutable snapshot (owned): FT-safe borrowed access from here on. */
    PyObject* seq = tl_py_sequence_tuple(objects);   /* F-295 */
    if (seq == NULL) {
        return NULL;
    }

    Py_buffer ts_view;
    if (PyObject_GetBuffer(ts_obj, &ts_view,
                           PyBUF_FORMAT | PyBUF_C_CONTIGUOUS) < 0) {
        /* numpy datetime64 — the most likely real pandas-user input — has
         * a buffer interface that refuses dtype 'M' with a raw numpy
         * message. Replace it with the conversion recipe. */
        if (PyObject_CheckBuffer(ts_obj) &&
            PyErr_ExceptionMatches(PyExc_ValueError)) {
            PyObject* exc = PyErr_GetRaisedException();
            PyObject* str = exc ? PyObject_Str(exc) : NULL;
            const char* msg = str ? PyUnicode_AsUTF8(str) : NULL;
            if (msg != NULL && (strstr(msg, "dtype 'M'") != NULL ||
                                strstr(msg, "dtype 'm'") != NULL)) {
                Py_XDECREF(str);
                Py_XDECREF(exc);
                Py_DECREF(seq);
                PyErr_SetString(PyExc_ValueError,
                    "bulk_append() timestamps must be int64; for a numpy "
                    "datetime64/timedelta64 array use arr.view('int64') "
                    "(or astype('int64')) with a matching time_unit");
                return NULL;
            }
            Py_XDECREF(str);
            if (exc != NULL) {
                PyErr_SetRaisedException(exc);
            }
        }
        /* The most likely user mistake is passing a plain list/tuple of
         * ints; CPython's generic "a bytes-like object is required" gives
         * no remedy, so replace it with an actionable message — but ONLY
         * for objects with no buffer protocol at all. Real buffer producers
         * (e.g. a strided numpy view) raise accurate errors of their own. */
        if (!PyObject_CheckBuffer(ts_obj)) {
            PyErr_Format(PyExc_TypeError,
                "bulk_append() timestamps must be an int64 buffer "
                "(e.g. numpy int64 array or array.array('q')), not %.80s; "
                "build one with array.array('q', ts) or "
                "np.asarray(ts, dtype=np.int64), or use extend()",
                Py_TYPE(ts_obj)->tp_name);
        }
        Py_DECREF(seq);
        return NULL;
    }
    if (ts_view.ndim != 1) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError,
            "bulk_append() timestamps must be a 1-D buffer");
        return NULL;
    }
    /* Reading through an int64_t* requires natural alignment; a sliced
     * byte-buffer cast (e.g. memoryview(bytearray(...))[1:9].cast("q")) can
     * be 8-byte-itemsize yet misaligned, which is C undefined behavior on
     * load. Real producers (numpy, array.array) are always aligned. */
    if (ts_view.len > 0 &&
        ((uintptr_t)ts_view.buf % _Alignof(int64_t)) != 0) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError,
            "bulk_append() timestamps buffer must be 8-byte aligned");
        return NULL;
    }
    if (ts_view.itemsize != (Py_ssize_t)sizeof(int64_t)) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError,
            "bulk_append() timestamps must have 8-byte items (int64)");
        return NULL;
    }
    switch (tl_py_buffer_fmt_is_native_i64(ts_view.format)) {
    case 1:
        break;
    case -1:
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError,
            "bulk_append() timestamps must be native byte order "
            "(byteswap the array first)");
        return NULL;
    default:
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError,
            "bulk_append() timestamps must be int64 "
            "(buffer format 'q' or 'l')");
        return NULL;
    }

    Py_ssize_t bn = ts_view.shape[0];
    if (PyTuple_GET_SIZE(seq) != bn) {
        PyErr_Format(PyExc_ValueError,
            "bulk_append() length mismatch: %zd timestamps, %zd objects",
            bn, PyTuple_GET_SIZE(seq));
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        return NULL;
    }
    if (bn == 0) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        Py_RETURN_NONE;
    }
    if ((size_t)bn > SIZE_MAX / sizeof(tl_record_t)) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        return PyErr_Format(PyExc_OverflowError, "batch size too large");
    }

    /* F-333: copy the timestamps and give the buffer back before any code of
     * the caller's runs (mostly_ordered's __bool__, the facade's default, a
     * warning hook): code that moves the exporter's memory there, as
     * ctypes.resize() or numpy's resize(refcheck=False) do, made the checks
     * below read freed memory. They read the copy. */
    tl_record_t* records =
        (tl_record_t*)PyMem_Malloc((size_t)bn * sizeof(tl_record_t));
    if (records == NULL) {
        PyBuffer_Release(&ts_view);
        Py_DECREF(seq);
        return PyErr_NoMemory();
    }
    for (Py_ssize_t i = 0; i < bn; i++) {
        records[i].ts = (tl_ts_t)((const int64_t*)ts_view.buf)[i];
    }
    PyBuffer_Release(&ts_view);

    /* Resolve mostly_ordered: explicit argument wins (None = use default);
     * omitted/None -> the facade's _mostly_ordered_default (extend parity);
     * attribute absent (raw _CTimelog) -> false. */
    int mostly_ordered = 0;
    if (mostly_ordered_obj != NULL && mostly_ordered_obj != Py_None) {
        mostly_ordered = PyObject_IsTrue(mostly_ordered_obj);
        if (mostly_ordered < 0) {
            PyMem_Free(records);
            Py_DECREF(seq);
            return NULL;
        }
    } else {
        PyObject* dflt = PyObject_GetAttrString((PyObject*)self,
                                                "_mostly_ordered_default");
        if (dflt == NULL) {
            /* Only a missing attribute (raw _CTimelog) is expected; anything
             * else (MemoryError, a raising facade property) must propagate,
             * not be silently swallowed. */
            if (!PyErr_ExceptionMatches(PyExc_AttributeError)) {
                PyMem_Free(records);
                Py_DECREF(seq);
                return NULL;
            }
            PyErr_Clear();
        } else {
            mostly_ordered = PyObject_IsTrue(dflt);
            Py_DECREF(dflt);
            if (mostly_ordered < 0) {
                PyMem_Free(records);
                Py_DECREF(seq);
                return NULL;
            }
        }
    }

    /* min_ts floor, TL_TS_MIN for none: read with the same acquire pairing
     * as append(), before the rows and again after a row's unit check,
     * whose warning's hook may reopen the log. A reopen since a row was
     * checked meets the check of the batch's smallest timestamp under
     * core_lock (F-459). */
    long long floor_v = tl_py_floor_now(self);
    long long min_v = TL_TS_MAX;

    int armed = atomic_load_explicit(&self->unit_hint, memory_order_relaxed);
    for (Py_ssize_t i = 0; i < bn; i++) {
        long long ts_ll = (long long)records[i].ts;
        if (tl_py_validate_record_ts(ts_ll) < 0 ||
            ts_ll < floor_v ||
            (armed && ts_ll > TL_PY_UNIT_BOUND && tl_py_unit_check(self, ts_ll, 1) < 0)) {
            if (!PyErr_Occurred()) {   /* below the floor: name the first row below it */
                Py_ssize_t k = 0;      /* (row i, or an earlier one if a hook raised the floor) */
                while ((long long)records[k].ts >= floor_v) {
                    k++;
                }
                PyErr_Format(PyExc_ValueError,
                    "bulk_append() timestamp %lld at index %zd is below "
                    "min_ts %lld", (long long)records[k].ts, k, floor_v);
            }
            for (Py_ssize_t j = 0; j < i; j++) {
                Py_DECREF(PyTuple_GET_ITEM(seq, j));
            }
            PyMem_Free(records);
            Py_DECREF(seq);
            return NULL;
        }
        if (armed && ts_ll > TL_PY_UNIT_BOUND) {
            floor_v = tl_py_floor_now(self);   /* F-459: after the warning's code */
        }
        min_v = ts_ll < min_v ? ts_ll : min_v;
        PyObject* obj = PyTuple_GET_ITEM(seq, i); /* borrowed from OUR tuple */
        Py_INCREF(obj);                           /* ownership -> the log */
        records[i].handle = tl_py_handle_encode(obj);
    }

    {
        uint32_t flags = mostly_ordered ? TL_APPEND_HINT_MOSTLY_IN_ORDER : 0;
        tl_status_t st;
        /* seq is OUR tuple: its item array is stable for the whole call. */
        PyObject* const* items = ((PyTupleObject*)seq)->ob_item;
        tl_py_handle_ctx_t* hctx = NULL;
        if (tl_py_prenote_and_lock(self, items, (size_t)bn, &hctx) < 0) {
            for (Py_ssize_t i = 0; i < bn; i++) {
                Py_DECREF(PyTuple_GET_ITEM(seq, i));
            }
            PyMem_Free(records);
            Py_DECREF(seq);
            return NULL;
        }
        /* F-459: under core_lock, the floor published with the engine the
         * batch goes into; a row below it refuses the batch, as above. */
        long long floor_now = tl_py_floor_now(self);
        int refused = min_v < floor_now;
        st = refused ? TL_EINVAL : tl_append_batch(self->tl, records, (size_t)bn, flags);
        *stored = !refused;
        st = tl_py_unlock_after_write(self, st);

        if (st == TL_OK || st == TL_EBUSY) {
            PyMem_Free(records);
            if (st == TL_EBUSY) {
                if (tl_py_handle_write_ebusy(self,
                        "Backpressure during bulk insert. "
                        "All records were committed. "
                        "Do not retry this write. "
                        "Call flush() or wait for background maintenance "
                        "to relieve.") < 0) {
                    tl_py_handle_ctx_decref(hctx);
                    Py_DECREF(seq);
                    return NULL;
                }
            }
            int drained = tl_py_write_drain(hctx);   /* F-336: -1, the batch stands */
            tl_py_handle_ctx_decref(hctx);
            Py_DECREF(seq);
            if (drained < 0) {
                return NULL;
            }
            Py_RETURN_NONE;
        }

        /* True failure (ENOMEM/EOVERFLOW/...), or a row below that floor:
         * engine inserted nothing. Raise with no lock held. */
        tl_py_live_unnote_n(hctx, items, (size_t)bn);
        for (Py_ssize_t i = 0; i < bn; i++) {
            Py_DECREF(PyTuple_GET_ITEM(seq, i));
        }
        tl_py_handle_ctx_decref(hctx);
        if (refused) {   /* the check above's error, for the first row below */
            Py_ssize_t i = 0;
            while ((long long)records[i].ts >= floor_now) {
                i++;
            }
            PyErr_Format(PyExc_ValueError,
                "bulk_append() timestamp %lld at index %zd is below "
                "min_ts %lld", (long long)records[i].ts, i, floor_now);
        }
        PyMem_Free(records);
        Py_DECREF(seq);
        return refused ? NULL : TL_PY_RAISE_STATUS(self, st);
    }
}

/*===========================================================================
 * PyTimelog_delete_range
 *
 * CRITICAL: Same TL_EBUSY semantics as append.
 *===========================================================================*/

/*
 * Finish a tombstone write (delete_range / delete_before) after the core call
 * returned and core_lock was released. Consumes the owned hctx reference
 * (always decrefs it). Mirrors the append EBUSY contract: on TL_EBUSY the
 * tombstone IS already in the log, so the busy policy is applied and the write
 * is never rolled back. On success (TL_OK or backpressure-handled EBUSY) the
 * retired refs are drained and None is returned; otherwise NULL is returned
 * with a Python exception set.
 */
static PyObject*
tl_py_finish_tombstone_write(PyTimelog* self, tl_py_handle_ctx_t* hctx,
                             tl_status_t st)
{
    if (st != TL_OK) {
        if (st != TL_EBUSY) {
            tl_py_handle_ctx_decref(hctx);
            return TL_PY_RAISE_STATUS(self, st);
        }
        if (tl_py_handle_write_ebusy(self,
                "Tombstone inserted but backpressure occurred. "
                "Do not retry this delete: a retry also deletes what was written since. "
                "Call flush() or wait for background maintenance to relieve.") < 0) {
            tl_py_handle_ctx_decref(hctx);
            return NULL;
        }
    }

    int drained = tl_py_write_drain(hctx);   /* F-336: -1, the tombstone stands */
    tl_py_handle_ctx_decref(hctx);
    if (drained < 0) {
        return NULL;
    }
    Py_RETURN_NONE;
}

static PyObject*
PyTimelog_delete_range(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    CHECK_CLOSED(self);

    long long t1_ll, t2_ll;
    if (tl_py_parse_ts_args("delete_range", args, nargs,
                            "t1", &t1_ll, "t2", &t2_ll) < 0) {
        return tl_py_not_own(self, 0);   /* a bound's __index__ (F-265) */
    }
    /* F-338: the unit hint on each real bound of a range that is not empty, before the tombstone. Under -W error
     * nothing is deleted; the error leaves as a bound's does. */
    if (t1_ll < t2_ll && (tl_py_unit_check(self, t1_ll, 0) < 0 ||
                          (t2_ll != (long long)TL_TS_MAX && tl_py_unit_check(self, t2_ll, 0) < 0))) {
        return tl_py_not_own(self, 0);
    }

    tl_status_t st;
    if (tl_py_lock_writable(self, 1) < 0) {
        return NULL;
    }
    tl_py_handle_ctx_t* hctx = tl_py_own_handle_ctx_locked(self);
    st = tl_delete_range(self->tl, (tl_ts_t)t1_ll, (tl_ts_t)t2_ll);
    st = tl_py_unlock_after_write(self, st);

    return tl_py_finish_tombstone_write(self, hctx, st);
}

/*===========================================================================
 * PyTimelog_delete_before
 *===========================================================================*/

static PyObject*
PyTimelog_delete_before(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    CHECK_CLOSED(self);

    long long cutoff_ll;
    if (tl_py_parse_ts_args("delete_before", args, nargs,
                            "cutoff", &cutoff_ll, NULL, NULL) < 0) {
        return tl_py_not_own(self, 0);   /* a bound's __index__ (F-265) */
    }
    if (cutoff_ll != (long long)TL_TS_MAX && tl_py_unit_check(self, cutoff_ll, 0) < 0) {
        return tl_py_not_own(self, 0);   /* F-338, as in delete_range() */
    }

    tl_status_t st;
    if (tl_py_lock_writable(self, 1) < 0) {
        return NULL;
    }
    tl_py_handle_ctx_t* hctx = tl_py_own_handle_ctx_locked(self);
    st = tl_delete_before(self->tl, (tl_ts_t)cutoff_ll);
    st = tl_py_unlock_after_write(self, st);

    return tl_py_finish_tombstone_write(self, hctx, st);
}

/*===========================================================================
 * PyTimelog_flush
 *===========================================================================*/

static PyObject*
PyTimelog_flush(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);

    tl_status_t st;
    if (tl_py_core_call_strict(self, tl_flush, &st) < 0) {
        return NULL;
    }

    if (st != TL_OK && st != TL_EOF) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    Py_RETURN_NONE;
}

/*===========================================================================
 * PyTimelog_compact
 *===========================================================================*/

static PyObject*
PyTimelog_compact(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);

    tl_status_t st;
    if (tl_py_core_call_strict(self, tl_compact, &st) < 0) {
        return NULL;
    }

    if (st != TL_OK && st != TL_EOF) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    Py_RETURN_NONE;
}

/*===========================================================================
 * PyTimelog_stats
 *===========================================================================*/

static PyObject*
PyTimelog_stats(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);

    tl_snapshot_t* snap = NULL;
    tl_py_handle_ctx_t* hctx = NULL;
    tl_py_engine_ctx_t* ectx = NULL;
    tl_py_pin_t* pin = NULL;
    tl_stats_t stats;

    if (tl_py_acquire_snapshot_pinned(self, &snap, &hctx, &ectx, &pin) < 0) {
        return NULL;
    }

    tl_status_t st = tl_stats(snap, &stats);
    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);

    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }

    /* One Py_BuildValue call builds the whole nested structure and cleans up
     * on failure internally. The result is a fresh, MUTABLE dict tree — the
     * facade adds keys to it. Codes: u64 -> "K" (cast unsigned long long),
     * i64 -> "L" (long long), double -> "d". */
    return Py_BuildValue(
        "{s:{s:K,s:K,s:K,s:K,s:L,s:L,s:K},"
        "s:{s:K,s:K,s:K},"
        "s:{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K},"
        "s:{s:K,s:K,s:K,s:K},"
        "s:{s:L,s:d,s:K,s:K}}",
        "storage",
            "segments_l0", (unsigned long long)stats.segments_l0,
            "segments_l1", (unsigned long long)stats.segments_l1,
            "pages_total", (unsigned long long)stats.pages_total,
            "records_estimate", (unsigned long long)stats.records_estimate,
            "min_ts", (long long)stats.min_ts,
            "max_ts", (long long)stats.max_ts,
            "tombstone_count", (unsigned long long)stats.tombstone_count,
        "memtable",
            "active_records", (unsigned long long)stats.memtable_active_records,
            "ooo_records", (unsigned long long)stats.memtable_ooo_records,
            "sealed_runs", (unsigned long long)stats.memtable_sealed_runs,
        "operational",
            "seals_total", (unsigned long long)stats.seals_total,
            "ooo_budget_hits", (unsigned long long)stats.ooo_budget_hits,
            "backpressure_waits", (unsigned long long)stats.backpressure_waits,
            "flushes_total", (unsigned long long)stats.flushes_total,
            "compactions_total", (unsigned long long)stats.compactions_total,
            "compaction_retries", (unsigned long long)stats.compaction_retries,
            "compaction_publish_ebusy",
                (unsigned long long)stats.compaction_publish_ebusy,
            "maintenance_failures", (unsigned long long)stats.maint_failures,
        "compaction_selection",
            "select_calls", (unsigned long long)stats.compaction_select_calls,
            "select_l0_inputs",
                (unsigned long long)stats.compaction_select_l0_inputs,
            "select_l1_inputs",
                (unsigned long long)stats.compaction_select_l1_inputs,
            "select_no_work", (unsigned long long)stats.compaction_select_no_work,
        "adaptive",
            "window", (long long)stats.adaptive_window,
            "ewma_density", (double)stats.adaptive_ewma_density,
            "flush_count", (unsigned long long)stats.adaptive_flush_count,
            "failures", (unsigned long long)stats.adaptive_failures);
}

/*===========================================================================
 * PyTimelog_maint_step
 *===========================================================================*/

static PyObject*
PyTimelog_maint_step(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);
    if (TL_PY_FORKED(self)) {   /* a fork child: the fork rule, not maint_step()'s mode rule (F-030) */
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
    }

    if (atomic_load_explicit(&self->maint_mode, memory_order_relaxed) != TL_MAINT_DISABLED) {
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
            "maint_step() requires maintenance='disabled'");
    }

    tl_status_t st;
    if (tl_py_core_call_strict(self, tl_maint_step, &st) < 0) {
        return NULL;
    }

    if (st == TL_OK) {
        Py_RETURN_TRUE;
    }
    if (st == TL_EOF) {
        Py_RETURN_FALSE;
    }
    return TL_PY_RAISE_STATUS(self, st);
}

/*===========================================================================
 * Timestamp navigation helpers
 *===========================================================================*/

typedef tl_status_t (*tl_py_snap_ts0_fn)(const tl_snapshot_t*, tl_ts_t*);
typedef tl_status_t (*tl_py_snap_ts1_fn)(const tl_snapshot_t*, tl_ts_t,
                                         tl_ts_t*);

/* Shared acquire-pinned / call / release / EOF->None / status->raise
 * choreography for the snapshot timestamp queries (min/max/next/prev). */
static PyObject*
tl_py_snap_query_ts0(PyTimelog* self, tl_py_snap_ts0_fn fn)
{
    tl_snapshot_t* snap = NULL;
    tl_py_handle_ctx_t* hctx = NULL;
    tl_py_engine_ctx_t* ectx = NULL;
    tl_py_pin_t* pin = NULL;
    tl_ts_t out;

    if (tl_py_acquire_snapshot_pinned(self, &snap, &hctx, &ectx, &pin) < 0) {
        return NULL;
    }

    tl_status_t st = fn(snap, &out);
    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);

    if (st == TL_EOF) {
        Py_RETURN_NONE;
    }
    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    return PyLong_FromLongLong((long long)out);
}

static PyObject*
tl_py_snap_query_ts1(PyTimelog* self, tl_py_snap_ts1_fn fn, tl_ts_t ts)
{
    tl_snapshot_t* snap = NULL;
    tl_py_handle_ctx_t* hctx = NULL;
    tl_py_engine_ctx_t* ectx = NULL;
    tl_py_pin_t* pin = NULL;
    tl_ts_t out;

    if (tl_py_acquire_snapshot_pinned(self, &snap, &hctx, &ectx, &pin) < 0) {
        return NULL;
    }

    tl_status_t st = fn(snap, ts, &out);
    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);

    if (st == TL_EOF) {
        Py_RETURN_NONE;
    }
    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    return PyLong_FromLongLong((long long)out);
}

static PyObject*
PyTimelog_min_ts(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);
    return tl_py_snap_query_ts0(self, tl_min_ts);
}

static PyObject*
PyTimelog_max_ts(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);
    return tl_py_snap_query_ts0(self, tl_max_ts);
}

/*===========================================================================
 * min_ts floor guard (single source of truth; facade `min_ts_floor` property)
 *
 * NOTE: distinct from min_ts() above, which returns the engine's smallest
 * stored timestamp. The "floor" is the facade's lower-bound REJECTION guard.
 *===========================================================================*/

static PyObject*
PyTimelog__set_min_ts_floor(PyTimelog* self, PyObject* value)
{
    /* Accepts None (clear the guard) or an int (already coerced by the facade
     * via _coerce_ts). Plain field state -> no CHECK_CLOSED (valid during
     * reopen() on a closed instance). */
    if (value == Py_None) {
        atomic_store_explicit(&self->has_min_ts_floor, 0, memory_order_release);
        atomic_store_explicit(&self->min_ts_floor, 0, memory_order_release);
        Py_RETURN_NONE;
    }
    long long v = PyLong_AsLongLong(value);
    if (v == -1 && PyErr_Occurred()) {
        return NULL;
    }
    /* Store the bound before the flag (release) so an append that acquires
     * has_min_ts_floor==1 observes this bound or a later store's (a reopen
     * that clears the floor stores 0 first: py_timelog.h, F-467). */
    atomic_store_explicit(&self->min_ts_floor, v, memory_order_release);
    atomic_store_explicit(&self->has_min_ts_floor, 1, memory_order_release);
    Py_RETURN_NONE;
}

static PyObject*
PyTimelog__min_ts_floor(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    if (!atomic_load_explicit(&self->has_min_ts_floor, memory_order_acquire)) {
        Py_RETURN_NONE;
    }
    return PyLong_FromLongLong(
        atomic_load_explicit(&self->min_ts_floor, memory_order_acquire));
}

/* _renote(err, stake): the error the facade's extend() raises for err, an error
 * of code it ran, as tl_py_renote makes the C stream's, with the note the C
 * stream's error took, by the count its stake keeps, when stake is not None
 * (F-269): none when that error took none, as after a reopen since the first
 * commit (b4-verify N-1), nor when the log was reopened since the open the
 * stake names, before or while the note went on (F-395, F-423).
 * One implementation for both: the
 * facade's except clause holds err, so a change goes on a copy. Returns err
 * when it is that error, else raises the error here, as the C stream does: a
 * raise in the facade's except clause would replace its __context__, such as
 * what the copy raised (F-274), on an object other code may hold. */
static PyObject*
PyTimelog__renote(PyTimelog* self, PyObject* const* args, Py_ssize_t nargs)
{
    uint64_t v[TL_PY_STAKE_N] = {0};   /* the stake: its open, the rows stored, its note's count */
    if (nargs != 2) {
        PyErr_Format(PyExc_TypeError, "_renote() takes exactly 2 arguments (%zd given)", nargs);
        return NULL;
    }
    if (!PyExceptionInstance_Check(args[0])) {
        PyErr_SetString(PyExc_TypeError, "_renote(err, stake): err must be an exception");
        return NULL;
    }
    if (args[1] != Py_None && tl_py_stake_get(args[1], v) < 0) {
        return NULL;
    }
    tl_py_module_state_t* st = TlPy_StateFromObject((PyObject*)self);
    PyErr_Clear();   /* no module state: no busy error of ours to convert */
    PyObject* own = v[0] != 0 && v[2] > 0 && atomic_load_explicit(&self->opens, memory_order_acquire) == v[0]
        ? PyUnicode_FromFormat("extend(): %zu" TL_PY_EXTEND_NOTE_TAIL, (size_t)v[2]) : NULL;
    PyErr_Clear();   /* no note built: it is missing (D6) */
    PyObject* err = tl_py_renote(st, Py_NewRef(args[0]), own, 0);
    /* The note goes on a copy, and the copy runs the class's code, which can close and reopen the log (F-395, 110.4's
     * route through the facade): the note then counts rows that went with the closed log, and goes. */
    if (own != NULL && atomic_load_explicit(&self->opens, memory_order_acquire) != v[0]) {
        err = tl_py_renote(st, err, NULL, 0);
    }
    Py_XDECREF(own);
    if (err != args[0]) {
        PyErr_SetRaisedException(err);   /* steals err */
        return NULL;
    }
    return err;
}

/* _settle(err, stake): the facade's extend() after its input's close, the last check of the lifecycle rule (F-423,
 * F-424): when the log was closed and reopened since the open the stake names, err, the C stream's error, gives way
 * as tl_py_settle says, raised here. Returns None when it stands. */
static PyObject*
PyTimelog__settle(PyTimelog* self, PyObject* const* args, Py_ssize_t nargs)
{
    uint64_t v[TL_PY_STAKE_N];
    if (nargs != 2) {
        PyErr_Format(PyExc_TypeError, "_settle() takes exactly 2 arguments (%zd given)", nargs);
        return NULL;
    }
    if (!PyExceptionInstance_Check(args[0])) {
        PyErr_SetString(PyExc_TypeError, "_settle(err, stake): err must be an exception");
        return NULL;
    }
    if (tl_py_stake_get(args[1], v) < 0) {
        return NULL;
    }
    if (v[0] == 0 || atomic_load_explicit(&self->opens, memory_order_acquire) == v[0]) {
        Py_RETURN_NONE;
    }
    PyErr_SetRaisedException(Py_NewRef(args[0]));
    return tl_py_settle(self, (size_t)v[1], v[3] != 0 && v[3] == (uint64_t)(uintptr_t)args[0]);
}

/* _foreign(err): tl_py_foreign for the facade, which raises TimelogError from err when it is true, as tl_py_renote
 * does. One test for both, which runs no code of err's type or its members' (F-282, dur-o-4). */
static PyObject*
PyTimelog__foreign(PyObject* cls, PyObject* err)
{
    tl_py_module_state_t* st = TlPy_StateFromType((PyTypeObject*)cls);
    if (st == NULL) {
        return NULL;
    }
    Py_ssize_t visits = TL_PY_GROUP_VISITS;
    return PyBool_FromLong(PyExceptionInstance_Check(err)
                           && tl_py_foreign(err, st->exc_timelog_busy_error, 0, &visits));
}

static PyObject*
PyTimelog_next_ts(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    CHECK_CLOSED(self);

    long long ts_ll;
    if (tl_py_parse_ts_args("next_ts", args, nargs,
                            "ts", &ts_ll, NULL, NULL) < 0) {
        return NULL;
    }
    return tl_py_snap_query_ts1(self, tl_next_ts, (tl_ts_t)ts_ll);
}

static PyObject*
PyTimelog_prev_ts(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    CHECK_CLOSED(self);

    long long ts_ll;
    if (tl_py_parse_ts_args("prev_ts", args, nargs,
                            "ts", &ts_ll, NULL, NULL) < 0) {
        return NULL;
    }
    return tl_py_snap_query_ts1(self, tl_prev_ts, (tl_ts_t)ts_ll);
}

/*===========================================================================
 * PyTimelog_validate
 *===========================================================================*/

static PyObject*
PyTimelog_validate(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);

    tl_snapshot_t* snap = NULL;
    tl_py_handle_ctx_t* hctx = NULL;
    tl_py_engine_ctx_t* ectx = NULL;
    tl_py_pin_t* pin = NULL;
    if (tl_py_acquire_snapshot_pinned(self, &snap, &hctx, &ectx, &pin) < 0) {
        return NULL;
    }

    /* O(N) walk of a pinned snapshot; no internal lock is held. */
    tl_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = tl_validate(snap);
    Py_END_ALLOW_THREADS
    tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);

    if (st == TL_EINTERNAL) {
        /* TimelogError, as documented; TL_EINTERNAL maps to SystemError elsewhere. */
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "snapshot validation failed");
    }
    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }

    Py_RETURN_NONE;
}

/*===========================================================================
 * PyTimelog_start_maint
 *===========================================================================*/

/* Shared core of start_maintenance() and __enter__: lock-checked
 * tl_maint_start, raising on failure. The deliberate edge differences —
 * ESTATE on non-background mode vs silent skip, and returning None vs
 * INCREF(self) — stay with the callers. Returns None on success. */
static PyObject*
tl_py_maint_start_locked(PyTimelog* self)
{
    tl_status_t st;
    if (tl_py_lock_writable(self, 1) < 0) {
        return NULL;
    }
    st = tl_maint_start(self->tl);
    TL_PY_UNLOCK(self);

    /* TL_OK = started or already running (idempotent);
     * TL_EBUSY = stop in progress, caller should retry. */
    if (st == TL_EINTERNAL) {
        return tl_py_raise_no_worker(self);
    }
    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    Py_RETURN_NONE;
}

static PyObject*
PyTimelog_start_maint(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);
    if (TL_PY_FORKED(self)) {   /* a fork child: the fork rule, not start_maintenance()'s mode rule (F-030) */
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
    }

    if (atomic_load_explicit(&self->maint_mode, memory_order_relaxed) != TL_MAINT_BACKGROUND) {
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE,
            "start_maintenance requires maintenance='background'");
    }

    return tl_py_maint_start_locked(self);
}

/*===========================================================================
 * PyTimelog_stop_maint
 *===========================================================================*/

static PyObject*
PyTimelog_stop_maint(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);

    tl_status_t st;
    if (tl_py_core_call_strict(self, tl_maint_stop, &st) < 0) {
        return NULL;
    }

    if (st != TL_OK) {
        return TL_PY_RAISE_STATUS(self, st);
    }
    Py_RETURN_NONE;
}

/*===========================================================================
 * Context Manager
 *===========================================================================*/

static PyObject*
PyTimelog_enter(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    CHECK_CLOSED(self);   /* closed, or never initialized (F-098) */
    if (TL_PY_FORKED(self)) {   /* a fork child: closed, with a worker or without (F-030) */
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, TL_PY_FORK_MSG);
    }

    /* Idempotent: re-starts maintenance if previously stopped. Unlike
     * start_maintenance(), a non-background mode is silently skipped. */
    if (atomic_load_explicit(&self->maint_mode, memory_order_relaxed) == TL_MAINT_BACKGROUND) {
        PyObject* r = tl_py_maint_start_locked(self);
        if (r == NULL) {
            return NULL;
        }
        Py_DECREF(r);
    }

    Py_INCREF(self);
    return (PyObject*)self;
}

/* Propagate close() errors only if `with` block succeeded. */
static PyObject*
PyTimelog_exit(PyTimelog* self, PyObject* args)
{
    PyObject* exc_type = NULL;
    PyObject* exc_val = NULL;
    PyObject* exc_tb = NULL;

    if (!PyArg_ParseTuple(args, "OOO", &exc_type, &exc_val, &exc_tb)) {
        return NULL;
    }

    PyObject* result = PyTimelog_close(self, NULL);

    if (result == NULL) {
        if (exc_type == Py_None) {
            return NULL;  /* Propagate close() error. */
        }
        /* Keep the body's exception, and close anyway (F-098): the
         * finalizer's close marks the log closed and leaves the engine to the
         * open readers, which keep their snapshots; the engine closes when
         * the last one ends. Detached: if the reader ended since, the engine
         * closes here, joining the worker (CP3-A-4). */
        PyErr_Clear();
        (void)pytimelog_close_no_raise(self, 1, 1);
        Py_RETURN_FALSE;
    }

    Py_DECREF(result);
    Py_RETURN_FALSE;
}

/**
 * Iterator mode enumeration.
 */
typedef enum {
    ITER_MODE_RANGE,
    ITER_MODE_SINCE,
    ITER_MODE_UNTIL,
    ITER_MODE_EQUAL,
    ITER_MODE_POINT
} iter_mode_t;

/*===========================================================================
 * Iterator Factory
 *
 * Creates PyTimelogIter instances for range queries.
 * Follows the protocol: pins_enter -> snapshot_acquire -> iter_create -> track
 *===========================================================================*/

/**
 * Internal factory: create a PyTimelogIter for the given mode and timestamps.
 *
 * @param self   The PyTimelog instance
 * @param mode   Iterator mode (range, since, until, equal, point)
 * @param t1     First timestamp (interpretation depends on mode)
 * @param t2     Second timestamp (only used by ITER_MODE_RANGE)
 * @return       New reference to PyTimelogIter, or NULL on error
 */
static PyObject* pytimelog_make_iter(PyTimelog* self,
                                     iter_mode_t mode,
                                     tl_ts_t t1, tl_ts_t t2)
{
    CHECK_CLOSED(self);

    tl_py_module_state_t* mod_st = TlPy_StateFromObject((PyObject*)self);
    if (mod_st == NULL) {
        return NULL;
    }

    /* Acquire snapshot + pin + owned handle_ctx/engine_ctx refs atomically
     * under core_lock so a concurrent close() cannot free the contexts
     * between pin entry and snapshot acquisition. On success these owned
     * refs and the pin are TRANSFERRED to the iterator below — no
     * additional incref — so the iterator's cleanup releases them exactly
     * once. */
    tl_snapshot_t* snap = NULL;
    tl_py_handle_ctx_t* hctx = NULL;
    tl_py_engine_ctx_t* ectx = NULL;
    tl_py_pin_t* pin = NULL;
    if (tl_py_acquire_snapshot_pinned(self, &snap, &hctx, &ectx, &pin) < 0) {
        return NULL;
    }
    tl_status_t st;

    tl_iter_t* it = NULL;
    switch (mode) {
        case ITER_MODE_RANGE:
            st = tl_iter_range(snap, t1, t2, &it);
            break;
        case ITER_MODE_SINCE:
            st = tl_iter_since(snap, t1, &it);
            break;
        case ITER_MODE_UNTIL:
            st = tl_iter_until(snap, t2, &it);
            break;
        case ITER_MODE_EQUAL:
            st = tl_iter_equal(snap, t1, &it);
            break;
        case ITER_MODE_POINT:
            st = tl_iter_point(snap, t1, &it);
            break;

        default:
            /* Unreachable: enum covers all cases, but satisfy -Wswitch-default */
            tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);
            PyErr_SetString(PyExc_SystemError, "Invalid iterator mode");
            return NULL;
    }

    if (st != TL_OK) {
        tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);
        return TL_PY_RAISE_STATUS(self, st);
    }

    PyTypeObject* iter_type = (PyTypeObject*)mod_st->type_timelog_iter;
    PyTimelogIter* pyit = (PyTimelogIter*)iter_type->tp_alloc(iter_type, 0);
    if (!pyit) {
        tl_iter_destroy(it);
        tl_py_release_snapshot_pinned(snap, hctx, ectx, pin);
        return PyErr_NoMemory();
    }

    /* Transfer the helper's owned pin + handle_ctx/engine_ctx refs and the
     * snapshot to the iterator. No extra incref: the iterator's cleanup
     * (pins_exit + decref both ctxs + snapshot release) balances exactly. */
    pyit->owner = Py_NewRef((PyObject*)self);
    pyit->pinned_snapshot = snap;
    pyit->iter = it;
    pyit->handle_ctx = hctx;
    pyit->engine_ctx = ectx;
    pyit->pin = pin;
    pyit->closed = 0;

    /* The normalized range of view(), len() and repr, one switch per mode.
     * range_unbounded marks [range_t1, +inf): since(), all() and
     * point(TL_TS_MAX); range_t2 is then TL_TS_MAX, which the count ignores.
     * RANGE(t1, TS_MAX) stays bounded (the half-open invariant); no record is
     * at TL_TS_MAX (D5), so the two read the same records. len() counts this
     * range in the pinned snapshot on first use, never here (F-089). */
    switch (mode) {
        case ITER_MODE_RANGE:
            pyit->range_t1 = t1; pyit->range_t2 = t2; pyit->range_unbounded = 0;
            break;
        case ITER_MODE_SINCE:
            pyit->range_t1 = t1; pyit->range_t2 = TL_TS_MAX; pyit->range_unbounded = 1;
            break;
        case ITER_MODE_UNTIL:
            pyit->range_t1 = TL_TS_MIN; pyit->range_t2 = t2; pyit->range_unbounded = 0;
            break;
        case ITER_MODE_EQUAL:
        case ITER_MODE_POINT:
            pyit->range_t1 = t1;
            pyit->range_t2 = (t1 < TL_TS_MAX) ? t1 + 1 : TL_TS_MAX;
            pyit->range_unbounded = (t1 == TL_TS_MAX) ? 1 : 0;
            break;
        default:
            pyit->range_t1 = TL_TS_MIN; pyit->range_t2 = TL_TS_MAX; pyit->range_unbounded = 1;
            break;
    }

    return (PyObject*)pyit;
}

/**
 * Timelog.range(t1, t2) -> TimelogIter
 *
 * Create an iterator for records in [t1, t2).
 * If t1 > t2, raises ValueError; t1 == t2 yields empty iterator.
 */
static PyObject* PyTimelog_range(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    /* No CHECK_CLOSED here (nor in since/until/equal/point): closed state is
     * enforced inside pytimelog_make_iter via tl_py_acquire_snapshot_pinned. */
    long long t1, t2;
    if (tl_py_parse_ts_args("range", args, nargs, "t1", &t1, "t2", &t2) < 0) {
        return NULL;
    }

    return pytimelog_make_iter(self, ITER_MODE_RANGE, (tl_ts_t)t1, (tl_ts_t)t2);
}

/**
 * Timelog.since(t) -> TimelogIter
 *
 * Create an iterator for records with ts >= t.
 */
static PyObject* PyTimelog_since(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    long long t;
    if (tl_py_parse_ts_args("since", args, nargs, "t", &t, NULL, NULL) < 0) {
        return NULL;
    }

    return pytimelog_make_iter(self, ITER_MODE_SINCE, (tl_ts_t)t, 0);
}

/**
 * Timelog.until(t) -> TimelogIter
 *
 * Create an iterator for records with ts < t.
 */
static PyObject* PyTimelog_until(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    long long t;
    if (tl_py_parse_ts_args("until", args, nargs, "t", &t, NULL, NULL) < 0) {
        return NULL;
    }

    return pytimelog_make_iter(self, ITER_MODE_UNTIL, 0, (tl_ts_t)t);
}

/**
 * Timelog.all() -> TimelogIter
 *
 * Create an iterator for all records.
 */
static PyObject* PyTimelog_all(PyTimelog* self, PyObject* Py_UNUSED(args))
{
    /* all() is since(TL_TS_MIN) */
    return pytimelog_make_iter(self, ITER_MODE_SINCE, TL_TS_MIN, 0);
}

/**
 * Timelog.equal(t) -> TimelogIter
 *
 * Create an iterator for records with ts == t.
 */
static PyObject* PyTimelog_equal(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    long long t;
    if (tl_py_parse_ts_args("equal", args, nargs, "t", &t, NULL, NULL) < 0) {
        return NULL;
    }

    return pytimelog_make_iter(self, ITER_MODE_EQUAL, (tl_ts_t)t, 0);
}

/**
 * Timelog.point(t) -> TimelogIter
 *
 * Create an iterator for records at exact timestamp t.
 * Alias for equal() for semantic clarity in point queries.
 */
static PyObject* PyTimelog_point(PyTimelog* self, PyObject *const *args, Py_ssize_t nargs)
{
    long long t;
    if (tl_py_parse_ts_args("point", args, nargs, "t", &t, NULL, NULL) < 0) {
        return NULL;
    }

    return pytimelog_make_iter(self, ITER_MODE_POINT, (tl_ts_t)t, 0);
}

/*===========================================================================
 * PageSpan Factory Methods
 *===========================================================================*/

/**
 * Timelog.page_spans(t1, t2, *, kind="segment") -> PageSpanIter
 *
 * Create an iterator yielding PageSpan objects for zero-copy timestamp access.
 *
 * Each yielded PageSpan exposes a contiguous slice of page memory as a
 * read-only memoryview via the buffer protocol.
 *
 * @param t1   Range start (inclusive)
 * @param t2   Range end (exclusive), or None for [t1, +inf), the same rows as
 *             t2 = TL_TS_MAX: no record is stored there (D5)
 * @param kind "segment" (currently supported value)
 * @return PageSpanIter iterator
 */
static PyObject* page_spans_impl(PyTimelog* self,
                                 PyObject* args,
                                 PyObject* kwds)
{
    static char* kwlist[] = {"t1", "t2", "kind", NULL};
    PyObject* t1_obj;
    PyObject* t2_obj;
    long long t1, t2 = TL_TS_MAX;
    const char* kind = "segment";

    CHECK_CLOSED(self);

    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OO|s:page_spans", kwlist,
                                     &t1_obj, &t2_obj, &kind)) {
        return NULL;
    }

    int t2_unbounded = (t2_obj == Py_None);
    if (tl_py_coerce_ts(t1_obj, &t1) < 0 ||
        (!t2_unbounded && tl_py_coerce_ts(t2_obj, &t2) < 0)) {
        return NULL;
    }
    if (tl_py_validate_ts(t1, "t1") < 0 ||
        tl_py_validate_ts(t2, "t2") < 0) {
        return NULL;
    }
    if (t1 > t2) {
        return PyErr_Format(PyExc_ValueError,
            "t1 (%lld) must be <= t2 (%lld)", t1, t2);
    }

    return PyPageSpanIter_Create((PyObject*)self, (tl_ts_t)t1, (tl_ts_t)t2,
                                 t2_unbounded, kind);
}

/*===========================================================================
 * Property Getters
 *===========================================================================*/

static PyObject* PyTimelog_get_closed(PyTimelog* self, void* Py_UNUSED(closure))
{
    /* Unlocked read; must be atomic so concurrent Python threads (e.g.,
     * one reading .closed while another runs .close()) cannot race. Closed
     * as CHECK_CLOSED sees it: a __new__-only instance has no engine (F-101). */
    return PyBool_FromLong(
        atomic_load_explicit(&self->closed, memory_order_acquire) ||
        atomic_load_explicit(&self->tl, memory_order_acquire) == NULL ||
        TL_PY_FORKED(self));   /* closed to a fork child that inherited it (F-030) */
}

static PyObject* PyTimelog_get_time_unit(PyTimelog* self, void* Py_UNUSED(closure))
{
    const char* unit_str;
    switch (atomic_load_explicit(&self->time_unit, memory_order_acquire)) {
        case TL_TIME_S:  unit_str = "s";  break;
        case TL_TIME_MS: unit_str = "ms"; break;
        case TL_TIME_US: unit_str = "us"; break;
        case TL_TIME_NS: unit_str = "ns"; break;
        default:         unit_str = "unknown"; break;
    }
    return PyUnicode_FromString(unit_str);
}

static PyObject* PyTimelog_get_maintenance_mode(PyTimelog* self, void* Py_UNUSED(closure))
{
    const char* mode_str;
    switch (atomic_load_explicit(&self->maint_mode, memory_order_relaxed)) {
        case TL_MAINT_DISABLED:   mode_str = "disabled";   break;
        case TL_MAINT_BACKGROUND: mode_str = "background"; break;
        default:                  mode_str = "unknown";    break;
    }
    return PyUnicode_FromString(mode_str);
}

static PyObject* PyTimelog_get_busy_policy(PyTimelog* self, void* Py_UNUSED(closure))
{
    const char* policy_str;
    switch (atomic_load_explicit(&self->busy_policy, memory_order_relaxed)) {
        case TL_PY_BUSY_RAISE:  policy_str = "raise";  break;
        case TL_PY_BUSY_SILENT: policy_str = "silent"; break;
        case TL_PY_BUSY_FLUSH:  policy_str = "flush";  break;
        default:                policy_str = "unknown"; break;
    }
    return PyUnicode_FromString(policy_str);
}

static PyObject* PyTimelog_get_retired_queue_len(PyTimelog* self, void* Py_UNUSED(closure))
{
    tl_py_handle_ctx_t* hctx = tl_py_acquire_owned_handle_ctx(self);
    uint64_t len = hctx != NULL ? tl_py_retired_queue_len(hctx) : 0;
    if (hctx != NULL) {
        tl_py_handle_ctx_decref(hctx);
    }
    return PyLong_FromUnsignedLongLong(len);
}

static PyObject* PyTimelog_get_alloc_failures(PyTimelog* self, void* Py_UNUSED(closure))
{
    tl_py_handle_ctx_t* hctx = tl_py_acquire_owned_handle_ctx(self);
    uint64_t failures = hctx != NULL ? tl_py_alloc_failures(hctx) : 0;
    if (hctx != NULL) {
        tl_py_handle_ctx_decref(hctx);
    }
    return PyLong_FromUnsignedLongLong(failures);
}

#ifdef TL_PY_MODULE_TEST_HOOKS
/* Test builds: _lock_stats(reset=False) -> {"pin_lock": (acquisitions, longest
 * hold in ns of the holder's CPU time, most pin-list steps of one drain gate
 * hold), "live_lock": (acquisitions, longest hold, most payloads one write
 * registered in one hold)} of the current handle context, "core_lock":
 * (acquisitions, 0, most payloads registered in one hold) of this object
 * (holds are not timed), "live_cap", the live table's capacity,
 * "pushes", the retired-stack pushes (a reader exit hands its blocked nodes
 * back in one), and "rebuilds": (rebuilds that replaced a table, of them the
 * shrinks, rebuilds that kept the replaced table for a registered walker);
 * reset zeroes the counters after the read. */
static PyObject* PyTimelog__lock_stats(PyTimelog* self, PyObject* args)
{
    int reset = 0;
    if (!PyArg_ParseTuple(args, "|p", &reset)) {
        return NULL;
    }
    tl_py_handle_ctx_t* hctx = tl_py_acquire_owned_handle_ctx(self);
    if (hctx == NULL) {
        return TL_PY_RAISE_STATUS_FMT(self, TL_ESTATE, "Timelog is closed");
    }
    tl_py_mutex_t* locks[2] = {&hctx->pin_lock, &hctx->live_lock};
    unsigned long long v[6];
    for (int i = 0; i < 2; i++) {
        v[3 * i] = atomic_load_explicit(&locks[i]->ops, memory_order_relaxed);
        v[3 * i + 1] = atomic_load_explicit(&locks[i]->max_hold_ns, memory_order_relaxed);
        v[3 * i + 2] = atomic_load_explicit(&locks[i]->max_steps, memory_order_relaxed);
        if (reset) {
            atomic_store_explicit(&locks[i]->ops, 0, memory_order_relaxed);
            atomic_store_explicit(&locks[i]->max_hold_ns, 0, memory_order_relaxed);
            atomic_store_explicit(&locks[i]->max_steps, 0, memory_order_relaxed);
        }
    }
    unsigned long long cap = tl_py_test_live_cap(hctx);
    unsigned long long pushes = reset
        ? atomic_exchange_explicit(&hctx->test_pushes, 0, memory_order_relaxed)
        : atomic_load_explicit(&hctx->test_pushes, memory_order_relaxed);
    _Atomic(uint64_t)* table[3] = {&hctx->test_rebuilds, &hctx->test_shrinks, &hctx->test_kept};
    unsigned long long rebuilds[3];
    for (int i = 0; i < 3; i++) {
        rebuilds[i] = reset ? atomic_exchange_explicit(table[i], 0, memory_order_relaxed)
                            : atomic_load_explicit(table[i], memory_order_relaxed);
    }
    tl_py_handle_ctx_decref(hctx);
    unsigned long long core = (reset   /* minus this call's own acquisition */
        ? atomic_exchange_explicit(&self->test_core_lock_ops, 0, memory_order_relaxed)
        : atomic_load_explicit(&self->test_core_lock_ops, memory_order_relaxed)) - 1;
    unsigned long long noted = reset
        ? atomic_exchange_explicit(&self->test_core_lock_noted, 0, memory_order_relaxed)
        : atomic_load_explicit(&self->test_core_lock_noted, memory_order_relaxed);
    return Py_BuildValue("{s:(KKK),s:(KKK),s:(KKK),s:K,s:K,s:(KKK)}", "pin_lock", v[0], v[1], v[2],
                         "live_lock", v[3], v[4], v[5], "core_lock", core, 0ULL, noted, "live_cap", cap,
                         "pushes", pushes, "rebuilds", rebuilds[0], rebuilds[1], rebuilds[2]);
}

/* Test builds: Timelog._test_holds() -> the seam holds begun so far in this
 * process; a test waits for the hold it needs instead of sleeping. */
static PyObject* PyTimelog__test_holds(PyObject* Py_UNUSED(cls), PyObject* Py_UNUSED(args))
{
    return PyLong_FromUnsignedLongLong(tl_py_test_holds_begun());
}

/* Test builds (F-261): Timelog._test_alloc_faults(seed, permille) -> the faults fired since the last call; fails
 * that share of every log's engine allocations, of py_handle.c's mallocs and of iterator steps; 0 disarms. */
static PyObject* PyTimelog__test_alloc_faults(PyObject* Py_UNUSED(cls), PyObject* args)
{
    unsigned long long seed;
    unsigned int permille;
    if (!PyArg_ParseTuple(args, "KI", &seed, &permille)) {
        return NULL;
    }
    return PyLong_FromUnsignedLongLong(tl_py_test_faults_arm(seed, permille < 1000 ? permille : 1000));
}
#endif

static PyObject* PyTimelog_get_busy_events(PyTimelog* self, void* Py_UNUSED(closure))
{
    uint64_t n = atomic_load_explicit(&self->busy_events, memory_order_relaxed);
    return PyLong_FromUnsignedLongLong(n);
}

/*===========================================================================
 * Property Table
 *===========================================================================*/

static PyGetSetDef PyTimelog_getset[] = {
    {"closed", (getter)PyTimelog_get_closed, NULL,
     "True if the timelog has been closed.", NULL},

    {"time_unit", (getter)PyTimelog_get_time_unit, NULL,
     "Time unit for timestamps ('s', 'ms', 'us', or 'ns').", NULL},

    {"maintenance_mode", (getter)PyTimelog_get_maintenance_mode, NULL,
     "Maintenance mode ('disabled' or 'background').", NULL},

    {"busy_policy", (getter)PyTimelog_get_busy_policy, NULL,
     "Backpressure policy ('raise', 'silent', or 'flush').", NULL},

    {"retired_queue_len", (getter)PyTimelog_get_retired_queue_len, NULL,
     "Approximate number of objects in retired queue awaiting DECREF.", NULL},

    {"alloc_failures", (getter)PyTimelog_get_alloc_failures, NULL,
     "Number of allocation failures in on_drop callback (each keeps a "
     "removed payload alive until close()).", NULL},

    {"busy_events", (getter)PyTimelog_get_busy_events, NULL,
     "Cumulative write-path backpressure (TL_EBUSY) events, counted under "
     "every busy_policy.", NULL},

    {NULL, NULL, NULL, NULL, NULL}
};

/* cp12-d-1: the keyword entries hold their arguments (tl_py_hold_kwargs). */
static PyObject*
PyTimelog_bulk_append(PyTimelog* self, PyObject* args, PyObject* kwds)
{
    PyObject* held = tl_py_hold_kwargs(kwds);
    if (held == NULL) {
        return NULL;
    }
    int stored = 0;
    PyObject* r = bulk_append_impl(self, args, kwds ? held : NULL, &stored);
    tl_py_release_held(held);
    /* F-265: an error before the engine call came from the caller's objects
     * sequence, buffer or mostly_ordered, or a warning hook. */
    return r == NULL && !stored ? tl_py_not_own(self, 0) : r;
}

static PyObject*
PyTimelog_page_spans(PyTimelog* self, PyObject* args, PyObject* kwds)
{
    PyObject* held = tl_py_hold_kwargs(kwds);
    if (held == NULL) {
        return NULL;
    }
    PyObject* r = page_spans_impl(self, args, kwds ? held : NULL);
    tl_py_release_held(held);
    return r;
}

/*===========================================================================
 * Method Table
 *===========================================================================*/

static PyMethodDef PyTimelog_methods[] = {
    {"append", (PyCFunction)(void(*)(void))PyTimelog_append,
     METH_FASTCALL | METH_KEYWORDS,
     "append($self, obj_or_ts, obj_or_none=None, *, ts=None)\n"
     "--\n\n"
     "append(obj) | append(obj, ts=X) | append(ts, obj) -> None\n\n"
     "Append a record. With one positional arg and no ts, the timestamp is\n"
     "taken from the wall clock (scaled by time_unit). 'ts' may be given as a\n"
     "keyword; the 2-positional form is (ts, obj).\n"
     "A ts of TL_TS_MAX raises ValueError; the largest is TL_TS_MAX - 1.\n\n"
     "Note: TimelogBusyError means the record WAS committed; do not retry."},

    {"extend", (PyCFunction)(void(*)(void))PyTimelog_extend, METH_VARARGS | METH_KEYWORDS,
     "extend($self, iterable, /, *, mostly_ordered=False)\n--\n\n"
     "Append multiple (ts, obj) records from an iterable.\n"
     "For a list or tuple, uses a single batch append (all-or-nothing).\n"
     "Any other iterable is read in chunks of 1024 records; the chunks\n"
     "committed before an error stay, and the error carries a note with\n"
     "their count.\n"
     "mostly_ordered is accepted for compatibility and currently ignored;\n"
     "sortedness is always verified, so the flag has no effect.\n\n"
     "Note: TimelogBusyError means the records WERE committed; do not retry.\n"
     "Under busy_policy='raise' it comes once, after the whole input is stored."},

    {"bulk_append", (PyCFunction)(void(*)(void))PyTimelog_bulk_append,
     METH_VARARGS | METH_KEYWORDS,
     "bulk_append($self, timestamps, objects, *, mostly_ordered=None)\n--\n\n"
     "Fast-path bulk append from a contiguous 1-D native-endian int64\n"
     "timestamp buffer (numpy int64 array, array.array('q'), memoryview)\n"
     "and a parallel concrete sequence of payload objects.\n\n"
     "Single all-or-nothing batch append. mostly_ordered=None uses the\n"
     "instance's mostly_ordered_default; the flag is accepted for\n"
     "compatibility and currently ignored (sortedness is always verified).\n"
     "Respects min_ts. A timestamp of TL_TS_MAX raises ValueError and stores\n"
     "nothing; the largest is TL_TS_MAX - 1.\n\n"
     "Note: TimelogBusyError means the records WERE committed; do not retry."},

    {"delete_range", (PyCFunction)(void(*)(void))PyTimelog_delete_range, METH_FASTCALL,
     "delete_range($self, t1, t2, /)\n--\n\n"
     "Mark records in [t1, t2) for deletion (tombstone).\n\n"
     "Note: TimelogBusyError means the tombstone WAS committed; do not retry."},

    {"delete_before", (PyCFunction)(void(*)(void))PyTimelog_delete_before, METH_FASTCALL,
     "delete_before($self, cutoff, /)\n--\n\n"
     "Mark records in [MIN, cutoff) for deletion.\n\n"
     "Note: TimelogBusyError means the tombstone WAS committed; do not retry."},

    {"flush", (PyCFunction)PyTimelog_flush, METH_NOARGS,
     "flush($self, /)\n--\n\n"
     "Synchronously flush memtable to L0 segments.\n"
     "Since 1.5 it does not raise TimelogBusyError: flushes and compactions\n"
     "publish in turn."},

    {"compact", (PyCFunction)PyTimelog_compact, METH_NOARGS,
     "compact($self, /)\n--\n\n"
     "Request compaction of all L0 work. In maintenance='disabled', call\n"
     "maint_step() until it returns False to perform it (with compaction\n"
     "caps it takes several steps). It does not flush: call flush() first\n"
     "so that it applies the deletes still in the memtable."},

    {"maint_step", (PyCFunction)PyTimelog_maint_step, METH_NOARGS,
     "maint_step($self, /)\n--\n\n"
     "Perform one unit of maintenance work in manual mode.\n"
     "Returns True if work was done, False if no work was due. Raises when\n"
     "the step fails (its data stays in place); MemoryError is transient:\n"
     "call it again."},

    {"stats", (PyCFunction)PyTimelog_stats, METH_NOARGS,
     "stats($self, /)\n--\n\n"
     "Return nested statistics dict by category (storage, memtable,\n"
     "operational, compaction_selection, adaptive)."},

    {"start_maintenance", (PyCFunction)PyTimelog_start_maint, METH_NOARGS,
     "start_maintenance($self, /)\n--\n\n"
     "Start background maintenance worker (background mode only)."},

    {"stop_maintenance", (PyCFunction)PyTimelog_stop_maint, METH_NOARGS,
     "stop_maintenance($self, /)\n--\n\n"
     "Stop background maintenance worker and wait for it to exit."},

    {"close", (PyCFunction)PyTimelog_close, METH_NOARGS,
     "close($self, /)\n--\n\n"
     "Close the timelog. Idempotent. While a reader of the open log is\n"
     "open (an iterator, a PageSpan, an exported memoryview), close() raises\n"
     "TimelogError and the log stays open with its records.\n\n"
     "WARNING: Timelog is in-memory; a close() that returns has discarded\n"
     "all records. flush() only materializes pending writes for readers\n"
     "while the log is open. A close() that returns releases the payloads\n"
     "the engine holds, but on a log that `with log:` closed when its block\n"
     "raised under an open reader: a close() after the last reader ends,\n"
     "reopen() or the log's collection releases those.\n\n"
     "Note: close() should not raise TimelogBusyError."},

    /* Iterator factory methods */
    {"range", (PyCFunction)(void(*)(void))PyTimelog_range, METH_FASTCALL,
     "range($self, t1, t2, /)\n--\n\n"
     "Return an iterator over records in [t1, t2).\n"
     "If t1 > t2, raises ValueError; t1 == t2 yields an empty iterator."},

    {"since", (PyCFunction)(void(*)(void))PyTimelog_since, METH_FASTCALL,
     "since($self, ts, /)\n--\n\n"
     "Return an iterator over the records at or after ts."},

    {"until", (PyCFunction)(void(*)(void))PyTimelog_until, METH_FASTCALL,
     "until($self, ts, /)\n--\n\n"
     "Return an iterator over the records before ts."},

    {"all", (PyCFunction)PyTimelog_all, METH_NOARGS,
     "all($self, /)\n--\n\n"
     "Return an iterator over all records."},

    {"equal", (PyCFunction)(void(*)(void))PyTimelog_equal, METH_FASTCALL,
     "equal($self, ts, /)\n--\n\n"
     "Return an iterator over the records at ts."},

    {"point", (PyCFunction)(void(*)(void))PyTimelog_point, METH_FASTCALL,
     "point($self, ts, /)\n--\n\n"
     "Return an iterator for the exact timestamp ts.\n"
     "Alias for equal() for point query semantics."},

    {"min_ts", (PyCFunction)PyTimelog_min_ts, METH_NOARGS,
     "min_ts($self, /)\n--\n\n"
     "Return minimum timestamp in snapshot, or None if empty."},

    {"_set_min_ts_floor", (PyCFunction)PyTimelog__set_min_ts_floor, METH_O,
     "_set_min_ts_floor($self, min_ts, /)\n--\n\n"
     "Internal: set (int) or clear (None) the min_ts rejection floor."},

    {"_min_ts_floor", (PyCFunction)PyTimelog__min_ts_floor, METH_NOARGS,
     "_min_ts_floor($self, /)\n--\n\n"
     "Internal: the min_ts rejection floor (None if unset)."},

    {"_extend", (PyCFunction)(void(*)(void))PyTimelog__extend, METH_FASTCALL,
     "_extend($self, iterable, mostly_ordered, stake, /)\n--\n\n"
     "Internal: extend() for the facade, which hands a bytearray, the stake its error leaves."},

    {"_renote", (PyCFunction)(void(*)(void))PyTimelog__renote, METH_FASTCALL,
     "_renote($self, err, stake, /)\n--\n\n"
     "Internal: the error extend() raises for err, an error of code it ran, with the note its stake counts."},

    {"_settle", (PyCFunction)(void(*)(void))PyTimelog__settle, METH_FASTCALL,
     "_settle($self, err, stake, /)\n--\n\n"
     "Internal: raises the lifecycle rule's error for err when the log was reopened since the open its stake names."},

    {"_foreign", (PyCFunction)PyTimelog__foreign, METH_O | METH_CLASS,
     "_foreign($cls, err, /)\n--\n\n"
     "Internal: whether err, an error of code a call ran, is another call's outcome that the call must not pass on."},

    {"max_ts", (PyCFunction)PyTimelog_max_ts, METH_NOARGS,
     "max_ts($self, /)\n--\n\n"
     "Return maximum timestamp in snapshot, or None if empty."},

    {"next_ts", (PyCFunction)(void(*)(void))PyTimelog_next_ts, METH_FASTCALL,
     "next_ts($self, ts, /)\n--\n\n"
     "Return next timestamp strictly greater than ts, or None."},

    {"prev_ts", (PyCFunction)(void(*)(void))PyTimelog_prev_ts, METH_FASTCALL,
     "prev_ts($self, ts, /)\n--\n\n"
     "Return previous timestamp strictly less than ts, or None."},

    {"validate", (PyCFunction)PyTimelog_validate, METH_NOARGS,
     "validate($self, /)\n--\n\n"
     "Walk the snapshot (O(N)); raises TimelogError on an invariant violation."},

    /* PageSpan factory methods */
    {"page_spans", (PyCFunction)(void(*)(void))PyTimelog_page_spans, METH_VARARGS | METH_KEYWORDS,
     "page_spans($self, t1, t2, kind='segment')\n--\n\n"
     "Return an iterator yielding PageSpan objects for [t1, t2), or for\n"
     "[t1, +inf) when t2 is None (as t2=TL_TS_MAX: no record is stored there).\n"
     "Each PageSpan exposes a contiguous slice of page timestamps\n"
     "as a read-only memoryview (zero-copy). Use for bulk timestamp\n"
     "access without per-record Python object allocation.\n\n"
     "Only FLUSHED segments are visible: on a freshly-written log call\n"
     "flush() first, or this yields nothing while len(log) is non-zero.\n\n"
     "Parameters:\n"
     "  t1: Range start (inclusive)\n"
     "  t2: Range end (exclusive), or None for no end\n"
     "  kind: 'segment' (currently supported value)\n\n"
     "Returns:\n"
     "  PageSpanIter yielding PageSpan objects"},

    {"__enter__", (PyCFunction)PyTimelog_enter, METH_NOARGS,
     "__enter__($self, /)\n--\n\nContext manager entry."},

    {"__exit__", (PyCFunction)PyTimelog_exit, METH_VARARGS,
     "__exit__($self, exc_type, exc, tb, /)\n--\n\nContext manager exit (closes the timelog)."},

#ifdef TL_PY_MODULE_TEST_HOOKS
    {"_lock_stats", (PyCFunction)PyTimelog__lock_stats, METH_VARARGS,
     "_lock_stats($self, reset=False, /)\n--\n\nTest builds only: per lock (acquisitions, longest hold in ns of the "
     "holder's CPU time, most work in one hold), live_cap, pushes and rebuilds."},
    {"_test_holds", (PyCFunction)PyTimelog__test_holds, METH_NOARGS | METH_STATIC,
     "_test_holds()\n--\n\nTest builds only: the seam holds begun so far in this process."},
    {"_test_alloc_faults", (PyCFunction)PyTimelog__test_alloc_faults, METH_VARARGS | METH_STATIC,
     "_test_alloc_faults(seed, permille, /)\n--\n\nTest builds only: fail that share of allocations and iterator "
     "steps; 0 disarms; returns the faults fired since the last call."},
#endif

    {NULL, NULL, 0, NULL}
};

/*===========================================================================
 * Type Specification
 *===========================================================================*/

static PyType_Slot PyTimelog_slots[] = {
    {Py_tp_doc, PyDoc_STR(
        "Timelog(**kwargs)\n--\n\n"  /* keywords only; inspect and stubtest read it (F-012) */
        "Timelog engine wrapper.\n\n"
        "A time-indexed multimap for (timestamp, object) records.\n\n"
        "Thread Safety:\n"
        "    Writes may come from several threads: each engine call takes its\n"
        "    turn. Lifecycle operations need external synchronization.\n"
        "    Snapshot-based iterators\n"
        "    are safe for concurrent reads.\n"
    )},
    {Py_tp_new, (void*)PyTimelog_new},
    {Py_tp_init, (void*)PyTimelog_init},
    {Py_tp_dealloc, (void*)PyTimelog_dealloc},
    {Py_tp_finalize, (void*)PyTimelog_finalize},
    {Py_tp_traverse, (void*)PyTimelog_traverse},
    {Py_tp_clear, (void*)PyTimelog_clear},
    {Py_tp_methods, PyTimelog_methods},
    {Py_tp_getset, PyTimelog_getset},
    /* Deliberately NO Py_tp_call / vectorcall slot: Timelog instances are not
     * callable, and wiring tp_vectorcall on a heap type carries lifetime and
     * tp_vectorcall_offset hazards. The METH_FASTCALL methods are per-method
     * vectorcall (the correct, supported form). Regression-guarded by
     * test_hardening.py (Py_TPFLAGS_HAVE_VECTORCALL must stay clear). */
    {0, NULL}
};

static PyType_Spec PyTimelog_spec = {
    .name = "timelog._timelog.Timelog",
    .basicsize = sizeof(PyTimelog),
    .itemsize = 0,
    .flags = Py_TPFLAGS_DEFAULT |
             Py_TPFLAGS_BASETYPE |
             Py_TPFLAGS_HAVE_GC |
             Py_TPFLAGS_IMMUTABLETYPE |
             Py_TPFLAGS_MANAGED_WEAKREF,
    .slots = PyTimelog_slots,
};

PyObject* TlPy_CreateTimelogType(PyObject* module)
{
    return PyType_FromModuleAndSpec(module, &PyTimelog_spec, NULL);
}

TL_PY_DEFINE_CHECK(TlPyTimelog_Check, type_timelog)
