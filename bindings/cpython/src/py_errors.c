/**
 * @file py_errors.c
 * @brief Error translation from Timelog status codes to Python exceptions
 */

#include "timelogpy/py_errors.h"

#include <assert.h>
#include <stdarg.h>

int TlPy_StateHasCompleteErrors(const tl_py_module_state_t* st)
{
    return st != NULL &&
           st->exc_timelog_error != NULL &&
           st->exc_timelog_busy_error != NULL;
}

int TlPy_InitErrors(PyObject* module, tl_py_module_state_t* st)
{
    PyObject* error = NULL;
    PyObject* busy = NULL;

    if (module == NULL || st == NULL) {
        PyErr_SetString(PyExc_RuntimeError,
                        "timelog module state is unavailable");
        return -1;
    }

    /* State is only ever written pairwise below and cleared pairwise by
     * TlPy_ClearErrors, so a half-populated or non-subclass pair is
     * unreachable by construction: complete state is already valid. */
    if (TlPy_StateHasCompleteErrors(st)) {
        return 0;
    }
    /* Fail loudly in debug builds if a future caller ever violates the
     * pairwise write/clear discipline (would silently leak the survivor). */
    assert(st->exc_timelog_error == NULL && st->exc_timelog_busy_error == NULL);

    /* Named for the facade that exports them (F-132): tracebacks print
     * timelog.TimelogError, and pickle finds the class there. */
    error = PyErr_NewExceptionWithDoc("timelog.TimelogError",
        "Invalid state, for example a call on a closed log.\n\n"
        "Base class of TimelogBusyError.",
        NULL, NULL);
    if (error == NULL) {
        return -1;
    }

    busy = PyErr_NewExceptionWithDoc("timelog.TimelogBusyError",
        "Backpressure.\n\n"
        "On a write (append, extend, bulk_append, a delete) the data WAS committed:\n"
        "do not retry. On flush(), compact() or maint_step() the publish retries\n"
        "were exhausted: safe to retry.",
        error, NULL);
    if (busy == NULL) {
        Py_DECREF(error);
        return -1;
    }

    st->exc_timelog_error = error;
    st->exc_timelog_busy_error = busy;

    return 0;
}

void TlPy_ClearErrors(tl_py_module_state_t* st)
{
    if (st == NULL) {
        return;
    }

    TL_PY_PRESERVE_EXC_BEGIN;
    Py_CLEAR(st->exc_timelog_busy_error);
    Py_CLEAR(st->exc_timelog_error);
    TL_PY_PRESERVE_EXC_END;
}

static PyObject* tlpy_status_to_exception_type(const tl_py_module_state_t* st,
                                               tl_status_t status)
{
    switch (status) {
        case TL_EINVAL:
            return PyExc_ValueError;
        case TL_ENOMEM:
            return PyExc_MemoryError;
        case TL_EOVERFLOW:
            return PyExc_OverflowError;
        case TL_EINTERNAL:
            return PyExc_SystemError;
        case TL_EBUSY:
            if (st != NULL && st->exc_timelog_busy_error != NULL) {
                return st->exc_timelog_busy_error;
            }
            return PyExc_RuntimeError;
        case TL_ESTATE:
        default:
            if (st != NULL && st->exc_timelog_error != NULL) {
                return st->exc_timelog_error;
            }
            return PyExc_RuntimeError;
    }
}

PyObject* TlPy_RaiseFromState(const tl_py_module_state_t* st,
                              tl_status_t status)
{
#ifndef NDEBUG
    assert(status != TL_OK && status != TL_EOF &&
           "TlPy_RaiseFromState called with success status");
#endif

    PyErr_SetString(tlpy_status_to_exception_type(st, status), tl_strerror(status));
    return NULL;
}

/*
 * Shared raiser core built on PyErr_FormatV (no 512-byte buffer, no
 * truncation). Uses PyUnicode_FromFormat's specifier set — no %f/%g; the
 * binding only uses %s, %llu, and literals.
 *
 * The formatted message stands alone. The engine status is already encoded
 * in the exception TYPE; appending ": invalid state" / ": resource busy" to
 * a complete sentence read like a formatting bug (v1.3 usability lab,
 * multiple personas). A NULL/empty FORMAT falls back to the status text so
 * the exception is never blank.
 */
static PyObject* tlpy_raise_fmt_va(const tl_py_module_state_t* st,
                                   tl_status_t status,
                                   const char* format, va_list args)
{
#ifndef NDEBUG
    assert(status != TL_OK && status != TL_EOF &&
           "tlpy_raise_fmt_va called with success status");
#endif

    PyObject* type = tlpy_status_to_exception_type(st, status);
    if (format == NULL || format[0] == '\0') {
        PyErr_SetString(type, tl_strerror(status));
    } else {
        PyErr_FormatV(type, format, args);
    }
    return NULL;
}

/* NOTE: test-only surface today — no production caller; the binding raises
 * via TlPy_RaiseFromObjectFmt. Kept because test_py_errors.c calls it. */
PyObject* TlPy_RaiseFromStateFmt(const tl_py_module_state_t* st,
                                 tl_status_t status,
                                 const char* format, ...)
{
    va_list args;
    va_start(args, format);
    (void)tlpy_raise_fmt_va(st, status, format, args);
    va_end(args);
    return NULL;
}

PyObject* TlPy_RaiseFromObject(PyObject* obj, tl_status_t status)
{
    tl_py_module_state_t* st = TlPy_StateFromObject(obj);
    if (st == NULL) {
        return NULL;
    }
    return TlPy_RaiseFromState(st, status);
}

PyObject* TlPy_RaiseFromObjectFmt(PyObject* obj,
                                  tl_status_t status,
                                  const char* format, ...)
{
    tl_py_module_state_t* st = TlPy_StateFromObject(obj);
    if (st == NULL) {
        return NULL;
    }

    va_list args;
    va_start(args, format);
    (void)tlpy_raise_fmt_va(st, status, format, args);
    va_end(args);
    return NULL;
}
