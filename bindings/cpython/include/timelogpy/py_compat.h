#ifndef TIMELOGPY_PY_COMPAT_H
#define TIMELOGPY_PY_COMPAT_H

#include <Python.h>
#include <pythread.h>
#include <stdatomic.h>
#include <stdint.h>

/* Runtime finalization: Py_IsFinalizing (3.13+) is 3.12's exported _Py_IsFinalizing. Neither calls Python, touches
 * the error indicator or needs an attached thread state (F-162: 3.12 used to call sys.is_finalizing()). */
#if PY_VERSION_HEX < 0x030D0000
#define TL_PY_IS_FINALIZING() _Py_IsFinalizing()
#else
#define TL_PY_IS_FINALIZING() Py_IsFinalizing()
#endif

/* PyDict_GetItemStringRef (3.13+) on every version: 1 and a new reference in *out when found, 0 when absent, -1 with
 * an exception set on error. 3.12's PyDict_GetItemString swallows errors, so a MemoryError read as "absent" (F-162). */
static inline int tl_py_dict_get_string_ref(PyObject* dict, const char* key, PyObject** out)
{
#if PY_VERSION_HEX >= 0x030D0000
    return PyDict_GetItemStringRef(dict, key, out);
#else
    *out = NULL;
    PyObject* k = PyUnicode_FromString(key);
    if (k == NULL) {
        return -1;
    }
    PyObject* v = PyDict_GetItemWithError(dict, k); /* borrowed; 3.12 has no free-threaded build */
    Py_DECREF(k);
    if (v == NULL) {
        return PyErr_Occurred() ? -1 : 0;
    }
    *out = Py_NewRef(v);
    return 1;
#endif
}

/* PyObject_GetOptionalAttr (3.13+) is 3.12's exported _PyObject_LookupAttr: 1 and a new reference in *out when found,
 * 0 when absent, which makes no AttributeError, -1 with an exception set on error. */
#if PY_VERSION_HEX >= 0x030D0000
#define TL_PY_GET_OPTIONAL_ATTR(obj, name, out) PyObject_GetOptionalAttr((obj), (name), (out))
#else
#define TL_PY_GET_OPTIONAL_ATTR(obj, name, out) _PyObject_LookupAttr((obj), (name), (out))
#endif

#ifndef TL_PY_TSAN_ENABLED
#  if defined(__has_feature)
#    if __has_feature(thread_sanitizer)
#      define TL_PY_TSAN_ENABLED 1
#    endif
#  endif
#  if !defined(TL_PY_TSAN_ENABLED) && defined(__SANITIZE_THREAD__)
#    define TL_PY_TSAN_ENABLED 1
#  endif
#  if !defined(TL_PY_TSAN_ENABLED)
#    define TL_PY_TSAN_ENABLED 0
#  endif
#endif

#if TL_PY_TSAN_ENABLED
/* CPython critical sections live in libpython, which stock and CI interpreters
 * do not compile with TSan. Mirror their synchronization edges so TSan can see
 * the protection around the fields they guard. */
void __tsan_acquire(void* addr);
void __tsan_release(void* addr);
#define TL_PY_TSAN_ACQUIRE(addr) __tsan_acquire((void*)(addr))
#define TL_PY_TSAN_RELEASE(addr) __tsan_release((void*)(addr))
#else
#define TL_PY_TSAN_ACQUIRE(addr) ((void)(addr))
#define TL_PY_TSAN_RELEASE(addr) ((void)(addr))
#endif

/*===========================================================================
 * Binding mutex (pin_lock, live_lock): a yield spinlock on every version
 *
 *   tl_py_mutex_t           embed by value; nothing to free
 *   tl_py_mutex_init(m)     cannot fail
 *   TL_PY_MUTEX_LOCK(m)     acquire ordering; spins, yielding the CPU, never parks
 *   TL_PY_MUTEX_UNLOCK(m)   release ordering
 *
 * A waiter never detaches its thread state (F-167). A contended PyMutex parked
 * detached, and CPython handed it to a waiter parked for more than 1 ms before
 * that waiter re-attached; a daemon thread that re-attaches once interpreter
 * finalization has begun is frozen for ever, so it froze owning the lock and a
 * teardown hook that needed the lock hung. A waiter that stays attached cannot
 * be frozen owning the lock. The price: it holds up a stop-the-world until it
 * has the lock, hence the holder rule in py_handle.h. With a GIL the lock is
 * never contended (a holder keeps the GIL for its whole section).
 * PyThread_type_lock also waits attached, but a lock pair costs ~175 more
 * instructions on 3.14t (a call into libpython, a clock read, two semaphore
 * operations) and min_ts takes two pairs.
 * ponytail: a spin, no queue. A waiter burns a CPU for as long as a long hold
 * lasts: a live-table rebuild, O(the table), which only a write runs (a
 * growth, or the shrink after deletes) and a write of at most 4096 payloads
 * runs with core_lock released (F-173). The other holds are bounded: a write
 * registers at most 4096 payloads per live_lock hold (F-211); a drain looks up
 * the epochs of at most 4096 nodes per live_lock hold, gates as many per
 * pin_lock hold and drops one payload per live_lock hold; release_all only
 * detaches the tables; a reader exit is O(1) (F-171 c). Park attached (futex) if a long hold ever shows in a profile.
 *===========================================================================*/

typedef struct {
    atomic_int held;                 /* 1 while owned */
#ifdef TL_PY_MODULE_TEST_HOOKS
    _Atomic(uint64_t) ops;           /* test builds: acquisitions */
    _Atomic(uint64_t) max_hold_ns;   /* test builds: the longest hold */
    _Atomic(uint64_t) max_steps;     /* test builds: the most work in one hold (TL_PY_MUTEX_NOTE_STEPS) */
    uint64_t since_ns;               /* test builds: start of the current hold (the holder's) */
#endif
} tl_py_mutex_t;

/* Test builds: the holder records the work units of its hold (pin_lock: the
 * pin-list steps of a drain gate; live_lock: the payloads a write registers),
 * for Timelog._lock_stats(). Written only by holders. */
#ifdef TL_PY_MODULE_TEST_HOOKS
static inline void tl_py_test_note_max(_Atomic(uint64_t)* mx, uint64_t v)
{
    if (v > atomic_load_explicit(mx, memory_order_relaxed)) {
        atomic_store_explicit(mx, v, memory_order_relaxed);
    }
}
#define TL_PY_MUTEX_NOTE_STEPS(m, k) tl_py_test_note_max(&(m)->max_steps, (uint64_t)(k))
#else
#define TL_PY_MUTEX_NOTE_STEPS(m, k) ((void)(k))
#endif

void tl_py_mutex_wait(tl_py_mutex_t* m);      /* py_handle.c: the contended path */
#ifdef TL_PY_MODULE_TEST_HOOKS
void tl_py_mutex_note_lock(tl_py_mutex_t* m);    /* py_handle.c: count and time each hold */
void tl_py_mutex_note_unlock(tl_py_mutex_t* m);
#endif

static inline void tl_py_mutex_init(tl_py_mutex_t* m)
{
    atomic_init(&m->held, 0);
#ifdef TL_PY_MODULE_TEST_HOOKS
    atomic_init(&m->ops, 0);
    atomic_init(&m->max_hold_ns, 0);
    atomic_init(&m->max_steps, 0);
    m->since_ns = 0;
#endif
}
static inline void tl_py_mutex_lock(tl_py_mutex_t* m)
{
    if (atomic_exchange_explicit(&m->held, 1, memory_order_acquire) != 0) {
        tl_py_mutex_wait(m);
    }
#ifdef TL_PY_MODULE_TEST_HOOKS
    tl_py_mutex_note_lock(m);
#endif
}
static inline void tl_py_mutex_unlock(tl_py_mutex_t* m)
{
#ifdef TL_PY_MODULE_TEST_HOOKS
    tl_py_mutex_note_unlock(m);
#endif
    atomic_store_explicit(&m->held, 0, memory_order_release);
}
#define TL_PY_MUTEX_LOCK(m)   tl_py_mutex_lock(m)
#define TL_PY_MUTEX_UNLOCK(m) tl_py_mutex_unlock(m)

/*===========================================================================
 * Critical-section compat — Py_BEGIN_CRITICAL_SECTION (3.13+)
 *
 * Use these around mutable extension-object field accesses that need to be
 * serialized when multiple Python threads may touch the same object. On
 * 3.12 the macros are no-ops because the GIL serializes all object access;
 * heap-type registration keeps a single PyTimelog instance bound to one
 * interpreter, so cross-interpreter concurrency cannot occur there either.
 *
 * INVARIANT (PEP 703):
 *   Critical sections do NOT pin their target via refcount. They take an
 *   internal per-object mutex. The caller MUST already hold a strong
 *   Python reference to the target object for the full duration of
 *   TL_PY_OBJ_LOCK ... TL_PY_OBJ_UNLOCK. For methods invoked via Python's
 *   bound-method dispatch this is automatic — the dispatch holds an
 *   implicit ref on `self`. For C-internal callers (factory helpers,
 *   release hooks), an explicit Py_INCREF before TL_PY_OBJ_LOCK is
 *   REQUIRED. Failing this is an immediate UAF risk under free-threaded
 *   builds.
 *
 * SCOPE:
 *   Critical sections are leaf scopes. Do NOT hold them across Py_DECREF,
 *   allocations that can run Python, warnings, finalizers, or any code
 *   that may re-enter Python and try to take a lock; doing so risks
 *   deadlock or lock-order violations.
 *
 *   Permitted under a single-object critical section:
 *     - A lone Py_INCREF / Py_NewRef of a DISTINCT object (e.g. capturing a
 *       strong ref to self->timelog/self->owner before releasing the lock).
 *       INCREF executes no Python and cannot recurse into the same object's
 *       critical section, so it is safe and is used to pin a borrowed field
 *       for use after unlock.
 *     - The pure-C engine iterator step (tl_iter_next / tl_pagespan_iter_next)
 *       is deliberately held under the iterator's own critical section: it
 *       executes no Python, acquires no lock another thread could hold while
 *       waiting on this CS, and doing so closes the close-vs-iternext UAF
 *       window. Do NOT generalize this to other tl_* calls that may block.
 *===========================================================================*/

#if PY_VERSION_HEX >= 0x030D0000
#define TL_PY_OBJ_LOCK(obj)                                           \
    {                                                                 \
        PyObject* tl_py_cs_obj__ = (PyObject*)(obj);                  \
        Py_BEGIN_CRITICAL_SECTION(tl_py_cs_obj__);                    \
        TL_PY_TSAN_ACQUIRE(tl_py_cs_obj__)
#define TL_PY_OBJ_UNLOCK()                                            \
        TL_PY_TSAN_RELEASE(tl_py_cs_obj__);                           \
        Py_END_CRITICAL_SECTION();                                    \
    }
#define TL_PY_OBJ_LOCK2(a, b)                                         \
    {                                                                 \
        PyObject* tl_py_cs_obj1__ = (PyObject*)(a);                   \
        PyObject* tl_py_cs_obj2__ = (PyObject*)(b);                   \
        Py_BEGIN_CRITICAL_SECTION2(tl_py_cs_obj1__, tl_py_cs_obj2__); \
        TL_PY_TSAN_ACQUIRE(tl_py_cs_obj1__);                          \
        TL_PY_TSAN_ACQUIRE(tl_py_cs_obj2__)
#define TL_PY_OBJ_UNLOCK2()                                           \
        TL_PY_TSAN_RELEASE(tl_py_cs_obj2__);                          \
        TL_PY_TSAN_RELEASE(tl_py_cs_obj1__);                          \
        Py_END_CRITICAL_SECTION2();                                   \
    }
#else
/* GIL-serialized fallback. (void) casts suppress unused-arg warnings. */
#define TL_PY_OBJ_LOCK(obj)   do { (void)(obj);
#define TL_PY_OBJ_UNLOCK()    } while (0)
#define TL_PY_OBJ_LOCK2(a, b) do { (void)(a); (void)(b);
#define TL_PY_OBJ_UNLOCK2()   } while (0)
#endif

/*===========================================================================
 * Shared object idioms
 *===========================================================================*/

/*
 * Standard tp_dealloc epilogue for a GC-tracked heap type: capture the type,
 * untrack, run the type-specific cleanup, free the instance, then drop the
 * reference the instance held on its (heap) type. Centralizing this keeps the
 * easy-to-forget Py_DECREF(tp) correct across every heap type. cleanup_stmt is
 * a single statement (no trailing semicolon) and runs after untrack, before
 * the instance is freed.
 */
#define TL_PY_GC_DEALLOC(self, cleanup_stmt)             \
    do {                                                 \
        PyTypeObject* tl_dealloc_tp__ = Py_TYPE(self);   \
        PyObject_GC_UnTrack(self);                       \
        cleanup_stmt;                                    \
        tl_dealloc_tp__->tp_free((PyObject*)(self));     \
        Py_DECREF(tl_dealloc_tp__);                      \
    } while (0)

/*
 * Define a read-only `closed` boolean getter that samples self->closed under
 * the per-object critical section. Used by the iterator/span heap types whose
 * `closed` flag is a plain field guarded by TL_PY_OBJ_LOCK (PyTimelog's is
 * _Atomic and intentionally keeps its own getter).
 */
#define TL_PY_DEFINE_CLOSED_GETTER(Fn, Type)             \
    static PyObject* Fn(Type* self, void* closure)       \
    {                                                    \
        (void)closure;                                   \
        int closed;                                      \
        TL_PY_OBJ_LOCK(self);                            \
        closed = self->closed;                           \
        TL_PY_OBJ_UNLOCK();                              \
        return PyBool_FromLong(closed);                  \
    }

/*
 * Define a read-only int64 timestamp getter over a PageSpan-style field that
 * is immutable after construction: sample `closed` and the field under the
 * per-object critical section, raise the closed ValueError outside it.
 * (Sibling of TL_PY_DEFINE_CLOSED_GETTER; the field type is tl_ts_t at every
 * expansion site.)
 */
#define TL_PY_DEFINE_SPAN_TS_GETTER(Fn, Type, field)     \
    static PyObject* Fn(Type* self, void* closure)       \
    {                                                    \
        (void)closure;                                   \
        int closed;                                      \
        long long v;                                     \
        TL_PY_OBJ_LOCK(self);                            \
        closed = self->closed;                           \
        v = (long long)self->field;                      \
        TL_PY_OBJ_UNLOCK();                              \
        if (closed) {                                    \
            PyErr_SetString(PyExc_ValueError,            \
                            "PageSpan is closed");       \
            return NULL;                                 \
        }                                                \
        return PyLong_FromLongLong(v);                   \
    }

/*
 * A list for n items that fails cleanly (F-295). Free-threaded CPython's PyList_New(n > 0), 3.13 to 3.15, releases a
 * list it could not take from its free list before it sets the list's item pointer, when the item array cannot be
 * allocated; list_dealloc then reads stale bytes as items, and the process crashes. There the list is [None] grown
 * in place to n slots: PySequence_InPlaceRepeat's list_resize allocates the new item array before it changes the list
 * (CPython 3.13 to 3.16), so a failed allocation leaves the list whole. A row overwrites a None slot with
 * PyList_SET_ITEM and no DECREF, as None is immortal, and PyList_SetSlice drops the slots left. Appending every row
 * instead made next_batch 1.28 times as slow as 1.4.0's on 3.14t (F-435). A one-slot list is the [None] itself: the
 * repeat would only take the list's critical section again. GIL builds preallocate. *cap gets the slots that
 * tl_py_list_put fills in place.
 */
static inline PyObject* tl_py_list_new(Py_ssize_t n, Py_ssize_t* cap)
{
    *cap = n;
#ifdef Py_GIL_DISABLED
    if (n > 0) {
        PyObject* list = PyList_New(0);
        if (list == NULL || PyList_Append(list, Py_None) < 0) {
            Py_XDECREF(list);
            return NULL;
        }
        if (n == 1) {
            return list;
        }
        PyObject* grown = PySequence_InPlaceRepeat(list, n);
        Py_DECREF(list);
        return grown;
    }
#endif
    return PyList_New(n);
}

/* Puts item, a new reference it steals, at index i of a tl_py_list_new list: in place below cap, else appended. -1
 * with an error set when the append fails. */
static inline int tl_py_list_put(PyObject* list, Py_ssize_t i, Py_ssize_t cap, PyObject* item)
{
    if (i < cap) {
        PyList_SET_ITEM(list, i, item);
        return 0;
    }
    int rc = PyList_Append(list, item);
    Py_DECREF(item);
    return rc;
}

/* PySequence_Tuple, which 3.14 and 3.15 build through PyList_New(16) for an iterable of 8 items or more that is not a
 * list or a tuple (F-295): on free-threaded builds such an iterable goes through PySequence_List's list, which grows by
 * appends, and that list's tuple. */
static inline PyObject* tl_py_sequence_tuple(PyObject* v)
{
#ifdef Py_GIL_DISABLED
    if (!PyList_CheckExact(v) && !PyTuple_CheckExact(v)) {
        PyObject* list = PySequence_List(v);
        PyObject* t = list != NULL ? PyList_AsTuple(list) : NULL;
        Py_XDECREF(list);
        return t;
    }
#endif
    return PySequence_Tuple(v);
}

/*
 * Shared __enter__ for context-manager heap types whose entry is exactly
 * "return self" (PageSpan, TimelogIter, PageSpanIter). PyTimelog's __enter__
 * is deliberately NOT a user — it also restarts maintenance.
 */
static inline PyObject* tl_py_enter_self(PyObject* self, PyObject* noargs)
{
    (void)noargs;
    return Py_NewRef(self);
}

/*
 * Shared __reduce__ of the reader types (TimelogIter, PageSpanIter, PageSpan,
 * PageSpanObjectsView): a reader views a live snapshot, so pickle.dumps (every
 * protocol), copy.copy and copy.deepcopy raise TypeError (F-133). Without it,
 * copyreg pickled protocols 0-1 through object, and the payload failed only at
 * pickle.loads.
 */
static inline PyObject* tl_py_reduce_refuse(PyObject* self, PyObject* noargs)
{
    (void)noargs;
    PyObject* name = PyType_GetName(Py_TYPE(self));
    if (name != NULL) {
        PyErr_Format(PyExc_TypeError, "cannot pickle '%U' object", name);
        Py_DECREF(name);
    }
    return NULL;
}

#endif /* TIMELOGPY_PY_COMPAT_H */
