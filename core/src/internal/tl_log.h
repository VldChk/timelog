#ifndef TL_LOG_H
#define TL_LOG_H

#include "tl_defs.h"
#include "tl_atomic.h"
#include <stdarg.h>

/*===========================================================================
 * Log Context
 *
 * Uses tl_log_level_t from public API (timelog/timelog.h, included via tl_defs.h).
 * Internal code uses TL_LOG_* values directly.
 *===========================================================================*/

typedef struct tl_log_ctx {
    tl_log_fn       fn;
    void*           ctx;
    tl_log_level_t  max_level;
} tl_log_ctx_t;

/*===========================================================================
 * Initialization
 *===========================================================================*/

/**
 * Initialize log context from user configuration.
 * If fn is NULL, logging is disabled.
 * @param level Max log level to accept (use TL_LOG_NONE to disable all)
 */
void tl__log_init(tl_log_ctx_t* log, tl_log_fn fn, void* ctx, tl_log_level_t level);

/*===========================================================================
 * Logging Functions
 *===========================================================================*/

/**
 * Log a message at the specified level.
 * Thread-safe if the user's log function is thread-safe.
 * GCC and Clang check each call's format against its arguments (F-117).
 * MinGW's GCC is left out: it checks printf by Microsoft's rules, which may
 * reject the %zu the callers use.
 */
#if defined(__GNUC__) && !defined(__MINGW32__)
__attribute__((format(printf, 3, 4)))
#endif
void tl__log(tl_log_ctx_t* log, tl_log_level_t level,
             const char* fmt, ...);

void tl__log_v(tl_log_ctx_t* log, tl_log_level_t level,
               const char* fmt, va_list args);

/* How many calls of the caller's log_fn or allocator functions this thread is
 * inside, of any log (F-337). They may run under an engine lock, so a call
 * that takes a log is refused there, and a line logged while two are open is
 * dropped, so that a log_fn that closes on every line cannot recurse.
 * tl_open sets tl__cb_user_any for a log with either, and only then do
 * TL_CHECK_OPEN and tl_snapshot_acquire read the thread-local: in a shared
 * object each read of it is a call of __tls_get_addr, which the append,
 * delete and read paths of a process without such a log never make. */
extern TL_THREAD_LOCAL unsigned tl__cb_user;
extern tl_atomic_u32 tl__cb_user_any;
#define TL_IN_USER_CB() \
    (tl_atomic_load_relaxed_u32(&tl__cb_user_any) != 0 && tl__cb_user != 0)

/*===========================================================================
 * Convenience Macros
 *
 * Note: These macros use __VA_ARGS__ without the ## GCC extension for
 * MSVC portability. The format string is included in __VA_ARGS__.
 *===========================================================================*/

/* These require a `tl_log_ctx_t* log` in scope */

#define TL_LOG_ERROR(...) \
    tl__log(log, TL_LOG_ERROR, __VA_ARGS__)

#define TL_LOG_WARN(...) \
    tl__log(log, TL_LOG_WARN, __VA_ARGS__)

#define TL_LOG_INFO(...) \
    tl__log(log, TL_LOG_INFO, __VA_ARGS__)

#ifdef TL_DEBUG
    #define TL_LOG_DEBUG(...) \
        tl__log(log, TL_LOG_DEBUG, __VA_ARGS__)
    #define TL_LOG_TRACE(...) \
        tl__log(log, TL_LOG_TRACE, __VA_ARGS__)
#else
    #define TL_LOG_DEBUG(...) ((void)0)
    #define TL_LOG_TRACE(...) ((void)0)
#endif

/*===========================================================================
 * Global Log Macros (for use before instance is created)
 *===========================================================================*/

/* These use a static null log context - effectively disabled */
#define TL_LOG_STATIC_ERROR(...) ((void)0)
#define TL_LOG_STATIC_WARN(...)  ((void)0)

#endif /* TL_LOG_H */
