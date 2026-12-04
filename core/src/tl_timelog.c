#include "timelog/timelog.h"
#include "internal/tl_defs.h"
#include "internal/tl_alloc.h"
#include "internal/tl_log.h"
#include "internal/tl_sync.h"
#include "internal/tl_search.h"
#include "internal/tl_locks.h"
#include "internal/tl_math.h"
#include "internal/tl_timelog_internal.h"
#include "delta/tl_memtable.h"
#include "delta/tl_memview.h"
#include "delta/tl_memrun.h"
#include "delta/tl_flush.h"
#include "storage/tl_manifest.h"
#include "storage/tl_window.h"
#include "query/tl_snapshot.h"
#include "query/tl_segment_iter.h"
#include "query/tl_plan.h"
#include "query/tl_merge_iter.h"
#include "query/tl_filter.h"
#include "query/tl_point.h"
#include "query/tl_segment_range.h"
#include "query/tl_count.h"
#include "maint/tl_compaction.h"
#include "maint/tl_adaptive.h"

#include <string.h>

/* Common precondition check for public API functions. There is no "closed"
 * check: tl_close() frees the instance, so any later call is a use after
 * free that no flag inside the freed struct could report (F-038). Inside the
 * caller's log_fn or allocator functions every call is refused (F-337): they
 * may run under an engine lock that the call would take again. */
#define TL_CHECK_OPEN(tl) \
    do { \
        if ((tl) == NULL) return TL_EINVAL; \
        if (TL_IN_USER_CB()) return TL_ESTATE; \
    } while (0)

/* The log this thread runs a callback of: set around every on_drop_handle
 * loop, here and in tl_compact_one. While it is set, tl_flush,
 * tl_maint_step, tl_maint_stop and tl_close refuse a call on any log
 * (F-337): a flush fires its drops under flush_mu, which the first two would
 * take again; a worker cannot join itself, and a failed join left it
 * STOPPING for good, so tl_close aborted; a close would free the log under
 * the code that called the callback. Any log, not only this one: a drop that
 * enters a second log may fire that log's drops, whose own calls would come
 * back to this one. Appends, deletes and reads stay allowed. The caller's
 * log_fn and allocator functions, a worker's included, are counted in
 * tl__cb_user instead (tl_log.h), where every call is refused. */
TL_THREAD_LOCAL const tl_timelog_t* tl__cb_tl = NULL;

/*===========================================================================
 * Iterator Structure
 *
 * Wraps the query plan, K-way merge, and tombstone filter behind a single
 * forward iterator. Range mode uses the plan/kmerge/filter trio; point mode
 * skips them in favour of an eager lookup result.
 *===========================================================================*/

struct tl_iter {
    /* Range-mode state: plan owns sources and tombstones. */
    tl_plan_t           plan;
    tl_kmerge_iter_t    kmerge;
    tl_filter_iter_t    filter;

    /* Point-mode state: eagerly materialised match set. */
    tl_point_result_t   point_result;
    size_t              point_idx;

    /* Snapshot pins the underlying manifest/memview for the iterator's life. */
    tl_snapshot_t*      snapshot;
    tl_alloc_ctx_t*     alloc;

    bool                done;
    bool                initialized;
    bool                point_mode;
};

/*===========================================================================
 * Status Code Strings
 *===========================================================================*/

const char* tl_strerror(tl_status_t s) {
    switch (s) {
        case TL_OK:        return "success";
        case TL_EOF:       return "end of iteration";
        case TL_EINVAL:    return "invalid argument";
        case TL_ESTATE:    return "invalid state";
        case TL_EBUSY:     return "resource busy";
        case TL_ENOMEM:    return "out of memory";
        case TL_EOVERFLOW: return "arithmetic overflow";
        case TL_EINTERNAL: return "internal error";
        default:           return "unknown error";
    }
}

/*===========================================================================
 * Configuration Defaults
 *===========================================================================*/

tl_status_t tl_config_init_defaults(tl_config_t* cfg) {
    if (cfg == NULL) {
        return TL_EINVAL;
    }

    memset(cfg, 0, sizeof(*cfg));

    cfg->time_unit           = TL_TIME_MS;
    cfg->target_page_bytes   = TL_DEFAULT_TARGET_PAGE_BYTES;
    cfg->memtable_max_bytes  = TL_DEFAULT_MEMTABLE_MAX_BYTES;
    cfg->ooo_budget_bytes    = 0;  /* derived: memtable_max_bytes / 10 */
    cfg->sealed_max_runs     = TL_DEFAULT_SEALED_MAX_RUNS;
    cfg->sealed_wait_ms      = TL_DEFAULT_SEALED_WAIT_MS;
    cfg->maintenance_wakeup_ms = 0;  /* 0 = default (100ms) in normalize */
    cfg->max_delta_segments     = TL_DEFAULT_MAX_DELTA_SEGMENTS;
    cfg->window_size            = 0;    /* 0 = sized from the data (CP6d) */
    cfg->window_origin          = 0;
    cfg->delete_debt_threshold  = 0.0;  /* disabled */
    cfg->compaction_target_bytes = 0;
    cfg->max_compaction_inputs   = 0;
    cfg->max_compaction_windows  = 0;
    cfg->maintenance_mode = TL_MAINT_BACKGROUND;
    cfg->log_level = TL_LOG_INFO;

    return TL_OK;
}

/* struct tl_timelog is defined in tl_timelog_internal.h */

/*===========================================================================
 * Internal Validation
 *===========================================================================*/

/** Validate configuration values. Enums are cast to int so that negative
 *  values supplied via the C ABI are rejected rather than coerced. */
static tl_status_t validate_config(const tl_config_t* cfg) {
    TL_ASSERT(cfg != NULL);

    if ((int)cfg->time_unit < (int)TL_TIME_S ||
        (int)cfg->time_unit > (int)TL_TIME_NS) {
        return TL_EINVAL;
    }

    /* Byte sizes are 0 (the default) or at least 256: below that a page
     * degenerates and a memtable or OOO budget seals on (almost) every
     * append. The sealed queue is allocated at open, hence its cap (F-153). */
    const size_t min_bytes = TL_RECORD_SIZE * TL_MIN_PAGE_ROWS;
    if ((cfg->target_page_bytes > 0 && cfg->target_page_bytes < min_bytes) ||
        (cfg->memtable_max_bytes > 0 && cfg->memtable_max_bytes < min_bytes) ||
        (cfg->ooo_budget_bytes > 0 && cfg->ooo_budget_bytes < min_bytes) ||
        cfg->sealed_max_runs > TL_MAX_SEALED_RUNS) {
        return TL_EINVAL;
    }

    if ((int)cfg->maintenance_mode < (int)TL_MAINT_DISABLED ||
        (int)cfg->maintenance_mode > (int)TL_MAINT_BACKGROUND) {
        return TL_EINVAL;
    }

    /* Written so that NaN fails too: every comparison with NaN is false. */
    if (!(cfg->delete_debt_threshold >= 0.0 && cfg->delete_debt_threshold <= 1.0)) {
        return TL_EINVAL;
    }

    if (cfg->window_size < 0) {
        return TL_EINVAL;
    }

    if (cfg->log_level != TL_LOG_NONE &&
        ((int)cfg->log_level < (int)TL_LOG_ERROR ||
         (int)cfg->log_level > (int)TL_LOG_TRACE)) {
        return TL_EINVAL;
    }

    tl_status_t adapt_st = tl_adaptive_config_validate(&cfg->adaptive);
    if (adapt_st != TL_OK) {
        return adapt_st;
    }

    /* A custom allocator is all or nothing: no hook at all (libc), or
     * malloc_fn, realloc_fn and free_fn together. calloc_fn is optional
     * (emulated with malloc + memset); realloc cannot be emulated without the
     * old size. A partial set used to fall back to libc silently (F-113). */
    const tl_allocator_t* a = &cfg->allocator;
    if ((a->malloc_fn != NULL || a->calloc_fn != NULL ||
         a->realloc_fn != NULL || a->free_fn != NULL) &&
        (a->malloc_fn == NULL || a->realloc_fn == NULL || a->free_fn == NULL)) {
        return TL_EINVAL;
    }

    return TL_OK;
}

/**
 * Resolve zero-valued fields to their defaults. Base fields must be filled in
 * before derived ones (window size and OOO budget read from them).
 */
static void normalize_config(tl_timelog_t* tl) {
    tl_config_t* cfg = &tl->config;

    if (cfg->target_page_bytes == 0)
        cfg->target_page_bytes = TL_DEFAULT_TARGET_PAGE_BYTES;
    if (cfg->memtable_max_bytes == 0)
        cfg->memtable_max_bytes = TL_DEFAULT_MEMTABLE_MAX_BYTES;
    if (cfg->sealed_max_runs == 0)
        cfg->sealed_max_runs = TL_DEFAULT_SEALED_MAX_RUNS;
    if (cfg->max_delta_segments == 0)
        cfg->max_delta_segments = TL_DEFAULT_MAX_DELTA_SEGMENTS;

    /* Derived defaults (depend on base config resolved above). */
    tl->effective_window_size = (cfg->window_size == 0)
        ? tl_window_default_size(cfg->time_unit) : cfg->window_size;
    tl_grid_init(&tl->grid, tl->effective_window_size, cfg->window_origin);
    tl->effective_ooo_budget = (cfg->ooo_budget_bytes == 0)
        ? cfg->memtable_max_bytes / 10 : cfg->ooo_budget_bytes;

    if (cfg->maintenance_wakeup_ms == 0)
        cfg->maintenance_wakeup_ms = TL_DEFAULT_MAINTENANCE_WAKEUP_MS;
}

/*===========================================================================
 * Lock Initialization Helpers
 *===========================================================================*/

static tl_status_t init_locks(tl_timelog_t* tl) {
    tl_status_t s;

    /* Goto-cleanup ladder (house pattern): each label tears down exactly
     * the primitives initialised before the failed step, in reverse order. */
    s = tl_mutex_init(&tl->writer_mu);
    if (s != TL_OK) return s;

    s = tl_mutex_init(&tl->flush_mu);
    if (s != TL_OK) goto fail_flush_mu;

    s = tl_cond_init(&tl->publish_done);
    if (s != TL_OK) goto fail_publish_done;

    s = tl_mutex_init(&tl->maint_mu);
    if (s != TL_OK) goto fail_maint_mu;

    s = tl_cond_init(&tl->maint_cond);
    if (s != TL_OK) goto fail_maint_cond;

    s = tl_mutex_init(&tl->memtable_mu);
    if (s != TL_OK) goto fail_memtable_mu;

    s = tl_cond_init(&tl->memtable_cond);
    if (s != TL_OK) goto fail_memtable_cond;

    return TL_OK;

fail_memtable_cond:
    tl_mutex_destroy(&tl->memtable_mu);
fail_memtable_mu:
    tl_cond_destroy(&tl->maint_cond);
fail_maint_cond:
    tl_mutex_destroy(&tl->maint_mu);
fail_maint_mu:
    tl_cond_destroy(&tl->publish_done);
fail_publish_done:
    tl_mutex_destroy(&tl->flush_mu);
fail_flush_mu:
    tl_mutex_destroy(&tl->writer_mu);
    return s;
}

static void destroy_locks(tl_timelog_t* tl) {
    tl_cond_destroy(&tl->memtable_cond);
    tl_mutex_destroy(&tl->memtable_mu);
    tl_cond_destroy(&tl->maint_cond);
    tl_mutex_destroy(&tl->maint_mu);
    tl_cond_destroy(&tl->publish_done);
    tl_mutex_destroy(&tl->flush_mu);
    tl_mutex_destroy(&tl->writer_mu);
}

/*===========================================================================
 * Lifecycle Implementation
 *===========================================================================*/

tl_status_t tl_open(const tl_config_t* cfg, tl_timelog_t** out) {
    tl_status_t status;
    tl_timelog_t* tl = NULL;
    tl_config_t default_cfg;

    if (out == NULL) {
        return TL_EINVAL;
    }
    *out = NULL;

    if (cfg == NULL) {
        tl_config_init_defaults(&default_cfg);
        cfg = &default_cfg;
    }

    status = validate_config(cfg);
    if (status != TL_OK) {
        return status;
    }
    if (cfg->log_fn != NULL || cfg->allocator.malloc_fn != NULL) {
        tl_atomic_store_relaxed_u32(&tl__cb_user_any, 1);  /* see TL_IN_USER_CB */
    }

    tl_alloc_ctx_t temp_alloc;
    tl__alloc_init(&temp_alloc, &cfg->allocator);

    tl = TL_NEW(&temp_alloc, tl_timelog_t);
    if (tl == NULL) {
        tl__alloc_destroy(&temp_alloc);
        return TL_ENOMEM;
    }

    memset(tl, 0, sizeof(*tl));
    tl->config = *cfg;
    tl->owner_pid = tl_process_id();
    tl__alloc_init(&tl->alloc, &cfg->allocator);
    tl__log_init(&tl->log, cfg->log_fn, cfg->log_ctx, cfg->log_level);
    normalize_config(tl);

    status = init_locks(tl);
    if (status != TL_OK) {
        goto fail_locks;
    }

    status = tl_memtable_init(&tl->memtable,
                               &tl->alloc,
                               tl->config.memtable_max_bytes,
                               tl->effective_ooo_budget,
                               tl->config.sealed_max_runs);
    if (status != TL_OK) {
        goto fail_memtable;
    }
    tl->op_seq = 0;

    status = tl_manifest_create(&tl->alloc, &tl->manifest);
    if (status != TL_OK) {
        goto fail_manifest;
    }
    tl->next_gen = 1;
    tl->memview_cache = NULL;
    tl->memview_cache_epoch = 0;

    tl_atomic_init_u32(&tl->snapshot_count, 0);

    tl_atomic_init_u64(&tl->seals_total, 0);
    tl_atomic_init_u64(&tl->ooo_budget_hits, 0);
    tl_atomic_init_u64(&tl->backpressure_waits, 0);
    tl_atomic_init_u64(&tl->flushes_total, 0);
    tl_atomic_init_u64(&tl->compactions_total, 0);
    tl_atomic_init_u64(&tl->compaction_retries, 0);
    tl_atomic_init_u64(&tl->compaction_publish_ebusy, 0);
    tl_atomic_init_u64(&tl->compaction_select_calls, 0);
    tl_atomic_init_u64(&tl->compaction_select_l0_inputs, 0);
    tl_atomic_init_u64(&tl->compaction_select_l1_inputs, 0);
    tl_atomic_init_u64(&tl->compaction_select_no_work, 0);
    tl_atomic_init_u64(&tl->maint_failures, 0);

    tl->maint_state = TL_WORKER_STOPPED;
    tl->maint_shutdown = false;
    tl->flush_pending = false;
    tl->compact_pending = false;
    tl_atomic_init_u32(&tl->maint_running, 0);
    tl_atomic_init_u32(&tl->publish_waiting, 0);

    /* The grid freezes at the warm-up's end (tl_compact_one); until then a
     * window change starts an epoch, so L1 keeps its windows (C-10). */
    tl->window_grid_frozen = (tl_manifest_l1_count(tl->manifest) > 0);

    if (tl->config.maintenance_mode == TL_MAINT_BACKGROUND) {
        status = tl_maint_start(tl);
        if (status != TL_OK) {
            goto fail_worker;
        }
    }

    tl_log_ctx_t* log = &tl->log;
    TL_LOG_INFO("timelog opened: time_unit=%d, page_bytes=%zu, memtable_bytes=%zu",
                (int)tl->config.time_unit,
                tl->config.target_page_bytes,
                tl->config.memtable_max_bytes);

    *out = tl;
    return TL_OK;

    /* Failure ladder: tear everything we just built back down, in reverse
     * order of construction, so tl_open() leaves no half-initialised state. */
fail_worker:
    tl_manifest_release(tl->manifest);
fail_manifest:
    tl_memtable_destroy(&tl->memtable);
fail_memtable:
    destroy_locks(tl);
fail_locks:
    tl__alloc_destroy(&tl->alloc);
    TL__USER_CALL(&temp_alloc, temp_alloc.alloc.free_fn(temp_alloc.alloc.ctx, tl));
    return status;
}

void tl_close(tl_timelog_t* tl) {
    if (tl == NULL) {
        return;
    }

    tl_log_ctx_t* log = &tl->log;

    /* fork() child: the inherited locks may be held, or waited on, by parent
     * threads that do not exist here, so stopping, destroying or freeing could
     * block forever (pthread_cond_destroy did, F-030). Leave it all to process
     * exit. */
    if (tl->owner_pid != tl_process_id()) {
        return;
    }

    if (tl__cb_tl != NULL || tl__cb_user != 0) {
        TL_LOG_ERROR("tl_close: called from a callback, or after a longjmp out "
                     "of one, where no log may be closed: refused, the log stays open");
        return;
    }

    /* A snapshot the caller still holds borrows this log's allocator, which a
     * close frees with the log (F-347). Looked at before the worker is
     * stopped, so a refused close changes nothing: release the snapshots and
     * close again. The assertion is under TL_DEBUG only: in a release build
     * TL_ASSERT is TL_ASSUME, which would let the compiler drop this branch
     * (F-112). */
    uint32_t outstanding = tl_atomic_load_relaxed_u32(&tl->snapshot_count);
    if (outstanding != 0) {
        TL_LOG_ERROR("tl_close: %u snapshot(s) not released; release every snapshot "
                     "before tl_close(): refused, nothing was freed and the log stays open",
                     (unsigned)outstanding);
#ifdef TL_DEBUG
        TL_ASSERT_MSG(outstanding == 0,
            "tl_close() called with outstanding snapshots - caller must release all snapshots first");
#endif
        return;
    }

    TL_LOG_INFO("timelog closing");

    /* Stop the background worker before tearing down state it might touch.
     * tl_close() is not thread-safe; TL_EBUSY here means another thread is
     * already stopping the worker, so continuing would free state before
     * quiescence. Any non-OK stop result is therefore a hard lifecycle
     * violation, not a recoverable close outcome. */
    tl_status_t stop_st = tl_maint_stop(tl);
    if (stop_st != TL_OK) {
        TL_LOG_ERROR("tl_close: worker stop failed (%s), aborting to prevent corruption",
                     tl_strerror(stop_st));
        abort();
    }

    /* Contract: on_drop_handle fires only for tombstone-driven physical
     * deletes, at a seal, flush or compaction (F-029). Records still present at
     * close are NOT surfaced; the binding layer must track its own references. */
    if (tl->manifest != NULL) {
        tl_manifest_release(tl->manifest);
        tl->manifest = NULL;
    }

    if (tl->memview_cache != NULL) {
        tl_memview_shared_release(tl->memview_cache);
        tl->memview_cache = NULL;
    }

    tl_memtable_destroy(&tl->memtable);
    destroy_locks(tl);

    /* Copy the allocator out before destroying the embedded context: we need
     * a valid free_fn to release the tl_timelog_t struct itself. */
    tl_alloc_ctx_t alloc = tl->alloc;

    tl__alloc_destroy(&tl->alloc);
    TL__USER_CALL(&alloc, alloc.alloc.free_fn(alloc.alloc.ctx, tl));
}

/*===========================================================================
 * Write Path Implementation
 *===========================================================================*/

/* Forward declaration: the write path requests flushes after dropping
 * writer_mu, but the definition lives with the maintenance plumbing below. */
static void tl__maint_request_flush(tl_timelog_t* tl);
static void tl__maint_request_compact(tl_timelog_t* tl);

/* Drop the cached memview before the memtable or its sealed queue changes.
 * The change makes it stale anyway (the epoch moves on), but while it lives
 * it shares the active buffers, so the writer would copy them to grow or
 * seal (F-043), and it pins a popped memrun until the next snapshot (F-161).
 * Under writer_mu: a reference drop, the memview's destruction when it was
 * the last one. */
static void tl__drop_memview_cache(tl_timelog_t* tl) {
    if (tl->memview_cache != NULL) {
        tl_memview_shared_release(tl->memview_cache);
        tl->memview_cache = NULL;
    }
}

static void tl__emit_drop_callbacks(tl_timelog_t* tl,
                                    tl_record_t* dropped,
                                    size_t dropped_len) {
    if (dropped_len > 0 && tl->config.on_drop_handle != NULL) {
        const tl_timelog_t* outer = tl__cb_tl;
        tl__cb_tl = tl;
        for (size_t i = 0; i < dropped_len; i++) {
            tl->config.on_drop_handle(tl->config.on_drop_ctx,
                                      dropped[i].ts,
                                      dropped[i].handle);
        }
        tl__cb_tl = outer;
    }
    if (dropped != NULL) {
        tl__free(&tl->alloc, dropped);
    }
}

static tl_status_t tl__next_op_seq(tl_timelog_t* tl, tl_seq_t* out) {
    TL_ASSERT(tl != NULL);
    TL_ASSERT(out != NULL);
    if (tl->op_seq == UINT64_MAX) {
        return TL_EOVERFLOW;
    }
    tl->op_seq++;
    *out = tl->op_seq;
    return TL_OK;
}

static bool tl__inc_ts_safe(tl_ts_t ts, tl_ts_t* next) {
    TL_ASSERT(next != NULL);
    if (ts == TL_TS_MAX) {
        return false;
    }
    *next = ts + 1;
    return true;
}

static void tl__range_end_from_inclusive_max(tl_ts_t max_inclusive,
                                              tl_ts_t* t2,
                                              bool* t2_unbounded) {
    TL_ASSERT(t2 != NULL);
    TL_ASSERT(t2_unbounded != NULL);
    *t2_unbounded = !tl__inc_ts_safe(max_inclusive, t2);
    if (*t2_unbounded) {
        *t2 = 0;
    }
}

/**
 * Single seal attempt shared by both tries in handle_seal_with_backpressure.
 * On TL_OK: transfers the dropped-record buffer to the caller and requests
 * a worker wake-up. On failure: frees any partial drop buffer and returns
 * the raw seal status for the caller to map.
 */
static tl_status_t try_seal_once(tl_timelog_t* tl,
                                 bool* need_signal,
                                 tl_record_t** out_dropped,
                                 size_t* out_dropped_len) {
    tl_record_t* dropped = NULL;
    size_t dropped_len = 0;
    tl__drop_memview_cache(tl);   /* a reader may have filled it while we waited */
    tl_status_t seal_st = tl_memtable_seal_ex(&tl->memtable,
                                               &tl->memtable_mu,
                                               NULL,
                                               tl->op_seq,
                                               &dropped,
                                               &dropped_len);
    if (seal_st == TL_OK) {
        tl_atomic_inc_u64(&tl->seals_total);
        *need_signal = true;
        *out_dropped = dropped;
        *out_dropped_len = dropped_len;
        return TL_OK;
    }

    if (dropped != NULL) {
        tl__free(&tl->alloc, dropped);
    }
    return seal_st;
}

/**
 * Seal the active run if the memtable is full, applying backpressure when
 * the sealed-run queue has no room.
 *
 * Called with writer_mu held; returns with writer_mu held. May temporarily
 * drop writer_mu to wait on memtable_cond — this respects the lock order
 * (writer_mu must never be held while acquiring memtable_mu for a wait).
 *
 * Signalling is deferred: the worker is woken only after writer_mu is
 * released, because maint_mu sits to the left of writer_mu in the lock
 * order. The caller must observe *need_signal and call
 * tl__maint_request_flush() outside the writer_mu critical section.
 *
 * @param tl          Engine instance.
 * @param need_signal Out: true if the caller should wake the worker.
 * @return TL_OK on success or no-op; TL_EBUSY signals that the original write
 *         already succeeded but back-end work could not be enqueued — the
 *         caller must not retry the write, as the record is already in the log.
 */
static tl_status_t handle_seal_with_backpressure(tl_timelog_t* tl,
                                                  bool* need_signal,
                                                  tl_record_t** out_dropped,
                                                  size_t* out_dropped_len) {
    TL_ASSERT(out_dropped != NULL);
    TL_ASSERT(out_dropped_len != NULL);

    *need_signal = false;
    *out_dropped = NULL;
    *out_dropped_len = 0;

    if (!tl_memtable_should_seal(&tl->memtable)) {
        return TL_OK;
    }

    if (tl_memtable_ooo_budget_exceeded(&tl->memtable)) {
        tl_atomic_inc_u64(&tl->ooo_budget_hits);
    }

    tl_status_t seal_st = try_seal_once(tl, need_signal,
                                        out_dropped, out_dropped_len);
    if (seal_st == TL_OK) {
        return TL_OK;
    }

    if (seal_st != TL_EBUSY) {
        /* Any non-queue-full failure (e.g. ENOMEM during the seal) is
         * remapped to EBUSY: the write itself already succeeded, so we
         * must not let the caller retry it. EBUSY is the contractual
         * signal for "the record is in, but back-end work is degraded". */
        return TL_EBUSY;
    }

    /* No worker runs (manual mode, or stopped): nothing can free a slot, so
     * waiting would only stall the writer for sealed_wait_ms (F-031). A stop
     * that lands during a wait ends it.
     * sealed_wait_ms == 0: no wait and no count; a caller that waits does so
     * in tl_wait_backpressure, which counts the event once (F-003). */
    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0 ||
        tl->config.sealed_wait_ms == 0) {
        return TL_EBUSY;
    }

    /* Background mode: release writer_mu, wait for the worker to free a
     * sealed-queue slot, then re-acquire writer_mu and retry. Dropping the
     * writer lock is mandatory — the worker needs to publish a flushed
     * segment, which itself requires writer_mu. */
    tl_atomic_inc_u64(&tl->backpressure_waits);
    TL_UNLOCK_WRITER(tl);

    TL_LOCK_MEMTABLE(tl);
    bool have_space = tl_memtable_wait_for_space(&tl->memtable,
                                                   &tl->memtable_mu,
                                                   &tl->memtable_cond,
                                                   tl->config.sealed_wait_ms,
                                                   &tl->maint_running);
    TL_UNLOCK_MEMTABLE(tl);

    TL_LOCK_WRITER(tl);

    if (!have_space) {
        return TL_EBUSY;
    }

    seal_st = try_seal_once(tl, need_signal, out_dropped, out_dropped_len);
    if (seal_st == TL_OK) {
        return TL_OK;
    }

    /* Write succeeded but seal could not complete. Return EBUSY rather than
     * the inner error so the caller does not retry an already-applied write. */
    return TL_EBUSY;
}

/**
 * Shared write-path epilogue for the four write entrypoints and the seal of
 * tl_wait_backpressure.
 *
 * Called with writer_mu held; releases it. Seal/backpressure decisions
 * happen under writer_mu, but condvar signalling and user callbacks run
 * after it is released — the lock order forbids taking maint_mu under
 * writer_mu, and on_drop_handle may call into arbitrary user code. The
 * deferred order (unlock -> flush request -> drop callbacks) is contract.
 *
 * @param insert_st TL_OK or TL_EBUSY from the insert (EBUSY means the
 *        write IS committed — never retried, never rolled back), kept in
 *        tl->insert_busy for tl_wait_backpressure, which passes it back.
 *        Since handle_seal_with_backpressure returns only TL_OK/TL_EBUSY,
 *        the combine below reduces to `return seal_st` when insert_st is
 *        TL_OK, matching the delete entrypoints exactly.
 *
 * Kept small and static so it inlines; the append hot path is
 * benchmark-gated (audit C3).
 */
static tl_status_t tl__finish_write(tl_timelog_t* tl, tl_status_t insert_st) {
    bool need_signal = false;
    tl_record_t* dropped = NULL;
    size_t dropped_len = 0;

    tl_status_t seal_st = handle_seal_with_backpressure(tl, &need_signal,
                                                        &dropped, &dropped_len);
    tl->insert_busy = insert_st == TL_EBUSY;

    TL_UNLOCK_WRITER(tl);

    if (need_signal) {
        tl__maint_request_flush(tl);
    }
    tl__emit_drop_callbacks(tl, dropped, dropped_len);

    if (insert_st == TL_EBUSY || seal_st == TL_EBUSY) {
        return TL_EBUSY;
    }

    return seal_st;
}

tl_status_t tl_append(tl_timelog_t* tl, tl_ts_t ts, tl_handle_t handle) {
    TL_CHECK_OPEN(tl);
    if (ts == TL_TS_MAX) {
        return TL_EINVAL;   /* D5: no delete could reach it (F-010) */
    }

    TL_LOCK_WRITER(tl);

    tl_seq_t seq = 0;
    tl_status_t seq_st = tl__next_op_seq(tl, &seq);
    if (seq_st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return seq_st;
    }
    tl__drop_memview_cache(tl);
    tl_status_t insert_st = tl_memtable_insert(&tl->memtable, ts, handle, seq);
    if (insert_st != TL_OK && insert_st != TL_EBUSY) {
        TL_UNLOCK_WRITER(tl);
        return insert_st;
    }

    return tl__finish_write(tl, insert_st);
}

tl_status_t tl_append_batch(tl_timelog_t* tl, const tl_record_t* records,
                            size_t n, uint32_t flags) {
    TL_CHECK_OPEN(tl);
    if (n == 0) {
        return TL_OK; /* No-op for empty batch */
    }
    if (records == NULL) {
        return TL_EINVAL;
    }
    if (tl__alloc_would_overflow(n, sizeof(tl_record_t))) {
        return TL_EOVERFLOW;   /* no array holds n records: refused before the scan reads one */
    }
    for (size_t i = 0; i < n; i++) {
        if (records[i].ts == TL_TS_MAX) {
            return TL_EINVAL;   /* D5, as tl_append: the batch stores nothing */
        }
    }

    TL_LOCK_WRITER(tl);

    tl_seq_t seq = 0;
    tl_status_t seq_st = tl__next_op_seq(tl, &seq);
    if (seq_st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return seq_st;
    }
    tl__drop_memview_cache(tl);
    tl_status_t insert_st = tl_memtable_insert_batch(&tl->memtable, records, n,
                                                      flags, seq);
    if (insert_st != TL_OK && insert_st != TL_EBUSY) {
        TL_UNLOCK_WRITER(tl);
        /* All-or-nothing batch semantics: on failure no records are inserted,
         * so the caller may safely retry the entire batch. */
        return insert_st;
    }

    return tl__finish_write(tl, insert_st);
}

tl_status_t tl_delete_range(tl_timelog_t* tl, tl_ts_t t1, tl_ts_t t2) {
    TL_CHECK_OPEN(tl);

    if (t1 == t2) {
        return TL_OK;  /* empty range */
    }
    if (t1 > t2) {
        return TL_EINVAL;
    }

    TL_LOCK_WRITER(tl);

    tl_seq_t seq = 0;
    tl_status_t seq_st = tl__next_op_seq(tl, &seq);
    if (seq_st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return seq_st;
    }
    tl__drop_memview_cache(tl);
    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, t1, t2, seq);
    if (st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return st;
    }

    return tl__finish_write(tl, TL_OK);
}

tl_status_t tl_delete_before(tl_timelog_t* tl, tl_ts_t cutoff) {
    TL_CHECK_OPEN(tl);

    if (cutoff == TL_TS_MIN) {
        return TL_OK;
    }

    TL_LOCK_WRITER(tl);

    tl_seq_t seq = 0;
    tl_status_t seq_st = tl__next_op_seq(tl, &seq);
    if (seq_st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return seq_st;
    }
    tl__drop_memview_cache(tl);
    tl_status_t st = tl_memtable_insert_tombstone(&tl->memtable, TL_TS_MIN, cutoff, seq);
    if (st != TL_OK) {
        TL_UNLOCK_WRITER(tl);
        return st;
    }

    return tl__finish_write(tl, TL_OK);
}

/* The in-write wait of handle_seal_with_backpressure as a call of its own,
 * entered with no engine lock held (F-003). */
tl_status_t tl_wait_backpressure(tl_timelog_t* tl, uint32_t timeout_ms) {
    TL_CHECK_OPEN(tl);

    /* No worker runs: nothing can free a slot (F-031). No seal pending: the
     * write's TL_EBUSY came from its insert (an OOO head flush that failed),
     * not from the sealed queue, so there is nothing to wait for and the
     * TL_EBUSY stands (F-209). Only write calls change the active memtable,
     * and this is one: the check needs no lock. */
    if (tl_atomic_load_relaxed_u32(&tl->maint_running) == 0 ||
        !tl_memtable_should_seal(&tl->memtable)) {
        return TL_EBUSY;
    }

    TL_LOCK_MEMTABLE(tl);
    if (tl->memtable.sealed_len >= tl->memtable.sealed_max_runs) {
        tl_atomic_inc_u64(&tl->backpressure_waits);   /* counted when a wait starts */
    }
    bool have_space = tl_memtable_wait_for_space(&tl->memtable,
                                                   &tl->memtable_mu,
                                                   &tl->memtable_cond,
                                                   timeout_ms,
                                                   &tl->maint_running);
    TL_UNLOCK_MEMTABLE(tl);
    if (!have_space) {
        return TL_EBUSY;
    }

    /* Perform the seal the write could not; same epilogue as a write. A write
     * whose insert was busy too stays busy, as its in-write wait left it in
     * 1.4.0 (F-209). */
    TL_LOCK_WRITER(tl);
    return tl__finish_write(tl, tl->insert_busy ? TL_EBUSY : TL_OK);
}

/*===========================================================================
 * Flush Implementation
 *
 * A flush publishes under flush_mu, and so does a compaction, the only other
 * publisher, so nothing moves the manifest while a flush publishes. Only a
 * compaction rebases (F-044). The writer_mu critical section is the pointer
 * compare, the pointer swap and the memrun pop. All page and segment
 * construction happens off-lock.
 *===========================================================================*/

/**
 * Publish a pre-built L0 segment.
 *
 * Three phases ensure readers see a coherent manifest at all times:
 *   1. Pin the current manifest under writer_mu to obtain a stable base
 *      reference (prevents the manifest pointer from being recycled while
 *      we work off-lock).
 *   2. Build the new manifest off-lock using the manifest builder; all
 *      allocations happen here.
 *   3. Under writer_mu, confirm the manifest pointer still equals our base
 *      (flush_mu rules out anything else); then swap it.
 *      A snapshot capture holds writer_mu as well, so it sees the old or the
 *      new manifest, never a torn intermediate.
 *
 * @return TL_OK     swap succeeded; seg and mr ownership released here.
 *         TL_EINTERNAL  the manifest moved, a bug: flush_mu rules it out.
 *         Other     allocation/build failure. In both, seg is released here
 *                   and mr retained.
 */
static tl_status_t flush_publish(tl_timelog_t* tl, tl_memrun_t* mr, tl_segment_t* seg) {
    tl_status_t st;

    /* Pin the current manifest so it cannot be freed by a racing publisher
     * while we use it as the build base. The acquired ref is released once
     * we either succeed or have decided to abort the publication attempt. */
    TL_LOCK_WRITER(tl);
    tl_manifest_t* base = tl->manifest;
    tl_manifest_acquire(base);
    TL_UNLOCK_WRITER(tl);

    /* Build the new manifest off-lock. All allocation lives here, so writers
     * remain unblocked and the eventual swap is allocation-free. */
    tl_manifest_builder_t builder;
    tl_manifest_builder_init(&builder, &tl->alloc, base);
    st = tl_manifest_builder_add_l0(&builder, seg);
    if (st != TL_OK) {
        tl_manifest_builder_destroy(&builder);
        tl_manifest_release(base);
        tl_segment_release(seg);
        return st;
    }

    tl_manifest_t* new_manifest = NULL;
    st = tl_manifest_builder_build(&builder, &new_manifest);
    tl_manifest_builder_destroy(&builder);
    if (st != TL_OK) {
        tl_manifest_release(base);
        tl_segment_release(seg);
        return st;
    }

    /* Compare and swap. Every publisher holds flush_mu, as this flush does, so
     * the compare can only fail on a bug: a conflict here is nothing to retry. */
    TL_LOCK_WRITER(tl);

    if (tl->manifest != base) {
        TL_UNLOCK_WRITER(tl);
        tl_manifest_release(new_manifest);
        tl_manifest_release(base);
        tl_segment_release(seg);
        return TL_EINTERNAL;
    }

    tl_manifest_t* old = tl->manifest;
    tl->manifest = new_manifest;

    /* The memrun pop happens in the same writer_mu hold as the manifest swap,
     * and a snapshot capture holds writer_mu too. This is the invariant that
     * prevents a reader from counting a record twice (once in the new segment
     * and once in the still-queued memrun) or zero times (segment not yet
     * visible, memrun already popped). Both transitions are
     * observed atomically. */
    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */
    TL_LOCK_MEMTABLE(tl);
    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);
    TL_UNLOCK_MEMTABLE(tl);
    TL_UNLOCK_WRITER(tl);

    tl_manifest_release(base);
    tl_manifest_release(old);
    tl_memrun_release(mr);
    tl_segment_release(seg);  /* Builder retained its own reference. */

    tl_atomic_inc_u64(&tl->flushes_total);
    return TL_OK;
}

static void flush_discard_memrun(tl_timelog_t* tl, tl_memrun_t* mr) {
    TL_ASSERT(tl != NULL);
    TL_ASSERT(mr != NULL);

    TL_LOCK_WRITER(tl);
    tl__drop_memview_cache(tl);   /* it pins the popped memrun (F-161) */
    TL_LOCK_MEMTABLE(tl);
    tl_memtable_pop_oldest(&tl->memtable, &tl->memtable_cond);
    TL_UNLOCK_MEMTABLE(tl);
    TL_UNLOCK_WRITER(tl);

    tl_memrun_release(mr);
    tl_atomic_inc_u64(&tl->flushes_total);
}

#ifdef TL_TEST_HOOKS
/* Test-only failpoint: when non-zero, every flush fails with this status
 * before it does any work. Atomic: the worker reads it while a test writes it. */
tl_atomic_u32 tl_test_flush_fail_status = 0;
#endif

/**
 * Build an L0 segment from a single memrun and publish it.
 *
 * Ownership: on success the memrun is released here (its data is now in the
 * published segment). On failure the caller is responsible for releasing mr.
 */
static tl_status_t flush_one_memrun(tl_timelog_t* tl, tl_memrun_t* mr) {
    TL_ASSERT(tl != NULL);
    TL_ASSERT(mr != NULL);

    tl_status_t st;

#ifdef TL_TEST_HOOKS
    st = (tl_status_t)tl_atomic_load_relaxed_u32(&tl_test_flush_fail_status);
    if (st != TL_OK) {
        return st;
    }
#endif

    /* The 32-bit generation grows with each flush and compaction step, empty
     * steps and most failed attempts too, and wraps: below the wrap a newer
     * segment has a higher one. It orders only records of equal timestamp
     * across sources, and L0 keeps publication order (F-350). Allocate under
     * writer_mu so concurrent flush/compact paths see a consistent counter. */
    TL_LOCK_WRITER(tl);
    uint32_t gen = tl->next_gen++;
    TL_UNLOCK_WRITER(tl);

    /* Acquire a snapshot to read the current tombstone set: records covered
     * by tombstones are physically dropped during flush rather than copied
     * into the new segment. */
    tl_snapshot_t* snap = NULL;
    st = tl_snapshot_acquire_internal(tl, &tl->alloc, &snap);
    if (st != TL_OK) {
        return st;
    }

    tl_intervals_t tombs;
    tl_intervals_init(&tombs, &tl->alloc);

    tl_ts_t min_ts = tl_memrun_min_ts(mr);
    tl_ts_t max_ts = tl_memrun_max_ts(mr);
    tl_ts_t t2 = max_ts + 1;   /* D5: no record, and no bounded delete, at TL_TS_MAX */

    st = tl_snapshot_collect_tombstones(snap, &tombs,
                                        min_ts, t2, false);
    if (st != TL_OK) {
        tl_intervals_destroy(&tombs);
        tl_snapshot_release_internal(snap);
        return st;
    }

    if (!tl_intervals_is_empty(&tombs)) {
        tl_intervals_clip(&tombs, min_ts, t2);
    }

    /* Segment construction runs entirely off-lock; only the final manifest
     * swap in flush_publish() re-enters writer_mu. */
    tl_flush_ctx_t ctx = {
        .alloc = &tl->alloc,
        .target_page_bytes = tl->config.target_page_bytes,
        .generation = gen,
        .applied_seq = tl_snapshot_seq(snap),
        .tombs = tl_intervals_as_imm(&tombs),
        .collect_drops = (tl->config.on_drop_handle != NULL)
    };

    tl_segment_t* seg = NULL;
    tl_record_t* dropped = NULL;
    size_t dropped_len = 0;
    st = tl_flush_build(&ctx, mr, &seg, &dropped, &dropped_len);
    tl_intervals_destroy(&tombs);
    tl_snapshot_release_internal(snap);
    if (st != TL_OK) {
        return st;  /* mr retained for the caller to release. */
    }

    if (seg == NULL) {
        flush_discard_memrun(tl, mr);
        tl__emit_drop_callbacks(tl, dropped, dropped_len);
        return TL_OK;
    }

    st = flush_publish(tl, mr, seg);
    if (st == TL_OK) {
        tl__emit_drop_callbacks(tl, dropped, dropped_len);
    } else if (dropped != NULL) {
        /* Publish failed: records were never published, so no drop
         * callbacks by contract — free only. */
        tl__free(&tl->alloc, dropped);
    }
    return st;
}

/* Called holding flush_mu before each memrun of a tl_flush(): a compaction
 * publish that asked for flush_mu goes first (F-214). flush_mu is not fair: a
 * flusher that took it again before the woken publish ran kept the publish
 * waiting for thousands of flushes while L0 grew. The wait gives flush_mu up,
 * so the caller reads its state (the memrun to flush) after it. tl__flush_one
 * needs no wait: the worker publishes on its own thread, and the contract
 * serializes tl_maint_step with the other maintenance calls. */
static void flush_let_publish_first(tl_timelog_t* tl) {
    while (tl_atomic_load_u32(&tl->publish_waiting, TL_MO_SEQ_CST) != 0) {
        tl_cond_wait(&tl->publish_done, &tl->flush_mu);
    }
}

/*===========================================================================
 * tl__flush_one
 *
 * Maintenance-thread entry point: pop the oldest sealed memrun, build an L0
 * segment and publish it.
 *===========================================================================*/
static tl_status_t tl__flush_one(tl_timelog_t* tl) {
    TL_ASSERT(tl != NULL);

    TL_LOCK_FLUSH(tl);

    tl_memrun_t* mr = NULL;
    TL_LOCK_MEMTABLE(tl);
    tl_status_t st = tl_memtable_peek_oldest(&tl->memtable, &mr);
    TL_UNLOCK_MEMTABLE(tl);

    if (st != TL_OK || mr == NULL) {
        TL_UNLOCK_FLUSH(tl);
        return TL_EOF;
    }

    st = flush_one_memrun(tl, mr);
    if (st != TL_OK) {
        tl_memrun_release(mr);
    }

    TL_UNLOCK_FLUSH(tl);
    return st;
}

tl_status_t tl_flush(tl_timelog_t* tl) {
    TL_CHECK_OPEN(tl);
    if (tl__cb_tl != NULL) {
        return TL_ESTATE;  /* from a callback of a log: see tl__cb_tl */
    }

    tl_status_t st;

    TL_LOCK_FLUSH(tl);

    /* Drain semantics: seal the active run if non-empty, then flush every
     * sealed memrun. Repeat until both the active run and the sealed queue
     * are empty, so on return all data is durably in segments. */
    for (;;) {
        flush_let_publish_first(tl);
        tl_record_t* seal_dropped = NULL;
        size_t seal_dropped_len = 0;

        TL_LOCK_WRITER(tl);
        bool need_seal = !tl_memtable_is_active_empty(&tl->memtable);
        if (need_seal) {
            /* MUST be the drop-collecting seal: sealing applies the active
             * tombstone set, physically eliding covered memtable records.
             * The non-collecting variant silently discarded their handles
             * here, permanently leaking the bound Python payloads under the
             * natural retention order cutoff() -> flush() (records that
             * never reached a segment have no other drop path). v1.2 bug,
             * found by the v1.3 usability lab's TTL-cache persona. */
            tl__drop_memview_cache(tl);
            st = tl_memtable_seal_ex(&tl->memtable,
                                     &tl->memtable_mu,
                                     NULL,
                                     tl->op_seq,
                                     &seal_dropped,
                                     &seal_dropped_len);
            if (st != TL_OK && st != TL_EBUSY) {
                TL_UNLOCK_WRITER(tl);
                tl__emit_drop_callbacks(tl, seal_dropped, seal_dropped_len);
                TL_UNLOCK_FLUSH(tl);
                return st;
            }
            if (st == TL_OK) {
                tl_atomic_inc_u64(&tl->seals_total);
            }
        }
        TL_UNLOCK_WRITER(tl);

        /* Fire outside writer_mu (callbacks are engine-lock-free by
         * contract: the binding only mallocs + pushes a lock-free node). */
        tl__emit_drop_callbacks(tl, seal_dropped, seal_dropped_len);

        tl_memrun_t* mr = NULL;
        TL_LOCK_MEMTABLE(tl);
        st = tl_memtable_peek_oldest(&tl->memtable, &mr);
        TL_UNLOCK_MEMTABLE(tl);

        if (st != TL_OK || mr == NULL) {
            TL_LOCK_WRITER(tl);
            bool active_empty = tl_memtable_is_active_empty(&tl->memtable);
            TL_UNLOCK_WRITER(tl);

            if (active_empty) {
                break;
            }
            continue;
        }

        st = flush_one_memrun(tl, mr);
        if (st != TL_OK) {
            tl_memrun_release(mr);
            TL_UNLOCK_FLUSH(tl);
            /* FW-1: the memrun stays queued, maybe this call's own seal, which
             * asked the worker for nothing: ask now, not at its timed wake-up.
             * After flush_mu: maint_mu sits to its left in the lock order. */
            tl__maint_request_flush(tl);
            return st;
        }
    }

    TL_UNLOCK_FLUSH(tl);

    /* A user-driven flush publishes L0 segments outside the worker loop, so
     * nudge the worker if that pushed a compaction trigger over threshold.
     * Runs after flush_mu is released (lock order: maint_mu -> flush_mu).
     * The worker's periodic wake-up also re-evaluates triggers now; this
     * nudge just removes up to maintenance_wakeup_ms of latency. */
    if (tl->config.maintenance_mode == TL_MAINT_BACKGROUND &&
        tl_compact_needed(tl)) {
        tl__maint_request_compact(tl);
    }
    return TL_OK;
}

/*===========================================================================
 * Maintenance Request Helpers
 *
 * Deferred signalling pattern:
 *   - Always set the pending flag under maint_mu, so the worker's predicate
 *     check is race-free against the signal.
 *   - Signal the condvar only when the worker is RUNNING; a flag set before
 *     tl_maint_start() will be picked up immediately when the worker
 *     finishes initialisation.
 *   - Must be invoked after releasing writer_mu — maint_mu sits to its left
 *     in the lock order.
 *===========================================================================*/

static void tl__maint_request_flush(tl_timelog_t* tl) {
    TL_ASSERT(tl != NULL);

    if (tl->config.maintenance_mode != TL_MAINT_BACKGROUND) {
        return;
    }

    TL_LOCK_MAINT(tl);
    tl->flush_pending = true;

    if (tl->maint_state == TL_WORKER_RUNNING) {
        tl_cond_signal(&tl->maint_cond);
    }

    TL_UNLOCK_MAINT(tl);
}

static void tl__maint_request_compact(tl_timelog_t* tl) {
    TL_ASSERT(tl != NULL);

    TL_LOCK_MAINT(tl);
    tl->compact_pending = true;

    if (tl->config.maintenance_mode == TL_MAINT_BACKGROUND &&
        tl->maint_state == TL_WORKER_RUNNING) {
        tl_cond_signal(&tl->maint_cond);
    }

    TL_UNLOCK_MAINT(tl);
}

/*===========================================================================
 * Compaction API
 *===========================================================================*/

tl_status_t tl_compact(tl_timelog_t* tl) {
    TL_CHECK_OPEN(tl);

    tl__maint_request_compact(tl);

    return TL_OK;
}

/*===========================================================================
 * Snapshot API Implementation
 *===========================================================================*/

tl_status_t tl_snapshot_acquire(const tl_timelog_t* tl, tl_snapshot_t** out) {
    if (tl == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (TL_IN_USER_CB()) {
        return TL_ESTATE;  /* from the caller's log_fn or allocator: see TL_CHECK_OPEN */
    }

    tl_status_t st = tl_snapshot_acquire_internal((tl_timelog_t*)tl,
                                                  (tl_alloc_ctx_t*)&tl->alloc,
                                                  out);
    if (st == TL_OK) {
        /* One of the caller's: tl_close() refuses while it is open (F-347). */
        tl_atomic_fetch_add_u32(&((tl_timelog_t*)tl)->snapshot_count, 1, TL_MO_RELAXED);
    }
    return st;
}

void tl_snapshot_release(tl_snapshot_t* s) {
    tl_timelog_t* tl = (s != NULL) ? (tl_timelog_t*)s->parent : NULL;
    tl_snapshot_release_internal(s);
    if (tl != NULL) {
        /* Last: the release above still used the log's allocator. */
        tl_atomic_fetch_sub_u32(&tl->snapshot_count, 1, TL_MO_RELAXED);
    }
}

/*===========================================================================
 * Iterator Internal Helpers
 *===========================================================================*/

/**
 * Construct the plan/kmerge/filter pipeline for a half-open range query.
 * The plan owns the segment and memview sources; the kmerge produces a
 * merged sorted stream; the filter elides records covered by tombstones.
 */
static tl_status_t iter_create_internal(tl_snapshot_t* snap,
                                         tl_ts_t t1, tl_ts_t t2,
                                         bool t2_unbounded,
                                         tl_iter_t** out) {
    TL_ASSERT(snap != NULL);
    TL_ASSERT(out != NULL);

    *out = NULL;

    tl_alloc_ctx_t* alloc = snap->alloc;
    tl_status_t st;

    /* malloc, not TL_NEW's calloc: glibc serves calloc without its thread
     * cache, and the memset zeroes it anyway (F-109). */
    tl_iter_t* it = tl__malloc(alloc, sizeof(*it));
    if (it == NULL) {
        return TL_ENOMEM;
    }
    memset(it, 0, sizeof(*it));
    it->snapshot = snap;
    it->alloc = alloc;

    st = tl_plan_build(&it->plan, snap, alloc, t1, t2, t2_unbounded);
    if (st != TL_OK) {
        tl__free(alloc, it);
        return st;
    }

    if (tl_plan_is_empty(&it->plan)) {
        it->done = true;
        it->initialized = true;
        *out = it;
#ifdef TL_DEBUG
        tl_snapshot_iter_created(snap);
#endif
        return TL_OK;
    }

    st = tl_kmerge_iter_init(&it->kmerge, &it->plan, alloc);
    if (st != TL_OK) {
        tl_plan_destroy(&it->plan);
        tl__free(alloc, it);
        return st;
    }

    tl_intervals_imm_t tombs = {
        .data = tl_plan_tombstones(&it->plan),
        .len = tl_plan_tomb_count(&it->plan)
    };
    tl_filter_iter_init(&it->filter, &it->kmerge, tombs);

    it->done = tl_filter_iter_done(&it->filter);
    it->initialized = true;

#ifdef TL_DEBUG
    tl_snapshot_iter_created(snap);
#endif

    *out = it;
    return TL_OK;
}

/*===========================================================================
 * Iterator API Implementation
 *===========================================================================*/

tl_status_t tl_iter_range(const tl_snapshot_t* snap, tl_ts_t t1, tl_ts_t t2,
                          tl_iter_t** out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    /* Half-open [t1, t2) with t1 >= t2 is empty: tl_plan_build short-circuits
     * it before any source allocation and iter_create_internal then returns a
     * valid, already-exhausted iterator — no special case needed here. */
    return iter_create_internal((tl_snapshot_t*)snap, t1, t2, false, out);
}

tl_status_t tl_iter_since(const tl_snapshot_t* snap, tl_ts_t t1,
                          tl_iter_t** out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    return iter_create_internal((tl_snapshot_t*)snap, t1, 0, true, out);
}

tl_status_t tl_iter_until(const tl_snapshot_t* snap, tl_ts_t t2,
                          tl_iter_t** out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    return iter_create_internal((tl_snapshot_t*)snap, TL_TS_MIN, t2, false, out);
}

tl_status_t tl_iter_equal(const tl_snapshot_t* snap, tl_ts_t ts,
                          tl_iter_t** out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    tl_ts_t t2 = 0;
    bool t2_unbounded = false;
    tl__range_end_from_inclusive_max(ts, &t2, &t2_unbounded);
    return iter_create_internal((tl_snapshot_t*)snap, ts, t2, t2_unbounded, out);
}

tl_status_t tl_iter_point(const tl_snapshot_t* snap, tl_ts_t ts,
                          tl_iter_t** out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    *out = NULL;

    tl_alloc_ctx_t* alloc = snap->alloc;
    tl_iter_t* it = tl__malloc(alloc, sizeof(*it));   /* F-109: see iter_create_internal */
    if (it == NULL) {
        return TL_ENOMEM;
    }
    memset(it, 0, sizeof(*it));
    it->snapshot = (tl_snapshot_t*)snap;
    it->alloc = alloc;
    it->point_mode = true;
    it->point_idx = 0;

    tl_status_t st = tl_point_lookup(&it->point_result, snap, ts, alloc);
    if (st != TL_OK) {
        tl__free(alloc, it);
        /* More matches than a point lookup holds: stream them (F-049). */
        return (st == TL_EOVERFLOW) ? tl_iter_equal(snap, ts, out) : st;
    }

    it->done = (it->point_result.count == 0);
    it->initialized = true;

#ifdef TL_DEBUG
    tl_snapshot_iter_created((tl_snapshot_t*)snap);
#endif

    *out = it;
    return TL_OK;
}

tl_status_t tl_iter_next(tl_iter_t* it, tl_record_t* out) {
    if (it == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (!it->initialized) {
        return TL_ESTATE;
    }
    if (it->done) {
        return TL_EOF;
    }

    if (it->point_mode) {
        if (it->point_idx >= it->point_result.count) {
            it->done = true;
            return TL_EOF;
        }
        *out = it->point_result.records[it->point_idx];
        it->point_idx++;
        if (it->point_idx >= it->point_result.count) {
            it->done = true;
        }
        return TL_OK;
    }

    tl_status_t st = tl_filter_iter_next(&it->filter, out);
    if (st == TL_EOF) {
        it->done = true;
    }
    return st;
}

void tl_iter_destroy(tl_iter_t* it) {
    if (it == NULL) {
        return;
    }

#ifdef TL_DEBUG
    if (it->snapshot != NULL) {
        tl_snapshot_iter_destroyed(it->snapshot);
    }
#endif

    if (it->point_mode) {
        tl_point_result_destroy(&it->point_result);
        tl_alloc_ctx_t* alloc = it->alloc;
        tl__free(alloc, it);
        return;
    }

    /* Tear down range-mode resources in reverse order of acquisition.
     * The filter iterator is a thin view over the kmerge and owns no state
     * of its own, so it has no explicit destroy. */
    if (it->initialized && !tl_plan_is_empty(&it->plan)) {
        tl_kmerge_iter_destroy(&it->kmerge);
    }

    tl_plan_destroy(&it->plan);

    tl_alloc_ctx_t* alloc = it->alloc;
    tl__free(alloc, it);
}

tl_status_t tl_scan_range(const tl_snapshot_t* snap, tl_ts_t t1, tl_ts_t t2,
                          tl_scan_fn fn, void* ctx) {
    if (snap == NULL || fn == NULL) {
        return TL_EINVAL;
    }

    tl_iter_t* it = NULL;
    tl_status_t st = tl_iter_range(snap, t1, t2, &it);
    if (st != TL_OK) {
        return st;
    }

    tl_record_t rec;
    while ((st = tl_iter_next(it, &rec)) == TL_OK) {
        tl_scan_decision_t decision = fn(ctx, &rec);
        if (decision == TL_SCAN_STOP) {
            break;
        }
    }

    tl_iter_destroy(it);
    return (st == TL_EOF) ? TL_OK : st;
}



tl_status_t tl_count_range(const tl_timelog_t* tl, tl_ts_t t1, tl_ts_t t2,
                           uint64_t* out) {
    if (tl == NULL || out == NULL) {
        return TL_EINVAL;
    }

    tl_snapshot_t* snap = NULL;
    tl_status_t st = tl_snapshot_acquire(tl, &snap);
    if (st != TL_OK) {
        return st;
    }

    st = tl_snapshot_count_range_internal(snap, t1, t2, false, out);
    tl_snapshot_release(snap);
    return st;
}

tl_status_t tl_count(const tl_timelog_t* tl, uint64_t* out) {
    if (tl == NULL || out == NULL) {
        return TL_EINVAL;
    }

    tl_snapshot_t* snap = NULL;
    tl_status_t st = tl_snapshot_acquire(tl, &snap);
    if (st != TL_OK) {
        return st;
    }

    st = tl_snapshot_count_range_internal(snap, TL_TS_MIN, 0, true, out);
    tl_snapshot_release(snap);
    return st;
}

tl_status_t tl_snapshot_count_range(const tl_snapshot_t* snap,
                                     tl_ts_t t1, tl_ts_t t2,
                                     int t2_unbounded,
                                     uint64_t* out) {
    return tl_snapshot_count_range_internal(snap, t1, t2, t2_unbounded != 0, out);
}

/*===========================================================================
 * Timestamp Navigation
 *===========================================================================*/

/** First visible record at or after t1 (shared by tl_min_ts / tl_next_ts). */
static tl_status_t tl__nav_first_since(const tl_snapshot_t* snap, tl_ts_t t1,
                                       tl_ts_t* out) {
    tl_iter_t* it = NULL;
    tl_status_t st = tl_iter_since(snap, t1, &it);
    if (st != TL_OK) {
        return st;
    }

    tl_record_t rec;
    st = tl_iter_next(it, &rec);
    if (st == TL_OK) {
        *out = rec.ts;
    }

    tl_iter_destroy(it);
    return st;
}

#ifdef TL_TEST_HOOKS
/* The steps of tl_max_ts and tl_prev_ts: each count of their search, counted
 * while tl_test_l1_visits_on is set (tl_manifest.h), as the L1 visits are.
 * The F-106 tests read it; unset, a count costs one relaxed load. */
tl_atomic_u64 tl_test_nav_steps;
#endif

/* Whether [a, b] holds a visible record; b == TL_TS_MAX counts to +inf. */
static tl_status_t tl__nav_any(const tl_snapshot_t* snap, tl_ts_t a, tl_ts_t b,
                               bool* any) {
#ifdef TL_TEST_HOOKS
    if (tl_atomic_load_relaxed_u32(&tl_test_l1_visits_on)) {
        tl_atomic_fetch_add_u64(&tl_test_nav_steps, 1, TL_MO_RELAXED);
    }
#endif
    tl_ts_t t2 = 0;
    bool t2_unbounded = false;
    tl__range_end_from_inclusive_max(b, &t2, &t2_unbounded);
    uint64_t n = 0;
    tl_status_t st = tl_snapshot_count_range_internal(snap, a, t2, t2_unbounded, &n);
    *any = (n > 0);
    return st;
}

/**
 * Last visible record in [lo, hi] (F-106; shared by tl_max_ts / tl_prev_ts).
 * A count is exact, so [x, hi] holds a visible record for every x up to the
 * answer and for none past it. Windows [hi - d, hi] of 1, 2, 4, ... timestamps
 * step down from hi until one holds a record (exponential search), and
 * halving that window finds the answer (binary search): at most
 * 2 floor(log2(gap + 1)) + 1 counts, gap = hi - answer. A count's error is
 * returned, never read as "no record".
 */
static tl_status_t tl__nav_last_in(const tl_snapshot_t* snap, tl_ts_t lo,
                                   tl_ts_t hi, tl_ts_t* out) {
    bool any = false;
    tl_status_t st;
    tl_ts_t d = 0;
    for (;;) {
        tl_ts_t x;
        if (tl_sub_overflow_i64(hi, d, &x) || x < lo) {
            x = lo;
        }
        st = tl__nav_any(snap, x, hi, &any);
        if (st != TL_OK) {
            return st;
        }
        if (any) {
            lo = x;
            break;
        }
        if (x == lo) {
            return TL_EOF;
        }
        hi = x - 1;
        d = (d > INT64_MAX / 2) ? INT64_MAX : 2 * d + 1;
    }

    /* [lo, hi] holds the answer and hi - lo <= d, so nothing below overflows. */
    while (lo < hi) {
        tl_ts_t mid = hi - (hi - lo) / 2;   /* lo < mid <= hi */
        st = tl__nav_any(snap, mid, hi, &any);
        if (st != TL_OK) {
            return st;
        }
        if (any) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    *out = lo;
    return TL_OK;
}

tl_status_t tl_min_ts(const tl_snapshot_t* snap, tl_ts_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (!snap->has_data) {
        return TL_EOF;
    }

    return tl__nav_first_since(snap, TL_TS_MIN, out);
}

static void stats_record_bounds(const tl_snapshot_t* snap, tl_stats_t* out);   /* with tl_stats */

tl_status_t tl_max_ts(const tl_snapshot_t* snap, tl_ts_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (!snap->has_data) {
        return TL_EOF;
    }

    /* From the last stored record, not the snapshot's bound, which a pending
     * delete's end can raise to TL_TS_MAX (cp7-b-2). */
    tl_stats_t b;
    stats_record_bounds(snap, &b);
    if (b.max_ts < b.min_ts) {
        return TL_EOF;   /* no stored record */
    }
    return tl__nav_last_in(snap, b.min_ts, b.max_ts, out);
}

tl_status_t tl_next_ts(const tl_snapshot_t* snap, tl_ts_t ts, tl_ts_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (!snap->has_data) {
        return TL_EOF;
    }

    tl_ts_t next = 0;
    if (!tl__inc_ts_safe(ts, &next)) {
        return TL_EOF;
    }

    return tl__nav_first_since(snap, next, out);
}

tl_status_t tl_prev_ts(const tl_snapshot_t* snap, tl_ts_t ts, tl_ts_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }
    if (!snap->has_data) {
        return TL_EOF;
    }
    if (ts == TL_TS_MIN) {
        return TL_EOF;
    }

    /* The stored records' bounds enclose every record (cp7-b-2). */
    tl_stats_t b;
    stats_record_bounds(snap, &b);
    tl_ts_t hi = TL_MIN(ts - 1, b.max_ts);
    if (hi < b.min_ts) {
        return TL_EOF;
    }
    return tl__nav_last_in(snap, b.min_ts, hi, out);
}

/*===========================================================================
 * Background Maintenance Worker
 *
 * Worker loop:
 *   1. Block on maint_cond until a pending flag is set or shutdown is
 *      requested. A timed wait acts as a safety net for any signal that
 *      raced the predicate check.
 *   2. Sample and clear the pending flags under maint_mu so a write that
 *      arrives mid-iteration is not lost (the next signal re-arms the flag).
 *   3. Perform flush and/or compaction work with maint_mu released — both
 *      acquire locks that sit to its right in the lock order.
 *
 * Lock order within the loop: maint_mu (only during wait + flag sampling)
 *  -> flush_mu (inside tl__flush_one) -> writer_mu (inside publish).
 *
 * Pending flags are plain bools guarded by maint_mu rather than atomics:
 * the mutex doubles as the predicate barrier for the condition variable,
 * eliminating the classic lost-wakeup race between set-flag and signal.
 *===========================================================================*/

/* Exponential backoff bounds for failed maintenance steps: a step that keeps
 * failing runs at most about 10 times per second instead of spinning. */
#define TL_MAINT_BACKOFF_INIT_MS   10
#define TL_MAINT_BACKOFF_MAX_MS    100

typedef enum tl_work_t {
    TL_WORK_NONE               = 0,
    TL_WORK_FLUSH              = 1u << 0,
    TL_WORK_COMPACT_EXPLICIT   = 1u << 1,
    TL_WORK_COMPACT_HEURISTIC  = 1u << 2
} tl_work_t;

/* The one error arm of the worker, for any failure of a flush or compaction
 * step: count it, log the first failure of a streak, double the backoff
 * (capped) and return the delay to back off for. The caller resets
 * *backoff_ms when a step succeeds. */
static uint32_t tl__maint_backoff(tl_timelog_t* tl, const char* what,
                                  tl_status_t st, uint32_t* backoff_ms) {
    tl_atomic_inc_u64(&tl->maint_failures);
    if (*backoff_ms == TL_MAINT_BACKOFF_INIT_MS) {
        tl_log_ctx_t* log = &tl->log;
        TL_LOG_WARN("%s failed (%s); retrying with backoff", what, tl_strerror(st));
    }
    uint32_t delay_ms = *backoff_ms;
    *backoff_ms = TL_MIN(*backoff_ms * 2, TL_MAINT_BACKOFF_MAX_MS);
    return delay_ms;
}

static void* tl__maint_worker_entry(void* arg) {
    tl_timelog_t* tl = (tl_timelog_t*)arg;
    /* One streak per operation: a flush that succeeds must not restart the
     * streak of a compaction that keeps failing (one WARN per streak). */
    uint32_t flush_backoff = TL_MAINT_BACKOFF_INIT_MS;
    uint32_t compact_backoff = TL_MAINT_BACKOFF_INIT_MS;
    /* A failed compaction backs off until this monotonic time while the
     * worker keeps flushing; a failed flush sleeps the worker (F-198). */
    uint64_t compact_at = 0;

    for (;;) {
        tl_work_t work = TL_WORK_NONE;

        /* Predicate-guarded wait. The timed wait is defensive — under
         * correct signalling we'd be woken explicitly, but timing out
         * lets the worker recover from any missed wake-up. An explicit
         * request counts once a failed compaction's backoff has passed.
         * ponytail: the wait is not cut to that deadline, so a retry waits
         * for the next wake-up (maintenance_wakeup_ms at most); shorten the
         * timeout if long wake-up intervals ever need prompt retries. */
        TL_LOCK_MAINT(tl);
        bool compact_due = tl->compact_pending && tl_monotonic_ms() >= compact_at;
        while (!tl->maint_shutdown &&
               !tl->flush_pending &&
               !compact_due) {
            bool signalled = tl_cond_timedwait(&tl->maint_cond, &tl->maint_mu,
                                               tl->config.maintenance_wakeup_ms);
            compact_due = tl->compact_pending && tl_monotonic_ms() >= compact_at;
            if (!signalled) {
                break;
            }
        }

        if (tl->maint_shutdown) {
            TL_UNLOCK_MAINT(tl);
            break;
        }

        /* Sample then clear under maint_mu so any new request set after we
         * release the lock will arm the flag again and trigger another loop.
         * An explicit request that is not due yet stays armed. */
        if (tl->flush_pending) {
            work |= TL_WORK_FLUSH;
        }
        if (compact_due) {
            work |= TL_WORK_COMPACT_EXPLICIT;
            tl->compact_pending = false;
        }

        tl->flush_pending = false;

        TL_UNLOCK_MAINT(tl);

        /* Belt-and-braces: even if the flush flag was clear, a non-empty
         * sealed queue means there is work to do (e.g. wake-up without
         * an explicit signal). */
        TL_LOCK_MEMTABLE(tl);
        size_t sealed_len = tl_memtable_sealed_len(&tl->memtable);
        TL_UNLOCK_MEMTABLE(tl);
        if (sealed_len > 0) {
            work |= TL_WORK_FLUSH;
        }

        /* Evaluate the compaction heuristic on EVERY wake-up, not only when
         * this worker is about to flush. Triggers can change without worker
         * flush activity: a user-called tl_flush() publishes L0 segments
         * directly, and its tombstones then add delete debt with no new
         * writes. Delete debt counts only tombstones already in L0 segments:
         * a delete that is never flushed adds none, so an idle instance
         * reclaims nothing until tl_flush() (docs/operations.md). The check
         * is cheap (manifest counters + cursor sweep) and runs at most once
         * per maintenance_wakeup_ms when idle. Previously this was gated on
         * pending flush work, which let user-flushed L0 grow unboundedly and
         * left delete_debt_threshold inert on idle instances (v1.3 usability
         * lab findings). A compaction backing off is not due (F-198). */
        if (!(work & TL_WORK_COMPACT_EXPLICIT)) {
            if (tl_monotonic_ms() >= compact_at && tl_compact_needed(tl)) {
                work |= TL_WORK_COMPACT_HEURISTIC;
            }
        }

        /* Drain flushes, but stop as soon as compaction becomes due (so L0
         * cannot grow unbounded under heavy ingest; not while a failed
         * compaction backs off, F-198) or a stop is requested (so
         * tl_maint_stop waits for one step at most; the sealed runs left
         * stay readable, F-042). */
        if (work & TL_WORK_FLUSH) {
            tl_status_t st = TL_EOF;
            while (tl_atomic_load_relaxed_u32(&tl->maint_running) != 0 &&
                   (st = tl__flush_one(tl)) == TL_OK) {
                if (tl_monotonic_ms() >= compact_at && tl_compact_needed(tl)) {
                    work |= TL_WORK_COMPACT_HEURISTIC;
                    break;
                }
            }

            if (st == TL_OK || st == TL_EOF) {
                flush_backoff = TL_MAINT_BACKOFF_INIT_MS;
            } else {
                tl_sleep_ms(tl__maint_backoff(tl, "Flush", st, &flush_backoff));
            }

            /* Anything other than TL_EOF means we stopped early (compaction
             * cut-in, a stop, or a failure); ensure the worker will revisit
             * the flush queue on the next iteration. */
            if (st != TL_EOF) {
                TL_LOCK_MEMTABLE(tl);
                bool more_work = tl_memtable_has_sealed(&tl->memtable);
                TL_UNLOCK_MEMTABLE(tl);
                if (more_work) {
                    TL_LOCK_MAINT(tl);
                    tl->flush_pending = true;
                    TL_UNLOCK_MAINT(tl);
                }
            }
        }

        if ((work & (TL_WORK_COMPACT_EXPLICIT | TL_WORK_COMPACT_HEURISTIC)) &&
            tl_atomic_load_relaxed_u32(&tl->maint_running) != 0) {
            bool capped = false;
            tl_status_t st = tl_compact_one(tl, &capped);

            if (st == TL_OK || st == TL_EOF) {
                compact_backoff = TL_MAINT_BACKOFF_INIT_MS;
            } else {
                compact_at = tl_monotonic_ms() +
                             tl__maint_backoff(tl, "Compaction", st, &compact_backoff);
            }

            /* Retry transient failures; keep an explicit request armed while
             * a cap left L0 work, so one tl_compact() runs to the end (F-155). */
            if (st == TL_ENOMEM || st == TL_EBUSY ||
                (st == TL_OK && capped && (work & TL_WORK_COMPACT_EXPLICIT))) {
                TL_LOCK_MAINT(tl);
                tl->compact_pending = true;
                TL_UNLOCK_MAINT(tl);
            }
        } else if (work & TL_WORK_COMPACT_EXPLICIT) {
            /* A stop skipped the step: the request waits for a restarted
             * worker (F-196). */
            TL_LOCK_MAINT(tl);
            tl->compact_pending = true;
            TL_UNLOCK_MAINT(tl);
        }
    }

    return NULL;
}

/*===========================================================================
 * tl_maint_start
 *
 * Transition the worker from STOPPED to RUNNING. Idempotent when already
 * RUNNING; rejected with EBUSY while a previous stop is still in flight to
 * avoid spawning a second worker on top of the joining one.
 *===========================================================================*/

tl_status_t tl_maint_start(tl_timelog_t* tl) {
    TL_CHECK_OPEN(tl);
    if (tl->config.maintenance_mode != TL_MAINT_BACKGROUND ||
        tl->owner_pid != tl_process_id()) {
        return TL_ESTATE;  /* a fork() child owns no worker (F-030) */
    }

    TL_LOCK_MAINT(tl);

    switch (tl->maint_state) {
        case TL_WORKER_RUNNING:
            TL_UNLOCK_MAINT(tl);
            return TL_OK;
        case TL_WORKER_STOPPING:
            TL_UNLOCK_MAINT(tl);
            return TL_EBUSY;
        case TL_WORKER_STOPPED:
            break;
    }

    tl->maint_shutdown = false;

    tl_status_t st = tl_thread_create(&tl->maint_thread,
                                       tl__maint_worker_entry,
                                       tl);
    if (st != TL_OK) {
        TL_UNLOCK_MAINT(tl);
        tl_log_ctx_t* log = &tl->log;
        TL_LOG_ERROR("could not start the maintenance thread "
                     "(OS thread limit?); use TL_MAINT_DISABLED for many instances");
        return TL_EINTERNAL;
    }

    tl->maint_state = TL_WORKER_RUNNING;
    tl_atomic_store_relaxed_u32(&tl->maint_running, 1);

    /* Sealed runs a stop left behind are flush work for the new worker, which
     * sees only the flags (F-196). */
    TL_LOCK_MEMTABLE(tl);
    if (tl_memtable_has_sealed(&tl->memtable)) {
        tl->flush_pending = true;
    }
    TL_UNLOCK_MEMTABLE(tl);

    /* If any writer queued work before the worker was started, deliver the
     * wake-up now so we don't sleep on a non-empty work set. */
    if (tl->flush_pending || tl->compact_pending) {
        tl_cond_signal(&tl->maint_cond);
    }

    TL_UNLOCK_MAINT(tl);
    return TL_OK;
}

/*===========================================================================
 * tl_maint_stop
 *
 * Transition the worker through RUNNING -> STOPPING -> STOPPED. The join
 * itself happens after releasing maint_mu, because the worker may briefly
 * acquire locks that sit to the right of maint_mu in the lock order, and
 * blocking on join while holding maint_mu would deadlock.
 *
 * The maintenance-mode check is intentionally omitted so tl_close() can
 * call this unconditionally without first inspecting the configuration.
 *===========================================================================*/

tl_status_t tl_maint_stop(tl_timelog_t* tl) {
    if (tl == NULL) {
        return TL_EINVAL;
    }
    if (tl->owner_pid != tl_process_id()) {
        return TL_OK;  /* fork() child: no worker to join, no lock to trust */
    }
    if (tl__cb_tl != NULL || tl__cb_user != 0) {
        return TL_ESTATE;  /* from a callback of a log: the worker runs on */
    }

    TL_LOCK_MAINT(tl);

    switch (tl->maint_state) {
        case TL_WORKER_STOPPED:
            TL_UNLOCK_MAINT(tl);
            return TL_OK;
        case TL_WORKER_STOPPING:
            TL_UNLOCK_MAINT(tl);
            return TL_EBUSY;  /* Another thread is joining; TL_OK means quiesced. */
        case TL_WORKER_RUNNING:
            break;
    }

    tl->maint_state = TL_WORKER_STOPPING;
    tl_atomic_store_relaxed_u32(&tl->maint_running, 0);
    tl->maint_shutdown = true;
    tl_cond_signal(&tl->maint_cond);
    TL_UNLOCK_MAINT(tl);

    /* End a backpressure wait now: no worker will free a slot. The waiter
     * re-checks maint_running under memtable_mu, so the wake-up is not lost.
     * ponytail: a signal, not a broadcast: the single-writer rule allows one
     * waiter on memtable_cond. */
    TL_LOCK_MEMTABLE(tl);
    tl_cond_signal(&tl->memtable_cond);
    TL_UNLOCK_MEMTABLE(tl);

    /* Join the worker thread itself — must reference the struct member, not
     * a copy, since pthread_join consumes the handle in place. */
    tl_status_t st = tl_thread_join(&tl->maint_thread, NULL);

    TL_LOCK_MAINT(tl);
    if (st == TL_OK) {
        tl->maint_state = TL_WORKER_STOPPED;
        tl->maint_shutdown = false;
    }
    /* On join failure leave state == STOPPING and shutdown == true so the
     * worker is not erroneously considered restartable. */
    TL_UNLOCK_MAINT(tl);

    return (st == TL_OK) ? TL_OK : TL_EINTERNAL;
}

/*===========================================================================
 * tl_maint_step
 *
 * Manual-mode entry point: perform exactly one unit of maintenance work
 * (flush a sealed memrun if any is pending, otherwise advance compaction
 * by one step). Returns TL_EOF when no work is currently due, and the
 * status of a failed step (its inputs stay in place for the next call).
 *===========================================================================*/

tl_status_t tl_maint_step(tl_timelog_t* tl) {
    TL_CHECK_OPEN(tl);
    if (tl->config.maintenance_mode != TL_MAINT_DISABLED) {
        return TL_ESTATE;
    }
    if (tl__cb_tl != NULL) {
        return TL_ESTATE;  /* from on_drop_handle of a log: see tl__cb_tl */
    }

    TL_LOCK_MEMTABLE(tl);
    bool has_sealed = tl_memtable_has_sealed(&tl->memtable);
    TL_UNLOCK_MEMTABLE(tl);

    if (has_sealed) {
        tl_status_t st = tl__flush_one(tl);
        if (st != TL_EOF) {
            return st;  /* TL_OK, or the failure: the memrun stays queued */
        }
    }

    /* A user-issued tl_compact() sets compact_pending; otherwise fall back
     * to the heuristic that asks whether compaction is structurally due. */
    bool was_explicit = false;
    TL_LOCK_MAINT(tl);
    if (tl->compact_pending) {
        was_explicit = true;
    }
    TL_UNLOCK_MAINT(tl);

    bool do_compact = was_explicit || tl_compact_needed(tl);

    if (do_compact) {
        bool capped = false;
        tl_status_t st = tl_compact_one(tl, &capped);

        /* An explicit request stays armed while a cap left L0 work (F-155)
         * and after a transient failure; anything else consumes it. */
        bool keep = (st == TL_OK && capped) || st == TL_ENOMEM || st == TL_EBUSY;
        if (was_explicit && !keep) {
            TL_LOCK_MAINT(tl);
            tl->compact_pending = false;
            TL_UNLOCK_MAINT(tl);
        }

        return st;
    }

    return TL_EOF;
}

/*===========================================================================
 * Statistics and Diagnostics
 *===========================================================================*/

/* Widen the stats bounds to include records in [lo, hi]. */
static void stats_widen(tl_stats_t* out, tl_ts_t lo, tl_ts_t hi) {
    out->min_ts = TL_MIN(out->min_ts, lo);
    out->max_ts = TL_MAX(out->max_ts, hi);
}

/* Bounds of the memview's records, tombstones excluded. The active run and
 * the OOO head are sorted (the head in every snapshot); OOO runs and sealed
 * memruns carry their own record bounds. */
static void stats_memview_record_bounds(const tl_memview_t* mv, tl_stats_t* out) {
    const tl_record_t* r = tl_memview_run_data(mv);
    size_t n = tl_memview_run_len(mv);
    if (n > 0) {
        stats_widen(out, r[0].ts, r[n - 1].ts);
    }
    r = tl_memview_ooo_head_data(mv);
    n = tl_memview_ooo_head_len(mv);
    if (n > 0) {
        stats_widen(out, r[0].ts, r[n - 1].ts);
    }
    const tl_ooorunset_t* runs = tl_memview_ooo_runs(mv);
    for (size_t i = 0; i < tl_ooorunset_count(runs); i++) {
        const tl_ooorun_t* run = tl_ooorunset_run_at(runs, i);
        if (tl_ooorun_len(run) > 0) {
            stats_widen(out, tl_ooorun_min_ts(run), tl_ooorun_max_ts(run));
        }
    }
    for (size_t i = 0; i < tl_memview_sealed_len(mv); i++) {
        tl_ts_t lo;
        tl_ts_t hi;
        if (tl__memrun_record_bounds(tl_memview_sealed_get(mv, i), &lo, &hi)) {
            stats_widen(out, lo, hi);
        }
    }
}

/* Bounds of the stored records in out->min_ts and out->max_ts (F-039), not
 * the snapshot's pruning bounds, which span tombstones too. No record leaves
 * the sentinels, min_ts > max_ts. Segment record bounds come without scanning
 * rows; L1 is sorted and each of its segments holds records, so its bounds are
 * those of its first and last segment (F-089). O(K): tl_stats, tl_max_ts and
 * tl_prev_ts (cp7-b-2). */
static void stats_record_bounds(const tl_snapshot_t* snap, tl_stats_t* out) {
    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);
    out->min_ts = TL_TS_MAX;
    out->max_ts = TL_TS_MIN;
    stats_memview_record_bounds(tl_snapshot_memview(snap), out);
    for (uint32_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(manifest, i);
        if (tl_segment_has_records(seg)) {
            stats_widen(out, seg->record_min_ts, seg->record_max_ts);
        }
    }
    uint32_t n_l1 = tl_manifest_l1_count(manifest);
    if (n_l1 > 0) {
        stats_widen(out, tl_manifest_l1_get(manifest, 0)->record_min_ts,
                    tl_manifest_l1_get(manifest, n_l1 - 1)->record_max_ts);
    }
}

tl_status_t tl_stats(const tl_snapshot_t* snap, tl_stats_t* out) {
    if (snap == NULL || out == NULL) {
        return TL_EINVAL;
    }

    memset(out, 0, sizeof(*out));

    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);
    const tl_memview_t* memview = tl_snapshot_memview(snap);

    out->segments_l0 = tl_manifest_l0_count(manifest);
    out->segments_l1 = tl_manifest_l1_count(manifest);
    stats_record_bounds(snap, out);

    /* Count pages without scanning rows: L1's are the manifest's total (F-089). */
    uint64_t total_pages = manifest->l1_pages_total;
    for (uint32_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        total_pages += tl_manifest_l0_get(manifest, i)->page_count;
    }
    out->pages_total = total_pages;

    /* Tombstone-visible record estimate: identical to the unbounded
     * count query — the full-extent counting helpers were the range
     * variants specialized to [TL_TS_MIN, +inf) (B5). */
    tl_status_t count_st = tl_snapshot_count_range_internal(snap,
                                                            TL_TS_MIN,
                                                            0,
                                                            true,
                                                            &out->records_estimate);
    if (count_st != TL_OK) {
        return count_st;
    }

    /* Aggregate raw tombstone counts from every component. Not deduplicated
     * across components: overlapping intervals are still counted separately. */
    uint64_t tombstone_count = 0;
    tombstone_count += tl_memview_tomb_len(memview);

    for (size_t i = 0; i < tl_memview_sealed_len(memview); i++) {
        const tl_memrun_t* mr = tl_memview_sealed_get(memview, i);
        tl_intervals_imm_t mr_tombs = tl_memrun_tombs_imm(mr);
        tombstone_count += mr_tombs.len;
    }

    for (uint32_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l0_get(manifest, i);
        if (tl_segment_has_tombstones(seg)) {
            tl_intervals_imm_t seg_tombs = tl_segment_tombstones_imm(seg);
            tombstone_count += seg_tombs.len;
        }
    }

    out->tombstone_count = tombstone_count;

    /* Memtable metrics reflect the snapshot's frozen view, not the live
     * memtable, so they remain consistent for the snapshot's lifetime. */
    out->memtable_active_records = (uint64_t)tl_memview_run_len(memview);
    out->memtable_ooo_records = (uint64_t)tl_memview_ooo_total_len(memview);
    out->memtable_sealed_runs = (uint64_t)tl_memview_sealed_len(memview);

    /* Operational counters are monotonically increasing; relaxed loads are
     * sufficient because we never read a derived quantity that requires
     * cross-counter consistency. The cast drops const to satisfy the lock
     * macros, but we only read atomic counters with no state mutation. */
    tl_timelog_t* tl = (tl_timelog_t*)snap->parent;
    if (tl != NULL) {
        out->seals_total = tl_atomic_load_relaxed_u64(&tl->seals_total);
        out->ooo_budget_hits = tl_atomic_load_relaxed_u64(&tl->ooo_budget_hits);
        out->backpressure_waits = tl_atomic_load_relaxed_u64(&tl->backpressure_waits);
        out->flushes_total = tl_atomic_load_relaxed_u64(&tl->flushes_total);
        out->compactions_total = tl_atomic_load_relaxed_u64(&tl->compactions_total);
        out->compaction_retries = tl_atomic_load_relaxed_u64(&tl->compaction_retries);
        out->compaction_publish_ebusy = tl_atomic_load_relaxed_u64(&tl->compaction_publish_ebusy);
        out->compaction_select_calls = tl_atomic_load_relaxed_u64(&tl->compaction_select_calls);
        out->compaction_select_l0_inputs = tl_atomic_load_relaxed_u64(&tl->compaction_select_l0_inputs);
        out->compaction_select_l1_inputs = tl_atomic_load_relaxed_u64(&tl->compaction_select_l1_inputs);
        out->compaction_select_no_work = tl_atomic_load_relaxed_u64(&tl->compaction_select_no_work);
        out->maint_failures = tl_atomic_load_relaxed_u64(&tl->maint_failures);

        /* The window lives behind maint_mu: the picked one, or window_size,
         * in every mode (F-104, CP6d). The three EWMA fields read 0 since 1.5
         * (F-213): the memset above. */
        TL_LOCK_MAINT(tl);
        out->adaptive_window = tl->effective_window_size;
        TL_UNLOCK_MAINT(tl);
    }

    return TL_OK;
}

tl_status_t tl_validate(const tl_snapshot_t* snap) {
    if (snap == NULL) {
        return TL_EINVAL;
    }

    /* Validate from the leaves up, in every build: each component checks its
     * own invariants, then we verify cross-component bounds at the top. */
    const tl_manifest_t* manifest = tl_snapshot_manifest(snap);
    const tl_memview_t* memview = tl_snapshot_memview(snap);

    if (!tl_manifest_validate(manifest)) {
        return TL_EINTERNAL;
    }

    /* Every page of an L1 segment but its last holds the log's page capacity:
     * compaction cuts pages at capacity and keeps only full ones, so the pages
     * it keeps are those of a full rewrite (F-103). */
    const size_t cap = tl_page_builder_compute_capacity(snap->parent->config.target_page_bytes);
    for (uint32_t i = 0; i < tl_manifest_l1_count(manifest); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(manifest, i);
        for (uint32_t p = 0; p + 1 < seg->page_count; p++) {
            if (seg->catalog.pages[p].count != cap) {
                return TL_EINTERNAL;
            }
        }
    }

    /* An L0 delete at or below an L1 segment's watermark was applied when the
     * segment was built (tl_segment.h), so it covers none of its records; one
     * above it is pending. A cut keeps its segment's watermark (CP6d): a newer
     * one would hide a pending delete from the segment's records. One binary
     * search per delete, one seek per segment it overlaps. */
    for (uint32_t i = 0; i < tl_manifest_l0_count(manifest); i++) {
        tl_intervals_imm_t tombs = tl_segment_tombstones_imm(tl_manifest_l0_get(manifest, i));
        for (size_t t = 0; t < tombs.len; t++) {
            const tl_interval_t* iv = &tombs.data[t];
            for (size_t k = tl_manifest_l1_find_first_overlap(manifest, iv->start);
                 k < tl_manifest_l1_count(manifest); k++) {
                const tl_segment_t* seg = tl_manifest_l1_get(manifest, k);
                if (!iv->end_unbounded && seg->min_ts >= iv->end) {
                    break;
                }
                if (iv->max_seq > tl_segment_applied_seq(seg)) {
                    continue;
                }
                tl_segment_iter_t it;
                tl_record_t rec;
                tl_segment_iter_init(&it, seg, iv->start, iv->end, iv->end_unbounded);
                if (tl_segment_iter_next(&it, &rec) == TL_OK) {
                    return TL_EINTERNAL;   /* an applied delete over a live record */
                }
            }
        }
    }

    if (!tl_memview_validate(memview)) {
        return TL_EINTERNAL;
    }

    if (snap->has_data) {
        if (snap->min_ts > snap->max_ts) {
            return TL_EINTERNAL;
        }
    }

    return TL_OK;
}
