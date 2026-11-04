#ifndef TL_TIMELOG_INTERNAL_H
#define TL_TIMELOG_INTERNAL_H

/*===========================================================================
 * Internal Timelog Structure
 *
 * Sole authoritative definition of struct tl_timelog. External callers see
 * only the opaque tl_timelog_t pointer from timelog.h; this header is
 * shared between internal translation units (the main implementation, the
 * snapshot module, and any other internal module that needs field access).
 *===========================================================================*/

#include "tl_defs.h"
#include "tl_alloc.h"
#include "tl_log.h"
#include "tl_sync.h"
#include "tl_seqlock.h"
#include "../delta/tl_memtable.h"
#include "../storage/tl_manifest.h"
#include "../maint/tl_adaptive.h"
#include "../storage/tl_window.h"

/* Forward declaration to avoid heavy include dependencies. */
struct tl_memview_shared;
typedef struct tl_memview_shared tl_memview_shared_t;

/*===========================================================================
 * Maintenance Worker State Machine
 *
 * Three states under maint_mu. Transitions:
 *   STOPPED  -> RUNNING  via tl_maint_start
 *   RUNNING  -> STOPPING via tl_maint_stop
 *   STOPPING -> STOPPED  on successful join
 *
 * The intermediate STOPPING state prevents two dangerous races:
 *   - Double-spawn: tl_maint_start during RUNNING is idempotent (TL_OK).
 *   - Double-join: start/stop while STOPPING returns TL_EBUSY so we never
 *     pthread_join the same handle twice and never report TL_OK before the
 *     worker is quiesced.
 *===========================================================================*/
typedef enum tl_worker_state {
    TL_WORKER_STOPPED  = 0,
    TL_WORKER_RUNNING  = 1,
    TL_WORKER_STOPPING = 2
} tl_worker_state_t;

/**
 * Core engine instance.
 *
 * Field ordering groups frequently-accessed members to reduce cache-line
 * bouncing; config is stored inline so the hot path does not pay for a
 * pointer chase. Mutability and lock ownership are documented per field
 * below.
 */
struct tl_timelog {
    /*-----------------------------------------------------------------------
     * Configuration (immutable after init)
     *-----------------------------------------------------------------------*/
    tl_config_t     config;

    /*-----------------------------------------------------------------------
     * Effective Values
     *
     * Both fields are derived from config at open. effective_ooo_budget is
     * immutable for the lifetime of the instance. effective_window_size is
     * mutable: the window of the first estimate or of the newest switch,
     * under maint_mu, until window_grid_frozen latches the grid.
     *-----------------------------------------------------------------------*/
    tl_ts_t         effective_window_size;
    size_t          effective_ooo_budget;

    /*-----------------------------------------------------------------------
     * Owning Process (immutable after open)
     *
     * A fork() child sees another tl_process_id(). It inherits the locks in
     * whatever state the parent's threads left them and has no worker, so
     * close, start and stop there must not lock, join or free (F-030).
     *
     * ponytail: a pid check; a descendant that reuses the owner's pid (pid
     * wrap-around, or pid 1 of a new pid namespace) is not detected. A
     * pthread_atfork generation counter would be, if that ever matters.
     *-----------------------------------------------------------------------*/
    uint64_t        owner_pid;

    /*-----------------------------------------------------------------------
     * Subsystem Contexts
     *-----------------------------------------------------------------------*/
    tl_alloc_ctx_t  alloc;
    tl_log_ctx_t    log;

    /*-----------------------------------------------------------------------
     * Synchronisation
     *
     * Strict lock order, leftmost acquired first:
     *   maint_mu -> flush_mu -> writer_mu -> memtable_mu
     *
     * Acquiring a lock to the left of one you already hold is forbidden
     * and would deadlock against the worker thread.
     *-----------------------------------------------------------------------*/

    /* Serialises manifest publication and snapshot capture. The critical
     * section is intentionally short: publishers build off-lock and only
     * swap pointers here, and a capture shares the run and the tombstones,
     * copying only the OOO head (F-043): one chunk while the opportunistic
     * head flush runs. At the run limit with a full sealed queue that flush
     * and the seal are refused, and the head grows with every OOO write
     * (stored, TL_EBUSY) until a seal succeeds: a capture copies all of it. */
    tl_mutex_t      writer_mu;

    /* Serialises the manifest publishers: a flush's build and publish (one
     * flusher at a time) and a compaction's builds and swap (CP5-A-1). */
    tl_mutex_t      flush_mu;

    /* Compaction publishes that asked for flush_mu and have not swapped yet.
     * A flush holding flush_mu waits on publish_done while it is nonzero,
     * so a publish goes before the next flush (F-214: flush_mu is not fair).
     * Raised before the publish locks flush_mu, lowered and broadcast under
     * it after the swap. */
    tl_atomic_u32   publish_waiting;
    tl_cond_t       publish_done;   /* with flush_mu */

    /* Protects the maintenance state machine and the pending-work flags. */
    tl_mutex_t      maint_mu;
    tl_cond_t       maint_cond;

    /* Protects the memtable's sealed-memrun ring buffer. */
    tl_mutex_t      memtable_mu;
    tl_cond_t       memtable_cond;  /* Signalled when sealed queue gains space. */

    /* Seqlock, odd while a manifest swap or a sealed-queue pop is under way.
     * Nothing reads it: a snapshot capture holds writer_mu, as every
     * publisher does (CLAUDE.md invariant 6). */
    tl_seqlock_t    view_seq;

    /*-----------------------------------------------------------------------
     * Maintenance State
     *
     * Every flag in this block is protected by maint_mu and stored as a
     * plain bool, never an atomic (maint_running, a mirror for readers that
     * cannot take maint_mu, is the exception). The mutex doubles as the
     * predicate barrier for maint_cond, which closes the classic lost-wakeup
     * race that arises with naked atomic flags: a writer can set the flag
     * while the worker is between predicate check and wait.
     *
     * Signalling rule: always set the flag, but only signal the condvar
     * when the worker is RUNNING. A flag set before tl_maint_start() is
     * picked up automatically once the worker enters its loop.
     *-----------------------------------------------------------------------*/
    tl_worker_state_t maint_state;
    bool              maint_shutdown;   /* Request the worker to exit. */
    bool              flush_pending;    /* Sealed memrun(s) await flushing. */
    bool              compact_pending;  /* Explicit compaction was requested. */
    tl_thread_t       maint_thread;     /* Valid while maint_state == RUNNING. */

    /* Lock-free mirror of maint_state == RUNNING, for readers that cannot
     * take maint_mu: the write path's backpressure wait (it holds writer_mu)
     * and tl_wait_backpressure skip or end a wait for a worker that cannot
     * free a slot (F-031); the worker's drain loop and compaction step check
     * it so a stop waits only for the step in flight (F-042). Stored under
     * maint_mu: 1 once the thread exists, 0 on entering STOPPING. */
    tl_atomic_u32     maint_running;

    /*-----------------------------------------------------------------------
     * Adaptive Segmentation State
     *
     * The EWMA of flush density, fed under maint_mu. Nothing reads it to
     * size a window: the picker reads the stored records.
     *-----------------------------------------------------------------------*/
    tl_adaptive_state_t adaptive;

    /*-----------------------------------------------------------------------
     * The Window Grid, under maint_mu (C-10)
     *
     * grid: the windows compaction builds L1 in, set at open to one epoch of
     * effective_window_size. Without target_records the first L1 segment
     * freezes it, the default window widened once for sparse data (D6).
     * With target_records > 0 the grid is
     * provisional through a warm-up: each estimate commits its window as
     * one epoch while L1 is empty, or else, when it moves more than 2x, as
     * a new epoch in the L1 gap that holds the median L0 record (the
     * switch, tl_compact_one). window_basis: the records stored at the last
     * estimate, 0 before the first. The estimate at the warm-up's end sets
     * window_grid_frozen; once true it remains true, and no epoch starts.
     *-----------------------------------------------------------------------*/
    bool window_grid_frozen;
    uint64_t window_basis;
    tl_grid_t grid;

    /*-----------------------------------------------------------------------
     * Delta Layer
     *-----------------------------------------------------------------------*/

    /* Mutable write buffer that absorbs inserts and tombstones until the
     * active run is sealed and handed off to the flusher. */
    tl_memtable_t   memtable;

    /* Monotonic operation sequence, written under writer_mu. Drives the
     * sequence numbers stamped onto records and tombstones. */
    tl_seq_t        op_seq;

    /* The last write's insert returned TL_EBUSY (an OOO head flush that
     * failed), so tl_wait_backpressure keeps that write busy after the seal
     * it completes (F-209). Written and read under writer_mu. */
    bool            insert_busy;

    /* Shared cached memview reused across snapshot acquisitions when the
     * memtable epoch has not changed; saves a capture (allocations, the OOO
     * head copy and its sort). Dropped before every memtable change and pop
     * (tl__drop_memview_cache), under writer_mu. */
    tl_memview_shared_t* memview_cache;
    uint64_t             memview_cache_epoch;

    /*-----------------------------------------------------------------------
     * Storage Layer
     *
     * The manifest pointer is the engine's atomic publication root.
     * Every flush and compaction swaps it under writer_mu and inside a
     * seqlock write window so readers see either the pre-publish or
     * post-publish state, never an intermediate.
     *-----------------------------------------------------------------------*/
    tl_manifest_t*  manifest;
    uint32_t        next_gen;       /* Monotonic generation handed to new segments. */

    /*-----------------------------------------------------------------------
     * Operational Counters
     *
     * Cumulative since open. Stored as atomics because the writer thread
     * updates the ingest-side counters concurrently with the maintenance
     * thread updating the flush/compact counters, and tl_stats() may
     * sample any of them at any time. Relaxed loads are sufficient since
     * each counter is independent of the others.
     *-----------------------------------------------------------------------*/
    tl_atomic_u64   seals_total;
    tl_atomic_u64   ooo_budget_hits;            /* OOO budget exceeded (forced sort). */
    tl_atomic_u64   backpressure_waits;         /* Writer waited on the sealed queue. */
    tl_atomic_u64   flushes_total;
    tl_atomic_u64   compactions_total;
    tl_atomic_u64   compaction_retries;         /* Rebuilds after a lost compare (= rebases). */
    tl_atomic_u64   compaction_publish_ebusy;   /* Rebases: compares lost to a flush (F-044). */
    tl_atomic_u64   compaction_select_calls;
    tl_atomic_u64   compaction_select_l0_inputs;
    tl_atomic_u64   compaction_select_l1_inputs;
    tl_atomic_u64   compaction_select_no_work;
    tl_atomic_u64   maint_failures;             /* Failed worker flush/compaction attempts. */

#ifdef TL_DEBUG
    /*-----------------------------------------------------------------------
     * Debug-only outstanding snapshot count, used by tl_close() to fire
     * an assertion when callers forget to release their snapshots before
     * tearing the engine down. Atomic because snapshots can be acquired
     * and released from arbitrary threads.
     *-----------------------------------------------------------------------*/
    tl_atomic_u32   snapshot_count;
#endif
};

#endif /* TL_TIMELOG_INTERNAL_H */
