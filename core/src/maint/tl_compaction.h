#ifndef TL_COMPACTION_H
#define TL_COMPACTION_H

#include "../internal/tl_defs.h"
#include "../internal/tl_alloc.h"
#include "../internal/tl_intervals.h"
#include "../storage/tl_segment.h"
#include "../storage/tl_manifest.h"
#include "../storage/tl_window.h"

/*===========================================================================
 * Compaction Module
 *
 * L0 -> L1 compaction for the LSM-style storage layer.
 *
 * Goals:
 * 1. Bound read amplification: L0 count <= max_delta_segments
 * 2. Enforce L1 non-overlap: L1 segments aligned to time windows
 * 3. Fold tombstones: L1 segments are tombstone-free
 * 4. Preserve snapshot isolation: atomic manifest publication
 * 5. Support a handle-drop callback when records are retired
 *
 * Stages (run sequentially per compaction):
 *   tl_compact_needed   -- trigger check, with a delete-debt sweep when the threshold is set
 *   tl_compact_select   -- pin manifest, choose input segments
 *   tl_compact_merge    -- k-way merge with tombstone filtering (off-lock)
 *   tl_compact_publish  -- atomically swap to a new manifest
 *
 * Bounded selection for OOO workloads
 * -----------------------------------
 * Out-of-order ingestion can produce wide L0 spans that, if compacted in
 * one shot, would rewrite huge L1 ranges. To keep work bounded:
 *
 * - Selection is anchored on the oldest backlog and capped at
 *   max_compaction_windows windows, max_compaction_inputs L0 segments,
 *   and compaction_target_bytes estimated output.
 * - L1 segments are pulled in only when the merge changes them: their
 *   window holds an input record, or an input tombstone newer than the
 *   segment covers its records (F-045).
 *
 * Publish rebases (F-044):
 * A flush is the only other manifest publisher, and it only adds L0
 * segments newer than every compaction input, whose tombstones up to the
 * merge's applied_seq the merge already applied. So when the manifest moved
 * during a compaction, publish rebuilds the new manifest on the live one
 * instead of discarding the merge. It holds flush_mu from its first build to
 * the swap, so no flush lands between a build and its compare: the rebuild
 * cannot lose, and no merge is thrown away (CP5-A-1). The rebuilt manifest
 * must still hold every input (the builder's removal check), and L0
 * additions are placed by generation, so a residual tombstone segment and
 * the newer flushed segments stay in generation order.
 *
 * Thread Safety:
 * - One compaction runs at a time: the background worker is the only
 *   compactor, and tl_maint_step() (manual mode) is not thread-safe by
 *   contract (timelog.h). No lock serialises two compactors: of two
 *   concurrent tl_maint_step() callers, the one that publishes second finds
 *   inputs gone and gets TL_EINVAL.
 * - writer_mu is held only for the short publication phase; the long merge
 *   runs without locks, the manifest builds under flush_mu alone (a flush
 *   waits for at most two builds and the swap).
 *
 * Trigger coupling with flush (background mode):
 * The worker evaluates tl_compact_needed() on every wake-up (periodic or
 * signalled). Trigger state can change without worker-driven flushes: a
 * user-called tl_flush() publishes L0 segments directly (and nudges the
 * worker via tl__maint_request_compact). The tombstone trigger and delete
 * debt count only tombstones already in L0 segments, so a delete that is
 * never flushed counts for neither: an idle instance reclaims nothing until
 * its memtable seals or tl_flush() runs. The check is cheap (manifest
 * counters, one pass over the L0 segments + capped O(T+W) cursor sweep) and
 * runs at most once per maintenance_wakeup_ms when idle.
 *
 * Handle-drop callback semantics:
 * - Callbacks are DEFERRED until AFTER a successful publish. During merge,
 *   dropped (ts, handle) pairs are collected but not fired.
 * - A rebased publish keeps them (same merge). On failure, pending drops
 *   are discarded and will be re-collected from the next merge.
 * - The callback is a "retired" notification, NOT a "safe to free" signal:
 *   existing snapshots may still reference the dropped record. Users who
 *   need safe payload reclamation must layer their own epoch / RCU /
 *   hazard-pointer scheme on top (see tl_on_drop_fn docs in timelog.h).
 *===========================================================================*/

/* Forward declarations */
struct tl_timelog;
typedef struct tl_timelog tl_timelog_t;
struct tl_snapshot;
typedef struct tl_snapshot tl_snapshot_t;

/*===========================================================================
 * Compaction Context
 *
 * Holds all state for a single compaction operation.
 * Created by select, populated by merge, consumed by publish.
 *===========================================================================*/

typedef struct tl_compact_ctx {
    tl_timelog_t*       tl;              /* Parent instance */
    tl_alloc_ctx_t*     alloc;           /* Allocator */

    /* Input segments (pinned during compaction) */
    tl_segment_t**      input_l0;        /* Selected L0 segments */
    size_t              input_l0_len;
    tl_segment_t**      input_l1;        /* Selected L1 segments; the merge drops those it keeps */
    size_t              input_l1_len;
    bool                capped;          /* A cap left L0 segments unselected */

    /* Base of the next publish: the selection's manifest, then the live one
     * a lost publish rebased onto (F-044). Pinned. */
    tl_manifest_t*      base_manifest;
    tl_snapshot_t*      snapshot;        /* Pinned snapshot (for tombs + seq) */
    tl_seq_t            applied_seq;     /* Tombstone watermark for outputs */

    /* Effective tombstone sets (two distinct sets with different purposes)
     *
     * tombs:         Union of tombstones from INPUT segments only (unclipped).
     *                Used for: residual tombstone computation (tombstones that
     *                extend beyond the merged output window range).
     *
     * tombs_clipped: Tombstones from snapshot (global), clipped to output
     *                window range [first_window_start, last_window_end).
     *                Used for: record filtering during the K-way merge.
     *
     * Using the wrong set causes incorrect results:
     * - tombs_clipped for residuals → misses tombstones outside window
     * - tombs for filtering → applies tombstones from outside compaction scope
     */
    tl_intervals_t      tombs;           /* From input segments, unclipped */
    tl_intervals_t      tombs_clipped;   /* From snapshot, clipped to output range */

    /* Output segments */
    tl_segment_t**      output_l1;       /* New L1 segments */
    size_t              output_l1_len;
    size_t              output_l1_cap;

    tl_segment_t*       residual_tomb;   /* Tombstone-only L0 for residuals */

    /* Configuration (copied from tl) */
    tl_grid_t           grid;            /* The windows of this compaction */
    size_t              target_page_bytes;
    uint32_t            generation;

    /* Handle drop callback (matches tl_config_t naming) */
    tl_on_drop_fn       on_drop_handle;
    void*               on_drop_ctx;

    /* (ts, handle) pairs of records tombstoned during merge, queued
     * here so that the on_drop_handle callback fires only AFTER a
     * successful publish.
     *
     * Firing before publish would let user code free a payload while
     * the record is still visible in the manifest if merge or publish
     * later fails, producing UAF/double-free. On failure or exhausted
     * attempts the queue is discarded; the next merge will re-collect the
     * same drops from the freshly selected inputs. */
    tl_record_t*        dropped_records;
    size_t              dropped_len;
    size_t              dropped_cap;

    /* Output range (computed from input selection): the output windows are
     * the grid's windows from output_min_ts's to output_max_ts's */
    tl_ts_t             output_min_ts;
    tl_ts_t             output_max_ts;
} tl_compact_ctx_t;

/*===========================================================================
 * Context Lifecycle
 *===========================================================================*/

/**
 * Initialize compaction context.
 * Does NOT select segments - call tl_compact_select() next.
 *
 * @param window_size Effective window size (caller must read under maint_mu):
 *                    ctx->grid becomes one epoch of it; tl_compact_one then
 *                    sets the log's grid
 */
void tl_compact_ctx_init(tl_compact_ctx_t* ctx,
                          tl_timelog_t* tl,
                          tl_alloc_ctx_t* alloc,
                          tl_ts_t window_size);

/**
 * Destroy compaction context and release all pinned resources.
 * Safe to call at any point (partial initialization cleanup).
 */
void tl_compact_ctx_destroy(tl_compact_ctx_t* ctx);

/*===========================================================================
 * Compaction Phases
 *===========================================================================*/

/**
 * Returns true if compaction should run.
 *
 * Triggers:
 * - L0 count >= max_delta_segments
 * - L0 tombstone intervals >= TL_COMPACT_TOMBSTONE_TRIGGER (4096; F-102)
 * - Delete-debt fraction exceeds delete_debt_threshold (when configured)
 *
 * Briefly acquires writer_mu to pin the manifest (prevents UAF on a
 * concurrent swap). This is an advisory check; the selection phase
 * re-validates from the live manifest.
 *
 * Background-mode trigger coupling is described in the header block at the
 * top of this file: the worker evaluates this on every wake-up.
 */
bool tl_compact_needed(const tl_timelog_t* tl);

/**
 * Select inputs for the next compaction.
 *
 * Pins the current manifest, greedily picks L0 segments (subject to
 * input/window/byte caps), computes their covered time range, and pulls
 * in each L1 segment whose window holds an input record or whose records an
 * input tombstone newer than the segment covers (F-045).
 *
 * The caller MUST call tl_compact_ctx_destroy() regardless of the
 * return value: this function acquires manifest pins and segment refs
 * that even a partial failure leaves attached to the context.
 *
 * @param ctx  Initialised compaction context
 * @return TL_OK on success (inputs selected and pinned)
 *         TL_EOF if no work needed
 *         TL_ENOMEM on allocation failure
 *         TL_EOVERFLOW if window ID computation overflows
 */
tl_status_t tl_compact_select(tl_compact_ctx_t* ctx);

/**
 * Run the K-way merge over the selected inputs and produce output
 * segments.
 *
 * The merge filters out records covered by the snapshot tombstone set
 * (clipped to the output window range), partitions surviving records
 * along window boundaries to form L1 segments, and builds a residual
 * tombstone-only L0 segment for any tombstone portions that extend
 * outside the output range.
 *
 * It cuts each window's records into pages as it emits them (F-108), and
 * merges no page an L1 input keeps (F-103): the full pages before the one its
 * window's smallest input record could land in, unless a filter tombstone
 * newer than the input overlaps its records. The window's new segment shares
 * them. An input that keeps every page and whose window got no record (all
 * deleted) stays in the manifest: the merge drops it from input_l1.
 *
 * Dropped records are queued onto ctx->dropped_records for the
 * callback that fires later, AFTER publish succeeds (see the
 * dropped_records comment above for why).
 *
 * @param ctx  Context with selected inputs
 * @return TL_OK on success (outputs built)
 *         TL_ENOMEM on allocation failure
 *         TL_EOVERFLOW if window span too large
 */
tl_status_t tl_compact_merge(tl_compact_ctx_t* ctx);

/**
 * Atomically swap the manifest to one that includes the compaction
 * outputs.
 *
 * Under flush_mu, the manifest builder runs against ctx->base_manifest
 * without writer_mu; writer_mu, which a snapshot capture holds too, is then
 * taken only for an O(1) pointer compare and swap, so concurrent readers see
 * either the old or new manifest. If the live manifest is no longer that
 * base (a flush published during the merge), ctx->base_manifest becomes the
 * live manifest and the build runs again, which nothing can overtake (F-044).
 * Each such rebase adds 1 to compaction_publish_ebusy and 1 to compaction_retries.
 *
 * @param ctx  Context with built outputs
 * @return TL_OK on success
 *         TL_EINVAL if an input left the manifest (a second compactor took
 *                   it; never within the one-compactor contract)
 *         TL_ENOMEM on allocation failure
 *         TL_EBUSY only from the test failpoint tl_test_force_ebusy_count
 */
tl_status_t tl_compact_publish(tl_compact_ctx_t* ctx);

/**
 * Initialize ctx as the cut of the L1 segment old (CP6d): its one input is
 * old, its one output a new L1 segment over old's pages in order, with the
 * window [old->window_start, end), old's generation and old's applied_seq;
 * its base, the live manifest. No record is copied. The caller publishes it
 * with tl_compact_publish, which rebases it over a flush as any compaction,
 * and destroys ctx whatever this returns.
 *
 * @param end  The cut window's end, past old's last record
 * @return TL_OK, or TL_ENOMEM
 */
tl_status_t tl_compact_cut_init(tl_compact_ctx_t* ctx, tl_timelog_t* tl, tl_segment_t* old, tl_ts_t end);

/**
 * Run select -> merge -> publish once. The publish cannot lose to a flush
 * (see tl_compact_publish), so a merge is never thrown away.
 *
 * @param tl          Timelog instance
 * @param capped      Optional (NULL allowed): set to true on TL_OK when a cap
 *                    left L0 segments for a later step, false otherwise.
 *                    Each TL_OK step consumes at least one L0 segment.
 * @return TL_OK on success
 *         TL_EOF if no work needed
 *         TL_EINVAL if an input left the manifest (see tl_compact_publish)
 *         TL_ENOMEM on allocation failure
 *         TL_EOVERFLOW if window span too large
 *         TL_EBUSY only from the test failpoint (see tl_compact_publish)
 */
tl_status_t tl_compact_one(tl_timelog_t* tl, bool* capped);

#ifdef TL_TEST_HOOKS
/**
 * Test-only: exposes the delete-debt heuristic for unit testing.
 */
double tl_test_compute_delete_debt(const tl_timelog_t* tl,
                                   const tl_manifest_t* m);

/**
 * Test-only: the log's window grid, under maint_mu. Copies the origin and up
 * to cap epochs' starts and sizes; returns the epoch count.
 */
uint32_t tl_test_grid(tl_timelog_t* tl, tl_ts_t* origin, tl_ts_t* start, tl_ts_t* size, uint32_t cap);

/** Test-only: the cuts published so far, in every log (relaxed). */
extern tl_atomic_u64 tl_test_cuts;
#endif

#endif /* TL_COMPACTION_H */
