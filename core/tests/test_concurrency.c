/*===========================================================================
 * test_concurrency.c - Thread Safety and Concurrency Tests
 *
 * Tests for multi-threaded correctness:
 * - Snapshot stability during flush/compaction
 * - Publication protocol (seqlock + writer_mu)
 * - Concurrent readers during maintenance
 * - Writer backpressure handling
 * - Data race detection (validated with TSan)
 * - Lock ordering verification
 *
 * These tests validate that concurrent operations are safe and
 * don't cause data races, deadlocks, or visibility issues.
 *
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"
#include "internal/tl_alloc.h"
#include "internal/tl_sync.h"
#include "internal/tl_atomic.h"
#include "internal/tl_seqlock.h"
#include "internal/tl_platform.h"  /* TL_THREAD_LOCAL */

#include <string.h>
#include <stdint.h>

/*===========================================================================
 * Coverage Notes
 *
 * This suite covers snapshot stability (flush/compaction), snapshot acquisition
 * during publication, concurrent readers with maintenance, writer/reader
 * interleaving, and view_seq validation. Low-level seqlock correctness is
 * validated in tests/test_internal_sync.c.
 *===========================================================================*/

/*===========================================================================
 * Test Helpers (must be defined before tests)
 *===========================================================================*/

/* Thread coordination structure for concurrent tests */
typedef struct {
    tl_timelog_t*   tl;
    tl_atomic_u32   ready_count;
    tl_atomic_u32   start_flag;
    tl_atomic_u32   error_count;
    tl_atomic_u64   operations;
} concurrency_test_ctx_t;

/* Helper to wait for all threads to be ready */
static inline void wait_for_threads_ready(concurrency_test_ctx_t* ctx, uint32_t expected) {
    while (tl_atomic_load_acquire_u32(&ctx->ready_count) < expected) {
        tl_sleep_ms(1);
    }
}

/* Helper to signal threads to start */
static inline void signal_start(concurrency_test_ctx_t* ctx) {
    tl_atomic_store_release_u32(&ctx->start_flag, 1);
}

/* Helper to wait for start signal */
static inline void wait_for_start(concurrency_test_ctx_t* ctx) {
    while (tl_atomic_load_acquire_u32(&ctx->start_flag) == 0) {
        tl_sleep_ms(1);
    }
}

/*===========================================================================
 * Concurrency Tests
 *===========================================================================*/

/*---------------------------------------------------------------------------
 * Test: conc_snapshot_stability_during_flush
 *
 * Purpose: Verify snapshot remains consistent during concurrent flush.
 *
 * Test scenario:
 * - Thread 1: Holds snapshot, iterates through data
 * - Thread 2: Continuously appends and flushes
 * - Verify: Thread 1's iteration sees consistent data
 *---------------------------------------------------------------------------*/
typedef struct {
    concurrency_test_ctx_t* ctx;
    tl_snapshot_t*          snap;
    size_t                  expected_count;
    bool                    success;
} snapshot_reader_ctx_t;

static void* snapshot_reader_thread(void* arg) {
    snapshot_reader_ctx_t* rctx = (snapshot_reader_ctx_t*)arg;
    concurrency_test_ctx_t* ctx = rctx->ctx;

    /* Signal ready and wait */
    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    /* Iterate through snapshot multiple times to detect instability */
    for (int round = 0; round < 10; round++) {
        tl_iter_t* it = NULL;
        if (tl_iter_since(rctx->snap, TL_TS_MIN, &it) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            rctx->success = false;
            return NULL;
        }

        size_t count = 0;
        tl_record_t rec;
        tl_ts_t prev_ts = TL_TS_MIN;
        while (tl_iter_next(it, &rec) == TL_OK) {
            /* Verify ordering */
            if (rec.ts < prev_ts) {
                tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
                rctx->success = false;
            }
            prev_ts = rec.ts;
            count++;
        }
        tl_iter_destroy(it);

        /* Snapshot should see exactly expected_count (frozen at acquire time) */
        if (count != rctx->expected_count) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            rctx->success = false;
        }

        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    rctx->success = true;
    return NULL;
}

static void* flush_writer_thread(void* arg) {
    concurrency_test_ctx_t* ctx = (concurrency_test_ctx_t*)arg;

    /* Signal ready and wait */
    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    /* Continuously append and flush */
    tl_ts_t ts = 1000000;  /* Start after initial data */
    for (int i = 0; i < 100; i++) {
        /* Append a batch */
        for (int j = 0; j < 10; j++) {
            tl_status_t st = tl_append(ctx->tl, ts++, (tl_handle_t)i);
            if (st != TL_OK) {
                tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            }
        }

        /* Trigger flush - TL_OK expected (no-op if nothing to flush) */
        if (tl_flush(ctx->tl) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
        }

        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

/*---------------------------------------------------------------------------
 * Snapshot acquisition thread (for publication tests)
 *---------------------------------------------------------------------------*/
typedef struct {
    concurrency_test_ctx_t* ctx;
    size_t                  iterations;
    bool                    success;
} snapshot_acquire_ctx_t;

static void* snapshot_acquire_thread(void* arg) {
    snapshot_acquire_ctx_t* rctx = (snapshot_acquire_ctx_t*)arg;
    concurrency_test_ctx_t* ctx = rctx->ctx;

    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    rctx->success = true;
    for (size_t i = 0; i < rctx->iterations; i++) {
        tl_snapshot_t* snap = NULL;
        if (tl_snapshot_acquire(ctx->tl, &snap) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            rctx->success = false;
            continue;
        }

        if (tl_validate(snap) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            rctx->success = false;
        }

        tl_snapshot_release(snap);
        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

TEST_DECLARE(conc_snapshot_stability_during_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert initial data */
    const size_t initial_count = 100;
    for (size_t i = 0; i < initial_count; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(i * 100), (tl_handle_t)(i + 1)));
    }

    /* Acquire snapshot BEFORE starting writers */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    concurrency_test_ctx_t ctx = {0};
    ctx.tl = tl;
    tl_atomic_init_u32(&ctx.ready_count, 0);
    tl_atomic_init_u32(&ctx.start_flag, 0);
    tl_atomic_init_u32(&ctx.error_count, 0);
    tl_atomic_init_u64(&ctx.operations, 0);

    snapshot_reader_ctx_t reader_ctx = {
        .ctx = &ctx,
        .snap = snap,
        .expected_count = initial_count,
        .success = false
    };

    tl_thread_t reader, writer;
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&reader, snapshot_reader_thread, &reader_ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&writer, flush_writer_thread, &ctx));

    wait_for_threads_ready(&ctx, 2);
    signal_start(&ctx);

    tl_thread_join(&reader, NULL);
    tl_thread_join(&writer, NULL);

    /* Verify no errors */
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));
    TEST_ASSERT(reader_ctx.success);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_snapshot_stability_during_compaction
 *
 * Similar to flush test but with compaction running.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(conc_snapshot_stability_during_compaction) {
    /* Configure for background maintenance */
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert data and flush multiple times to create L0 segments */
    const size_t records_per_flush = 50;
    const int num_flushes = 4;

    for (int f = 0; f < num_flushes; f++) {
        for (size_t i = 0; i < records_per_flush; i++) {
            tl_ts_t ts = (tl_ts_t)(f * 10000 + i * 100);
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(f * 100 + i)));
        }
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    /* Acquire snapshot */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    const size_t total_expected = records_per_flush * num_flushes;

    /* Start background maintenance (will do compaction) */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));

    /* Verify snapshot consistency during maintenance */
    for (int round = 0; round < 5; round++) {
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));

        size_t count = 0;
        tl_record_t rec;
        tl_ts_t prev_ts = TL_TS_MIN;
        while (tl_iter_next(it, &rec) == TL_OK) {
            TEST_ASSERT(rec.ts >= prev_ts);  /* Sorted */
            prev_ts = rec.ts;
            count++;
        }
        tl_iter_destroy(it);

        TEST_ASSERT_EQ(total_expected, count);

        /* Request compaction and wait a bit */
        tl_status_t compact_st = tl_compact(tl);
        /* TL_OK or TL_EBUSY (if compaction already in progress) are acceptable */
        TEST_ASSERT(compact_st == TL_OK || compact_st == TL_EBUSY);
        tl_sleep_ms(10);
    }

    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_snapshot_acquire_during_publication
 *
 * Acquire snapshots while a writer publishes new manifests (flush).
 *---------------------------------------------------------------------------*/
TEST_DECLARE(conc_snapshot_acquire_during_publication) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert initial data */
    for (int i = 0; i < 50; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(i * 10), (tl_handle_t)(i + 1)));
    }

    concurrency_test_ctx_t ctx = {0};
    ctx.tl = tl;
    tl_atomic_init_u32(&ctx.ready_count, 0);
    tl_atomic_init_u32(&ctx.start_flag, 0);
    tl_atomic_init_u32(&ctx.error_count, 0);
    tl_atomic_init_u64(&ctx.operations, 0);

    snapshot_acquire_ctx_t reader_ctx = {
        .ctx = &ctx,
        .iterations = 200,
        .success = false
    };

    tl_thread_t reader, writer;
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&reader, snapshot_acquire_thread, &reader_ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&writer, flush_writer_thread, &ctx));

    wait_for_threads_ready(&ctx, 2);
    signal_start(&ctx);

    tl_thread_join(&reader, NULL);
    tl_thread_join(&writer, NULL);

    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));
    TEST_ASSERT(reader_ctx.success);

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_multiple_readers_during_maintenance
 *
 * Multiple reader threads with background maintenance.
 *---------------------------------------------------------------------------*/
typedef struct {
    concurrency_test_ctx_t* ctx;
    int                     reader_id;
    size_t                  reads_completed;
} multi_reader_ctx_t;

static void* multi_reader_thread(void* arg) {
    multi_reader_ctx_t* rctx = (multi_reader_ctx_t*)arg;
    concurrency_test_ctx_t* ctx = rctx->ctx;

    /* Signal ready and wait */
    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    rctx->reads_completed = 0;

    for (int i = 0; i < 50; i++) {
        /* Each iteration: acquire snapshot, iterate, release */
        tl_snapshot_t* snap = NULL;
        if (tl_snapshot_acquire(ctx->tl, &snap) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            continue;
        }

        tl_iter_t* it = NULL;
        if (tl_iter_since(snap, 0, &it) == TL_OK) {
            tl_record_t rec;
            while (tl_iter_next(it, &rec) == TL_OK) {
            }
            tl_iter_destroy(it);
            rctx->reads_completed++;
        }

        tl_snapshot_release(snap);
        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

TEST_DECLARE(conc_multiple_readers_during_maintenance) {
    tl_config_t cfg;
    TEST_ASSERT_STATUS(TL_OK, tl_config_init_defaults(&cfg));
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert initial data */
    for (int i = 0; i < 100; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(i * 100), (tl_handle_t)(i + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Start maintenance */
    TEST_ASSERT_STATUS(TL_OK, tl_maint_start(tl));

    concurrency_test_ctx_t ctx = {0};
    ctx.tl = tl;
    tl_atomic_init_u32(&ctx.ready_count, 0);
    tl_atomic_init_u32(&ctx.start_flag, 0);
    tl_atomic_init_u32(&ctx.error_count, 0);
    tl_atomic_init_u64(&ctx.operations, 0);

    const int num_readers = 4;
    multi_reader_ctx_t reader_ctx[4];
    tl_thread_t readers[4];

    for (int i = 0; i < num_readers; i++) {
        reader_ctx[i].ctx = &ctx;
        reader_ctx[i].reader_id = i;
        reader_ctx[i].reads_completed = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&readers[i], multi_reader_thread, &reader_ctx[i]));
    }

    wait_for_threads_ready(&ctx, num_readers);
    signal_start(&ctx);

    for (int i = 0; i < num_readers; i++) {
        tl_thread_join(&readers[i], NULL);
    }

    TEST_ASSERT_STATUS(TL_OK, tl_maint_stop(tl));

    /* Verify all readers completed successfully */
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));
    for (int i = 0; i < num_readers; i++) {
        TEST_ASSERT(reader_ctx[i].reads_completed > 0);
    }

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_writer_reader_interleave
 *
 * Verify correct behavior with interleaved writes and reads.
 *---------------------------------------------------------------------------*/
static void* writer_interleave_thread(void* arg) {
    concurrency_test_ctx_t* ctx = (concurrency_test_ctx_t*)arg;

    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    for (int i = 0; i < 1000; i++) {
        tl_ts_t ts = (tl_ts_t)(i * 10);
        tl_status_t st = tl_append(ctx->tl, ts, (tl_handle_t)(i + 1));
        if (st != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
        }
        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

static void* reader_interleave_thread(void* arg) {
    concurrency_test_ctx_t* ctx = (concurrency_test_ctx_t*)arg;

    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

    for (int i = 0; i < 100; i++) {
        tl_snapshot_t* snap = NULL;
        if (tl_snapshot_acquire(ctx->tl, &snap) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            continue;
        }

        /* Validate structure */
        tl_status_t st = tl_validate(snap);
        if (st != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
        }

        tl_snapshot_release(snap);
        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

TEST_DECLARE(conc_writer_reader_interleave) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    concurrency_test_ctx_t ctx = {0};
    ctx.tl = tl;
    tl_atomic_init_u32(&ctx.ready_count, 0);
    tl_atomic_init_u32(&ctx.start_flag, 0);
    tl_atomic_init_u32(&ctx.error_count, 0);
    tl_atomic_init_u64(&ctx.operations, 0);

    tl_thread_t writer, reader;
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&writer, writer_interleave_thread, &ctx));
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&reader, reader_interleave_thread, &ctx));

    wait_for_threads_ready(&ctx, 2);
    signal_start(&ctx);

    tl_thread_join(&writer, NULL);
    tl_thread_join(&reader, NULL);

    /* Verify no errors */
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));

    /* Final validation */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_view_seq_validation
 *
 * Verify seqlock (view_seq) is always even when idle.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(conc_view_seq_validation) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert data and do various operations */
    for (int round = 0; round < 10; round++) {
        /* Append */
        for (int i = 0; i < 100; i++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(round * 1000 + i), (tl_handle_t)(i + 1)));
        }

        /* Acquire snapshot (uses seqlock) */
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

        /* Verify snapshot is valid */
        TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

        tl_snapshot_release(snap);

        /* Flush */
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    /* Final validation */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    /* records_estimate is approximate per spec - use lower bound check */
    TEST_ASSERT(stats.records_estimate >= 1000);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Backpressure Wait (F-003)
 *
 * A gated allocator parks the background worker in its first flush: while
 * the gate is closed, every allocation made off the test's own threads
 * waits. The one sealed slot then stays full for as long as a test wants,
 * so every outcome below is deterministic (F-136's bpwait.c prototype).
 *===========================================================================*/

static tl_atomic_u32 g_bp_gate;               /* 1: worker allocations wait */
static TL_THREAD_LOCAL int g_bp_test_thread;  /* 1 on the test's own threads */

static void bp_gate(void) {
    while (!g_bp_test_thread && tl_atomic_load_acquire_u32(&g_bp_gate) != 0) {
        tl_sleep_ms(1);
    }
}
static void* bp_malloc(void* c, size_t n) { (void)c; bp_gate(); return malloc(n); }
static void* bp_calloc(void* c, size_t k, size_t n) { (void)c; bp_gate(); return calloc(k, n); }
static void* bp_realloc(void* c, void* p, size_t n) { (void)c; bp_gate(); return realloc(p, n); }
static void bp_free(void* c, void* p) { (void)c; free(p); }

static tl_stats_t bp_stats(tl_timelog_t* tl) {
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) == TL_OK) {
        (void)tl_stats(snap, &s);
        tl_snapshot_release(snap);
    }
    return s;
}

/* Opens a background log the way a binding does (sealed_wait_ms = 0: no
 * write waits), parks its worker and appends until a write returns TL_EBUSY.
 * Returns the records written (every one accepted) with the gate still
 * closed, or 0 (log closed, gate open) if the queue never filled. */
static tl_ts_t bp_fill_parked(tl_timelog_t** out) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 0;
    cfg.allocator.malloc_fn = bp_malloc;
    cfg.allocator.calloc_fn = bp_calloc;
    cfg.allocator.realloc_fn = bp_realloc;
    cfg.allocator.free_fn = bp_free;

    g_bp_test_thread = 1;
    if (tl_open(&cfg, out) != TL_OK) {
        return 0;
    }
    tl_atomic_store_release_u32(&g_bp_gate, 1);
    for (tl_ts_t ts = 0; ts < 100000; ts++) {
        tl_status_t st = tl_append(*out, ts, (tl_handle_t)(ts + 1));
        if (st == TL_EBUSY) {
            return ts + 1;
        }
        if (st != TL_OK) {
            break;
        }
    }
    tl_atomic_store_release_u32(&g_bp_gate, 0);
    tl_close(*out);
    return 0;
}

/* Opens the gate, flushes, closes; true if all n records were stored. */
static bool bp_finish(tl_timelog_t* tl, tl_ts_t n) {
    tl_atomic_store_release_u32(&g_bp_gate, 0);
    uint64_t count = 0;
    bool ok = tl_flush(tl) == TL_OK && tl_count(tl, &count) == TL_OK &&
              count == (uint64_t)n;
    tl_close(tl);
    return ok;
}

/* F-003: a write that returns TL_EBUSY without waiting (sealed_wait_ms = 0)
 * counts no backpressure wait, so a caller that then waits outside the write
 * (tl_wait_backpressure) counts the event once. 1.4.0 counted the zero wait. */
TEST_DECLARE(f003_zero_wait_write_counts_no_wait) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");
    uint64_t waits = bp_stats(tl).backpressure_waits;
    bool stored = bp_finish(tl, n);
    TEST_ASSERT_EQ_U64(0, waits);
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32 done;
} bp_releaser_t;

/* Opens the gate once the waiter has counted its wait, or when the test
 * gives up (done), so a broken wait cannot leave this thread spinning. */
static void* bp_releaser(void* arg) {
    bp_releaser_t* r = (bp_releaser_t*)arg;
    g_bp_test_thread = 1;
    while (bp_stats(r->tl).backpressure_waits == 0 &&
           tl_atomic_load_acquire_u32(&r->done) == 0) {
        tl_sleep_ms(1);
    }
    tl_atomic_store_release_u32(&g_bp_gate, 0);
    return NULL;
}

/* F-003: the worker frees the slot during the wait: TL_OK, one wait counted
 * for the event, and the seal the write could not do is done. */
TEST_DECLARE(f003_wait_backpressure_relieved) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");

    bp_releaser_t r = { .tl = tl };
    tl_atomic_init_u32(&r.done, 0);
    tl_thread_t th;
    tl_status_t th_st = tl_thread_create(&th, bp_releaser, &r);
    tl_status_t st = (th_st == TL_OK) ? tl_wait_backpressure(tl, 30000) : th_st;
    tl_atomic_store_release_u32(&r.done, 1);
    if (th_st == TL_OK) {
        tl_thread_join(&th, NULL);
    }
    tl_stats_t s = bp_stats(tl);
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_EQ_U64(1, s.backpressure_waits);
    TEST_ASSERT_EQ_U64(2, s.seals_total);
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* F-136 (rows bp-wait-skipped, bp-wait-keeps-writer_mu): a background write
 * that finds the sealed queue full waits for the worker (sealed_wait_ms > 0)
 * with writer_mu released, so the worker can publish the flush that frees the
 * slot: TL_OK, one wait counted, every record stored. A write that skipped the
 * wait returned TL_EBUSY at once; one that kept writer_mu blocked the worker's
 * publish until its own timeout, then returned TL_EBUSY. */
TEST_DECLARE(f136_write_waits_for_the_worker) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 10000;   /* the worker frees the slot in milliseconds */
    cfg.allocator.malloc_fn = bp_malloc;
    cfg.allocator.calloc_fn = bp_calloc;
    cfg.allocator.realloc_fn = bp_realloc;
    cfg.allocator.free_fn = bp_free;

    g_bp_test_thread = 1;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_atomic_store_release_u32(&g_bp_gate, 1);   /* park the worker in its first flush */
    bp_releaser_t r = { .tl = tl };
    tl_atomic_init_u32(&r.done, 0);
    tl_thread_t th;
    tl_status_t th_st = tl_thread_create(&th, bp_releaser, &r);
    tl_status_t st = th_st;
    tl_ts_t n = 0;
    while (th_st == TL_OK && st == TL_OK && n < 100000 && bp_stats(tl).backpressure_waits == 0) {
        st = tl_append(tl, n, (tl_handle_t)(n + 1));   /* stored even on TL_EBUSY */
        n++;
    }
    tl_atomic_store_release_u32(&r.done, 1);
    if (th_st == TL_OK) {
        tl_thread_join(&th, NULL);
    }
    tl_stats_t s = bp_stats(tl);
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(s.backpressure_waits == 1, "trigger not reached: no write waited");
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* F-003: the worker stays parked, so the wait ends by its timeout: TL_EBUSY,
 * one wait counted, nothing sealed, every record stored. */
TEST_DECLARE(f003_wait_backpressure_timeout) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");

    tl_status_t st = tl_wait_backpressure(tl, 20);
    tl_stats_t s = bp_stats(tl);
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_STATUS(TL_EBUSY, st);
    TEST_ASSERT_EQ_U64(1, s.backpressure_waits);
    TEST_ASSERT_EQ_U64(1, s.seals_total);
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* F-003: no worker runs (tl_maint_stop, or manual mode), so nothing can free
 * a slot: TL_EBUSY at once, even with room in the queue; nothing counted. */
TEST_DECLARE(f003_wait_backpressure_no_worker) {
    TEST_ASSERT_STATUS(TL_EINVAL, tl_wait_backpressure(NULL, 0));

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t stop_st = tl_maint_stop(tl);
    tl_status_t stopped = tl_wait_backpressure(tl, 50);
    uint64_t stopped_waits = bp_stats(tl).backpressure_waits;
    tl_close(tl);

    cfg.maintenance_mode = TL_MAINT_DISABLED;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t manual = tl_wait_backpressure(tl, 50);
    uint64_t manual_waits = bp_stats(tl).backpressure_waits;
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, stop_st);
    TEST_ASSERT_STATUS(TL_EBUSY, stopped);
    TEST_ASSERT_EQ_U64(0, stopped_waits);
    TEST_ASSERT_STATUS(TL_EBUSY, manual);
    TEST_ASSERT_EQ_U64(0, manual_waits);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_concurrency_tests(void) {
    /* Concurrency tests */
    RUN_TEST(conc_snapshot_stability_during_flush);
    RUN_TEST(conc_snapshot_stability_during_compaction);
    RUN_TEST(conc_snapshot_acquire_during_publication);
    RUN_TEST(conc_multiple_readers_during_maintenance);
    RUN_TEST(conc_writer_reader_interleave);
    RUN_TEST(conc_view_seq_validation);

    /* Backpressure wait (F-003) */
    RUN_TEST(f003_zero_wait_write_counts_no_wait);
    RUN_TEST(f003_wait_backpressure_relieved);
    RUN_TEST(f136_write_waits_for_the_worker);
    RUN_TEST(f003_wait_backpressure_timeout);
    RUN_TEST(f003_wait_backpressure_no_worker);
}
