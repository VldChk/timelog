/*===========================================================================
 * test_concurrency.c - Thread Safety and Concurrency Tests
 *
 * Tests for multi-threaded correctness:
 * - Snapshot stability during flush/compaction
 * - Publication protocol (writer_mu)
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
#include "internal/tl_platform.h"  /* TL_THREAD_LOCAL */
#include "internal/tl_timelog_internal.h"  /* F-043: the memtable behind a log */
#include "query/tl_snapshot.h"
#include "maint/tl_compaction.h"

#include <string.h>
#include <stdint.h>

/*===========================================================================
 * Coverage Notes
 *
 * This suite covers snapshot stability (flush/compaction, later deletes),
 * snapshot acquisition during publication, oracle-checked readers during
 * background maintenance, and writer/reader interleaving.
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

/* Records a full scan of snap yields, or SIZE_MAX if the scan fails or
 * yields them out of timestamp order. */
static size_t conc_scan(const tl_snapshot_t* snap) {
    tl_iter_t* it = NULL;
    if (tl_iter_since(snap, TL_TS_MIN, &it) != TL_OK) {
        return SIZE_MAX;
    }
    size_t n = 0;
    tl_record_t rec;
    tl_ts_t prev_ts = TL_TS_MIN;
    tl_status_t st;
    while ((st = tl_iter_next(it, &rec)) == TL_OK && rec.ts >= prev_ts) {
        prev_ts = rec.ts;
        n++;
    }
    tl_iter_destroy(it);
    return (st == TL_EOF) ? n : SIZE_MAX;
}

static tl_stats_t conc_stats(tl_timelog_t* tl) {
    tl_stats_t s;
    memset(&s, 0, sizeof(s));
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) == TL_OK) {
        (void)tl_stats(snap, &s);
        tl_snapshot_release(snap);
    }
    return s;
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

    /* Set once; only a failure below changes it */
    rctx->success = true;

    /* Iterate through snapshot multiple times to detect instability: it sees
     * exactly expected_count records, in order (frozen at acquire time) */
    for (int round = 0; round < 10; round++) {
        if (conc_scan(rctx->snap) != rctx->expected_count) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            rctx->success = false;
        }
        tl_atomic_fetch_add_u64(&ctx->operations, 1, TL_MO_RELAXED);
    }

    return NULL;
}

/* Appends 100 batches of 10 records from ts 1,000,000, each followed by a
 * flush and a delete of one 100-wide slice of [0, 10000), where the tests
 * put their initial records: by the end every initial record is deleted. */
static void* flush_writer_thread(void* arg) {
    concurrency_test_ctx_t* ctx = (concurrency_test_ctx_t*)arg;

    /* Signal ready and wait */
    tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELEASE);
    wait_for_start(ctx);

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

        if (tl_delete_range(ctx->tl, (tl_ts_t)i * 100, (tl_ts_t)i * 100 + 100) != TL_OK) {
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

    /* After the writer: the frozen snapshot still sees its 100 records, the
     * log only the writer's 1,000 (the deletes removed the initial ones) */
    size_t frozen = conc_scan(snap);
    uint64_t live = 0;
    tl_status_t count_st = tl_count(tl, &live);

    /* Verify no errors */
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));
    TEST_ASSERT(reader_ctx.success);
    TEST_ASSERT_EQ_SIZE(initial_count, frozen);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(1000, live);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Test: conc_snapshot_stability_during_compaction
 *
 * A snapshot taken over 4 L0 segments keeps seeing exactly their records
 * while the background worker compacts them, and after it has (F-116: the
 * test now waits until the worker has compacted).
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

    /* The worker runs since tl_open; below the L0 threshold it compacts only
     * on request. The snapshot is read while the worker compacts. */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    uint64_t compactions = 0;
    for (int i = 0; i < 1000 && compactions == 0; i++) {  /* liveness poll, up to 10 s */
        TEST_ASSERT_EQ_SIZE(total_expected, conc_scan(snap));
        compactions = conc_stats(tl).compactions_total;
        if (compactions == 0) {
            tl_sleep_ms(10);
        }
    }
    TEST_ASSERT_MSG(compactions > 0, "the worker did not compact on request within 10 s");

    /* After the compaction: the snapshot still sees its records, in order */
    TEST_ASSERT_EQ_SIZE(total_expected, conc_scan(snap));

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
 * Test: conc_flush_never_shows_a_memrun_twice
 *
 * A flush swaps in its segment and pops its memrun in one writer_mu hold.
 * Readers count on fresh snapshots while a writer appends four records and
 * flushes, so a reader often waits on writer_mu at the swap. A count above the
 * records appended so far is a memrun seen in its segment and in the queue.
 * The writer stops at the first such count. A race: one CPU rarely shows it.
 * The writer starts after three counts, and some count must end while it
 * writes; a failed count is an error (F-343).
 *---------------------------------------------------------------------------*/
static void* count_bound_reader(void* arg) {
    concurrency_test_ctx_t* ctx = (concurrency_test_ctx_t*)arg;
    while (tl_atomic_load_acquire_u32(&ctx->start_flag) == 0) {   /* set when the writer is done */
        tl_snapshot_t* snap = NULL;
        uint64_t n = 0;
        if (tl_snapshot_acquire(ctx->tl, &snap) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
            continue;
        }
        uint64_t appended = tl_atomic_load_acquire_u64(&ctx->operations);
        tl_status_t st = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &n);
        tl_snapshot_release(snap);
        if (st != TL_OK || n > appended) {
            tl_atomic_fetch_add_u32(&ctx->error_count, 1, TL_MO_RELAXED);
        } else {
            tl_atomic_fetch_add_u32(&ctx->ready_count, 1, TL_MO_RELAXED);   /* here: counts done */
        }
    }
    return NULL;
}

TEST_DECLARE(conc_flush_never_shows_a_memrun_twice) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    concurrency_test_ctx_t ctx = {0};
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &ctx.tl));
    tl_atomic_init_u32(&ctx.ready_count, 0);
    tl_atomic_init_u32(&ctx.start_flag, 0);
    tl_atomic_init_u32(&ctx.error_count, 0);
    tl_atomic_init_u64(&ctx.operations, 0);   /* records appended, counted before each append */

    tl_thread_t readers[3];
    for (int i = 0; i < 3; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&readers[i], count_bound_reader, &ctx));
    }
    while (tl_atomic_load_relaxed_u32(&ctx.ready_count) < 3 && tl_atomic_load_relaxed_u32(&ctx.error_count) == 0) {
        tl_sleep_ms(1);   /* liveness poll: the readers count before the writes start */
    }
    uint32_t counts_before = tl_atomic_load_relaxed_u32(&ctx.ready_count);
    tl_ts_t ts = 0;
    for (int i = 0; i < 10000 && tl_atomic_load_relaxed_u32(&ctx.error_count) == 0; i++) {
        for (int k = 0; k < 4; k++) {
            tl_atomic_fetch_add_u64(&ctx.operations, 1, TL_MO_ACQ_REL);
            if (tl_append(ctx.tl, ts++, 1) != TL_OK) {
                tl_atomic_fetch_add_u32(&ctx.error_count, 1, TL_MO_RELAXED);
            }
        }
        if (tl_flush(ctx.tl) != TL_OK) {
            tl_atomic_fetch_add_u32(&ctx.error_count, 1, TL_MO_RELAXED);
        }
        if (i % 128 == 127) {   /* keep L0 short: each count visits every segment */
            (void)tl_compact(ctx.tl);
            while (tl_maint_step(ctx.tl) == TL_OK) {}
        }
    }
    uint32_t counts_during = tl_atomic_load_relaxed_u32(&ctx.ready_count) - counts_before;
    tl_atomic_store_release_u32(&ctx.start_flag, 1);
    for (int i = 0; i < 3; i++) {
        tl_thread_join(&readers[i], NULL);
    }
    tl_close(ctx.tl);
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&ctx.error_count));
    TEST_ASSERT_MSG(counts_during > 0, "trigger not reached: no count ended while the writer wrote");
}

/*---------------------------------------------------------------------------
 * Test: f116_oracle_readers_during_maintenance
 *
 * Readers during background seals, flushes and compactions, checked against a
 * model (F-116; replaces a test that gave the worker nothing to do). A small
 * memtable and a low L0 threshold keep the worker busy while the main thread
 * writes a fixed schedule of in-order and out-of-order appends, deletes and
 * flushes, mirroring every stored write in the model. Each reader checks, on
 * its own snapshots, timestamp order and that the count equals the scan. The
 * readers read on until the worker has compacted and a read has started after
 * it ("trigger not reached" otherwise: they once stopped with the writer, in
 * most runs before any compaction). At the end a full scan must equal the
 * model.
 *---------------------------------------------------------------------------*/
#define F116_READERS 3
#define F116_ROUNDS  40

typedef struct {
    tl_timelog_t* tl;
    test_model_t  model;    /* the writer's; read by the test after the joins */
    tl_handle_t   handles;  /* last handle used */
    tl_atomic_u32 stop;
    tl_atomic_u32 errors;
    tl_atomic_u32 reads;
} f116_ctx_t;

static void* f116_reader(void* arg) {
    f116_ctx_t* c = (f116_ctx_t*)arg;
    do {  /* at least one read, even when the writer is done first */
        tl_snapshot_t* snap = NULL;
        size_t n = SIZE_MAX;
        uint64_t count = UINT64_MAX;
        if (tl_snapshot_acquire(c->tl, &snap) == TL_OK) {
            n = conc_scan(snap);
            (void)tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &count);
            tl_snapshot_release(snap);
        }
        if (n == SIZE_MAX || count != (uint64_t)n) {
            tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
        }
        tl_atomic_fetch_add_u32(&c->reads, 1, TL_MO_RELAXED);
    } while (tl_atomic_load_acquire_u32(&c->stop) == 0);
    return NULL;
}

/* One write of the schedule. A stored write (TL_OK, or TL_EBUSY: stored under
 * backpressure) goes into the model; any other status is an error. */
static void f116_append(f116_ctx_t* c, tl_ts_t ts) {
    tl_handle_t h = ++c->handles;
    tl_status_t st = tl_append(c->tl, ts, h);
    if (st == TL_OK || st == TL_EBUSY) {
        c->model.recs[c->model.len++] = (tl_record_t){ .ts = ts, .handle = h };
    } else {
        tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
    }
}

static void f116_delete(f116_ctx_t* c, tl_ts_t t1, tl_ts_t t2) {
    tl_status_t st = (t1 == TL_TS_MIN) ? tl_delete_before(c->tl, t2)
                                       : tl_delete_range(c->tl, t1, t2);
    if (st == TL_OK || st == TL_EBUSY) {
        test_model_delete(&c->model, t1, t2);
    } else {
        tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
    }
}

TEST_DECLARE(f116_oracle_readers_during_maintenance) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 16 * 1024;  /* a seal every few hundred records */
    cfg.max_delta_segments = 4;          /* compactions while the writer runs */

    f116_ctx_t c = { .model = { .recs = malloc(F116_ROUNDS * 250 * sizeof(tl_record_t)) } };
    TEST_ASSERT_NOT_NULL(c.model.recs);
    tl_atomic_init_u32(&c.stop, 0);
    tl_atomic_init_u32(&c.errors, 0);
    tl_atomic_init_u32(&c.reads, 0);
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &c.tl));

    tl_thread_t readers[F116_READERS];
    int started = 0;
    while (started < F116_READERS &&
           tl_thread_create(&readers[started], f116_reader, &c) == TL_OK) {
        started++;
    }

    /* Per round: 50 out-of-order records back in the previous round's span,
     * 200 in order, a delete of both kinds; a flush every 4th round. */
    for (int r = 0; r < F116_ROUNDS; r++) {
        tl_ts_t base = (tl_ts_t)r * 1000;
        for (int i = 0; r > 0 && i < 50; i++) {
            f116_append(&c, base - 998 + i * 16);
        }
        for (int i = 0; i < 200; i++) {
            f116_append(&c, base + i * 4);
        }
        tl_status_t fst = (r % 4 == 3) ? tl_flush(c.tl) : TL_OK;
        if (fst != TL_OK) {   /* tl_flush gives no TL_EBUSY since 1.5 (F-044, F-343) */
            tl_atomic_fetch_add_u32(&c.errors, 1, TL_MO_RELAXED);
        }
        f116_delete(&c, base - 600, base - 500);
    }
    f116_delete(&c, TL_TS_MIN, 1000);  /* tl_delete_before at a stored timestamp */

    /* The readers read on through a compaction: once the worker has compacted,
     * wait for more reads than there are readers, so at least one read started
     * after the compaction (liveness poll, up to 10 s). */
    uint32_t mark = UINT32_MAX;
    for (int i = 0; i < 1000 && tl_atomic_load_relaxed_u32(&c.reads) <= mark; i++) {
        if (mark == UINT32_MAX && conc_stats(c.tl).compactions_total > 0) {
            mark = tl_atomic_load_relaxed_u32(&c.reads) + F116_READERS;
        }
        tl_sleep_ms(10);
    }
    bool reached = mark != UINT32_MAX && tl_atomic_load_relaxed_u32(&c.reads) > mark;
    tl_atomic_store_release_u32(&c.stop, 1);
    for (int i = 0; i < started; i++) {
        tl_thread_join(&readers[i], NULL);
    }

    tl_snapshot_t* snap = NULL;
    bool matches = false;
    uint64_t count = 0;
    if (tl_snapshot_acquire(c.tl, &snap) == TL_OK) {
        matches = test_model_matches(&c.model, snap);
        (void)tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &count);
        tl_snapshot_release(snap);
    }
    size_t expected = c.model.len;
    free(c.model.recs);
    tl_close(c.tl);

    TEST_ASSERT_EQ(F116_READERS, started);
    TEST_ASSERT_MSG(reached, "trigger not reached: no read after a compaction within 10 s");
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&c.errors));
    TEST_ASSERT_MSG(matches, "final scan differs from the writer's model");
    TEST_ASSERT_EQ_U64(expected, count);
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
 * Test: f043_readers_share_the_run_across_growth_and_seal
 *
 * F-043: snapshots share the active run's buffers with the writer. Four
 * readers acquire, scan and count in a loop while one writer appends, deletes
 * active records and flushes. Per round the writer also holds two snapshots
 * of its own: G across a growth of the run, H across the flush's seal, which
 * drops records H still shows. The readers check that every record pairs its
 * handle with its timestamp, in strictly increasing order (every timestamp is
 * unique, so a record seen twice fails too), and that the count matches the
 * scan; G and H must equal the writer's model at their capture. Under TSan
 * every access to the shared buffers is checked.
 *---------------------------------------------------------------------------*/
#define F043_READERS 4
#define F043_ROUNDS  20
#define F043_PER     600

typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32 stop;
    tl_atomic_u32 errors;
    tl_atomic_u32 reads;
} f043_ctx_t;

static void* f043_reader(void* arg) {
    f043_ctx_t* c = (f043_ctx_t*)arg;
    do {  /* at least one read, even when the writer is done first */
        tl_snapshot_t* snap = NULL;
        tl_iter_t* it = NULL;
        bool ok = tl_snapshot_acquire(c->tl, &snap) == TL_OK &&
                  tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
        uint64_t n = 0;
        if (ok) {
            tl_record_t rec;
            tl_ts_t prev = TL_TS_MIN;
            tl_status_t st;
            while ((st = tl_iter_next(it, &rec)) == TL_OK) {
                ok = ok && (n == 0 || rec.ts > prev) && rec.handle == (tl_handle_t)rec.ts + 1;
                prev = rec.ts;
                n++;
            }
            uint64_t count = UINT64_MAX;
            ok = ok && st == TL_EOF &&
                 tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &count) == TL_OK && count == n;
        }
        tl_iter_destroy(it);
        tl_snapshot_release(snap);
        if (!ok) {
            tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
        }
        tl_atomic_fetch_add_u32(&c->reads, 1, TL_MO_RELAXED);
    } while (tl_atomic_load_acquire_u32(&c->stop) == 0);
    return NULL;
}

TEST_DECLARE(f043_readers_share_the_run_across_growth_and_seal) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;   /* seals happen at the writer's flushes */

    f043_ctx_t c;
    memset(&c, 0, sizeof(c));
    tl_atomic_init_u32(&c.stop, 0);
    tl_atomic_init_u32(&c.errors, 0);
    tl_atomic_init_u32(&c.reads, 0);
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &c.tl));
    size_t cap = F043_ROUNDS * F043_PER;
    test_model_t m = { (tl_record_t*)malloc(cap * sizeof(tl_record_t)), 0 };
    test_model_t mg = { (tl_record_t*)malloc(cap * sizeof(tl_record_t)), 0 };
    test_model_t mh = { (tl_record_t*)malloc(cap * sizeof(tl_record_t)), 0 };
    TEST_ASSERT(m.recs != NULL && mg.recs != NULL && mh.recs != NULL);

    tl_thread_t readers[F043_READERS];
    int started = 0;
    while (started < F043_READERS &&
           tl_thread_create(&readers[started], f043_reader, &c) == TL_OK) {
        started++;
    }
    for (int i = 0; i < 1000 && tl_atomic_load_relaxed_u32(&c.reads) < F043_READERS; i++) {
        tl_sleep_ms(10);   /* liveness poll: the readers are reading (up to 10 s) */
    }
    uint32_t reads_before = tl_atomic_load_relaxed_u32(&c.reads);

    bool grew = true;
    bool shared_seal = true;
    bool isolated = true;
    uint32_t errors = 0;
    for (int r = 0; r < F043_ROUNDS; r++) {
        tl_ts_t base = (tl_ts_t)r * 1000;
        tl_snapshot_t* g = NULL;
        tl_snapshot_t* h = NULL;
        for (int i = 0; i < F043_PER; i++) {
            if (i == F043_PER / 2) {   /* 300 records in 512 slots: G spans the growth */
                errors += tl_snapshot_acquire(c.tl, &g) != TL_OK;
                memcpy(mg.recs, m.recs, m.len * sizeof(tl_record_t));
                mg.len = m.len;
            }
            tl_ts_t ts = base + i;
            errors += tl_append(c.tl, ts, (tl_handle_t)ts + 1) != TL_OK;
            m.recs[m.len++] = (tl_record_t){ .ts = ts, .handle = (tl_handle_t)ts + 1 };
        }
        grew = grew && g != NULL && tl_snapshot_memview(g)->run_buf != c.tl->memtable.run;
        errors += tl_snapshot_acquire(c.tl, &h) != TL_OK;
        memcpy(mh.recs, m.recs, m.len * sizeof(tl_record_t));
        mh.len = m.len;
        shared_seal = shared_seal && h != NULL &&
                      tl_snapshot_memview(h)->run_buf == c.tl->memtable.run;
        errors += tl_delete_range(c.tl, base + 100, base + 200) != TL_OK;
        test_model_delete(&m, base + 100, base + 200);
        errors += tl_delete_range(c.tl, base + 400, base + 450) != TL_OK;
        test_model_delete(&m, base + 400, base + 450);
        errors += tl_flush(c.tl) != TL_OK;   /* seals the run H shares */
        isolated = isolated && g != NULL && h != NULL &&
                   test_model_matches(&mg, g) && test_model_matches(&mh, h);
        tl_snapshot_release(g);
        tl_snapshot_release(h);
    }
    uint32_t reads_during = tl_atomic_load_relaxed_u32(&c.reads) - reads_before;

    tl_atomic_store_release_u32(&c.stop, 1);
    for (int i = 0; i < started; i++) {
        tl_thread_join(&readers[i], NULL);
    }
    tl_snapshot_t* snap = NULL;
    bool matches = false;
    if (tl_snapshot_acquire(c.tl, &snap) == TL_OK) {
        matches = test_model_matches(&m, snap);
        tl_snapshot_release(snap);
    }
    tl_close(c.tl);
    free(m.recs);
    free(mg.recs);
    free(mh.recs);

    /* The defects first, then the triggers (CP6A-C-7): a broken seal must
     * not report a liveness trigger instead. */
    TEST_ASSERT_EQ(F043_READERS, started);
    TEST_ASSERT_EQ(0, errors);
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&c.errors));
    TEST_ASSERT_MSG(isolated, "a snapshot held across a growth or a seal differs from its model");
    TEST_ASSERT_MSG(matches, "final scan differs from the writer's model");
    TEST_ASSERT_MSG(reads_during >= F043_READERS,
                    "trigger not reached: the readers did not read while the writer wrote");
    TEST_ASSERT_MSG(grew, "trigger not reached: the run did not grow past a snapshot's buffer");
    TEST_ASSERT_MSG(shared_seal, "trigger not reached: the flush sealed a run no snapshot shared");
}

/*---------------------------------------------------------------------------
 * Test: f043_tsan_handoff_of_shared_buffers
 *
 * F-043 (CP6A-C-3): the orders D25's sharing rests on, made deterministic for
 * TSan; the readers above reach them only by timing. Every signal between the
 * threads is a relaxed flag, so it adds no happens-before edge.
 * 1. The reader reads the run its snapshot shares and releases it; then the
 *    writer grows the run in place. The only edge from those reads to the
 *    realloc is the refcount: the reader's acq_rel release, the writer's
 *    acquire load in tl_rcbuf_shared.
 * 2. The reader holds the pending deletes while the writer adds one adjacent
 *    to the last (another seq, so the two stay apart), and reads them only
 *    then: the writer must append past what the reader was given and leave
 *    the unchanged last interval alone.
 * Without TSan the test checks only what the reader saw.
 *---------------------------------------------------------------------------*/
typedef struct {
    tl_timelog_t* tl;
    tl_atomic_u32 phase;
    tl_status_t acq[2];     /* the reader's two snapshot acquires */
    uint64_t seen_run;      /* records the reader scanned in step 1 */
    uint64_t seen_tombs;    /* tombstones its snapshot of step 2 counts */
} f043_ho_t;

static void f043_ho_wait(f043_ho_t* h, uint32_t phase) {
    while (tl_atomic_load_relaxed_u32(&h->phase) != phase) {
        tl_sleep_ms(1);
    }
}

static uint64_t f043_ho_scan(tl_snapshot_t* snap) {
    uint64_t n = 0;
    tl_iter_t* it = NULL;
    if (tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK) {
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            n++;
        }
    }
    tl_iter_destroy(it);
    return n;
}

/* The reader passes every phase whether its acquires succeed or not, so a
 * failed one ends the test by name, not by the watchdog (F-343). */
static void* f043_ho_reader(void* arg) {
    f043_ho_t* h = (f043_ho_t*)arg;
    tl_snapshot_t* snap = NULL;
    h->acq[0] = tl_snapshot_acquire(h->tl, &snap);      /* shares 15 records in 16 slots */
    tl_atomic_store_relaxed_u32(&h->phase, 1);
    f043_ho_wait(h, 2);                                 /* the writer appended a 16th */
    if (h->acq[0] == TL_OK) {
        h->seen_run = f043_ho_scan(snap);
        tl_snapshot_release(snap);                      /* the last reference to the run */
    }
    tl_atomic_store_relaxed_u32(&h->phase, 3);
    f043_ho_wait(h, 4);                                 /* one delete pending */
    snap = NULL;
    h->acq[1] = tl_snapshot_acquire(h->tl, &snap);
    tl_atomic_store_relaxed_u32(&h->phase, 5);
    f043_ho_wait(h, 6);                                 /* the writer appended a second */
    if (h->acq[1] == TL_OK) {
        tl_stats_t s;
        h->seen_tombs = tl_stats(snap, &s) == TL_OK ? s.tombstone_count : 0;
        (void)f043_ho_scan(snap);
        tl_snapshot_release(snap);
    }
    tl_atomic_store_relaxed_u32(&h->phase, 7);
    return NULL;
}

TEST_DECLARE(f043_tsan_handoff_of_shared_buffers) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    f043_ho_t h;
    memset(&h, 0, sizeof(h));
    tl_atomic_init_u32(&h.phase, 0);
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &h.tl));
    for (tl_ts_t ts = 0; ts < 15; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(h.tl, ts, (tl_handle_t)ts + 1));
    }
    tl_thread_t th;
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&th, f043_ho_reader, &h));
    f043_ho_wait(&h, 1);
    tl_status_t st1 = tl_append(h.tl, 15, 16);          /* fits: the reader still shares */
    tl_atomic_store_relaxed_u32(&h.phase, 2);
    f043_ho_wait(&h, 3);
    tl_status_t st2 = tl_append(h.tl, 16, 17);          /* 17 > 16 slots: grows in place */
    tl_status_t st3 = tl_delete_range(h.tl, 100, 101);
    tl_atomic_store_relaxed_u32(&h.phase, 4);
    f043_ho_wait(&h, 5);
    tl_status_t st4 = tl_delete_range(h.tl, 101, 102);  /* appends past the reader's one */
    tl_atomic_store_relaxed_u32(&h.phase, 6);
    f043_ho_wait(&h, 7);
    tl_thread_join(&th, NULL);
    tl_close(h.tl);

    TEST_ASSERT(st1 == TL_OK && st2 == TL_OK && st3 == TL_OK && st4 == TL_OK);
    TEST_ASSERT_STATUS(TL_OK, h.acq[0]);
    TEST_ASSERT_STATUS(TL_OK, h.acq[1]);
    TEST_ASSERT_EQ_U64(15, h.seen_run);
    TEST_ASSERT_EQ_U64(1, h.seen_tombs);
}

/*===========================================================================
 * F-034: threads that share one snapshot create and destroy iterators on it.
 * The Debug build's outstanding-iterator counter was a plain uint32_t: lost
 * updates tripped its asserts ("iter_count > 0" in destroy, or "Outstanding
 * iterators" at release). Release builds have no counter.
 *===========================================================================*/

typedef struct {
    tl_snapshot_t* snap;
    tl_atomic_u32  ready;
    tl_atomic_u32  errors;
} f034_ctx_t;

static void* f034_iter_thread(void* arg) {
    f034_ctx_t* c = (f034_ctx_t*)arg;
    tl_atomic_fetch_add_u32(&c->ready, 1, TL_MO_RELAXED);
    while (tl_atomic_load_relaxed_u32(&c->ready) < 4) {
        /* start together */
    }
    for (int i = 0; i < 50000; i++) {
        tl_iter_t* it = NULL;
        if (tl_iter_range(c->snap, 0, 10, &it) != TL_OK) {
            tl_atomic_fetch_add_u32(&c->errors, 1, TL_MO_RELAXED);
            break;
        }
        tl_iter_destroy(it);
    }
    return NULL;
}

TEST_DECLARE(f034_shared_snapshot_iterators) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1, 1));

    f034_ctx_t c;
    memset(&c, 0, sizeof(c));
    tl_atomic_init_u32(&c.ready, 0);
    tl_atomic_init_u32(&c.errors, 0);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &c.snap));

    tl_thread_t th[4];
    int started = 0;
    while (started < 4 && tl_thread_create(&th[started], f034_iter_thread, &c) == TL_OK) {
        started++;
    }
    if (started < 4) {   /* unblock the started ones */
        tl_atomic_fetch_add_u32(&c.ready, (uint32_t)(4 - started), TL_MO_RELAXED);
    }
    for (int i = 0; i < started; i++) {
        tl_thread_join(&th[i], NULL);
    }
    tl_snapshot_release(c.snap);
    tl_close(tl);

    TEST_ASSERT(started == 4);
    TEST_ASSERT_EQ(0, tl_atomic_load_relaxed_u32(&c.errors));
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
    uint64_t waits = conc_stats(tl).backpressure_waits;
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
    while (conc_stats(r->tl).backpressure_waits == 0 &&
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
    tl_stats_t s = conc_stats(tl);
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
    while (th_st == TL_OK && st == TL_OK && n < 100000 && conc_stats(tl).backpressure_waits == 0) {
        st = tl_append(tl, n, (tl_handle_t)(n + 1));   /* stored even on TL_EBUSY */
        n++;
    }
    tl_atomic_store_release_u32(&r.done, 1);
    if (th_st == TL_OK) {
        tl_thread_join(&th, NULL);
    }
    tl_stats_t s = conc_stats(tl);
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_MSG(s.backpressure_waits == 1, "trigger not reached: no write waited");
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* The least time tl_monotonic_ms shows for a timed wait of ms that ran out:
 * all of it but the clock's last millisecond on POSIX (macOS waits on
 * CLOCK_REALTIME); half on Windows, which may end a timed wait a clock tick
 * early (F-343). */
#ifdef _WIN32
#define BP_WAIT_FLOOR_MS(ms) ((ms) / 2)
#else
#define BP_WAIT_FLOOR_MS(ms) ((ms) - 1)
#endif

/* F-136: no worker frees the slot in time: the write that waits (sealed_wait_ms
 * > 0) returns TL_EBUSY after its one wait, and it stays stored. The wait
 * ends by its timeout whatever the clock: the worker stays parked until
 * bp_finish, after the write returned. The count is no witness of the wait
 * (one per call that finds the queue full), so the write's own time is:
 * BP_WAIT_FLOOR_MS of its wait at least (F-343). */
TEST_DECLARE(f136_write_wait_times_out_busy_and_stored) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    cfg.sealed_wait_ms = 50;
    cfg.allocator.malloc_fn = bp_malloc;
    cfg.allocator.calloc_fn = bp_calloc;
    cfg.allocator.realloc_fn = bp_realloc;
    cfg.allocator.free_fn = bp_free;

    g_bp_test_thread = 1;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_atomic_store_release_u32(&g_bp_gate, 1);   /* park the worker in its first flush */
    tl_status_t st = TL_OK;
    tl_ts_t n = 0;
    uint64_t took = 0;   /* the last write's time, in ms */
    while (st == TL_OK && n < 100000 && conc_stats(tl).backpressure_waits == 0) {
        uint64_t t0 = tl_monotonic_ms();
        st = tl_append(tl, n, (tl_handle_t)(n + 1));
        took = tl_monotonic_ms() - t0;
        n++;
    }
    uint64_t waits = conc_stats(tl).backpressure_waits;
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_MSG(waits == 1, "trigger not reached: no write waited");
    TEST_ASSERT_STATUS(TL_EBUSY, st);
    TEST_ASSERT_MSG(took >= BP_WAIT_FLOOR_MS(50), "the write that waited returned before its 50 ms ran out: "
                    "no deadline expired");
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* F-003: the worker stays parked, so the wait ends by its timeout: TL_EBUSY,
 * one wait counted, nothing sealed, every record stored, and the call took
 * BP_WAIT_FLOOR_MS of its timeout at least. The timeout outlasts the worker's
 * default wake-up, 100 ms, so a wait cut into slices of it fails (F-343). */
TEST_DECLARE(f003_wait_backpressure_timeout) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");

    uint64_t t0 = tl_monotonic_ms();
    tl_status_t st = tl_wait_backpressure(tl, 250);
    uint64_t took = tl_monotonic_ms() - t0;
    tl_stats_t s = conc_stats(tl);
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_STATUS(TL_EBUSY, st);
    TEST_ASSERT_EQ_U64(1, s.backpressure_waits);
    TEST_ASSERT_EQ_U64(1, s.seals_total);
    TEST_ASSERT_MSG(took >= BP_WAIT_FLOOR_MS(250), "the wait returned before its 250 ms ran out: no deadline "
                    "expired");
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

typedef struct {
    tl_timelog_t* tl;
    tl_status_t   st;
    tl_atomic_u32 done;
} bp_waiter_t;

static void* bp_waiter(void* arg) {
    bp_waiter_t* w = (bp_waiter_t*)arg;
    g_bp_test_thread = 1;
    w->st = tl_wait_backpressure(w->tl, 60000);
    tl_atomic_store_release_u32(&w->done, 1);
    return NULL;
}

static void* bp_stopper(void* arg) {
    g_bp_test_thread = 1;
    (void)tl_maint_stop((tl_timelog_t*)arg);
    return NULL;
}

/* F-003 (cp2a-a-4): a tl_maint_stop() that lands during a backpressure wait
 * ends it with TL_EBUSY: no worker will free a slot. The worker stays parked
 * (the stop joins it only once the gate opens), so only the stop can end the
 * wait. 4a0be50 waited out the whole timeout. The stop starts only once the
 * waiter is in its wait (F-343): it counts under memtable_mu and holds the
 * lock until the wait releases it, so after this thread has taken the lock a
 * waiter that has not returned is waiting. */
TEST_DECLARE(f003_stop_ends_backpressure_wait) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");

    bp_waiter_t w = { .tl = tl, .st = TL_EINTERNAL };
    tl_atomic_init_u32(&w.done, 0);
    tl_thread_t waiter;
    tl_thread_t stopper;
    bool waiting = tl_thread_create(&waiter, bp_waiter, &w) == TL_OK;
    for (int i = 0; waiting && i < 5000 && conc_stats(tl).backpressure_waits == 0; i++) {
        tl_sleep_ms(1);
    }
    bool counted = waiting && conc_stats(tl).backpressure_waits == 1;
    if (counted) {
        tl_mutex_lock(&tl->memtable_mu);
        tl_mutex_unlock(&tl->memtable_mu);
    }
    bool in_wait = counted && tl_atomic_load_acquire_u32(&w.done) == 0;
    bool stopping = in_wait && tl_thread_create(&stopper, bp_stopper, tl) == TL_OK;
    for (int i = 0; stopping && i < 5000 && tl_atomic_load_acquire_u32(&w.done) == 0; i++) {
        tl_sleep_ms(1);   /* gate closed: nothing but the stop can end the wait */
    }
    bool ended = tl_atomic_load_acquire_u32(&w.done) != 0;
    tl_atomic_store_release_u32(&g_bp_gate, 0);   /* the parked flush completes */
    if (stopping) {
        tl_thread_join(&stopper, NULL);
    }
    if (waiting) {
        tl_thread_join(&waiter, NULL);
    }
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_MSG(counted, "trigger not reached: the waiter counted no wait");
    TEST_ASSERT_MSG(in_wait, "the waiter returned before the stop: no wait for the stop to end");
    TEST_ASSERT_MSG(stopping, "trigger not reached: no stopper");
    TEST_ASSERT_MSG(ended, "the wait outlived the stop: it waits for its timeout");
    TEST_ASSERT_STATUS(TL_EBUSY, w.st);
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/* Appends until a write returns TL_EBUSY: the sealed queue is full and a
 * seal is pending. Returns the last status. */
static tl_status_t f003_fill(tl_timelog_t* tl) {
    tl_status_t st = TL_OK;
    for (tl_ts_t ts = 0; ts < 100000 && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
    }
    return st;
}

/* F-003: no worker runs (tl_maint_stop, or manual mode), so nothing can free
 * a slot: TL_EBUSY at once, nothing counted. F-380: with a seal pending, after
 * a write's TL_EBUSY, so that the no-worker test decides; on an empty log the
 * test for nothing to seal returned first. */
TEST_DECLARE(f003_wait_backpressure_no_worker) {
    TEST_ASSERT_STATUS(TL_EINVAL, tl_wait_backpressure(NULL, 0));

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 512;
    cfg.sealed_max_runs = 1;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t stop_st = tl_maint_stop(tl);
    tl_status_t stopped_fill = f003_fill(tl);
    tl_status_t stopped = tl_wait_backpressure(tl, 50);
    uint64_t stopped_waits = conc_stats(tl).backpressure_waits;
    tl_close(tl);

    cfg.maintenance_mode = TL_MAINT_DISABLED;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_status_t manual_fill = f003_fill(tl);
    tl_status_t manual = tl_wait_backpressure(tl, 50);
    uint64_t manual_waits = conc_stats(tl).backpressure_waits;
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_OK, stop_st);
    TEST_ASSERT_STATUS(TL_EBUSY, stopped_fill);   /* trigger: a seal is pending */
    TEST_ASSERT_STATUS(TL_EBUSY, stopped);
    TEST_ASSERT_EQ_U64(0, stopped_waits);
    TEST_ASSERT_STATUS(TL_EBUSY, manual_fill);
    TEST_ASSERT_STATUS(TL_EBUSY, manual);
    TEST_ASSERT_EQ_U64(0, manual_waits);
}

/* F-043, F-108 (CP6A-C-5): the seal tl_wait_backpressure performs runs
 * through try_seal_once, which drops the cached memview first: a reader may
 * have filled it since the write that returned TL_EBUSY. Kept, the cache
 * shares the run, so the seal hands the run on at its doubled capacity
 * (F-108 part a). The worker flushes the full queue, the test's last stats
 * snapshot is cached, the worker is parked again, and the wait seals; the
 * worker's flush of that memrun waits at the gate, so the test can look. */
TEST_DECLARE(f043_wait_backpressure_seal_drops_the_cached_memview) {
    tl_timelog_t* tl = NULL;
    tl_ts_t n = bp_fill_parked(&tl);
    TEST_ASSERT_MSG(n > 0, "trigger not reached: the sealed queue never filled");
    tl_atomic_store_release_u32(&g_bp_gate, 0);
    tl_stats_t s = conc_stats(tl);
    for (int i = 0; i < 1000 && s.memtable_sealed_runs > 0; i++) {
        tl_sleep_ms(10);   /* liveness poll: the worker flushes the queue (up to 10 s) */
        s = conc_stats(tl);
    }
    tl_atomic_store_release_u32(&g_bp_gate, 1);
    bool cached = s.memtable_sealed_runs == 0 && tl->memview_cache != NULL &&
                  tl_rcbuf_shared(tl->memtable.run);
    tl_status_t st = tl_wait_backpressure(tl, 30000);
    const tl_memtable_t* mt = &tl->memtable;
    const tl_memrun_t* mr = (mt->sealed_len == 1) ? tl_memtable_sealed_at(mt, 0) : NULL;
    bool fitted = mr != NULL && mr->run_owner != NULL && mr->run_owner->cap == mr->run_len;
    size_t slots = (mr != NULL && mr->run_owner != NULL) ? mr->run_owner->cap : 0;
    size_t len = (mr != NULL) ? mr->run_len : 0;
    bool stored = bp_finish(tl, n);

    TEST_ASSERT_MSG(cached, "trigger not reached: no cached memview shared the run before the wait");
    TEST_ASSERT_STATUS(TL_OK, st);
    char msg[200];
    snprintf(msg, sizeof(msg),
             "F-043: the seal of tl_wait_backpressure kept %zu slots for %zu records: the cached "
             "memview shared the run", slots, len);
    TEST_ASSERT_MSG(fitted, msg);
    TEST_ASSERT_MSG(stored, "a record written under backpressure is missing");
}

/*---------------------------------------------------------------------------
 * CP5-A-1 (F-044): an application thread that appends one record and flushes,
 * as fast as it can, next to the background worker (the review's starve.c,
 * over 200 one-record L1 segments that every manifest build copies). A flush
 * that lands during a merge makes the publish rebase; none may throw its merge
 * away. 3b91e01 lost 3 publish windows in a row now and then and did: 3 to 6
 * merges in each of 30 Debug runs (1 to 62 per 4 s run in the review), as
 * 1.4.0 did on any flush. A short merge (Release) sees no flush in some runs
 * of F044_FLUSHES, so the loop goes on until a publish has rebased, up to 100
 * times as many flushes, while L0 stays under F044_FLUSHES segments ("trigger
 * not reached" otherwise; it needs two CPUs: on one, the worker mostly
 * compacts between two flushes). L0 must drain once the loop stops; its peak
 * is only reported: it grows during each merge, which no flush waits for. A
 * publish waits for one flush at most (F-214); before that hand-off flush_mu's
 * unfairness let the loop hold a publish off for thousands of flushes (1
 * Release run in 300, at a load of 8 on 8 CPUs, landed no compaction in its
 * second half, peak L0 2,551). Counts only: the loop length is a number of
 * flushes.
 *---------------------------------------------------------------------------*/
#define F044_FLUSHES 4000

TEST_DECLARE(f044_flush_loop_next_to_the_worker) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t pre[200];
    for (int i = 0; i < 200; i++) {
        pre[i] = (tl_record_t){ .ts = (tl_ts_t)i * 1000, .handle = 1 };
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append_batch(tl, pre, 200, 0));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_stats_t s0 = conc_stats(tl);
    for (int i = 0; i < 1000 && (s0.segments_l0 != 0 || s0.segments_l1 != 200); i++) {
        tl_sleep_ms(10);   /* liveness poll: the preload compacts (up to 10 s) */
        s0 = conc_stats(tl);
    }

    uint32_t errors = 0;
    uint64_t peak_l0 = 0;
    uint64_t done_mid = 0;
    uint64_t rebases = 0;
    int flushes = 0;
    for (; flushes < F044_FLUSHES ||
           (rebases == 0 && peak_l0 < F044_FLUSHES && flushes < 100 * F044_FLUSHES); flushes++) {
        tl_ts_t ts = 200 * 1000 + flushes;   /* into the newest windows */
        tl_status_t ast = tl_append(tl, ts, (tl_handle_t)1);
        tl_status_t fst = tl_flush(tl);
        errors += (ast != TL_OK && ast != TL_EBUSY) || fst != TL_OK;   /* no TL_EBUSY from tl_flush (F-343) */
        if (flushes % 64 == 0 || flushes == F044_FLUSHES / 2) {
            tl_stats_t s = conc_stats(tl);
            peak_l0 = TL_MAX(peak_l0, s.segments_l0);
            rebases = s.compaction_publish_ebusy - s0.compaction_publish_ebusy;
            if (flushes == F044_FLUSHES / 2) {
                done_mid = s.compactions_total;
            }
        }
    }
    tl_stats_t s1 = conc_stats(tl);
    tl_stats_t s2 = s1;
    for (int i = 0; i < 1000 && s2.segments_l0 > 8; i++) {
        tl_sleep_ms(10);   /* liveness poll: the worker catches up (up to 10 s) */
        s2 = conc_stats(tl);
    }
    tl_close(tl);

    rebases = s1.compaction_publish_ebusy - s0.compaction_publish_ebusy;
    uint64_t exhausted = rebases - (s1.compaction_retries - s0.compaction_retries);
    char msg[256];
    snprintf(msg, sizeof msg,
             "%llu merges thrown away, %llu failed steps (%llu rebases in %d flushes, %llu + %llu compactions, "
             "peak L0 %llu)",
             (unsigned long long)exhausted, (unsigned long long)(s1.maint_failures - s0.maint_failures),
             (unsigned long long)rebases, flushes, (unsigned long long)(done_mid - s0.compactions_total),
             (unsigned long long)(s1.compactions_total - done_mid), (unsigned long long)peak_l0);
    TEST_ASSERT_EQ_U64(0, s0.segments_l0);
    TEST_ASSERT_EQ_U64(200, s0.segments_l1);
    TEST_ASSERT_EQ(0, errors);
    TEST_ASSERT_MSG(rebases > 0, "trigger not reached: no flush landed during a merge");
    TEST_ASSERT_MSG(exhausted == 0 && s1.maint_failures == s0.maint_failures, msg);
    TEST_ASSERT_MSG(s2.segments_l0 <= 8, "L0 did not drain back to max_delta_segments");
}

#ifdef TL_TEST_HOOKS
extern void (*tl_test_publish_hook)(tl_timelog_t* tl);   /* tl_compaction.c */
extern uint64_t tl_test_publish_flushes0;                 /* tl_compaction.c */

static tl_atomic_u64 g_f214_most;     /* most flushes published ahead of one compaction publish */
static tl_atomic_u64 g_f214_behind;   /* manifest builds that had a flush published ahead */

/* tl_test_publish_hook, on the worker under flush_mu after each build: the
 * flushes published since the publish asked for flush_mu. */
static void f214_count_flushes_ahead(tl_timelog_t* tl) {
    uint64_t n = tl_atomic_load_u64(&tl->flushes_total, TL_MO_SEQ_CST) - tl_test_publish_flushes0;
    if (n > tl_atomic_load_relaxed_u64(&g_f214_most)) {
        tl_atomic_store_relaxed_u64(&g_f214_most, n);
    }
    if (n > 0) {
        tl_atomic_inc_u64(&g_f214_behind);
    }
}

/*---------------------------------------------------------------------------
 * F-214: next to a thread that appends one record and flushes, as fast as it
 * can, a compaction publish lets at most one flush publish ahead of it: the
 * one in progress when it asked for flush_mu. flush_mu is not fair, and the
 * flusher took it again before the woken publish ran, so 1f2708a let the
 * publish wait for a run of flushes (thousands on a loaded machine) while L0
 * grew by one segment each. The loop runs until 200 builds had a flush ahead,
 * up to 400,000 flushes, and needs 20: on one CPU a flush ahead takes a
 * preemption inside a flush, and the cap gave fewer than 200 in 5 runs of 6.
 * Each such build is one chance for that wait to show: with 20 as the stop,
 * the mutant passed 1 run of 3 beside a heavy run (F-234). Counts only.
 *---------------------------------------------------------------------------*/
TEST_DECLARE(f214_a_waiting_publish_goes_before_the_next_flush) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;

    tl_atomic_init_u64(&g_f214_most, 0);
    tl_atomic_init_u64(&g_f214_behind, 0);
    tl_test_publish_hook = f214_count_flushes_ahead;   /* before the worker starts */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    uint32_t errors = 0;
    int flushes = 0;
    for (; flushes < 400000 && tl_atomic_load_relaxed_u64(&g_f214_behind) < 200; flushes++) {
        tl_status_t ast = tl_append(tl, (tl_ts_t)flushes, (tl_handle_t)1);
        tl_status_t fst = tl_flush(tl);
        errors += (ast != TL_OK && ast != TL_EBUSY) || fst != TL_OK;
    }
    tl_stats_t s = conc_stats(tl);
    tl_close(tl);   /* joins the worker */
    tl_test_publish_hook = NULL;

    uint64_t most = tl_atomic_load_relaxed_u64(&g_f214_most);
    uint64_t behind = tl_atomic_load_relaxed_u64(&g_f214_behind);
    char msg[200];
    snprintf(msg, sizeof msg, "a compaction publish waited for %llu flushes (%llu builds had one ahead; %d flushes, "
             "%llu compactions)", (unsigned long long)most, (unsigned long long)behind, flushes,
             (unsigned long long)s.compactions_total);
    TEST_ASSERT_EQ(0, errors);
    TEST_ASSERT_MSG(behind >= 20, "trigger not reached: fewer than 20 publishes found a flush in progress");
    TEST_ASSERT_MSG(most <= 1, msg);
}

/* F-214: a drain waits before each memrun, not once per tl_flush. The drop
 * callback of its first memrun runs with flush_mu held and parks there until a
 * publish asks for flush_mu, so the publish always arrives in mid-drain, on any
 * number of CPUs. It then waits for no further flush. */
static tl_atomic_u32 g_f214_drops;
static tl_timelog_t* g_f214_tl;

static void f214_park_until_a_publish_asks(void* ctx, tl_ts_t ts, tl_handle_t h) {
    (void)ctx; (void)ts; (void)h;
    if (tl_atomic_fetch_add_u32(&g_f214_drops, 1, TL_MO_SEQ_CST) == 0) {
        while (tl_atomic_load_u32(&g_f214_tl->publish_waiting, TL_MO_SEQ_CST) == 0) {
            tl_sleep_ms(1);
        }
    }
}

static void* f214_publisher(void* arg) {
    tl_status_t* st = (tl_status_t*)arg;
    while (tl_atomic_load_u32(&g_f214_drops, TL_MO_SEQ_CST) == 0) {
        tl_sleep_ms(1);
    }
    *st = tl_compact_one(g_f214_tl, NULL);
    return NULL;
}

TEST_DECLARE(f214_a_drain_of_many_memruns_lets_the_publish_go_first) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;
    cfg.memtable_max_bytes = 4096;      /* 256 records a memrun */
    cfg.sealed_max_runs = 16;
    cfg.on_drop_handle = f214_park_until_a_publish_asks;
    tl_atomic_init_u64(&g_f214_most, 0);
    tl_atomic_init_u64(&g_f214_behind, 0);
    tl_atomic_init_u32(&g_f214_drops, 0);
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &g_f214_tl));
    tl_timelog_t* tl = g_f214_tl;
    tl_ts_t ts = 0;
    for (int i = 0; i < 2; i++) {       /* L0 for the compaction */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts++, (tl_handle_t)1));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }
    tl_ts_t first = ts;
    for (int i = 0; i < 8 * 256; i++) {
        tl_status_t ast = tl_append(tl, ts++, (tl_handle_t)1);
        TEST_ASSERT(ast == TL_OK || ast == TL_EBUSY);
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, first, first + 1));
    uint64_t sealed = conc_stats(tl).memtable_sealed_runs;

    tl_test_publish_hook = f214_count_flushes_ahead;
    tl_status_t pub = TL_EINTERNAL;
    tl_thread_t th;
    TEST_ASSERT_STATUS(TL_OK, tl_thread_create(&th, f214_publisher, &pub));
    tl_status_t fst = tl_flush(tl);
    tl_thread_join(&th, NULL);
    tl_test_publish_hook = NULL;
    uint64_t compactions = conc_stats(tl).compactions_total;
    tl_close(tl);

    uint64_t most = tl_atomic_load_relaxed_u64(&g_f214_most);
    char msg[120];
    snprintf(msg, sizeof msg, "a publish waited for %llu flushes of a drain of %llu memruns",
             (unsigned long long)most, (unsigned long long)sealed);
    TEST_ASSERT_STATUS(TL_OK, fst);
    TEST_ASSERT_STATUS(TL_OK, pub);
    TEST_ASSERT_MSG(sealed >= 7 && compactions == 1, "trigger not reached: no drain, or no publish in it");
    TEST_ASSERT_MSG(most <= 1, msg);
}

#endif /* TL_TEST_HOOKS */

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_concurrency_tests(void) {
    /* Every test here runs threads: a failure ends the run */
    RUN_TEST_OR_EXIT(conc_snapshot_stability_during_flush);
    RUN_TEST_OR_EXIT(conc_snapshot_stability_during_compaction);
    RUN_TEST_OR_EXIT(conc_snapshot_acquire_during_publication);
    RUN_TEST_OR_EXIT(conc_flush_never_shows_a_memrun_twice);
    RUN_TEST_OR_EXIT(f116_oracle_readers_during_maintenance);
    RUN_TEST_OR_EXIT(conc_writer_reader_interleave);
    RUN_TEST_OR_EXIT(f043_readers_share_the_run_across_growth_and_seal);
    RUN_TEST_OR_EXIT(f043_tsan_handoff_of_shared_buffers);
    RUN_TEST_OR_EXIT(f044_flush_loop_next_to_the_worker);
#ifdef TL_TEST_HOOKS
    RUN_TEST_OR_EXIT(f214_a_waiting_publish_goes_before_the_next_flush);
    RUN_TEST_OR_EXIT(f214_a_drain_of_many_memruns_lets_the_publish_go_first);
#endif

    /* Backpressure wait (F-003) */
    RUN_TEST_OR_EXIT(f003_zero_wait_write_counts_no_wait);
    RUN_TEST_OR_EXIT(f003_wait_backpressure_relieved);
    RUN_TEST_OR_EXIT(f136_write_waits_for_the_worker);
    RUN_TEST_OR_EXIT(f136_write_wait_times_out_busy_and_stored);
    RUN_TEST_OR_EXIT(f003_wait_backpressure_timeout);
    RUN_TEST_OR_EXIT(f003_stop_ends_backpressure_wait);
    RUN_TEST_OR_EXIT(f003_wait_backpressure_no_worker);
    RUN_TEST_OR_EXIT(f043_wait_backpressure_seal_drops_the_cached_memview);
    RUN_TEST_OR_EXIT(f034_shared_snapshot_iterators);
}
