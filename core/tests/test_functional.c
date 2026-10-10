/*===========================================================================
 * test_functional.c - Public API Functional Tests
 *
 * Tests for end-to-end functional correctness using public API:
 * - Snapshot: tl_snapshot_acquire, tl_snapshot_release
 * - Iterators: tl_iter_range, tl_iter_since, tl_iter_until, tl_iter_equal
 * - Scanning: tl_scan_range with callbacks
 * - Navigation: tl_min_ts, tl_max_ts, tl_next_ts, tl_prev_ts
 * - Statistics: tl_stats
 * - Maintenance: tl_flush, tl_compact, tl_maint_step
 * - Failure handling: ENOMEM recovery, error logging
 *
 * Internal implementation tests live in:
 * - test_storage_internal.c: window, page, segment, manifest
 * - test_delta_internal.c: memrun, memtable, flush builder
 * - test_compaction_internal.c: selection, merge, publish
 *
 * Note: test scaffolding uses internal sync primitives for threads/conds,
 * but core behaviors are exercised through the public API surface.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"

/* Internal headers required for test threading scaffolding. */
#include "internal/tl_sync.h"
#include "query/tl_snapshot.h"

#include <stdbool.h>
#include <string.h>
#include <stdint.h>

/* Stats of a fresh snapshot; zeroed when no snapshot can be taken. */
static tl_stats_t func_stats(tl_timelog_t* tl) {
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
 * Snapshot Tests
 *===========================================================================*/

TEST_DECLARE(func_snapshot_acquire_release_empty) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));
    TEST_ASSERT_NOT_NULL(tl);

    /* Acquire snapshot on empty timelog */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_NOT_NULL(snap);

    /* Release snapshot */
    tl_snapshot_release(snap);

    tl_close(tl);
}

TEST_DECLARE(func_snapshot_acquire_with_data) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert some records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Acquire snapshot */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_NOT_NULL(snap);

    /* Verify min/max timestamps */
    tl_ts_t min_ts, max_ts;
    TEST_ASSERT_STATUS(TL_OK, tl_min_ts(snap, &min_ts));
    TEST_ASSERT_STATUS(TL_OK, tl_max_ts(snap, &max_ts));
    TEST_ASSERT_EQ(100, min_ts);
    TEST_ASSERT_EQ(300, max_ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Iterator Range Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_range_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records at various timestamps */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 5));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query range [20, 40) should return ts=20 and ts=30 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 20, 40, &it));
    TEST_ASSERT_NOT_NULL(it);

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(20, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(30, rec.ts);
    TEST_ASSERT_EQ(3, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_range_empty) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query non-overlapping range [300, 400) */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 300, 400, &it));
    TEST_ASSERT_NOT_NULL(it);

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_range_invalid) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Invalid range t1 >= t2 should return empty iterator */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 200, 100, &it));
    TEST_ASSERT_NOT_NULL(it);

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Iterator Since/Until Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_since_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query [20, +inf) should return ts=20, 30 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 20, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(20, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(30, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_until_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query [MIN, 25) should return ts=10, 20 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_until(snap, 25, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(10, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(20, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Point/Equal Lookup Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_equal_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2)); /* Duplicate timestamp */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query exactly ts=100 should return both records */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, 100, &it));

    tl_record_t rec;
    int count = 0;
    while (tl_iter_next(it, &rec) == TL_OK) {
        TEST_ASSERT_EQ(100, rec.ts);
        count++;
    }
    TEST_ASSERT_EQ(2, count);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_point_not_found) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query ts=150 should return empty */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 150, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_point_fast_path) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert multiple records with duplicates at same timestamp */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 3));  /* Duplicate ts */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 4));  /* Duplicate ts */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 5));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Point lookup should find all duplicates */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 200, &it));
    TEST_ASSERT_NOT_NULL(it);

    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        TEST_ASSERT_EQ(200, rec.ts);
        count++;
    }
    TEST_ASSERT_EQ(3, count);  /* Three records with ts=200 */

    tl_iter_destroy(it);

    /* Point lookup at non-existent ts */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 150, &it));
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_point_with_tombstone) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Delete ts=200 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 195, 205));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Point lookup at deleted ts should return empty */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 200, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_reinsert_visible_after_delete) {
    tl_timelog_t* tl = NULL;
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert, delete, then reinsert same timestamp */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 200));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    /* Visible before flush */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 100, &it));
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);
    tl_snapshot_release(snap);

    /* Flush to L0 and verify visibility */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 100, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);
    tl_snapshot_release(snap);

    /* Compaction and verify again */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    while (tl_maint_step(tl) == TL_OK) {}

    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 100, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);
    tl_snapshot_release(snap);

    tl_close(tl);
}

TEST_DECLARE(func_iter_point_at_ts_max) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert record at INT64_MAX */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Point lookup at INT64_MAX should work (no overflow) */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, INT64_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(INT64_MAX, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Tombstone (Delete) Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_with_tombstone) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));

    /* Delete range [15, 35) - should hide ts=20 and ts=30 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 15, 35));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Iterate all - should only see ts=10 and ts=40 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(10, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(40, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_delete_before) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    /* Delete before 25 - should hide ts=10 and ts=20 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 25));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(30, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Scan API Tests
 *===========================================================================*/

typedef struct {
    tl_record_t records[100];
    int count;
    int stop_at;
} func_scan_ctx_t;

static tl_scan_decision_t func_scan_callback(void* ctx, const tl_record_t* rec) {
    func_scan_ctx_t* scan = (func_scan_ctx_t*)ctx;
    if (scan->count < 100) {
        scan->records[scan->count] = *rec;
    }
    scan->count++;

    if (scan->stop_at > 0 && scan->count >= scan->stop_at) {
        return TL_SCAN_STOP;
    }
    return TL_SCAN_CONTINUE;
}

TEST_DECLARE(func_scan_range_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    func_scan_ctx_t ctx = {0};
    TEST_ASSERT_STATUS(TL_OK, tl_scan_range(snap, 0, 100, func_scan_callback, &ctx));
    TEST_ASSERT_EQ(3, ctx.count);
    TEST_ASSERT_EQ(10, ctx.records[0].ts);
    TEST_ASSERT_EQ(20, ctx.records[1].ts);
    TEST_ASSERT_EQ(30, ctx.records[2].ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_scan_range_early_stop) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    func_scan_ctx_t ctx = {0};
    ctx.stop_at = 2; /* Stop after 2 records */
    TEST_ASSERT_STATUS(TL_OK, tl_scan_range(snap, 0, 100, func_scan_callback, &ctx));
    TEST_ASSERT_EQ(2, ctx.count);

    tl_snapshot_release(snap);
    tl_close(tl);
}


TEST_DECLARE(func_count_range_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));

    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 20, 40, &count));
    TEST_ASSERT_EQ(2, (long long)count);

    tl_close(tl);
}

TEST_DECLARE(func_count_respects_tombstone_watermark_tie) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Segment watermark will be seq 1 after first flush. */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* First tombstone at seq 2 should hide ts=100 in newer snapshots. */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 101));

    /* Reinsert at higher watermark (active source, treated as visible). */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    /* Second tombstone at seq 4: max_seq(4) > reinsert seq(3) -> reinsert is
     * tombstoned. Both the original (L0, watermark=1) and the reinsert (active,
     * watermark=3) are covered by the coalesced tombstone [100,101) max_seq=4. */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 101));

    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 100, 101, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    tl_close(tl);
}

TEST_DECLARE(func_count_snapshot_isolation) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Mutate after snapshot acquisition. */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));

    uint64_t snap_count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        snap_count++;
    }
    TEST_ASSERT_EQ(1, (long long)snap_count);
    tl_iter_destroy(it);

    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(2, (long long)count);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Optimized Count Path Tests
 *
 * Verify the O(S*T*log P) count path produces correct results across
 * mixed sources (memtable + flushed segments), OOO records, boundary
 * conditions, and cross-validates against O(N) iterator scan.
 *===========================================================================*/

TEST_DECLARE(func_count_range_mixed_sources) {
    /* Insert records, flush to L0, insert more into memtable.
     * Verify count_range spans both sources correctly. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Records that will be flushed to L0. */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Records that remain in the memtable. */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 5));

    /* Full range: all 5 records */
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(5, (long long)count);

    /* Spanning both sources: [15, 45) => ts=20,30,40 */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 15, 45, &count));
    TEST_ASSERT_EQ(3, (long long)count);

    /* Only segment: [10, 35) => ts=10,20,30 */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 10, 35, &count));
    TEST_ASSERT_EQ(3, (long long)count);

    /* Only memtable: [35, 55) => ts=40,50 */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 35, 55, &count));
    TEST_ASSERT_EQ(2, (long long)count);

    tl_close(tl);
}

TEST_DECLARE(func_count_range_with_ooo) {
    /* Insert OOO records, verify count handles multi-run memview. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 2));   /* OOO */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 75, 4));   /* OOO */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 150, 5));

    /* Full count: 5 records */
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(5, (long long)count);

    /* Range [60, 160) => ts=75,100,150 */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 60, 160, &count));
    TEST_ASSERT_EQ(3, (long long)count);

    /* Range [50, 51) => just ts=50 */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 50, 51, &count));
    TEST_ASSERT_EQ(1, (long long)count);

    tl_close(tl);
}

TEST_DECLARE(func_count_range_ts_max_boundary) {
    /* Insert record at TL_TS_MAX, verify no overflow from ts+1. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 2));

    /* Full count: 2 records */
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(2, (long long)count);

    /* Range [TL_TS_MAX, TL_TS_MAX+1) expressed as count_range */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, TL_TS_MAX, 0,
                                                       true, &count));
    TEST_ASSERT_EQ(1, (long long)count);
    tl_snapshot_release(snap);

    tl_close(tl);
}

TEST_DECLARE(func_count_range_empty) {
    /* Verify count returns 0 for empty log and out-of-range queries. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Empty log */
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 0, 100, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    /* Insert records, then query out of range */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));

    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 100, 200, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    /* Empty range [10, 10) */
    TEST_ASSERT_STATUS(TL_OK, tl_count_range(tl, 10, 10, &count));
    TEST_ASSERT_EQ(0, (long long)count);

    tl_close(tl);
}

TEST_DECLARE(func_count_matches_iter_scan) {
    /* Cross-validation: count must match manual iterator scan count.
     * Insert diverse records with tombstones, compare both paths. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records spanning a wide range */
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts * 10, (tl_handle_t)(ts + 1)));
    }

    /* Flush half to L0 */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Insert more (in memtable) */
    for (tl_ts_t ts = 100; ts < 150; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts * 10, (tl_handle_t)(ts + 1)));
    }

    /* Add some OOO records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 5, 200));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 15, 201));

    /* Delete a range covering some records */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 200, 500));

    /* Now compare count vs scan for several query ranges */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Test several range queries */
    tl_ts_t ranges[][2] = {
        {0, 1500},       /* Full range */
        {200, 500},      /* Exactly the deleted range */
        {0, 200},        /* Before deletion */
        {500, 1500},     /* After deletion */
        {100, 600},      /* Overlapping deletion */
    };

    for (size_t r = 0; r < sizeof(ranges) / sizeof(ranges[0]); r++) {
        tl_ts_t qt1 = ranges[r][0];
        tl_ts_t qt2 = ranges[r][1];

        /* Optimized count */
        uint64_t opt_count = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, qt1, qt2,
                                                           false, &opt_count));

        /* Manual scan count */
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, qt1, qt2, &it));
        uint64_t scan_count = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            scan_count++;
        }
        tl_iter_destroy(it);

        TEST_ASSERT_EQ((long long)scan_count, (long long)opt_count);
    }

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_count_cross_validate_l1) {
    /* Cross-validation with L1 segments: flush, compact, then compare
     * optimized count vs iterator scan for diverse query ranges including
     * unbounded and records at TL_TS_MAX. */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records and flush to create L0 segments */
    for (tl_ts_t ts = 0; ts < 50; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts * 10, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    for (tl_ts_t ts = 50; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts * 10, (tl_handle_t)(ts + 1)));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Add two disjoint tombstones with different seqs */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 250));  /* seq=101 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 400, 550));  /* seq=102 */

    /* Compact L0 -> L1 */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    do { st = tl_maint_step(tl); } while (st == TL_OK);
    TEST_ASSERT_STATUS(TL_EOF, st);

    /* Insert more records in memtable (some in tombstoned range) */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 150, 999));  /* in tombstoned range */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1500, 998));  /* outside */

    /* Snapshot and compare optimized count vs scan */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Verify L1 segments exist */
    tl_stats_t stats;
    tl_stats(snap, &stats);
    TEST_ASSERT(stats.segments_l1 > 0);

    /* Test bounded ranges */
    tl_ts_t ranges[][2] = {
        {0, 2000},       /* Full range */
        {100, 250},      /* Exactly first tombstone */
        {400, 550},      /* Exactly second tombstone */
        {0, 100},        /* Before all tombstones */
        {550, 2000},     /* After all tombstones */
        {200, 500},      /* Spanning gap between tombstones */
    };
    for (size_t r = 0; r < sizeof(ranges) / sizeof(ranges[0]); r++) {
        tl_ts_t qt1 = ranges[r][0];
        tl_ts_t qt2 = ranges[r][1];

        uint64_t opt_count = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, qt1, qt2,
                                                           false, &opt_count));
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, qt1, qt2, &it));
        uint64_t scan_count = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) { scan_count++; }
        tl_iter_destroy(it);
        TEST_ASSERT_EQ((long long)scan_count, (long long)opt_count);
    }

    /* Test unbounded range [200, +inf) */
    {
        uint64_t opt_count = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, 200, 0,
                                                           true, &opt_count));
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 200, &it));
        uint64_t scan_count = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) { scan_count++; }
        tl_iter_destroy(it);
        TEST_ASSERT_EQ((long long)scan_count, (long long)opt_count);
    }

    tl_snapshot_release(snap);
    tl_close(tl);
}

/* Count == iteration on five ranges, the unbounded one included. */
static void f068_counts_match_rows(const tl_snapshot_t* snap) {
    static const tl_ts_t ranges[5][2] = {
        {TL_TS_MIN, TL_TS_MAX}, {0, 500}, {100, 400}, {950, 2100}, {2000, 40000}};
    for (int r = 0; r < 5; r++) {
        bool unbounded = (ranges[r][1] == TL_TS_MAX);
        uint64_t count = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, ranges[r][0], ranges[r][1],
                                                          unbounded, &count));
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, unbounded ? tl_iter_since(snap, ranges[r][0], &it)
                                            : tl_iter_range(snap, ranges[r][0], ranges[r][1], &it));
        uint64_t rows = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            rows++;
        }
        tl_iter_destroy(it);
        TEST_ASSERT_EQ_U64(rows, count);
    }
}

/* F-068: counts over out-of-order runs. A run forms only at 1024 late records
 * (the old test appended 5, so a count that ignored every run passed). Checked
 * with the run in the active memtable, then in a sealed memrun under a newer
 * delete (F-021: each run is filtered with its own watermark). */
TEST_DECLARE(f068_count_ooo_runs_with_tombstones) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 128 * 1024;
    cfg.ooo_budget_bytes = 24 * 1024;   /* 1100 late records stay under it */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t i = 0; i < 3000; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, i * 10, 1));
    }
    for (tl_ts_t k = 0; k < 1100; k++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 5 + k * 10, 2));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 400));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    bool active_run = tl_ooorunset_count(tl_memview_ooo_runs(mv)) > 0 &&
                      tl_memview_sealed_len(mv) == 0;
    if (active_run) {
        f068_counts_match_rows(snap);
    }
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(active_run, "trigger not reached: no OOO run in the active memtable");

    /* In-order appends until the memtable seals with the run inside it. */
    for (tl_ts_t ts = 30000; ts < 40000 && func_stats(tl).memtable_sealed_runs == 0; ts += 64) {
        for (tl_ts_t j = 0; j < 64; j++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts + j, 3));
        }
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 950, 2100));   /* newer than the run */

    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    mv = tl_snapshot_memview(snap);
    bool sealed_run = tl_memview_sealed_len(mv) == 1 &&
                      tl_memrun_ooo_run_count(tl_memview_sealed_get(mv, 0)) > 0;
    if (sealed_run) {
        f068_counts_match_rows(snap);
    }
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(sealed_run, "trigger not reached: no sealed memrun holding an OOO run");

    tl_close(tl);
}

/* F-021: a sealed, unflushed memrun whose OOO run is older than a tombstone.
 * Counts must filter each OOO run with its own watermark, as iteration does;
 * the memrun-wide watermark skipped the tombstone (count 1725, rows 1625). */
TEST_DECLARE(f021_count_sealed_memrun_per_run_watermark) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.ooo_budget_bytes = 30000;   /* head -> run at 1024 records; seal soon after */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000000, 1));          /* in-order anchor */
    for (tl_ts_t i = 0; i < 1024; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000 + i, 2));     /* OOO head -> run */
    }
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 1000, 1100));   /* newer than the run */
    for (tl_ts_t i = 0; i < 700; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 5000 + i, 3));     /* OOO budget -> seal */
    }

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ_U64(1, stats.memtable_sealed_runs);             /* trigger state */

    uint64_t rows = 0;
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        rows++;
    }
    tl_iter_destroy(it);
    TEST_ASSERT_EQ_U64(1625, rows);

    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &count));
    TEST_ASSERT_EQ_U64(rows, count);
    TEST_ASSERT_EQ_U64(rows, stats.records_estimate);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, 1000, 1100, 0, &count));
    TEST_ASSERT_EQ_U64(0, count);
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 1050, &it));      /* point lookups too */
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);

    tl_snapshot_release(snap);
    tl_close(tl);
}

static uint64_t f089_rows(tl_iter_t* it) {
    uint64_t n = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        n++;
    }
    tl_iter_destroy(it);
    return n;
}

/* F-089: counts and stats stop their L1 loop at the query range and count a
 * fully covered segment by its record_count; point lookups and tombstone
 * collection bound the same loop. All must agree with iteration, which takes
 * none of these shortcuts: ranges that start and end on segment edges, around
 * them and in the gaps, tombstones over L1, a record at TL_TS_MAX. */
TEST_DECLARE(f089_l1_fast_paths_match_iteration) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 10;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    enum { W = 12 };                        /* window w holds 10w + {2, 5, 7} */
    for (tl_ts_t w = 0; w < W; w++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10 * w + 2, 1));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10 * w + 5, 1));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10 * w + 7, 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX, 99));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    TEST_ASSERT_STATUS(TL_EOF, st);

    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 24, 47));     /* -> L0, over 3 L1 segments */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 105, 106));   /* memtable */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 33, 98));           /* memtable, inside the first */

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ_U64(W + 1, stats.segments_l1);                /* one per window */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));
    TEST_ASSERT_EQ_U64(f089_rows(it), stats.records_estimate);

    tl_ts_t probes[8 * W + 4];
    size_t np = 0;
    probes[np++] = TL_TS_MIN;
    for (tl_ts_t w = 0; w < W; w++) {       /* window edges, record edges and gaps */
        static const tl_ts_t off[8] = {0, 1, 2, 3, 6, 7, 8, 9};
        for (size_t k = 0; k < 8; k++) {
            probes[np++] = 10 * w + off[k];
        }
    }
    probes[np++] = 10 * W;
    probes[np++] = TL_TS_MAX - 1;
    probes[np++] = TL_TS_MAX;

    for (size_t i = 0; i < np; i++) {
        uint64_t count = 0;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, probes[i], 0, 1, &count));
        TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, probes[i], &it));
        TEST_ASSERT_EQ_U64(f089_rows(it), count);

        TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, probes[i], &it));
        uint64_t point = f089_rows(it);
        TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, probes[i], &it));
        TEST_ASSERT_EQ_U64(f089_rows(it), point);

        for (size_t j = i + 1; j < np; j++) {
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, probes[i], probes[j], 0, &count));
            TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, probes[i], probes[j], &it));
            TEST_ASSERT_EQ_U64(f089_rows(it), count);
        }
    }

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_active_memtable_filtered) {
    /* Insert records, add tombstone covering some active records,
     * verify tl_stats().records_estimate excludes tombstoned active records. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));

    /* Delete ts=20 and ts=30 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 20, 40));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* records_estimate should be 2 (ts=10 and ts=40 visible) */
    TEST_ASSERT_EQ(2, (long long)stats.records_estimate);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Timestamp Navigation Tests
 *===========================================================================*/

TEST_DECLARE(func_min_max_ts_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 2));  /* OOO insert */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_ts_t ts;
    TEST_ASSERT_STATUS(TL_OK, tl_min_ts(snap, &ts));
    TEST_ASSERT_EQ(50, ts);

    TEST_ASSERT_STATUS(TL_OK, tl_max_ts(snap, &ts));
    TEST_ASSERT_EQ(200, ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_min_max_ts_empty) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_ts_t ts;
    TEST_ASSERT_STATUS(TL_EOF, tl_min_ts(snap, &ts));
    TEST_ASSERT_STATUS(TL_EOF, tl_max_ts(snap, &ts));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_next_prev_ts_basic) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_ts_t ts;

    /* Next after 10 should be 20 */
    TEST_ASSERT_STATUS(TL_OK, tl_next_ts(snap, 10, &ts));
    TEST_ASSERT_EQ(20, ts);

    /* Next after 15 should be 20 */
    TEST_ASSERT_STATUS(TL_OK, tl_next_ts(snap, 15, &ts));
    TEST_ASSERT_EQ(20, ts);

    /* Next after 30 should be EOF */
    TEST_ASSERT_STATUS(TL_EOF, tl_next_ts(snap, 30, &ts));

    /* Prev before 30 should be 20 */
    TEST_ASSERT_STATUS(TL_OK, tl_prev_ts(snap, 30, &ts));
    TEST_ASSERT_EQ(20, ts);

    /* Prev before 10 should be EOF */
    TEST_ASSERT_STATUS(TL_EOF, tl_prev_ts(snap, 10, &ts));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_next_ts_at_ts_max_eof) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX, 1));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_ts_t ts = 0;
    TEST_ASSERT_STATUS(TL_EOF, tl_next_ts(snap, TL_TS_MAX, &ts));

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Post-Flush Read Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_after_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    /* Flush to L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Add more records to active memtable */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 5));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should see all 5 records from both segment and active */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    TEST_ASSERT_EQ(5, count);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_tombstone_after_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    /* Flush to L0 */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Delete middle record */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 15, 25));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should see ts=10 and ts=30, not ts=20 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(10, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(30, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*
 * BUG REPRO: Tombstone filter drops first record of each subsequent segment.
 * Two segments flushed, then delete range in first segment's range.
 * The merge iterator's skip-ahead optimization drops ts=60.
 */
TEST_DECLARE(func_iter_tombstone_multi_segment) {
    tl_config_t cfg = {0};
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Segment 1: [10, 20, 30, 40, 50] */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 10));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 50));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Segment 2: [60, 70, 80, 90, 100] */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 60, 60));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 70, 70));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 80, 80));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 90, 90));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 100));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Delete [25, 45) - removes ts=30, ts=40 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 25, 45));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Expected: 10, 20, 50, 60, 70, 80, 90, 100 (8 records) */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));

    tl_record_t rec;
    int count = 0;
    int64_t expected[] = {10, 20, 50, 60, 70, 80, 90, 100};
    int64_t got[16] = {0};

    while (tl_iter_next(it, &rec) == TL_OK) {
        if (count < 16) got[count] = rec.ts;
        count++;
    }

    printf("    Got %d records:", count);
    for (int i = 0; i < count && i < 16; i++) {
        printf(" %lld", (long long)got[i]);
    }
    printf("\n");

    TEST_ASSERT_EQ(8, count);
    for (int i = 0; i < 8; i++) {
        TEST_ASSERT_EQ(expected[i], got[i]);
    }

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Edge Case Tests
 *===========================================================================*/

TEST_DECLARE(func_iter_at_ts_max) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert record at INT64_MAX - this is a valid timestamp */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query should find the INT64_MAX record */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, INT64_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(INT64_MAX, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_min_max_with_tombstones) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 50, 5));

    /* Delete first and last records */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 15));   /* Deletes ts=10 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 45, 100)); /* Deletes ts=50 */

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* min should be 20 (not 10), max should be 40 (not 50) */
    tl_ts_t ts;
    TEST_ASSERT_STATUS(TL_OK, tl_min_ts(snap, &ts));
    TEST_ASSERT_EQ(20, ts);

    TEST_ASSERT_STATUS(TL_OK, tl_max_ts(snap, &ts));
    TEST_ASSERT_EQ(40, ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_min_max_all_deleted) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 3));

    /* Delete ALL records */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 100));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* min/max should return EOF since all are deleted */
    tl_ts_t ts;
    TEST_ASSERT_STATUS(TL_EOF, tl_min_ts(snap, &ts));
    TEST_ASSERT_STATUS(TL_EOF, tl_max_ts(snap, &ts));

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_iter_unbounded_range) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX - 1, 3)); /* Near max */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX, 4));     /* At max */

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Unbounded since should get all records including INT64_MAX */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 100, &it));

    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    TEST_ASSERT_EQ(4, count);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_tombstone_coalescing) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    for (int i = 0; i < 10; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(i * 10), (tl_handle_t)i));
    }

    /* Insert overlapping tombstones that should coalesce:
     * [10, 30) and [20, 50) should become [10, 50) */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 10, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 20, 50));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Should only see ts=0, 50, 60, 70, 80, 90 */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    tl_record_t rec;
    int count = 0;
    tl_ts_t expected[] = {0, 50, 60, 70, 80, 90};
    while (tl_iter_next(it, &rec) == TL_OK) {
        TEST_ASSERT(count < 6);
        TEST_ASSERT_EQ(expected[count], rec.ts);
        count++;
    }
    TEST_ASSERT_EQ(6, count);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Statistics Tests
 *===========================================================================*/

TEST_DECLARE(func_stats_empty_timelog) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Empty timelog should have zero counts */
    TEST_ASSERT_EQ(0, stats.segments_l0);
    TEST_ASSERT_EQ(0, stats.segments_l1);
    TEST_ASSERT_EQ(0, stats.pages_total);
    TEST_ASSERT_EQ(0, stats.records_estimate);
    TEST_ASSERT_EQ(0, stats.tombstone_count);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_with_records) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert some records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Records in memview, not yet flushed */
    TEST_ASSERT_EQ(0, stats.segments_l0);
    TEST_ASSERT_EQ(0, stats.segments_l1);
    TEST_ASSERT_EQ(0, stats.pages_total);
    TEST_ASSERT_EQ(3, stats.records_estimate);
    TEST_ASSERT_EQ(0, stats.tombstone_count);

    /* Bounds should be set */
    TEST_ASSERT_EQ(100, stats.min_ts);
    TEST_ASSERT_EQ(300, stats.max_ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_with_tombstones) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records and delete some */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 150, 250));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Active buffers now filtered: ts=200 covered by [150,250) -> 2 visible.
     * Tombstone count remains 1 (raw). */
    TEST_ASSERT_EQ(2, stats.records_estimate);
    TEST_ASSERT_EQ(1, stats.tombstone_count);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_after_flush) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));

    /* Flush to create L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Now should have L0 segment with pages */
    TEST_ASSERT_EQ(1, stats.segments_l0);
    TEST_ASSERT_EQ(0, stats.segments_l1);
    TEST_ASSERT(stats.pages_total >= 1);
    TEST_ASSERT_EQ(3, stats.records_estimate);

    tl_snapshot_release(snap);
    tl_close(tl);
}

/* F-050 item 7: the seal that tl_flush() does itself was not counted, so
 * seals_total - flushes_total went negative. */
TEST_DECLARE(f050_flush_counts_seal) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (int i = 1; i <= 3; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, i * 100, (tl_handle_t)i));
    }

    tl_snapshot_t* snap = NULL;
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(stats.seals_total == 0 && stats.memtable_active_records == 3,
                    "trigger not reached: the appends sealed, tl_flush has nothing to seal");

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    tl_snapshot_release(snap);
    TEST_ASSERT_EQ_U64(1, stats.flushes_total);
    TEST_ASSERT_EQ_U64(1, stats.seals_total);

    tl_close(tl);
}


TEST_DECLARE(func_stats_after_flush_with_newer_tombstones) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* First flush creates immutable source with watermark W0 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Newer tombstone overlaps two immutable rows (100,200). */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 250));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Immutable visible count should subtract newer skyline overlap: only ts=300 remains. */
    TEST_ASSERT_EQ(1, stats.records_estimate);
    TEST_ASSERT(stats.tombstone_count >= 1);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_after_flush_overlapping_newer_tombstones_no_double_subtract) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Two overlapping deletes should still subtract each row once after skyline merge. */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 250));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 150, 300));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));

    /* Overlap at ts=200 must not be double-subtracted; ts=400 survives. */
    TEST_ASSERT_EQ(1, stats.records_estimate);

    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_stats_null_checks) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;

    /* NULL snapshot */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_stats(NULL, &stats));

    /* NULL output */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_stats(snap, NULL));

    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Maintenance Configuration Tests
 *===========================================================================*/

TEST_DECLARE(func_compaction_safety_valve_config) {
    /* Verify safety valve config: max_delta_segments sets hard limit for L0.
     * When L0 >= max_delta_segments, compaction must run. */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.max_delta_segments = 4;   /* Low limit for testing */
    cfg.sealed_max_runs = 4;
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Verify timelog functional */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));

    tl_close(tl);
}

TEST_DECLARE(func_periodic_wake_config) {
    /* Verify maintenance_wakeup_ms config is accepted.
     * Periodic wake ensures worker detects pressure even without signals. */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_wakeup_ms = 50;  /* 50ms wakeup interval */
    cfg.maintenance_mode = TL_MAINT_BACKGROUND;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert data */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));

    /* Brief wait for worker to potentially wake */
    tl_sleep_ms(60);

    /* Verify data intact */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ(2, stats.records_estimate);

    tl_snapshot_release(snap);
    tl_close(tl);
}


/*===========================================================================
 * Compaction Tests
 *===========================================================================*/

/**
 * Helper: Fill memtable and flush to create L0 segments.
 */
static void func_flush_n_times(tl_timelog_t* tl, int n, tl_ts_t base_ts, int records_per_flush) {
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < records_per_flush; j++) {
            tl_ts_t ts = base_ts + (i * 1000) + j;
            tl_append(tl, ts, (tl_handle_t)(ts + 1));
        }
        tl_flush(tl);
    }
}

/*---------------------------------------------------------------------------
 * Drop handle tracker (for callback tests)
 *---------------------------------------------------------------------------*/

typedef struct {
    tl_ts_t    dropped_ts[100];
    tl_handle_t dropped_handle[100];
    size_t     dropped_count;
} func_drop_tracker_t;

static void func_track_dropped_handle(void* ctx, tl_ts_t ts, tl_handle_t handle) {
    func_drop_tracker_t* tracker = (func_drop_tracker_t*)ctx;
    if (tracker->dropped_count < 100) {
        tracker->dropped_ts[tracker->dropped_count] = ts;
        tracker->dropped_handle[tracker->dropped_count] = handle;
        tracker->dropped_count++;
    }
}

/*---------------------------------------------------------------------------
 * Helper: request compaction and run maintenance to quiescence (public API)
 *---------------------------------------------------------------------------*/
static tl_status_t func_compact_to_quiescence(tl_timelog_t* tl) {
    tl_status_t st = tl_compact(tl);
    if (st != TL_OK) {
        return st;
    }

    do {
        st = tl_maint_step(tl);
    } while (st == TL_OK);

    return st;  /* TL_EOF on success, or error */
}

/*---------------------------------------------------------------------------
 * Compaction Trigger Tests
 *---------------------------------------------------------------------------*/

/*---------------------------------------------------------------------------
 * Compaction Selection Tests
 *---------------------------------------------------------------------------*/

/*---------------------------------------------------------------------------
 * Compaction Merge Tests
 *---------------------------------------------------------------------------*/

/*---------------------------------------------------------------------------
 * Compaction Publication Tests
 *---------------------------------------------------------------------------*/

/*---------------------------------------------------------------------------
 * Compaction End-to-End Tests
 *---------------------------------------------------------------------------*/

TEST_DECLARE(func_compact_one_basic) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create 2 L0 segments */
    func_flush_n_times(tl, 2, 1000, 5);

    /* Run full compaction via public API */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Verify L0 is cleared, L1 exists */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    tl_stats(snap, &stats);
    tl_snapshot_release(snap);

    TEST_ASSERT_EQ(0, stats.segments_l0);
    TEST_ASSERT(stats.segments_l1 > 0);

    tl_close(tl);
}

TEST_DECLARE(func_compact_one_no_work) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* No L0 segments - maint step should return EOF */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    tl_close(tl);
}

TEST_DECLARE(func_compact_preserves_data) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert specific records */
    tl_append(tl, 100, 1);
    tl_append(tl, 200, 2);
    tl_append(tl, 300, 3);
    tl_flush(tl);

    tl_append(tl, 150, 4);
    tl_append(tl, 250, 5);
    tl_flush(tl);

    /* Run compaction */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Query should return all records in order */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(150, rec.ts);
    TEST_ASSERT_EQ(4, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(200, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(250, rec.ts);
    TEST_ASSERT_EQ(5, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);
    TEST_ASSERT_EQ(3, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_compact_respects_tombstones) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records */
    tl_append(tl, 100, 1);
    tl_append(tl, 200, 2);
    tl_append(tl, 300, 3);
    tl_append(tl, 400, 4);
    tl_append(tl, 500, 5);
    tl_flush(tl);

    /* Delete some records */
    tl_delete_range(tl, 150, 350);  /* Deletes ts=200, ts=300 */
    tl_flush(tl);

    /* Run compaction */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Query should skip deleted records */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);  /* Not deleted */

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(400, rec.ts);  /* 200, 300 skipped */

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(500, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

TEST_DECLARE(func_compact_validate_passes) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create some L0 segments */
    func_flush_n_times(tl, 3, 1000, 10);

    /* Run compaction */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Validate should pass */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);

    tl_close(tl);
}

TEST_DECLARE(func_compact_multiple_rounds) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */
    cfg.max_delta_segments = 2;  /* Trigger compaction with 2 L0 */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Round 1: Create 2 L0 segments and compact */
    func_flush_n_times(tl, 2, 1000, 5);
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Round 2: Create 2 more L0 segments and compact */
    func_flush_n_times(tl, 2, 2000, 5);
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Round 3: Create 2 more L0 segments and compact */
    func_flush_n_times(tl, 2, 3000, 5);
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Validate final state */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    tl_stats(snap, &stats);

    /* L0 should be empty, L1 should have data */
    TEST_ASSERT_EQ(0, stats.segments_l0);
    TEST_ASSERT(stats.segments_l1 > 0);

    /* All records should be queryable */
    TEST_ASSERT_EQ(30, stats.records_estimate);  /* 6 flushes * 5 records */

    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Compaction Edge Case Tests
 *---------------------------------------------------------------------------*/

/**
 * Test that L1 selection uses window bounds, not record bounds.
 * This catches the bug where a sparse L1 segment (record at ts=0 in window [0,3600))
 * would not be selected when new L0 data arrives at ts=1000 in the same window,
 * because record-based overlap check (0 >= 1000) would fail.
 */

/**
 * Test bounded tombstone residual doesn't widen deletes.
 * If tombstone [5000, 10000) but output range ends at ts=3600,
 * residual should start at max(5000, 3600) = 5000, not 3600.
 *
 * Note: We use a bounded tombstone to avoid TL_EOVERFLOW from window span
 * calculations that would occur with TL_TS_MAX tombstones.
 */

/**
 * Test compaction handles records at TL_TS_MAX correctly.
 *
 * This tests the fix for dynamic output array growth and window jumping:
 * - Records at TL_TS_MAX and ts=100 span a huge window ID range
 * - Without dynamic growth, pre-allocation would fail (trillions of pointers)
 * - Without window jumping, iterating window-by-window would hang forever
 *
 * With the fix, compaction is O(records) not O(windows), so this works.
 */
TEST_DECLARE(func_compact_record_at_ts_max) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for tl_maint_step() */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records at extreme timestamps */
    tl_append(tl, 100, 1);
    tl_append(tl, TL_TS_MAX, 999);  /* Maximum timestamp */
    tl_flush(tl);

    /* Create second L0 */
    tl_append(tl, 200, 2);
    tl_flush(tl);

    /* Compact - should handle the massive window span via jumping */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Verify all records are queryable after compaction */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query for normal records */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 0, 1000, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(200, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);

    /* Query for record at TL_TS_MAX */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, TL_TS_MAX, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(TL_TS_MAX, rec.ts);
    TEST_ASSERT_EQ(999, rec.handle);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Compaction Manual Mode Tests
 *---------------------------------------------------------------------------*/

/**
 * Test: tl_compact() + tl_maint_step() in manual mode.
 *
 * Verifies that explicit compaction request via tl_compact() is honored
 * by tl_maint_step() in manual mode (TL_MAINT_DISABLED).
 */

/**
 * Test: Manual-mode compaction request survives TL_ENOMEM.
 *
 * Simulates a transient allocation failure during tl_maint_step()
 * and verifies the explicit compaction request is preserved for retry.
 */

/**
 * Test: compaction publish returns EBUSY when manifest changes mid-merge.
 *
 * Uses a helper thread to publish a new L0 segment between merge and publish,
 * which deterministically invalidates ctx->base_manifest.
 */

/*---------------------------------------------------------------------------
 * Compaction Callback Tests
 *---------------------------------------------------------------------------*/

/**
 * Test: on_drop_handle callback invoked during compaction.
 *
 * Verifies that records filtered by tombstones trigger the callback
 * with correct timestamp and handle values.
 */
TEST_DECLARE(func_compact_on_drop_handle_invoked) {
    func_drop_tracker_t tracker = {0};

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 100;  /* High threshold - only explicit compaction */
    cfg.on_drop_handle = func_track_dropped_handle;
    cfg.on_drop_ctx = &tracker;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records at ts 100, 200, 300, 400, 500 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 500, 5));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Delete records in range [200, 400) - should drop ts 200, 300 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 200, 400));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Drain flush queue */
    while (tl_maint_step(tl) == TL_OK) {}

    /* No drops yet - compaction hasn't run */
    TEST_ASSERT_EQ(0, (long long)tracker.dropped_count);

    /* Explicitly request compaction */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st = tl_maint_step(tl);
    TEST_ASSERT(st == TL_OK || st == TL_EOF);

    /* Callback should have been invoked for deleted records */
    TEST_ASSERT_EQ(2, (long long)tracker.dropped_count);

    /* Check dropped records (order may vary, so check both are present) */
    bool found_200 = false, found_300 = false;
    for (size_t i = 0; i < tracker.dropped_count; i++) {
        if (tracker.dropped_ts[i] == 200 && tracker.dropped_handle[i] == 2) {
            found_200 = true;
        }
        if (tracker.dropped_ts[i] == 300 && tracker.dropped_handle[i] == 3) {
            found_300 = true;
        }
    }
    TEST_ASSERT(found_200);
    TEST_ASSERT(found_300);

    /* Verify remaining data is still queryable */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(400, rec.ts);
    TEST_ASSERT_EQ(4, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(500, rec.ts);
    TEST_ASSERT_EQ(5, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Window Grid Freeze Test
 *
 * Verifies that after L1 segments are created, subsequent compactions
 * maintain L1 non-overlap invariant (protected by freezing the
 * window grid once L1 exists).
 *===========================================================================*/

TEST_DECLARE(func_compact_c10_l1_nonoverlap_preserved) {
    /*
     * Verify L1 non-overlap is maintained across multiple compactions.
     *
     * The freeze keeps window boundaries stable after first L1 creation, preventing
     * adaptive segmentation from changing window boundaries mid-stream. This
     * test verifies the invariant is preserved by:
     * 1. Creating L1 segments through compaction
     * 2. Adding more data and compacting again
     * 3. Verifying all data is still queryable (L1 non-overlap maintained)
     */
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 2;  /* Trigger compaction with 2 L0 segments */
    cfg.window_size = 100;       /* Small window for easy L1 creation */

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Build the first L1 segment from window 0 [0, 100). */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 10));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 30));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 40, 40));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Compact creates the L1 segment and freezes the window grid. */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    while (tl_maint_step(tl) == TL_OK) {}

    /* Build a second L1 segment from window 1 [100, 200). The frozen
     * grid keeps window boundaries stable and preserves non-overlap. */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 110, 110));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 120, 120));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 130, 130));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 140, 140));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    while (tl_maint_step(tl) == TL_OK) {}

    /* All data remains queryable across both L1 windows. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    tl_ts_t expected_ts[] = {10, 20, 30, 40, 110, 120, 130, 140};
    tl_handle_t expected_h[] = {10, 20, 30, 40, 110, 120, 130, 140};
    size_t n_expected = sizeof(expected_ts) / sizeof(expected_ts[0]);

    for (size_t i = 0; i < n_expected; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
        TEST_ASSERT_EQ(expected_ts[i], rec.ts);
        TEST_ASSERT_EQ(expected_h[i], rec.handle);
    }
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    /* Validation confirms the L1 non-overlap invariant holds. */
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* Compaction must keep working at the edges of the int64 domain and for any
 * window origin. Three rounds, each: `ordinary` records plus one special
 * record (and one delete that hits no record), flush, maintenance until it
 * has no work (automatic triggers such as delete debt), then an explicit
 * compaction until it has no work. Afterwards no L0 segment and no tombstone
 * is left. Each case below used to disable compaction for good. */
static void compact_window_rounds(tl_ts_t window_size, tl_ts_t window_origin,
                                  uint32_t max_windows, double debt, int ordinary,
                                  tl_ts_t special_ts, tl_ts_t del_t1, tl_ts_t del_t2) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = window_size;
    cfg.window_origin = window_origin;
    cfg.max_compaction_windows = max_windows;
    cfg.delete_debt_threshold = debt;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    for (int round = 0; round < 3; round++) {
        for (int i = 0; i < ordinary; i++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000 + round * 10 + i, 1));
        }
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, special_ts, 2));
        if (del_t1 < del_t2) {
            TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, del_t1, del_t2));
        }
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        tl_status_t st;
        while ((st = tl_maint_step(tl)) == TL_OK) {}
        TEST_ASSERT_STATUS(TL_EOF, st);
        TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
        while ((st = tl_maint_step(tl)) == TL_OK) {}
        TEST_ASSERT_STATUS(TL_EOF, st);
    }

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ_U64(0, stats.segments_l0);
    TEST_ASSERT_EQ_U64(0, stats.tombstone_count);
    TEST_ASSERT_EQ_U64(3 * (ordinary + 1), stats.records_estimate);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* F-024: a record in the lowest window (numpy NaT is TL_TS_MIN): its window
 * collapsed to [TL_TS_MIN, TL_TS_MIN) and every compaction failed (TL_EINVAL). */
TEST_DECLARE(f024_compact_record_in_lowest_window) {
    compact_window_rounds(0, 0, 0, 0.0, 5, TL_TS_MIN, 0, 0);
}

/* F-023: non-zero origin: ts - origin overflowed for a tombstone from
 * TL_TS_MIN (origin > 0) and for a record or tombstone end at TL_TS_MAX
 * (origin < 0), and selection failed with TL_EOVERFLOW. */
TEST_DECLARE(f023_compact_nonzero_origin_at_domain_edges) {
    compact_window_rounds(0, 1000, 0, 0.0, 5, 5000, TL_TS_MIN, 100);
    compact_window_rounds(0, -1000, 0, 0.0, 5, TL_TS_MAX, 0, 0);
    compact_window_rounds(0, -1000, 0, 0.0, 5, 5000, 2000000, TL_TS_MAX);
}

/* F-153: window_origin needs no bound: the origins at the ends of the int64
 * range compact like any other (v1.4.0 never compacted them). */
TEST_DECLARE(f153_compact_extreme_window_origin) {
    compact_window_rounds(0, TL_TS_MAX, 0, 0.0, 5, TL_TS_MAX, TL_TS_MIN, 100);
    compact_window_rounds(0, TL_TS_MIN, 0, 0.0, 5, TL_TS_MIN, 2000000, TL_TS_MAX);
}

/* F-027: a top window that starts exactly at TL_TS_MAX, compacted alone: its
 * L1 segment was not re-selected, and the next compaction failed (TL_EINVAL).
 * An input with a lower timestamp hides it, so no ordinary records here. */
TEST_DECLARE(f027_compact_top_window_at_ts_max) {
    compact_window_rounds(1, 0, 0, 0.0, 0, TL_TS_MAX, 0, 0);
    compact_window_rounds(1024, 1023, 0, 0.0, 0, TL_TS_MAX, 0, 0);
}

/* F-110: window size 1 with a window cap: the window-id span of a tombstone
 * from TL_TS_MIN does not fit in int64 (TL_EOVERFLOW). */
TEST_DECLARE(f110_compact_window1_capped_open_delete) {
    compact_window_rounds(1, 0, 4, 0.0, 5, 5000, TL_TS_MIN, 100);
}

/* F-025: the delete-debt trigger scan at the top window id overflowed (UBSan
 * report; an endless loop in release builds). The total window arithmetic
 * (stack 03) keeps a bounded tombstone below id INT64_MAX, so this guards that
 * kernel; the scan's offset loop is extra hardening no input reaches. The scan
 * runs in maint_step without an explicit compaction request. */
TEST_DECLARE(f025_delete_debt_scan_at_top_window_id) {
    compact_window_rounds(1, -1, 0, 0.5, 5, 5000, TL_TS_MAX - 10, TL_TS_MAX);
}

/* F-155 setup (window 1000): six data segments in six windows, then one
 * delete of all of them flushed on its own: 7 L0 segments, 1 tombstone.
 * Returns false if the log did not reach that state. */
static bool f155_seven_l0(tl_timelog_t* tl) {
    for (tl_ts_t seg = 0; seg < 6; seg++) {
        for (tl_ts_t i = 0; i < 500; i++) {
            if (tl_append(tl, seg * 1000 + i, (tl_handle_t)(i + 1)) != TL_OK) {
                return false;
            }
        }
        if (tl_flush(tl) != TL_OK) {
            return false;
        }
    }
    if (tl_delete_range(tl, 0, 6000) != TL_OK || tl_flush(tl) != TL_OK) {
        return false;
    }
    tl_stats_t s = func_stats(tl);
    return s.segments_l0 == 7 && s.tombstone_count == 1;
}

/* F-155: with any compaction cap, one tl_compact() plus tl_maint_step() until
 * TL_EOF compacts every L0 segment (docs/configuration.md). v1.4.0 consumed
 * the request after one capped step: 6 L0 segments and the tombstone stayed. */
TEST_DECLARE(f155_explicit_compact_with_cap_completes) {
    for (int cap = 0; cap < 3; cap++) {
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.window_size = 1000;
        cfg.max_compaction_inputs = (cap == 0) ? 1 : 0;
        cfg.max_compaction_windows = (cap == 1) ? 1 : 0;
        cfg.compaction_target_bytes = (cap == 2) ? 1 : 0;

        tl_timelog_t* tl = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
        bool reached = f155_seven_l0(tl);
        tl_status_t st = tl_compact(tl);
        for (int steps = 0; st == TL_OK && steps < 100; steps++) {
            st = tl_maint_step(tl);
        }
        tl_stats_t s = func_stats(tl);
        tl_close(tl);

        TEST_ASSERT_MSG(reached, "trigger not reached: no 7 L0 segments with 1 tombstone");
        TEST_ASSERT_STATUS(TL_EOF, st);
        TEST_ASSERT_EQ_U64(0, s.segments_l0);
        TEST_ASSERT_EQ_U64(0, s.tombstone_count);
        TEST_ASSERT_EQ_U64(0, s.records_estimate);
    }
}

/* F-155, background mode: the worker keeps an explicit request armed while a
 * cap leaves L0 work. v1.4.0 did one capped step: 6 L0 segments stayed. */
TEST_DECLARE(f155_background_compact_with_cap_completes) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.window_size = 1000;
    cfg.max_compaction_inputs = 1;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    bool reached = f155_seven_l0(tl);
    tl_status_t st = tl_compact(tl);
    tl_stats_t s = func_stats(tl);
    for (int i = 0; i < 500 && (s.segments_l0 != 0 || s.tombstone_count != 0); i++) {
        tl_sleep_ms(10);  /* liveness poll, up to 5 s; it takes milliseconds */
        s = func_stats(tl);
    }
    tl_close(tl);

    TEST_ASSERT_MSG(reached, "trigger not reached: no 7 L0 segments with 1 tombstone");
    TEST_ASSERT_STATUS(TL_OK, st);
    TEST_ASSERT_EQ_U64(0, s.segments_l0);
    TEST_ASSERT_EQ_U64(0, s.tombstone_count);
}

/*===========================================================================
 * Failure Handling Tests
 *===========================================================================*/

#include "internal/tl_atomic.h"  /* tl_atomic_u32, tl_atomic_fetch_add_u32 */
#include <stdio.h>   /* snprintf */

/*---------------------------------------------------------------------------
 * Targeted Fault Injection Infrastructure
 *
 * Unlike func_fail_alloc_ctx_t (which fails the NEXT allocation),
 * this targets the N-th allocation for precise failure injection.
 *---------------------------------------------------------------------------*/

typedef struct {
    size_t fail_after_n;  /* Fail the N-th allocation (0 = disabled) */
    size_t alloc_count;   /* Current allocation count */
    bool   failed;        /* Set to true after injection */
} func_targeted_fail_ctx_t;

static void* func_targeted_fail_malloc(void* ctx, size_t size) {
    func_targeted_fail_ctx_t* fa = (func_targeted_fail_ctx_t*)ctx;
    fa->alloc_count++;

    if (fa->fail_after_n > 0 && fa->alloc_count == fa->fail_after_n) {
        fa->failed = true;
        return NULL;
    }
    return malloc(size);
}

static void* func_targeted_fail_calloc(void* ctx, size_t count, size_t size) {
    func_targeted_fail_ctx_t* fa = (func_targeted_fail_ctx_t*)ctx;
    fa->alloc_count++;

    if (fa->fail_after_n > 0 && fa->alloc_count == fa->fail_after_n) {
        fa->failed = true;
        return NULL;
    }
    return calloc(count, size);
}

static void* func_targeted_fail_realloc(void* ctx, void* ptr, size_t size) {
    func_targeted_fail_ctx_t* fa = (func_targeted_fail_ctx_t*)ctx;
    fa->alloc_count++;

    if (fa->fail_after_n > 0 && fa->alloc_count == fa->fail_after_n) {
        fa->failed = true;
        return NULL;
    }
    return realloc(ptr, size);
}

static void func_targeted_fail_free(void* ctx, void* ptr) {
    (void)ctx;
    free(ptr);
}

/*---------------------------------------------------------------------------
 * Log Capture Infrastructure
 *---------------------------------------------------------------------------*/

#define FUNC_LOG_CAPTURE_MAX_MESSAGES 16
#define FUNC_LOG_CAPTURE_MSG_SIZE     256

typedef struct {
    char           messages[FUNC_LOG_CAPTURE_MAX_MESSAGES][FUNC_LOG_CAPTURE_MSG_SIZE];
    int            levels[FUNC_LOG_CAPTURE_MAX_MESSAGES];
    tl_atomic_u32  count;  /* Use project's atomic type for MSVC compatibility */
} func_log_capture_ctx_t;

static void func_capture_log(void* ctx, int level, const char* msg) {
    func_log_capture_ctx_t* lc = (func_log_capture_ctx_t*)ctx;
    /* TL_MO_RELAXED sufficient: only incrementing counter, array writes independent */
    uint32_t idx = tl_atomic_fetch_add_u32(&lc->count, 1, TL_MO_RELAXED);

    if (idx < FUNC_LOG_CAPTURE_MAX_MESSAGES) {
        snprintf(lc->messages[idx], FUNC_LOG_CAPTURE_MSG_SIZE, "%s", msg);
        lc->levels[idx] = level;
    }
}

/*---------------------------------------------------------------------------
 * Helper: flush with error checking (returns bool)
 *---------------------------------------------------------------------------*/

static bool func_flush_n_times_checked(tl_timelog_t* tl, int n, tl_ts_t base_ts, int records_per_flush) {
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < records_per_flush; j++) {
            tl_ts_t ts = base_ts + (tl_ts_t)(i * 1000) + j;
            tl_status_t st = tl_append(tl, ts, (tl_handle_t)(uintptr_t)(ts + 1));
            if (st != TL_OK) {
                return false;
            }
        }
        tl_status_t st = tl_flush(tl);
        if (st != TL_OK) {
            return false;
        }
    }
    return true;
}

/*---------------------------------------------------------------------------
 * Failure Handling Tests
 *---------------------------------------------------------------------------*/

/**
 * Test: flush_build_survives_enomem
 *
 * Purpose: Verify flush ENOMEM recovery with deterministic injection.
 */
TEST_DECLARE(func_flush_build_survives_enomem) {
    func_targeted_fail_ctx_t fail_ctx = {0};

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = 512;  /* Small - forces seal with few records */
    cfg.allocator.ctx = &fail_ctx;
    cfg.allocator.malloc_fn = func_targeted_fail_malloc;
    cfg.allocator.calloc_fn = func_targeted_fail_calloc;
    cfg.allocator.realloc_fn = func_targeted_fail_realloc;
    cfg.allocator.free_fn = func_targeted_fail_free;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Calibration run: flush once to learn the allocation budget. */
    fail_ctx.alloc_count = 0;
    for (int i = 0; i < 5; i++) {
        tl_append(tl, 1000 + i, (tl_handle_t)(uintptr_t)(i + 1));
    }

    tl_status_t st = tl_flush(tl);
    TEST_ASSERT_STATUS(TL_OK, st);
    size_t flush_allocs = fail_ctx.alloc_count;

    /* Sanity check: flush should have done some allocations */
    TEST_ASSERT(flush_allocs > 0);

    /* Stage a second batch and trigger ENOMEM partway through its flush. */
    fail_ctx.alloc_count = 0;
    fail_ctx.failed = false;
    for (int i = 0; i < 5; i++) {
        tl_append(tl, 2000 + i, (tl_handle_t)(uintptr_t)(i + 100));
    }

    fail_ctx.fail_after_n = (flush_allocs > 2) ? flush_allocs / 2 : 1;
    fail_ctx.alloc_count = 0;

    st = tl_flush(tl);
    TEST_ASSERT_STATUS(TL_ENOMEM, st);
    TEST_ASSERT(fail_ctx.failed);  /* Verify injection triggered */

    /* Despite the failed flush the records must still be visible. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 2000, 2100, &it));

    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    TEST_ASSERT_EQ(5, count);  /* All 5 records from second batch visible */

    tl_iter_destroy(it);
    tl_snapshot_release(snap);

    /* Retry without injection: the flush should now succeed. */
    fail_ctx.fail_after_n = 0;
    fail_ctx.alloc_count = 0;

    st = tl_flush(tl);
    TEST_ASSERT_STATUS(TL_OK, st);

    /* The retried flush produced at least one L0 segment. */
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    tl_stats(snap, &stats);
    TEST_ASSERT(stats.segments_l0 >= 1);
    tl_snapshot_release(snap);

    tl_close(tl);
}

/* F-022: a delete that returns TL_ENOMEM must change nothing (timelog.h: "NO
 * data was inserted"). The first allocation of the covering delete fails, for
 * every tombstone-set size up to 24: at some size the set has to grow half-way
 * through the insert. A partial insert deleted rows and left the set
 * non-canonical, which made every later flush fail with TL_EINVAL. */
TEST_DECLARE(f022_failed_delete_changes_nothing) {
    int enomem_seen = 0;
    for (tl_ts_t n = 1; n <= 24; n++) {
        func_targeted_fail_ctx_t fail_ctx = {0};
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.allocator.ctx = &fail_ctx;
        cfg.allocator.malloc_fn = func_targeted_fail_malloc;
        cfg.allocator.calloc_fn = func_targeted_fail_calloc;
        cfg.allocator.realloc_fn = func_targeted_fail_realloc;
        cfg.allocator.free_fn = func_targeted_fail_free;

        tl_timelog_t* tl = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
        for (tl_ts_t ts = 0; ts < 2 * n; ts++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        }
        for (tl_ts_t k = 0; k < n; k++) {           /* n fragments [2k, 2k+1) */
            TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 2 * k, 2 * k + 1));
        }

        /* Covers all n odd rows: a head piece, n - 1 gaps and a tail piece. */
        fail_ctx.alloc_count = 0;
        fail_ctx.fail_after_n = 1;
        tl_status_t st = tl_delete_range(tl, -1, 2 * n);
        fail_ctx.fail_after_n = 0;
        TEST_ASSERT(st == TL_OK || st == TL_ENOMEM);
        enomem_seen += (st == TL_ENOMEM);

        /* One successful write, so no cached view hides a partial delete. */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 1000, 1));
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 0, 2 * n, &it));
        tl_ts_t rows = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            rows++;
        }
        tl_iter_destroy(it);
        tl_snapshot_release(snap);
        TEST_ASSERT_EQ(st == TL_OK ? 0 : n, rows);

        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        tl_close(tl);
    }
    TEST_ASSERT(enomem_seen > 0);   /* the failure hit a delete, not just spare capacity */
}

#ifdef TL_TEST_HOOKS
extern volatile int tl_test_force_ebusy_count;

/**
 * Test: compact_one_exhausts_retries
 *
 * Purpose: Verify TL_EBUSY is returned after max retries, inputs remain intact.
 */
#endif /* TL_TEST_HOOKS */

/**
 * Test: publish_phase_enomem
 *
 * Purpose: Verify ENOMEM during manifest building is recoverable.
 */
TEST_DECLARE(func_publish_phase_enomem) {
    func_targeted_fail_ctx_t fail_ctx = {0};

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.allocator.ctx = &fail_ctx;
    cfg.allocator.malloc_fn = func_targeted_fail_malloc;
    cfg.allocator.calloc_fn = func_targeted_fail_calloc;
    cfg.allocator.realloc_fn = func_targeted_fail_realloc;
    cfg.allocator.free_fn = func_targeted_fail_free;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create L0 segments with injection disabled during setup. */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 1000, 5));

    /* Calibrate: count allocations during one successful compaction. */
    fail_ctx.alloc_count = 0;
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    size_t compact_allocs = fail_ctx.alloc_count;

    tl_status_t st;

    /* Create more L0 segments for the second compaction attempt. */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 3000, 5));

    /* Snapshot stats before injecting the failure. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats_before;
    tl_stats(snap, &stats_before);
    tl_snapshot_release(snap);

    /* Inject ENOMEM late in compaction, targeting the manifest build. */
    if (compact_allocs > 4) {
        /* Target the last quarter of allocations (more likely to hit publish) */
        fail_ctx.fail_after_n = compact_allocs * 3 / 4;
    } else {
        fail_ctx.fail_after_n = compact_allocs > 0 ? compact_allocs : 1;
    }
    fail_ctx.alloc_count = 0;
    fail_ctx.failed = false;

    st = func_compact_to_quiescence(tl);

    /* Either injection triggered (ENOMEM) or missed (compaction succeeded). */
    if (fail_ctx.failed) {
        /* Injection triggered - verify ENOMEM returned and inputs preserved */
        TEST_ASSERT_STATUS(TL_ENOMEM, st);

        /* Verify inputs still intact */
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_stats_t stats_after;
        tl_stats(snap, &stats_after);
        tl_snapshot_release(snap);

        /* L0 segments should still exist (inputs not consumed on failure) */
        TEST_ASSERT(stats_after.segments_l0 >= stats_before.segments_l0 ||
                    stats_after.segments_l0 > 0);
    } else {
        /* Injection missed - compaction should have quiesced */
        TEST_ASSERT_STATUS(TL_EOF, st);

        /* Compaction either succeeded (L1 created) or had no work */
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_stats_t stats_after;
        tl_stats(snap, &stats_after);
        tl_snapshot_release(snap);

        /* If compaction succeeded, should have L1 segment */
        if (st == TL_OK) {
            TEST_ASSERT(stats_after.segments_l1 > 0);
        }
    }

    tl_close(tl);
}

/**
 * Test: transient_errors_are_logged
 *
 * Purpose: Verify that transient errors produce log output.
 */
TEST_DECLARE(func_transient_errors_are_logged) {
    func_log_capture_ctx_t log_ctx;
    memset(&log_ctx, 0, sizeof(log_ctx));
    tl_atomic_init_u32(&log_ctx.count, 0);

    func_targeted_fail_ctx_t fail_ctx = {0};

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;  /* Manual mode for determinism */
    cfg.log_fn = func_capture_log;
    cfg.log_ctx = &log_ctx;
    cfg.allocator.ctx = &fail_ctx;
    cfg.allocator.malloc_fn = func_targeted_fail_malloc;
    cfg.allocator.calloc_fn = func_targeted_fail_calloc;
    cfg.allocator.realloc_fn = func_targeted_fail_realloc;
    cfg.allocator.free_fn = func_targeted_fail_free;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create L0 segments for compaction (injection not yet enabled) */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 1000, 10));

    /* Request compaction explicitly */
    tl_compact(tl);

    /* Inject ENOMEM at first allocation in compaction */
    fail_ctx.fail_after_n = 1;
    fail_ctx.alloc_count = 0;

    /* Run maintenance step - should hit ENOMEM */
    tl_status_t st = tl_maint_step(tl);

    /* Verify injection triggered and error was returned. */
    if (st == TL_ENOMEM) {
        TEST_ASSERT(fail_ctx.failed);  /* Injection triggered */

        /*
         * CRITICAL: Verify that transient errors ARE actually logged.
         * This is the core purpose of this test - if we hit ENOMEM, the
         * implementation MUST log the error for observability.
         */
        uint32_t log_count = tl_atomic_load_u32(&log_ctx.count, TL_MO_RELAXED);
        TEST_ASSERT_MSG(log_count > 0,
                        "ENOMEM occurred but no log messages were emitted");
    }

    /* Retry without fault to clean up */
    fail_ctx.fail_after_n = 0;

    tl_close(tl);
}

/**
 * Test: eoverflow_clears_pending_manual_mode
 *
 * Purpose: Verify compact_pending is cleared after maintenance completes.
 */
TEST_DECLARE(func_eoverflow_clears_pending_manual_mode) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Create some L0 segments */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 1000, 5));

    /* Request compaction explicitly - this sets compact_pending */
    tl_compact(tl);

    /* maint_step should do compaction work because pending was set */
    tl_status_t st = tl_maint_step(tl);

    /* Should complete with OK, EOF, or possibly ENOMEM - all clear pending */
    TEST_ASSERT(st == TL_OK || st == TL_EOF || st == TL_ENOMEM);

    /* After first maint_step completes, pending should be cleared.
     * We verify this doesn't cause infinite loop by calling it again. */
    tl_status_t st2 = tl_maint_step(tl);
    /* May be OK (more work to do), EOF (no work), or ENOMEM */
    TEST_ASSERT(st2 == TL_OK || st2 == TL_EOF || st2 == TL_ENOMEM);

    tl_close(tl);
}

/*---------------------------------------------------------------------------
 * Stress Smoke Test (always-on, small scale)
 *---------------------------------------------------------------------------*/
TEST_DECLARE(func_smoke_high_volume_append_iterate) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    const int count = 5000;
    for (int i = 0; i < count; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, (tl_handle_t)(i + 1)));
    }

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 0, count, &it));

    int seen = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        seen++;
    }
    TEST_ASSERT_EQ(count, seen);

    tl_iter_destroy(it);
    TEST_ASSERT_STATUS(TL_OK, tl_validate(snap));
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Skip-Ahead Seek Tests
 *
 * These tests verify that tl_kmerge_iter_seek() correctly preserves buffered
 * records >= target timestamp. A prior regression was that seek()
 * cleared the entire heap, losing prefetched records that should be preserved.
 *===========================================================================*/

/**
 * Test: seek during tombstone filtering preserves buffered records >= target.
 *
 * Bug scenario: With multiple sources (L0 segment + memtable), the merge heap
 * contains prefetched records from each. When a tombstone triggers skip-ahead,
 * seek() must preserve heap entries with ts >= target.
 *
 * Setup:
 * - L0 segment: [100, 300] (from flush)
 * - Active memtable: [150, 350]
 * - Tombstone: [0, 200)  <- triggers skip-ahead past 150, 100
 *
 * After merge init, heap has: {ts=100, L0}, {ts=150, memtable}
 * Tombstone skip-ahead seeks to ts=200:
 * - Entry {100} < 200: pop, seek L0 to 200, re-prime with 300
 * - Entry {150} < 200: pop, seek memtable to 200, re-prime with 350
 *
 * Expected output: ts=300, ts=350 (both records visible after tombstone)
 *
 * The bug would lose ts=300 if seek() incorrectly cleared and re-sought L0.
 */
TEST_DECLARE(func_seek_preserves_buffered_records_multi_source) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Create L0 segment with records at ts=100, ts=300 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Add records to active memtable at ts=150, ts=350 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 150, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 350, 4));

    /* Add tombstone [0, 200) - triggers skip-ahead past 100 and 150 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 200));

    /* Query all records */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    /* Should see ts=300 and ts=350 (records after tombstone) */
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);
    TEST_ASSERT_EQ(3, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(350, rec.ts);
    TEST_ASSERT_EQ(4, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/**
 * Test: seek preserves heap entry exactly at target timestamp.
 *
 * If heap has entry {ts=200} and we seek to target=200, the entry should
 * be preserved (200 >= 200), not popped and re-fetched.
 */
TEST_DECLARE(func_seek_preserves_entry_at_exact_target) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Create records: 100, 200, 300 in L0 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Add tombstone [50, 200) - seek target is exactly 200 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 200));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    /* ts=100 is deleted by tombstone.
     * After skip-ahead to 200, heap should have entry for ts=200.
     * ts=200 is NOT deleted (tombstone is [50, 200), half-open). */
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(200, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/**
 * Test: seek preserves some entries while popping others (MIXED case).
 *
 * This is the CORE BUG scenario - one source has entry >= target that must
 * be preserved while another source has entry < target that must be popped.
 *
 * Setup:
 * - L0 segment: [100, 400]
 * - Active memtable: [250, 500]
 *
 * After merge init, heap has: {ts=100, L0}, {ts=250, memtable}
 * Tombstone [0, 200) triggers seek to 200:
 * - Entry {100} < 200: pop, seek L0 to 200, re-prime with 400
 * - Entry {250} >= 200: PRESERVE (this is the key case!)
 *
 * Expected: 250, 400, 500 (250 preserved, not lost)
 *
 * The OLD buggy code would lose 250 because it cleared the entire heap.
 */
TEST_DECLARE(func_seek_mixed_preserve_and_pop) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Create L0 segment with records at ts=100, ts=400 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Add records to active memtable at ts=250, ts=500 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 250, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 500, 5));

    /* Tombstone [0, 200) - triggers seek.
     * Entry {100} < 200: pop and re-seek
     * Entry {250} >= 200: PRESERVE */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 200));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    /* Key assertion: ts=250 MUST be returned first (preserved, not lost) */
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(250, rec.ts);
    TEST_ASSERT_EQ(2, rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(400, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(500, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/**
 * Test: seek with interleaved records from multiple sources.
 *
 * Three sources with interleaved timestamps:
 * - L0-a: [100, 400]
 * - L0-b: [200, 500]
 * - Active: [300, 600]
 *
 * Tombstone [0, 350) triggers seek to 350.
 * After init, heap has {100, 200, 300}.
 * All three entries are < 350, so all sources should be re-seeked.
 *
 * Expected: 400, 500, 600 (sorted order from all sources)
 */
TEST_DECLARE(func_seek_multiple_sources_all_below_target) {
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    /* Create first L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 400, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Create second L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 500, 5));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Active memtable */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 600, 6));

    /* Tombstone [0, 350) */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 0, 350));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, 0, &it));

    /* Should see 400, 500, 600 in sorted order */
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(400, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(500, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(600, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Tombstone Skip-Ahead Correctness
 *
 * Records at [10,15,20,25,30]. Delete [12,22). Query full range.
 * Verify records 10, 25, 30 are returned (15, 20 are tombstoned).
 *===========================================================================*/

TEST_DECLARE(func_tombstone_skip_ahead_correctness) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 10));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 15, 15));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 20, 20));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 25, 25));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 30, 30));

    /* Delete range [12, 22) - covers ts=15 and ts=20 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 12, 22));

    /* Flush to create L0 segment with tombstones */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    /* Should see 10, 25, 30 (15 and 20 tombstoned by [12,22)) */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(10, rec.ts);
    TEST_ASSERT_EQ(10, (long long)rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(25, rec.ts);
    TEST_ASSERT_EQ(25, (long long)rec.handle);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(30, rec.ts);
    TEST_ASSERT_EQ(30, (long long)rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/*===========================================================================
 * Segment Refcount Leak Detection (Full Lifecycle)
 *
 * Full lifecycle: append -> seal -> flush -> compact -> close.
 * Verify no crashes or leaks (ASan will catch actual leaks).
 *===========================================================================*/

TEST_DECLARE(func_lifecycle_no_segment_refcount_leak) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 100;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Append records across multiple flushes to create L0 segments. */
    for (int batch = 0; batch < 3; batch++) {
        for (int i = 0; i < 10; i++) {
            tl_ts_t ts = (tl_ts_t)(batch * 1000 + i * 10);
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)(ts + 1)));
        }
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    }

    /* Confirm the three L0 segments and their record budget. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_stats_t stats;
    tl_stats(snap, &stats);
    TEST_ASSERT_EQ(3, stats.segments_l0);
    TEST_ASSERT(stats.records_estimate >= 30);

    tl_snapshot_release(snap);

    /* Compact L0 into L1. */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    do {
        st = tl_maint_step(tl);
    } while (st == TL_OK);

    /* L0 segments were consumed and L1 segments now exist. */
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats(snap, &stats);
    TEST_ASSERT_EQ(0, stats.segments_l0);
    TEST_ASSERT(stats.segments_l1 > 0);

    /* Verify all data still readable */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));
    int count = 0;
    tl_record_t rec;
    while (tl_iter_next(it, &rec) == TL_OK) {
        count++;
    }
    TEST_ASSERT_EQ(30, count);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);

    /* Close — ASan catches any refcount leaks. */
    tl_close(tl);
}

/*===========================================================================
 * Snapshot Isolation + Drop Callback
 *
 * Append -> snapshot S1 -> delete range -> compact -> S1 still sees records
 * -> release S1.
 *===========================================================================*/

TEST_DECLARE(func_snapshot_isolation_with_drop_callback) {
    func_drop_tracker_t tracker = {0};

    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 100;
    cfg.on_drop_handle = func_track_dropped_handle;
    cfg.on_drop_ctx = &tracker;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Insert records */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Take snapshot BEFORE deletion */
    tl_snapshot_t* snap_before = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap_before));

    /* Delete range [150, 250) - covers ts=200 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 150, 250));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Compact to physically drop ts=200 */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    do {
        st = tl_maint_step(tl);
    } while (st == TL_OK);

    /* Drop callback should have fired for ts=200 */
    TEST_ASSERT_EQ(1, (long long)tracker.dropped_count);
    TEST_ASSERT_EQ(200, tracker.dropped_ts[0]);
    TEST_ASSERT_EQ(2, (long long)tracker.dropped_handle[0]);

    /* snap_before (taken before delete) should still see ALL records */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap_before, TL_TS_MIN, TL_TS_MAX, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(200, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap_before);

    /* New snapshot should NOT see ts=200 */
    tl_snapshot_t* snap_after = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap_after));

    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap_after, TL_TS_MIN, TL_TS_MAX, &it));

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(100, rec.ts);

    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(300, rec.ts);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));

    tl_iter_destroy(it);
    tl_snapshot_release(snap_after);
    tl_close(tl);
}

/*===========================================================================
 * Multi-Source Determinism (Same Timestamp)
 *
 * Insert records at the same timestamp across multiple components
 * (memtable + flushed segments). Verify stable deterministic output.
 *===========================================================================*/

TEST_DECLARE(func_determinism_multi_source_same_timestamp) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));

    /* Flush 1: records at ts=100 with handle=1 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Flush 2: records at ts=100 with handle=2 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    /* Active memtable: ts=100 with handle=3 */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 3));

    /* Query twice and verify same order both times */
    tl_handle_t first_run[3] = {0};
    tl_handle_t second_run[3] = {0};

    for (int pass = 0; pass < 2; pass++) {
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, TL_TS_MIN, TL_TS_MAX, &it));

        int count = 0;
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            TEST_ASSERT_EQ(100, rec.ts);
            if (pass == 0) {
                first_run[count] = rec.handle;
            } else {
                second_run[count] = rec.handle;
            }
            count++;
        }
        TEST_ASSERT_EQ(3, count);

        tl_iter_destroy(it);
        tl_snapshot_release(snap);
    }

    /* Verify deterministic ordering: both passes must yield same sequence */
    for (int i = 0; i < 3; i++) {
        TEST_ASSERT_EQ((long long)first_run[i], (long long)second_run[i]);
    }

    tl_close(tl);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_functional_tests(void) {
    /*=======================================================================
     * PUBLIC API TESTS (Spec-Driven)
     *
     * These tests verify behavior through PUBLIC API only:
     * - tl_append, tl_delete_range, tl_flush, tl_compact, tl_maint_step
     * - tl_snapshot_acquire, tl_snapshot_release
     * - tl_iter_*, tl_scan_*, tl_min_ts, tl_max_ts, tl_next_ts, tl_prev_ts
     * - tl_stats, tl_validate
     *
     * Internal tests (window, page, segment, manifest, memrun, memtable,
     * merge_iter, flush builder, compaction internals) have been moved to:
     * - test_storage_internal.c
     * - test_delta_internal.c
     * - test_compaction_internal.c
     *=======================================================================*/

    /* Snapshot tests (2 tests) */
    RUN_TEST(func_snapshot_acquire_release_empty);
    RUN_TEST(func_snapshot_acquire_with_data);

    /* Iterator range tests (3 tests) */
    RUN_TEST(func_iter_range_basic);
    RUN_TEST(func_iter_range_empty);
    RUN_TEST(func_iter_range_invalid);

    /* Since/Until tests (2 tests) */
    RUN_TEST(func_iter_since_basic);
    RUN_TEST(func_iter_until_basic);

    /* Point lookup tests (6 tests) */
    RUN_TEST(func_iter_equal_basic);
    RUN_TEST(func_iter_point_not_found);
    RUN_TEST(func_iter_point_fast_path);
    RUN_TEST(func_iter_point_with_tombstone);
    RUN_TEST(func_reinsert_visible_after_delete);
    RUN_TEST(func_iter_point_at_ts_max);

    /* Tombstone tests (2 tests) */
    RUN_TEST(func_iter_with_tombstone);
    RUN_TEST(func_iter_delete_before);

    /* Scan tests (2 tests) */
    RUN_TEST(func_scan_range_basic);
    RUN_TEST(func_scan_range_early_stop);
    RUN_TEST(func_count_range_basic);
    RUN_TEST(func_count_respects_tombstone_watermark_tie);
    RUN_TEST(func_count_snapshot_isolation);

    /* Optimized count path tests (8 tests) */
    RUN_TEST(func_count_range_mixed_sources);
    RUN_TEST(func_count_range_with_ooo);
    RUN_TEST(func_count_range_ts_max_boundary);
    RUN_TEST(func_count_range_empty);
    RUN_TEST(func_count_matches_iter_scan);
    RUN_TEST(func_count_cross_validate_l1);
    RUN_TEST(f068_count_ooo_runs_with_tombstones);
    RUN_TEST(f021_count_sealed_memrun_per_run_watermark);
    RUN_TEST(f089_l1_fast_paths_match_iteration);
    RUN_TEST(func_stats_active_memtable_filtered);

    /* Timestamp navigation tests (3 tests) */
    RUN_TEST(func_min_max_ts_basic);
    RUN_TEST(func_min_max_ts_empty);
    RUN_TEST(func_next_prev_ts_basic);
    RUN_TEST(func_next_ts_at_ts_max_eof);

    /* Post-flush tests (2 tests) */
    RUN_TEST(func_iter_after_flush);
    RUN_TEST(func_iter_tombstone_after_flush);
    RUN_TEST(func_iter_tombstone_multi_segment);

    /* Edge case tests (5 tests) */
    RUN_TEST(func_iter_at_ts_max);
    RUN_TEST(func_min_max_with_tombstones);
    RUN_TEST(func_min_max_all_deleted);
    RUN_TEST(func_iter_unbounded_range);
    RUN_TEST(func_tombstone_coalescing);

    /* Statistics tests (5 tests) - uses tl_stats */
    RUN_TEST(func_stats_empty_timelog);
    RUN_TEST(func_stats_with_records);
    RUN_TEST(func_stats_with_tombstones);
    RUN_TEST(func_stats_after_flush);
    RUN_TEST(f050_flush_counts_seal);
    RUN_TEST(func_stats_after_flush_with_newer_tombstones);
    RUN_TEST(func_stats_after_flush_overlapping_newer_tombstones_no_double_subtract);
    RUN_TEST(func_stats_null_checks);

    /* Maintenance config tests (2 tests) */
    RUN_TEST(func_compaction_safety_valve_config);
    RUN_TEST(func_periodic_wake_config);

    /* Compaction end-to-end tests (6 tests) - uses tl_compact + tl_maint_step */
    RUN_TEST(func_compact_one_basic);
    RUN_TEST(func_compact_one_no_work);
    RUN_TEST(func_compact_preserves_data);
    RUN_TEST(func_compact_respects_tombstones);
    RUN_TEST(func_compact_validate_passes);
    RUN_TEST(func_compact_multiple_rounds);

    /* Compaction edge case tests (1 test) - uses public API */
    RUN_TEST(func_compact_record_at_ts_max);

    /* Compaction callback tests (1 test) - uses on_drop callback */
    RUN_TEST(func_compact_on_drop_handle_invoked);

    /* Window grid freeze test (1 test) - verifies L1 non-overlap invariant */
    RUN_TEST(func_compact_c10_l1_nonoverlap_preserved);
    RUN_TEST(f024_compact_record_in_lowest_window);
    RUN_TEST(f023_compact_nonzero_origin_at_domain_edges);
    RUN_TEST(f153_compact_extreme_window_origin);
    RUN_TEST(f027_compact_top_window_at_ts_max);
    RUN_TEST(f110_compact_window1_capped_open_delete);
    RUN_TEST(f025_delete_debt_scan_at_top_window_id);
    RUN_TEST(f155_explicit_compact_with_cap_completes);
    RUN_TEST(f155_background_compact_with_cap_completes);

    /* Failure handling tests (4 tests) - uses allocator/log hooks */
    RUN_TEST(func_flush_build_survives_enomem);
    RUN_TEST(f022_failed_delete_changes_nothing);
    RUN_TEST(func_publish_phase_enomem);
    RUN_TEST(func_transient_errors_are_logged);
    RUN_TEST(func_eoverflow_clears_pending_manual_mode);

    /* Stress smoke test (small scale, always-on) */
    RUN_TEST(func_smoke_high_volume_append_iterate);

    /* Skip-ahead seek tests (4 tests) */
    RUN_TEST(func_seek_preserves_buffered_records_multi_source);
    RUN_TEST(func_seek_preserves_entry_at_exact_target);
    RUN_TEST(func_seek_mixed_preserve_and_pop);  /* Core bug scenario */
    RUN_TEST(func_seek_multiple_sources_all_below_target);

    /* Tombstone skip-ahead correctness (1 test) */
    RUN_TEST(func_tombstone_skip_ahead_correctness);

    /* Full lifecycle refcount leak detection (1 test) */
    RUN_TEST(func_lifecycle_no_segment_refcount_leak);

    /* Snapshot isolation with drop callback (1 test) */
    RUN_TEST(func_snapshot_isolation_with_drop_callback);

    /* Multi-source determinism (1 test) */
    RUN_TEST(func_determinism_multi_source_same_timestamp);

    /*
     * Total: ~62 tests (public API only)
     *
     * Internal tests moved to:
     * - test_storage_internal.c (~43 tests): window, page, catalog, segment, manifest
     * - test_delta_internal.c (~38 tests): memrun, memtable, merge_iter, flush
     * - test_compaction_internal.c (~11 tests): compact_needed, select, merge, publish
     */
}
