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
#include "internal/tl_timelog_internal.h"  /* F-043: the memtable behind a log */
#include "query/tl_snapshot.h"
#include "query/tl_point.h"      /* F-049: TL_POINT_EAGER_MAX */
#include "internal/tl_tombstone_utils.h"   /* F-102: the tombstone visit counter */
#include "query/tl_filter.h"      /* F-233: the filter-drop counter */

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

    /* A record at INT64_MAX - 1, the largest stamp (D5) */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX - 1, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Point lookup at INT64_MAX - 1: the bounded [INT64_MAX - 1, INT64_MAX) */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, INT64_MAX - 1, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(INT64_MAX - 1, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);

    /* Point lookup at INT64_MAX works (no overflow) and finds nothing */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, INT64_MAX, &it));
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
    /* Records at the top, TL_TS_MAX - 1 the largest stamp (D5): no overflow
     * from ts + 1 in the counts. */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(NULL, &tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 2, 2));

    /* Full count: 2 records */
    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ(2, (long long)count);

    /* [TL_TS_MAX - 1, +inf) and [TL_TS_MAX - 1, TL_TS_MAX) count the same */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, TL_TS_MAX - 1, 0,
                                                       true, &count));
    TEST_ASSERT_EQ(1, (long long)count);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, TL_TS_MAX - 1, TL_TS_MAX,
                                                       false, &count));
    TEST_ASSERT_EQ(1, (long long)count);
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range_internal(snap, TL_TS_MAX, 0,
                                                       true, &count));
    TEST_ASSERT_EQ(0, (long long)count);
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

/* F-157: a counting allocator. Each block carries its size in a header, so the
 * live and peak bytes do not depend on the C library. One thread only. It also
 * counts calloc_fn calls (F-109). */
#define F157_HDR ((size_t)16)
static size_t f157_live, f157_peak, f157_callocs;

static void* f157_malloc(void* ctx, size_t n) {
    (void)ctx;
    char* b = (char*)malloc(F157_HDR + n);
    if (b == NULL) {
        return NULL;
    }
    memcpy(b, &n, sizeof(n));
    f157_live += n;
    f157_peak = (f157_live > f157_peak) ? f157_live : f157_peak;
    return b + F157_HDR;
}

static void* f157_calloc(void* ctx, size_t k, size_t n) {
    f157_callocs++;
    if (n != 0 && k > SIZE_MAX / n) {
        return NULL;
    }
    void* p = f157_malloc(ctx, k * n);
    if (p != NULL) {
        memset(p, 0, k * n);
    }
    return p;
}

static void f157_free(void* ctx, void* p) {
    (void)ctx;
    if (p != NULL) {
        size_t n;
        memcpy(&n, (char*)p - F157_HDR, sizeof(n));
        f157_live -= n;
        free((char*)p - F157_HDR);
    }
}

static void* f157_realloc(void* ctx, void* p, size_t n) {
    if (p == NULL) {
        return f157_malloc(ctx, n);
    }
    size_t old;
    memcpy(&old, (char*)p - F157_HDR, sizeof(old));
    char* b = (char*)realloc((char*)p - F157_HDR, F157_HDR + n);
    if (b == NULL) {
        return NULL;
    }
    memcpy(b, &n, sizeof(n));
    f157_live = f157_live - old + n;
    f157_peak = (f157_live > f157_peak) ? f157_live : f157_peak;
    return b + F157_HDR;
}

/* F-157: one shuffled batch of 1M records (almost all out of order) into a
 * 64 MiB memtable. The per-record path reserved the whole batch in both the
 * active run and the OOO head, and the head kept that capacity for the life of
 * the log (the review: 56.3 B/record after flush and compaction at 5M records,
 * against 16 for a sorted batch). Now each vector reserves its share and a
 * head far above its chunk size is freed when it empties. Measured here
 * (B/record): peak 73.2, after the batch 16.0, after flush and compaction
 * 16.0; before the fix 98.3, 57.9 and 41.2; reserving the batch in both
 * vectors again: peak 98.3, after the batch 32.8. */
TEST_DECLARE(f157_unsorted_batch_memory) {
    enum { N = 1000000 };
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = (size_t)64 << 20;
    cfg.allocator.malloc_fn = f157_malloc;
    cfg.allocator.calloc_fn = f157_calloc;
    cfg.allocator.realloc_fn = f157_realloc;
    cfg.allocator.free_fn = f157_free;
    f157_live = 0;
    f157_peak = 0;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t* r = (tl_record_t*)malloc(N * sizeof(*r));   /* the caller's: not counted */
    TEST_ASSERT_NOT_NULL(r);
    for (size_t i = 0; i < N; i++) {
        r[i].ts = (tl_ts_t)i;
        r[i].handle = i + 1;
    }
    uint64_t x = 88172645463325252ull;
    for (size_t i = N - 1; i > 0; i--) {   /* Fisher-Yates */
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        size_t j = (size_t)(x % (i + 1));
        tl_record_t t = r[i]; r[i] = r[j]; r[j] = t;
    }

    size_t base = f157_live;
    f157_peak = base;
    tl_status_t st = tl_append_batch(tl, r, N, 0);
    free(r);
    TEST_ASSERT(st == TL_OK || st == TL_EBUSY);
    double peak = (double)(f157_peak - base) / N;
    double after_batch = (double)(f157_live - base) / N;

    /* Trigger state: the batch went through the OOO head into a sealed memrun. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    bool trigger = tl_memview_sealed_len(mv) == 1 &&
                   tl_memrun_ooo_len(tl_memview_sealed_get(mv, 0)) > N / 2;
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(trigger, "trigger not reached: the batch did not pass the OOO head");

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    while ((st = tl_maint_step(tl)) == TL_OK) {
    }
    TEST_ASSERT_STATUS(TL_EOF, st);
    TEST_ASSERT_EQ_U64(N, func_stats(tl).records_estimate);
    double after = (double)(f157_live - base) / N;

    char msg[240];
    snprintf(msg, sizeof(msg),
             "F-157: bytes per record: peak %.1f (want <= 80), after the batch %.1f (want <= 17), "
             "after flush and compaction %.1f (want <= 17)", peak, after_batch, after);
    TEST_ASSERT_MSG(peak <= 80.0 && after_batch <= 17.0 && after <= 17.0, msg);

    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* A manual-mode log on the F-157 counting allocator, with a fixed one-hour
 * window: CP6d sizes a default window from the data, and the F-049 tests'
 * duplicates at one timestamp then spread over several L1 segments. */
static tl_timelog_t* f043_open(size_t memtable_max_bytes, size_t sealed_max_runs) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 3600000;
    cfg.memtable_max_bytes = memtable_max_bytes;
    cfg.sealed_max_runs = sealed_max_runs;
    cfg.allocator.malloc_fn = f157_malloc;
    cfg.allocator.calloc_fn = f157_calloc;
    cfg.allocator.realloc_fn = f157_realloc;
    cfg.allocator.free_fn = f157_free;
    f157_live = 0;
    f157_peak = 0;
    tl_timelog_t* tl = NULL;
    return tl_open(&cfg, &tl) == TL_OK ? tl : NULL;
}

/* F-043: the first snapshot after a write copied the active run, its records
 * and their seqs, under writer_mu: about 12 MB for 500,000 records, and every
 * writer waited for it. It now shares the run's buffers: the bytes it
 * allocates do not grow with the run. */
TEST_DECLARE(f043_capture_after_append_shares_the_run) {
    enum { N = 500000 };
    tl_timelog_t* tl = f043_open((size_t)64 << 20, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (size_t i = 0; i < N; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, N, N + 1));

    size_t before = f157_live;
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    size_t bytes = f157_live - before;
    tl_stats_t s;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &s));
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(s.memtable_active_records == N + 1 && s.memtable_sealed_runs == 0,
                    "trigger not reached: the records are not all in the active run");

    char msg[200];
    snprintf(msg, sizeof(msg),
             "F-043: the snapshot after one append allocated %zu bytes over %d active records "
             "(want < 1 MiB): it copies the active run", bytes, N + 1);
    TEST_ASSERT_MSG(bytes < ((size_t)1 << 20), msg);

    /* The released snapshot's memview stays cached until the next write, which
     * drops it: the run then grows in place. Kept, the cache would share the
     * old buffers, so the growth would copy them and both would stay live. */
    size_t grow_from = f157_live;
    for (size_t i = N + 1; i <= ((size_t)1 << 19); i++) {   /* the 2^19 slots plus one */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
    }
    size_t grown = f157_live - grow_from;   /* 2^19 records and seqs more: 12 MiB */
    snprintf(msg, sizeof(msg),
             "F-043: the growth after a released snapshot added %zu bytes (want <= 13 MiB): "
             "the cached memview kept the old run alive", grown);
    TEST_ASSERT_MSG(grown <= ((size_t)13 << 20), msg);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);

    /* The same for a batch (CP6A-C-5): a run filling its 2^19 slots, a
     * released snapshot, then a one-record batch that crosses the doubling.
     * Kept, the cache would add 25,165,872 bytes instead of 12,582,736. */
    tl = f043_open((size_t)64 << 20, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (size_t i = 0; i < ((size_t)1 << 19); i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_snapshot_release(snap);
    grow_from = f157_live;
    tl_record_t one = { .ts = (tl_ts_t)1 << 19, .handle = 1 };
    TEST_ASSERT_STATUS(TL_OK, tl_append_batch(tl, &one, 1, 0));
    grown = f157_live - grow_from;
    snprintf(msg, sizeof(msg),
             "F-043: the batch growth after a released snapshot added %zu bytes (want <= 13 MiB): "
             "the cached memview kept the old run alive", grown);
    TEST_ASSERT_MSG(grown <= ((size_t)13 << 20), msg);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* F-043: snapshots share the active run's buffers with the writer, and still
 * see exactly their own state. S1 holds the run while it grows (the writer
 * moves to a new buffer), S2 holds it while a delete covers active records
 * and the flush seals them (the seal copies the survivors). Each snapshot
 * reads its oracle, the log the post-delete one, and nothing leaks. */
TEST_DECLARE(f043_snapshots_keep_their_run_across_growth_and_seal) {
    test_model_t m1 = { (tl_record_t*)malloc(310 * sizeof(tl_record_t)), 0 };
    test_model_t m2 = { (tl_record_t*)malloc(310 * sizeof(tl_record_t)), 0 };
    test_model_t m3 = { (tl_record_t*)malloc(310 * sizeof(tl_record_t)), 0 };
    TEST_ASSERT(m1.recs != NULL && m2.recs != NULL && m3.recs != NULL);
    tl_timelog_t* tl = f043_open((size_t)64 << 20, 4);
    TEST_ASSERT_NOT_NULL(tl);
    const tl_memtable_t* mt = &tl->memtable;
    tl_snapshot_t* s1 = NULL;
    tl_snapshot_t* s2 = NULL;

    for (size_t i = 0; i < 310; i++) {
        if (i == 100) {
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &s1));
        }
        if (i == 300) {
            /* Trigger states: S1's run grew into a new buffer; S2 shares
             * the current one, and the delete covers its records. */
            TEST_ASSERT_MSG(tl_snapshot_memview(s1)->run_buf != mt->run,
                            "trigger not reached: the run did not grow past S1's buffer");
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &s2));
            TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 50, 250));
            test_model_delete(&m3, 50, 250);
        }
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
        tl_record_t r = { .ts = (tl_ts_t)i, .handle = i + 1 };
        if (i < 100) {
            m1.recs[m1.len++] = r;
        }
        if (i < 300) {
            m2.recs[m2.len++] = r;
        }
        m3.recs[m3.len++] = r;
    }
    TEST_ASSERT_MSG(tl_snapshot_memview(s2)->run_buf == mt->run && tl_rcbuf_shared(mt->run),
                    "trigger not reached: S2 does not share the run that the flush seals");
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_MSG(test_model_matches(&m1, s1), "S1 differs from the log it was taken of");
    TEST_ASSERT_MSG(test_model_matches(&m2, s2), "S2 differs from the log it was taken of");
    tl_snapshot_t* now = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &now));
    TEST_ASSERT_MSG(test_model_matches(&m3, now), "the log differs from the post-delete model");
    tl_snapshot_release(now);
    tl_snapshot_release(s1);
    tl_snapshot_release(s2);
    free(m1.recs);
    free(m2.recs);
    free(m3.recs);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* F-043, the deletes (CP6A-A-1): the first snapshot after a delete copied all
 * pending tombstones under writer_mu, 32 bytes each: 33,040 bytes at 1,024
 * point deletes, up to memtable_max_bytes. A capture now shares them as it
 * shares the run, and a delete later than every pending one appends past what
 * a reader was given. Each measured delete runs while a snapshot holds the
 * pending deletes and is adjacent to the last one (its own seq, so the two do
 * not merge): it allocates nothing, and the capture after it a constant few
 * bytes, at 1,000, 10,000 and the most a 1 MiB memtable holds next to 1,000
 * records (24 B per record, 32 per interval). */
TEST_DECLARE(f043_capture_after_a_delete_shares_the_tombstones) {
    const size_t n_rec = 1000;
    const size_t most = (TL_DEFAULT_MEMTABLE_MAX_BYTES - 24 * n_rec - 1) / 32;
    const size_t marks[3] = { 1000, 10000, most };
    long long del_bytes[3] = { 0, 0, 0 };
    size_t cap_bytes[3] = { 0, 0, 0 };
    bool isolated = true;
    tl_timelog_t* tl = f043_open(TL_DEFAULT_MEMTABLE_MAX_BYTES, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (size_t i = 0; i < n_rec; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)(2 * i), i + 1));
    }
    size_t mi = 0;
    for (size_t t = 1; t <= most; t++) {
        tl_ts_t ts = (tl_ts_t)(1000000 + t);
        if (mi == 3 || t != marks[mi]) {
            TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, ts, ts + 1));
            continue;
        }
        tl_snapshot_t* held = NULL;
        tl_snapshot_t* after = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &held));
        size_t before = f157_live;
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, ts, ts + 1));
        del_bytes[mi] = (long long)f157_live - (long long)before;
        before = f157_live;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &after));
        cap_bytes[mi] = f157_live - before;
        tl_stats_t sh;
        tl_stats_t sa;
        TEST_ASSERT_STATUS(TL_OK, tl_stats(held, &sh));
        TEST_ASSERT_STATUS(TL_OK, tl_stats(after, &sa));
        isolated = isolated && sh.tombstone_count == t - 1 && sa.tombstone_count == t;
        tl_snapshot_release(after);
        tl_snapshot_release(held);
        mi++;
    }
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 1000000 + (tl_ts_t)most + 1,
                                              1000000 + (tl_ts_t)most + 2));
    tl_stats_t sealed = func_stats(tl);
    TEST_ASSERT_MSG(s.memtable_sealed_runs == 0 && s.tombstone_count == most &&
                    sealed.memtable_sealed_runs == 1,
                    "trigger not reached: the last mark is not the most deletes the memtable holds");
    TEST_ASSERT_MSG(isolated, "a snapshot held across a delete sees it, or the next one misses it");

    char msg[360];
    snprintf(msg, sizeof(msg),
             "F-043: at %zu, %zu and %zu pending deletes the snapshot after a delete allocated %zu, %zu "
             "and %zu bytes (want the same few bytes at each) and the delete under a held snapshot "
             "%lld, %lld and %lld (want none): the tombstones are copied, not shared",
             marks[0], marks[1], marks[2], cap_bytes[0], cap_bytes[1], cap_bytes[2],
             del_bytes[0], del_bytes[1], del_bytes[2]);
    TEST_ASSERT_MSG(cap_bytes[0] < 1024 && cap_bytes[1] == cap_bytes[0] &&
                    cap_bytes[2] == cap_bytes[0] &&
                    del_bytes[0] <= 0 && del_bytes[1] <= 0 && del_bytes[2] <= 0, msg);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* F-161: the memview cache pinned the memrun a flush had just published, as
 * L0 pages and as the dead memrun, until the next snapshot: 32.8 bytes per
 * record after a 1M-record batch and a flush (42.9 at 5M in the review). */
TEST_DECLARE(f161_flush_frees_the_cached_memrun) {
    enum { N = 1000000 };
    tl_timelog_t* tl = f043_open(TL_DEFAULT_MEMTABLE_MAX_BYTES, 4);
    TEST_ASSERT_NOT_NULL(tl);
    tl_record_t* r = (tl_record_t*)malloc(N * sizeof(*r));   /* the caller's: not counted */
    TEST_ASSERT_NOT_NULL(r);
    for (size_t i = 0; i < N; i++) {
        r[i].ts = (tl_ts_t)i;
        r[i].handle = i + 1;
    }
    size_t base = f157_live;
    tl_status_t st = tl_append_batch(tl, r, N, 0);
    free(r);
    TEST_ASSERT(st == TL_OK || st == TL_EBUSY);

    /* One snapshot, released: the cached memview it leaves pins the memrun. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    bool trigger = tl_memview_sealed_len(mv) == 1 &&
                   tl_memrun_run_len(tl_memview_sealed_get(mv, 0)) == N;
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(trigger, "trigger not reached: the batch is not one sealed memrun");

    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    double after = (double)(f157_live - base) / N;   /* no snapshot since the flush */
    char msg[200];
    snprintf(msg, sizeof(msg),
             "F-161: %.1f bytes per record after the flush (want <= 17): the cached memview "
             "pins the flushed memrun", after);
    TEST_ASSERT_MSG(after <= 17.0, msg);

    /* The other pop: a memrun that a newer delete empties is discarded, not
     * published. The flush's own snapshot is the cached memview here. */
    size_t flushed = f157_live;
    tl_record_t* r2 = (tl_record_t*)malloc(N * sizeof(*r2));
    TEST_ASSERT_NOT_NULL(r2);
    for (size_t i = 0; i < N; i++) {
        r2[i].ts = (tl_ts_t)(N + i);
        r2[i].handle = i + 1;
    }
    st = tl_append_batch(tl, r2, N, 0);
    free(r2);
    TEST_ASSERT(st == TL_OK || st == TL_EBUSY);
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, N, 2 * N));   /* stays active */
    tl_stats_t s0;
    memset(&s0, 0, sizeof(s0));
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &s0));
    tl_snapshot_release(snap);
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));   /* flushes the memrun, seals nothing */
    double discarded = (double)(f157_live - flushed) / N;
    tl_stats_t s1 = func_stats(tl);   /* after the measurement: it would drop the cache */
    TEST_ASSERT_MSG(s0.memtable_sealed_runs == 1 && s1.memtable_sealed_runs == 0 &&
                    s1.segments_l0 == s0.segments_l0 && s1.records_estimate == N,
                    "trigger not reached: the second memrun was not discarded");
    snprintf(msg, sizeof(msg),
             "F-161: %.1f bytes per record after a discarded memrun (want <= 1): the cached "
             "memview pins it", discarded);
    TEST_ASSERT_MSG(discarded <= 1.0, msg);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* F-043 (CP6A-C-5): both deletes drop the cached memview first. Kept, it would
 * share the pending deletes, so a delete that rewrites them, inside the set or
 * over its start, would copy all of them instead of splicing in place:
 * 32 bytes per pending delete. */
TEST_DECLARE(f043_deletes_drop_the_cached_memview) {
    tl_timelog_t* tl = f043_open(TL_DEFAULT_MEMTABLE_MAX_BYTES, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t i = 0; i < 1000; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 4 * i, 4 * i + 1));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));   /* caches a memview */
    tl_snapshot_release(snap);
    size_t before = f157_live;
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 2002, 2003));   /* between two pending */
    long long inside = (long long)f157_live - (long long)before;

    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_snapshot_release(snap);
    before = f157_live;
    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 2000));        /* over the first 500 */
    long long over = (long long)f157_live - (long long)before;
    tl_stats_t s = func_stats(tl);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);

    TEST_ASSERT_MSG(s.tombstone_count == 502, "trigger not reached: the deletes did not land as planned");
    char msg[200];
    snprintf(msg, sizeof(msg),
             "F-043: tl_delete_range inside the pending deletes allocated %lld bytes after a released "
             "snapshot (want none): the cached memview kept them shared", inside);
    TEST_ASSERT_MSG(inside <= 0, msg);
    snprintf(msg, sizeof(msg),
             "F-043: tl_delete_before over the pending deletes allocated %lld bytes after a released "
             "snapshot (want none): the cached memview kept them shared", over);
    TEST_ASSERT_MSG(over <= 0, msg);
}

/* M09a, M09b (CP6A-C-2): every write and both pops drop the cached memview
 * first, so only the epoch keeps a capture that a flush's pop or a delete
 * overtook, between the capture and the cache install, out of the cache. An
 * allocator hook runs tl_maint_step (a flush: build, publish, pop) or a delete
 * inside the off-lock sort of the OOO head, which is exactly there. Cached
 * anyway, the memview would count the flushed memrun twice, in its L0 segment
 * and as the memrun it still holds, or bring the deleted records back. */
static tl_timelog_t* g_m09_tl;
static int g_m09_armed;       /* 1: the next allocation of g_m09_size runs the action */
static size_t g_m09_size;
static bool g_m09_delete;
static tl_status_t g_m09_st;

static void* m09_malloc(void* ctx, size_t n) {
    (void)ctx;
    if (g_m09_armed && n == g_m09_size) {
        g_m09_armed = 0;
        /* A call from the allocator is refused since F-337: this test's
         * injected race lifts the mark for its one call. */
        unsigned in_callback = tl__cb_user;
        tl__cb_user = 0;
        g_m09_st = g_m09_delete ? tl_delete_range(g_m09_tl, 1000, 1100) : tl_maint_step(g_m09_tl);
        tl__cb_user = in_callback;
    }
    return malloc(n);
}
static void* m09_calloc(void* ctx, size_t k, size_t n) { (void)ctx; return calloc(k, n); }
static void* m09_realloc(void* ctx, void* p, size_t n) { (void)ctx; return realloc(p, n); }
static void m09_free(void* ctx, void* p) { (void)ctx; free(p); }

TEST_DECLARE(f161_capture_overtaken_by_a_pop_or_delete_is_not_cached) {
    enum { HEAD = 37 };
    for (int mode = 0; mode < 2; mode++) {
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.allocator.malloc_fn = m09_malloc;
        cfg.allocator.calloc_fn = m09_calloc;
        cfg.allocator.realloc_fn = m09_realloc;
        cfg.allocator.free_fn = m09_free;
        g_m09_delete = mode == 1;
        g_m09_armed = 0;
        g_m09_st = TL_EINTERNAL;
        TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &g_m09_tl));

        /* One sealed memrun (24 B per active record), one in-order record and
         * an unsorted OOO head, whose sort allocates HEAD x 24 bytes. */
        const size_t per_seal = (cfg.memtable_max_bytes + 23) / 24;
        for (size_t i = 0; i < per_seal; i++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(g_m09_tl, (tl_ts_t)(1000 + i), i + 1));
        }
        TEST_ASSERT_STATUS(TL_OK, tl_append(g_m09_tl, 10000000, 1));
        for (int i = 0; i < HEAD; i++) {
            TEST_ASSERT_STATUS(TL_OK, tl_append(g_m09_tl, (tl_ts_t)(HEAD - i), 2));
        }
        uint64_t want = per_seal + 1 + HEAD - (g_m09_delete ? 100 : 0);

        g_m09_size = HEAD * (sizeof(tl_record_t) + sizeof(tl_seq_t));
        g_m09_armed = 1;
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(g_m09_tl, &snap));   /* the hook fires here */
        tl_snapshot_release(snap);
        bool fired = g_m09_armed == 0;

        uint64_t got = 0;
        tl_iter_t* it = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(g_m09_tl, &snap));   /* the cache, if installed */
        TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));
        tl_record_t rec;
        while (tl_iter_next(it, &rec) == TL_OK) {
            got++;
        }
        tl_iter_destroy(it);
        tl_snapshot_release(snap);
        tl_close(g_m09_tl);

        TEST_ASSERT_MSG(fired && g_m09_st == TL_OK,
                        "trigger not reached: no flush or delete ran inside the head sort");
        char msg[200];
        snprintf(msg, sizeof(msg),
                 "M09%c: %llu records after a %s overtook the capture, want %llu: the stale memview "
                 "was cached", g_m09_delete ? 'b' : 'a', (unsigned long long)got,
                 g_m09_delete ? "delete" : "flush", (unsigned long long)want);
        TEST_ASSERT_MSG(got == want, msg);
    }
}

#ifdef TL_TEST_HOOKS
extern tl_atomic_u32 tl_test_flush_fail_status;   /* tl_timelog.c */
#endif

/* F-108 part a: the seal handed the run to its memrun with the capacity that
 * doubling left, 65,536 slots for 43,691 records of a 1 MiB memtable: 24 bytes
 * per sealed record. 22 memtables of single appends end on a seal, so nothing
 * is active and the bytes are the sealed runs' alone. */
TEST_DECLARE(f108_seal_fits_the_run) {
    const size_t per_seal = (TL_DEFAULT_MEMTABLE_MAX_BYTES + 23) / 24;   /* 24 B per active record */
    const size_t n = 22 * per_seal;
    tl_timelog_t* tl = f043_open(TL_DEFAULT_MEMTABLE_MAX_BYTES, 64);
    TEST_ASSERT_NOT_NULL(tl);
    size_t base = f157_live;
    for (size_t i = 0; i < n; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
    }
    double per = (double)(f157_live - base) / (double)n;

    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.memtable_sealed_runs == 22 && s.memtable_active_records == 0,
                    "trigger not reached: the appends did not end on the 22nd seal");
    char msg[200];
    snprintf(msg, sizeof(msg),
             "F-108: %.2f bytes per record in 22 sealed memruns (want <= 17): the seal keeps "
             "the run's doubled capacity", per);
    TEST_ASSERT_MSG(per <= 17.0, msg);

#ifdef TL_TEST_HOOKS
    /* The tl_flush seal (CP6A-C-5): a snapshot taken and released before it
     * leaves a cached memview that shares the run, and tl_flush drops it
     * before it seals, so the seal fits the run too. The flush then fails
     * (the test hook), which keeps the memrun in the queue to look at. */
    for (size_t i = n; i < n + per_seal / 2; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (tl_ts_t)i, i + 1));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_snapshot_release(snap);
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, (uint32_t)TL_ENOMEM);
    tl_status_t st = tl_flush(tl);
    tl_atomic_store_relaxed_u32(&tl_test_flush_fail_status, 0);
    const tl_memtable_t* mt = &tl->memtable;
    TEST_ASSERT_MSG(st == TL_ENOMEM && mt->sealed_len == 23,
                    "trigger not reached: tl_flush did not seal and stop at the failing flush");
    const tl_memrun_t* mr = tl_memtable_sealed_at(mt, 22);
    snprintf(msg, sizeof(msg),
             "F-108: the tl_flush seal after a released snapshot kept %zu slots for %zu records: "
             "the cached memview shared the run", mr->run_owner->cap, mr->run_len);
    TEST_ASSERT_MSG(mr->run_len == per_seal / 2 && mr->run_owner->cap == mr->run_len, msg);
#endif
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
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
 * them and in the gaps, tombstones over L1, a record at TL_TS_MAX - 1, the
 * largest stamp (D5), in the top window. */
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
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 99));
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

/* The steps of tl_max_ts and tl_prev_ts: a TL_TEST_HOOKS counter of
 * tl_timelog.c that the F-106 tests and the F-089 visit test read. It counts while f089_visits_start's
 * switch is on. */
extern tl_atomic_u64 tl_test_nav_steps;

/* L1 segments that tl_manifest_l1_get handed out between start and stop (the
 * TL_TEST_HOOKS counter of tl_manifest.h; binary searches count nothing). */
static void f089_visits_start(void) {
    tl_atomic_store_relaxed_u64(&tl_test_l1_visits, 0);
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 1);
}

static uint64_t f089_visits_stop(void) {
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 0);
    return tl_atomic_load_relaxed_u64(&tl_test_l1_visits);
}

/* A manual log of n L1 segments of one record each: window 1, records at
 * 0 .. n-1 with handle ts + 1. On the F-157 allocator when counted. */
static tl_timelog_t* f089_l1_log(size_t n, bool counted) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1;
    cfg.memtable_max_bytes = (size_t)64 << 20;
    if (counted) {
        cfg.allocator.malloc_fn = f157_malloc;
        cfg.allocator.calloc_fn = f157_calloc;
        cfg.allocator.realloc_fn = f157_realloc;
        cfg.allocator.free_fn = f157_free;
    }
    tl_timelog_t* tl = NULL;
    tl_record_t* r = (tl_record_t*)malloc(n * sizeof(*r));
    if (r == NULL || tl_open(&cfg, &tl) != TL_OK) {
        free(r);
        return NULL;
    }
    for (size_t i = 0; i < n; i++) {
        r[i].ts = (tl_ts_t)i;
        r[i].handle = (tl_handle_t)i + 1;
    }
    tl_status_t st = tl_append_batch(tl, r, n, 0);
    free(r);
    if ((st == TL_OK || st == TL_EBUSY) && tl_flush(tl) == TL_OK && tl_compact(tl) == TL_OK) {
        while ((st = tl_maint_step(tl)) == TL_OK) {
        }
        if (st == TL_EOF && func_stats(tl).segments_l1 == n) {
            return tl;
        }
    }
    tl_close(tl);
    return NULL;
}

/* The reads of the F-089 tests, on a snapshot of an f089_l1_log of n segments
 * with [100, 110) deleted: open-ended and bounded iterators (their first
 * records; one reads past the delete), min_ts, next_ts, counts, stats, point
 * and equal lookups. */
enum { F089_OPS = 11 };
static const char* const f089_op_name[F089_OPS] = {
    "tl_iter_since(TL_TS_MIN) and its first record", "tl_min_ts", "tl_next_ts(n / 2)",
    "tl_iter_since(95) and its first 6 records (past the delete)", "tl_iter_range(10, n - 10) and its first record",
    "tl_snapshot_count_range(TL_TS_MIN, +inf)", "tl_snapshot_count_range(10, n - 10)", "tl_stats",
    "tl_iter_point(n / 2)", "tl_iter_equal(n / 2)", "tl_snapshot_count_range(n / 2, n / 2 + 1)"};

static bool f089_op(int op, const tl_snapshot_t* snap, tl_ts_t n) {
    tl_iter_t* it = NULL;
    tl_record_t rec;
    tl_ts_t ts = 0;
    uint64_t c = 0;
    tl_stats_t s;
    bool ok = false;
    switch (op) {
    case 0: ok = tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK && tl_iter_next(it, &rec) == TL_OK && rec.ts == 0; break;
    case 1: ok = tl_min_ts(snap, &ts) == TL_OK && ts == 0; break;
    case 2: ok = tl_next_ts(snap, n / 2, &ts) == TL_OK && ts == n / 2 + 1; break;
    case 3:
        ok = tl_iter_since(snap, 95, &it) == TL_OK;
        for (int i = 0; ok && i < 6; i++) {
            ok = tl_iter_next(it, &rec) == TL_OK && rec.ts == (i < 5 ? 95 + i : 110);
        }
        break;
    case 4: ok = tl_iter_range(snap, 10, n - 10, &it) == TL_OK && tl_iter_next(it, &rec) == TL_OK && rec.ts == 10; break;
    case 5: ok = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c) == TL_OK && c == (uint64_t)n - 10; break;
    case 6: ok = tl_snapshot_count_range(snap, 10, n - 10, 0, &c) == TL_OK && c == (uint64_t)n - 30; break;
    case 7: ok = tl_stats(snap, &s) == TL_OK && s.records_estimate == (uint64_t)n - 10 && s.min_ts == 0 &&
                 s.max_ts == n - 1; break;
    case 8: ok = tl_iter_point(snap, n / 2, &it) == TL_OK && tl_iter_next(it, &rec) == TL_OK && rec.ts == n / 2; break;
    case 9: ok = tl_iter_equal(snap, n / 2, &it) == TL_OK && tl_iter_next(it, &rec) == TL_OK && rec.ts == n / 2; break;
    case 10: ok = tl_snapshot_count_range(snap, n / 2, n / 2 + 1, 0, &c) == TL_OK && c == 1; break;
    default: break;
    }
    tl_iter_destroy(it);
    return ok;
}

/* The counts of the F-089 test under a wide pending delete, newer than every
 * L1 segment: shape 0 adds [n / 2, TL_TS_MAX) to [100, 110) (cp7-a-2); shape 1,
 * on a fresh log, deletes [10, n - 10) only (cp7-c-1). */
enum { F089_WIDE_OPS = 3 };
static const char* const f089_wide_op_name[F089_WIDE_OPS] = {
    "tl_snapshot_count_range(TL_TS_MIN, +inf)", "tl_snapshot_count_range(10, n - 10)", "tl_stats"};
static const char* const f089_wide_name[2] = {"[100, 110) and [n / 2, TL_TS_MAX)", "[10, n - 10)"};

static bool f089_wide_op(int op, int shape, const tl_snapshot_t* snap, tl_ts_t n) {
    uint64_t all = (shape == 0) ? (uint64_t)(n / 2 - 10) : 20;
    uint64_t c = 0;
    tl_stats_t s;
    switch (op) {
    case 0: return tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c) == TL_OK && c == all;
    case 1: return tl_snapshot_count_range(snap, 10, n - 10, 0, &c) == TL_OK && c == (shape == 0 ? all - 10 : 0);
    case 2: return tl_stats(snap, &s) == TL_OK && s.records_estimate == all;
    default: return false;
    }
}

/* F-089: an open-ended read, min_ts, next_ts, a count and stats walked every L1
 * segment they could reach: an iterator opened a merge source for each, a count
 * counted each and stats summed each. Each read now visits as many segments at
 * 8,000 as at 500: the L1 source opens only the segments it reads, a count takes
 * the segments inside its range from the manifest's prefix sums and deducts a
 * pending delete from the segments under it. A wide delete newer than every L1
 * segment takes the segments under it from the prefix sums too: a count stepped
 * over each, 251 at 500 and 4,001 at 8,000 under [n / 2, TL_TS_MAX) (cp7-a-2).
 * prev_ts across [10, n - 10) makes at most 4 L1 visits a count (cp7-c-1). */
TEST_DECLARE(f089_reads_visit_as_many_l1_segments_at_500_as_at_8000) {
    static const size_t sizes[2] = {500, 8000};
    tl_timelog_t* tl[2] = {NULL, NULL};
    tl_snapshot_t* snap[2] = {NULL, NULL};
    for (int k = 0; k < 2; k++) {
        tl[k] = f089_l1_log(sizes[k], false);
        TEST_ASSERT_MSG(tl[k] != NULL, "trigger not reached: no log of one L1 segment per record");
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl[k], 100, 110));   /* pending, no record in the memtable */
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl[k], &snap[k]));
    }
    tl_stats_t s = func_stats(tl[1]);
    TEST_ASSERT_MSG(s.segments_l1 == 8000 && s.tombstone_count == 1 &&
                    s.memtable_active_records + s.memtable_ooo_records == 0,
                    "trigger not reached: a pending delete over 8,000 L1 segments and an empty memtable");

    char msg[240];
    for (int op = 0; op < F089_OPS; op++) {
        uint64_t v[2];
        for (int k = 0; k < 2; k++) {
            f089_visits_start();
            bool ok = f089_op(op, snap[k], (tl_ts_t)sizes[k]);
            v[k] = f089_visits_stop();
            snprintf(msg, sizeof(msg), "%s gave a wrong result at %zu L1 segments", f089_op_name[op], sizes[k]);
            TEST_ASSERT_MSG(ok, msg);
        }
        snprintf(msg, sizeof(msg), "F-089: %s visited %llu L1 segments at 500 and %llu at 8,000",
                 f089_op_name[op], (unsigned long long)v[0], (unsigned long long)v[1]);
        TEST_ASSERT_MSG(v[0] == v[1], msg);
    }
    for (int shape = 0; shape < 2; shape++) {
        for (int k = 0; k < 2; k++) {
            tl_snapshot_release(snap[k]);
            if (shape == 1) {
                tl_close(tl[k]);
                tl[k] = f089_l1_log(sizes[k], false);
                TEST_ASSERT_MSG(tl[k] != NULL, "trigger not reached: no log of one L1 segment per record");
            }
            TEST_ASSERT_STATUS(TL_OK, shape == 0 ? tl_delete_range(tl[k], (tl_ts_t)sizes[k] / 2, TL_TS_MAX)
                                                 : tl_delete_range(tl[k], 10, (tl_ts_t)sizes[k] - 10));
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl[k], &snap[k]));
        }
        for (int op = 0; op < F089_WIDE_OPS; op++) {
            uint64_t v[2];
            for (int k = 0; k < 2; k++) {
                f089_visits_start();
                bool ok = f089_wide_op(op, shape, snap[k], (tl_ts_t)sizes[k]);
                v[k] = f089_visits_stop();
                snprintf(msg, sizeof(msg), "%s under %s gave a wrong result at %zu L1 segments",
                         f089_wide_op_name[op], f089_wide_name[shape], sizes[k]);
                TEST_ASSERT_MSG(ok, msg);
            }
            snprintf(msg, sizeof(msg), "F-089: %s under %s visited %llu L1 segments at 500 and %llu at 8,000",
                     f089_wide_op_name[op], f089_wide_name[shape], (unsigned long long)v[0],
                     (unsigned long long)v[1]);
            TEST_ASSERT_MSG(v[0] == v[1], msg);
        }
    }
    /* prev_ts(n - 10) crosses [10, n - 10): a count visits its two edge segments
     * and two per delete, and the search reads the first and last for its bounds. */
    for (int k = 0; k < 2; k++) {
        tl_ts_t ts = 0;
        tl_atomic_store_relaxed_u64(&tl_test_nav_steps, 0);
        f089_visits_start();
        tl_status_t st = tl_prev_ts(snap[k], (tl_ts_t)sizes[k] - 10, &ts);
        uint64_t v = f089_visits_stop();
        uint64_t steps = tl_atomic_load_relaxed_u64(&tl_test_nav_steps);
        snprintf(msg, sizeof(msg), "F-089: tl_prev_ts(n - 10) under [10, n - 10) gave %lld after %llu counts and %llu "
                 "L1 visits at %zu L1 segments, want 9 and at most 4 visits a count", (long long)ts,
                 (unsigned long long)steps, (unsigned long long)v, sizes[k]);
        TEST_ASSERT_MSG(st == TL_OK && ts == 9 && steps > 0 && v <= 4 * steps + 2, msg);
    }
    for (int k = 0; k < 2; k++) {
        tl_snapshot_release(snap[k]);
        tl_close(tl[k]);
    }
}

/* F-089 (cp7-c-2): a count over L1 finds the first segment each pending delete
 * reaches by binary search. A compaction of another window after the deletes,
 * before any flush, stamps its output with a seq at least theirs, so a count
 * steps over the segments each delete covers; that step too starts at the
 * delete. A walk from the first inner segment kept every result and visited
 * about n segments per delete. Visits are equal at 500 and 8,000. */
TEST_DECLARE(f089_counts_after_a_later_compaction_visit_as_many_l1_segments_at_500_as_at_8000) {
    static const size_t sizes[2] = {500, 8000};
    char msg[240];
    uint64_t v[2][3];
    for (int k = 0; k < 2; k++) {
        tl_ts_t n = (tl_ts_t)sizes[k];
        tl_timelog_t* tl = f089_l1_log(sizes[k], false);
        TEST_ASSERT_MSG(tl != NULL, "trigger not reached: no log of one L1 segment per record");
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 2 * n, 1));            /* a far window, in L0 */
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 100, 110));       /* pending in the memtable */
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, n - 20, n - 19));
        TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));                      /* rewrites the far window only */
        tl_status_t st;
        while ((st = tl_maint_step(tl)) == TL_OK) {}
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_intervals_imm_t tombs = tl_memview_tombs_imm(tl_snapshot_memview(snap));
        bool gate_off = tombs.len == 2;
        for (size_t i = 0; i < tombs.len; i++) {
            gate_off = gate_off && tombs.data[i].max_seq <= tl_snapshot_manifest(snap)->l1_max_applied_seq;
        }
        tl_stats_t s = func_stats(tl);
        TEST_ASSERT_MSG(gate_off && s.segments_l1 == sizes[k] + 1 && s.segments_l0 == 0 &&
                        s.memtable_active_records + s.memtable_ooo_records == 0,
                        "trigger not reached: two pending deletes no newer than the newest L1 segment");
        for (int op = 0; op < 3; op++) {
            uint64_t c = 0;
            f089_visits_start();
            bool ok = (op == 0) ? tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c) == TL_OK && c == (uint64_t)n - 10
                    : (op == 1) ? tl_snapshot_count_range(snap, 10, n - 10, 0, &c) == TL_OK && c == (uint64_t)n - 31
                    : tl_stats(snap, &s) == TL_OK && s.records_estimate == (uint64_t)n - 10;
            v[k][op] = f089_visits_stop();
            snprintf(msg, sizeof(msg), "%s gave a wrong result at %zu L1 segments", f089_wide_op_name[op], sizes[k]);
            TEST_ASSERT_MSG(ok, msg);
        }
        tl_snapshot_release(snap);
        tl_close(tl);
    }
    for (int op = 0; op < 3; op++) {
        snprintf(msg, sizeof(msg), "F-089: %s after a later compaction visited %llu L1 segments at 500 and %llu at 8,000",
                 f089_wide_op_name[op], (unsigned long long)v[0][op], (unsigned long long)v[1][op]);
        TEST_ASSERT_MSG(v[0][op] == v[1][op], msg);
    }
}

/* F-089: an open-ended read opened one merge source per L1 segment it could
 * reach, 112 B each and a heap entry, before it read one record: about 1.7 MB
 * at 8,000 segments for tl_iter_since(TL_TS_MIN), tl_min_ts and tl_next_ts
 * (4.5 MB at 20,000). L1 is one source now: the bytes do not grow with it. */
TEST_DECLARE(f089_open_ended_reads_allocate_as_much_at_500_as_at_8000_l1_segments) {
    static const size_t sizes[2] = {500, 8000};
    size_t peak[2][3];
    for (int k = 0; k < 2; k++) {
        f157_live = 0;
        tl_timelog_t* tl = f089_l1_log(sizes[k], true);
        TEST_ASSERT_MSG(tl != NULL, "trigger not reached: no log of one L1 segment per record");
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_ts_t n = (tl_ts_t)sizes[k];
        for (int op = 0; op < 3; op++) {
            size_t base = f157_live;
            f157_peak = base;
            TEST_ASSERT(f089_op(op, snap, n));
            peak[k][op] = f157_peak - base;
        }
        tl_snapshot_release(snap);
        tl_close(tl);
        TEST_ASSERT_EQ_SIZE(0, f157_live);
    }
    char msg[240];
    for (int op = 0; op < 3; op++) {
        snprintf(msg, sizeof(msg), "F-089: %s allocated %zu B at 500 L1 segments and %zu B at 8,000",
                 f089_op_name[op], peak[0][op], peak[1][op]);
        TEST_ASSERT_MSG(peak[0][op] == peak[1][op] && peak[1][op] < 65536, msg);
    }
}

/* F-089: reads over L1 with deletes pending and no record in the memtable, so
 * the filter skips each deleted run with a seek: one through the L1 source
 * lands past its segment, on a segment edge, inside a segment or past the last.
 * Iteration and counts of every range agree with a model. */
TEST_DECLARE(f089_l1_reads_with_pending_deletes_match_a_model) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 10;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    enum { W = 12 };                        /* window w holds 10w + {2, 5, 7} */
    tl_ts_t live[3 * W];
    size_t n = 0;
    for (tl_ts_t w = 0; w < W; w++) {
        for (int k = 0; k < 3; k++) {
            tl_ts_t ts = 10 * w + (k == 0 ? 2 : k == 1 ? 5 : 7);
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
            live[n++] = ts;
        }
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    TEST_ASSERT_STATUS(TL_EOF, st);
    static const tl_ts_t del[5][2] = {{24, 47}, {60, 70}, {85, 86}, {92, 95}, {107, 200}};
    for (int d = 0; d < 5; d++) {
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, del[d][0], del[d][1]));
        size_t w = 0;
        for (size_t i = 0; i < n; i++) {
            if (live[i] < del[d][0] || live[i] >= del[d][1]) {
                live[w++] = live[i];
            }
        }
        n = w;
    }
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.segments_l1 == W && s.tombstone_count == 5 &&
                    s.memtable_active_records + s.memtable_ooo_records == 0,
                    "trigger not reached: deletes pending over L1 and an empty memtable");

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    char msg[160];
    for (tl_ts_t a = -1; a <= 10 * W + 1; a++) {
        for (tl_ts_t b = a; b <= 10 * W + 2; b++) {
            bool unb = (b == 10 * W + 2);       /* the last column is [a, +inf) */
            tl_iter_t* it = NULL;
            TEST_ASSERT_STATUS(TL_OK, unb ? tl_iter_since(snap, a, &it) : tl_iter_range(snap, a, b, &it));
            size_t i = 0;
            while (i < n && live[i] < a) {
                i++;
            }
            size_t want = 0;
            tl_record_t rec;
            while ((st = tl_iter_next(it, &rec)) == TL_OK) {
                snprintf(msg, sizeof(msg), "[%lld, %lld%s): got %lld, want %lld", (long long)a, (long long)b,
                         unb ? " +inf" : "", (long long)rec.ts, (long long)(i < n ? live[i] : -1));
                TEST_ASSERT_MSG(i < n && (unb || live[i] < b) && rec.ts == live[i] &&
                                rec.handle == (tl_handle_t)rec.ts + 1, msg);
                i++;
                want++;
            }
            TEST_ASSERT_STATUS(TL_EOF, st);
            tl_iter_destroy(it);
            snprintf(msg, sizeof(msg), "[%lld, %lld%s): iteration stopped early", (long long)a, (long long)b,
                     unb ? " +inf" : "");
            TEST_ASSERT_MSG(i == n || (!unb && live[i] >= b), msg);
            uint64_t c = 0;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, a, unb ? 0 : b, unb, &c));
            TEST_ASSERT_EQ_U64(want, c);
        }
    }
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* F-089 (cp7-a-6): the L1 source takes the watermark of each segment it reads.
 * Window 0 is rewritten after a pending delete over windows 5 to 7, so its
 * segment is newer than the delete and the others older. A source that kept
 * window 0's watermark for all of L1 brought the 3,000 deleted records back;
 * only the oracle saw it. */
TEST_DECLARE(f089_l1_source_takes_each_segments_watermark) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    uint64_t want_rows = 0, want_sum = 0;
    for (tl_ts_t ts = 0; ts < 10000; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
        if (ts < 5000 || ts >= 8000) {
            want_rows++;
            want_sum += (uint64_t)ts + 1;
        }
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    for (tl_ts_t ts = 500; ts < 510; ts++) {                       /* late records for window 0 */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 100000));
        want_rows++;
        want_sum += (uint64_t)ts + 100000;
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 5000, 8000));   /* pending in the memtable */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));                     /* rewrites window 0 only */
    while ((st = tl_maint_step(tl)) == TL_OK) {}

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* m = tl_snapshot_manifest(snap);
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.segments_l1 == 10 && s.segments_l0 == 0 && s.tombstone_count == 1 &&
                    s.memtable_active_records + s.memtable_ooo_records == 0 &&
                    tl_segment_applied_seq(tl_manifest_l1_get(m, 0)) >
                        tl_segment_applied_seq(tl_manifest_l1_get(m, 9)),
                    "trigger not reached: window 0 newer than the other windows, a delete pending over them");

    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 0, 10000, &it));
    uint64_t rows = 0, sum = 0, under = 0;
    tl_record_t rec;
    while ((st = tl_iter_next(it, &rec)) == TL_OK) {
        rows++;
        sum += rec.handle;
        under += (rec.ts >= 5000 && rec.ts < 8000);
    }
    TEST_ASSERT_STATUS(TL_EOF, st);
    tl_iter_destroy(it);
    uint64_t c = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, 0, 10000, 0, &c));
    char msg[200];
    snprintf(msg, sizeof(msg), "F-089: %llu rows, %llu of them deleted; want %llu rows, none deleted, count %llu",
             (unsigned long long)rows, (unsigned long long)under, (unsigned long long)want_rows,
             (unsigned long long)c);
    TEST_ASSERT_MSG(rows == want_rows && under == 0 && sum == want_sum && c == want_rows, msg);
    tl_snapshot_release(snap);
    tl_close(tl);
}

/* Rows of [0, 45000) and the records the filter dropped reading them
 * (tl_filter.h's TL_TEST_HOOKS counter). The rows must be 0 to below_40000 - 1
 * and then 40,000 on, in order, each with its handle, then TL_EOF; a read with
 * any other row, or without TL_EOF, gives 0 (F-343). */
static uint64_t f233_read(tl_timelog_t* tl, uint64_t below_40000, uint64_t* drops) {
    tl_snapshot_t* snap = NULL;
    tl_iter_t* it = NULL;
    uint64_t rows = 0;
    bool exact = true;
    tl_status_t st = TL_EINVAL;
    tl_record_t rec;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return 0;
    }
    tl_atomic_store_relaxed_u64(&tl_test_filter_drops, 0);
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 1);
    if (tl_iter_range(snap, 0, 45000, &it) == TL_OK) {
        while ((st = tl_iter_next(it, &rec)) == TL_OK) {
            tl_ts_t want = (rows < below_40000) ? (tl_ts_t)rows : (tl_ts_t)(rows - below_40000) + 40000;
            exact = exact && rec.ts == want && rec.handle == (tl_handle_t)want + 1;
            rows++;
        }
    }
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 0);
    *drops = tl_atomic_load_relaxed_u64(&tl_test_filter_drops);
    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    return (exact && st == TL_EOF) ? rows : 0;
}

/* F-233: a bounded read seeks past a pending delete only when the delete is
 * newer than every source. With L1 one source, its bound was the newest L1
 * segment: one compaction of any window after the delete made the read drop
 * every deleted record one by one, 30,000 here where it dropped 1. The read
 * now looks only at the L1 segments under the delete. */
TEST_DECLARE(f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 50000; ts++) {                      /* 50 windows */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    for (tl_ts_t ts = 500000; ts < 500010; ts++) {                /* a far window in L0 */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, 7));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 10000, 40000));  /* pending in the memtable */

    uint64_t drops[3];
    uint64_t rows[3];
    rows[0] = f233_read(tl, 10000, &drops[0]);
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));                     /* rewrites the far window only */
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    const tl_manifest_t* m = tl_snapshot_manifest(snap);
    tl_stats_t s = func_stats(tl);
    bool newer = s.segments_l1 == 51 && m->l1_max_applied_seq > tl_segment_applied_seq(tl_manifest_l1_get(m, 10));
    tl_snapshot_release(snap);
    TEST_ASSERT_MSG(newer && s.segments_l0 == 0 && s.tombstone_count == 1 &&
                    s.memtable_active_records + s.memtable_ooo_records == 0,
                    "trigger not reached: the far window's L1 segment newer than a delete pending over others");
    rows[1] = f233_read(tl, 10000, &drops[1]);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                       /* the delete moves to L0, still pending */
    rows[2] = f233_read(tl, 10000, &drops[2]);

    char msg[200];
    for (int k = 0; k < 3; k++) {
        snprintf(msg, sizeof(msg), "F-233: read %d gave %llu of the 15,000 rows", k, (unsigned long long)rows[k]);
        TEST_ASSERT_MSG(rows[k] == 15000, msg);
    }
    snprintf(msg, sizeof(msg), "F-233: a read across the delete dropped %llu records before the far window's "
             "compaction, %llu after it and %llu with the delete in L0; a skip drops 1", (unsigned long long)drops[0],
             (unsigned long long)drops[1], (unsigned long long)drops[2]);
    TEST_ASSERT_MSG(drops[0] == drops[1] && drops[0] == drops[2] && drops[0] <= 1, msg);
    tl_close(tl);
}

/* F-352: a skip asked the L1 source for a stop after the source had run out.
 * A read of [0, 45000) takes the one L1 segment's 10 rows first. The 500
 * deleted rows that follow sit in an older L0 segment, and the read dropped
 * them one by one: the finished L1 segment, stamped after the delete, stopped
 * every skip at the row it was asked about. One drop and one seek now, as
 * with no L1 segment at all. */
TEST_DECLARE(f352_a_finished_l1_source_does_not_stop_a_skip) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;
    cfg.max_compaction_inputs = 1;                                 /* a step takes the oldest L0 segment alone */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 10; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                       /* L0: window 0 */
    for (tl_ts_t ts = 40000; ts < 41000; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                       /* L0: window 40 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 40500, 100000));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                       /* L0: the delete */
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));                  /* window 0 goes to L1, stamped after the delete */
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.segments_l1 == 1 && s.segments_l0 == 2 && s.tombstone_count == 1,
                    "trigger not reached: one L1 segment behind a delete pending over an L0 segment");
    uint64_t drops = 0;
    uint64_t rows = f233_read(tl, 10, &drops);
    tl_close(tl);
    char msg[200];
    snprintf(msg, sizeof(msg), "F-352: the read gave %llu of the 510 rows and dropped %llu deleted records one by "
             "one, want 1", (unsigned long long)rows, (unsigned long long)drops);
    TEST_ASSERT_MSG(rows == 510 && drops == 1, msg);
}

/* F-352: the same stop with the read inside the L1 segment. One window holds
 * its rows 0 to 9 and 100,005, so its source is not done when the 500 deleted
 * rows of [40500, 100000) come, and the stop at the segment's first record,
 * behind the read, dropped them one by one. Its first record in the skip is
 * none: one drop and one seek, to the skip's end. The older L0 segment's live
 * row 100,001 lies between that end and the segment's next record, so a stop
 * whose search ran past the skip seeked over it. */
TEST_DECLARE(f352_an_l1_segment_the_read_is_inside_does_not_stop_a_skip) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000000;                                     /* one window for every row */
    cfg.max_compaction_inputs = 1;
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    for (tl_ts_t ts = 0; ts < 10; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100005, 100006));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    for (tl_ts_t ts = 40000; ts < 41000; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100001, 100002));     /* live: past the delete, before 100,005 */
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 40500, 100000));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));                  /* the first L0 segment goes to L1 alone */
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.segments_l1 == 1 && s.segments_l0 == 2 && s.tombstone_count == 1,
                    "trigger not reached: one L1 segment around a delete pending over an L0 segment");

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_atomic_store_relaxed_u64(&tl_test_filter_drops, 0);
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 1);
    tl_iter_t* it = NULL;
    uint64_t rows = 0;
    bool exact = true;
    tl_status_t st = tl_iter_range(snap, 0, 200000, &it);
    tl_record_t rec;
    while (st == TL_OK && (st = tl_iter_next(it, &rec)) == TL_OK) {
        tl_ts_t want = (rows < 10) ? (tl_ts_t)rows : (rows < 510) ? (tl_ts_t)rows - 10 + 40000
                     : (rows == 510) ? 100001 : 100005;
        exact = exact && rec.ts == want && rec.handle == (tl_handle_t)want + 1;
        rows++;
    }
    tl_atomic_store_relaxed_u32(&tl_test_l1_visits_on, 0);
    uint64_t drops = tl_atomic_load_relaxed_u64(&tl_test_filter_drops);
    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
    char msg[200];
    snprintf(msg, sizeof(msg), "F-352: the read gave %llu rows%s, end %d, and dropped %llu deleted records one by "
             "one; want 512 rows in order, TL_EOF and 1", (unsigned long long)rows, exact ? "" : " not as written",
             (int)st, (unsigned long long)drops);
    TEST_ASSERT_MSG(exact && st == TL_EOF && rows == 512 && drops == 1, msg);
}

/* F-049: a point lookup copied every match into one doubling array before it
 * returned its first record: about 3 MB for 100,000 records at one timestamp
 * (24 MiB for a million). It holds at most TL_POINT_EAGER_MAX of them, then
 * streams through the range iterator. */
TEST_DECLARE(f049_point_lookup_streams_many_duplicates) {
    enum { N = 100000, M = 10 };
    tl_timelog_t* tl = f043_open((size_t)16 << 20, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (size_t i = 0; i < N; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 7, (tl_handle_t)i + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 6, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 8, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    TEST_ASSERT_STATUS(TL_EOF, st);
    for (size_t i = 0; i < M; i++) {           /* and some in the memtable */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 7, (tl_handle_t)(N + i) + 1));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    TEST_ASSERT_MSG(func_stats(tl).segments_l1 == 1, "trigger not reached: the duplicates are not in L1");

    size_t base = f157_live;
    f157_peak = base;
    tl_iter_t* it = NULL;
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 7, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    size_t first = f157_peak - base;
    size_t got = 1;
    bool same_ts = (rec.ts == 7);
    while ((st = tl_iter_next(it, &rec)) == TL_OK) {
        got++;
        same_ts = same_ts && rec.ts == 7;
    }
    TEST_ASSERT_STATUS(TL_EOF, st);
    tl_iter_destroy(it);
    char msg[200];
    snprintf(msg, sizeof(msg), "F-049: a point lookup over %d records at one timestamp allocated %zu B before its "
             "first record (want < 64 KiB)", N + M, first);
    TEST_ASSERT_MSG(first < 65536, msg);
    TEST_ASSERT_EQ_SIZE((size_t)N + M, got);
    TEST_ASSERT(same_ts);
    tl_snapshot_release(snap);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

static int f049_cmp(const void* a, const void* b) {
    const tl_record_t* x = (const tl_record_t*)a;
    const tl_record_t* y = (const tl_record_t*)b;
    return (x->handle > y->handle) - (x->handle < y->handle);
}

/* F-049: up to TL_POINT_EAGER_MAX matches a point lookup holds them all, as
 * 1.4.0 did; one more and it streams. Both give what tl_iter_equal gives, with
 * matches in L1, in L0 and in the memtable, at 7 and at TL_TS_MAX - 1, the
 * largest stamp (D5). */
TEST_DECLARE(f049_point_lookup_is_eager_up_to_its_cap) {
    for (size_t run = 0; run < 4; run++) {
        size_t n = TL_POINT_EAGER_MAX + run % 2;
        tl_ts_t ts = (run < 2) ? 7 : TL_TS_MAX - 1;
        tl_timelog_t* tl = f043_open((size_t)1 << 20, 4);
        TEST_ASSERT_NOT_NULL(tl);
        for (size_t i = 0; i < n; i++) {
            if (i == n / 3 || i == 2 * n / 3) {   /* a third in L1, a third in L0, the rest in the memtable */
                TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts - 1, 1));
                TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts < TL_TS_MAX - 1 ? ts + 1 : ts - 2, 1));
                TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
                if (i == n / 3) {
                    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
                    tl_status_t st;
                    while ((st = tl_maint_step(tl)) == TL_OK) {}
                    TEST_ASSERT_STATUS(TL_EOF, st);
                }
            }
            TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)i + 1));
        }
        tl_stats_t s = func_stats(tl);
        TEST_ASSERT_MSG(s.segments_l1 == 1 && s.segments_l0 == 1 && s.memtable_active_records > 0,
                        "trigger not reached: matches in L1, L0 and the memtable");
        tl_snapshot_t* snap = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
        tl_record_t got[2][TL_POINT_EAGER_MAX + 1];
        size_t len[2] = {0, 0};
        size_t held = 0;
        for (int k = 0; k < 2; k++) {
            size_t base = f157_live;
            tl_iter_t* it = NULL;
            TEST_ASSERT_STATUS(TL_OK, k == 0 ? tl_iter_point(snap, ts, &it) : tl_iter_equal(snap, ts, &it));
            if (k == 0) {
                held = f157_live - base;
            }
            tl_record_t rec;
            tl_status_t st;
            while ((st = tl_iter_next(it, &rec)) == TL_OK) {
                TEST_ASSERT(len[k] < n);
                got[k][len[k]++] = rec;
            }
            TEST_ASSERT_STATUS(TL_EOF, st);
            tl_iter_destroy(it);
            qsort(got[k], len[k], sizeof(got[k][0]), f049_cmp);
        }
        TEST_ASSERT_EQ_SIZE(n, len[0]);
        TEST_ASSERT_EQ_SIZE(n, len[1]);
        for (size_t i = 0; i < n; i++) {
            TEST_ASSERT(got[0][i].ts == ts && got[0][i].handle == (tl_handle_t)i + 1);
            TEST_ASSERT(got[1][i].ts == ts && got[1][i].handle == (tl_handle_t)i + 1);
        }
        if (n == TL_POINT_EAGER_MAX) {
            TEST_ASSERT_MSG(held >= n * sizeof(tl_record_t),
                            "trigger not reached: a lookup at the cap does not hold its matches");
        }
        tl_snapshot_release(snap);
        tl_close(tl);
        TEST_ASSERT_EQ_SIZE(0, f157_live);
    }
}

/* F-109: a point lookup spent about half its instructions in calloc and free:
 * the snapshot and the iterator came from calloc, which glibc serves without
 * its thread cache, and were zeroed again by memset. They come from malloc now:
 * with the memview cached, a snapshot, a point lookup and a range read make no
 * calloc_fn call. */
TEST_DECLARE(f109_reads_make_no_calloc) {
    tl_timelog_t* tl = f043_open((size_t)1 << 20, 4);
    TEST_ASSERT_NOT_NULL(tl);
    for (tl_ts_t ts = 0; ts < 1000; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));   /* captures the memview and caches it */
    tl_snapshot_release(snap);

    f157_callocs = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_iter_t* it = NULL;
    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_point(snap, 500, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT(rec.ts == 500 && rec.handle == 501);
    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);
    TEST_ASSERT_STATUS(TL_OK, tl_iter_range(snap, 10, 20, &it));
    size_t got = 0;
    while (tl_iter_next(it, &rec) == TL_OK) {
        TEST_ASSERT(rec.ts == (tl_ts_t)(10 + got) && rec.handle == (tl_handle_t)(11 + got));
        got++;
    }
    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    TEST_ASSERT_EQ_SIZE(10, got);
    char msg[160];
    snprintf(msg, sizeof(msg), "F-109: a snapshot, a point lookup and a range read made %zu calloc_fn calls (want 0)",
             f157_callocs);
    TEST_ASSERT_MSG(f157_callocs == 0, msg);
    tl_close(tl);
    TEST_ASSERT_EQ_SIZE(0, f157_live);
}

/* Tombstone intervals the reads walked between start and stop (the
 * TL_TEST_HOOKS counter of tl_tombstone_utils.h; binary searches count
 * nothing). */
static void f102_visits_start(void) {
    tl_atomic_store_relaxed_u64(&tl_test_tomb_visits, 0);
    tl_atomic_store_relaxed_u32(&tl_test_tomb_visits_on, 1);
}

static uint64_t f102_visits_stop(void) {
    tl_atomic_store_relaxed_u32(&tl_test_tomb_visits_on, 0);
    return tl_atomic_load_relaxed_u64(&tl_test_tomb_visits);
}

/* The manual logs of the F-102 tests, for t: shape 'A' holds records at
 * 0 .. 2t - 1 compacted into L1. Shape 'B' holds no L1, only narrow runs of
 * records: an L0 segment at [100, 110), a sealed memrun of one record at 10^12
 * and an out-of-order run at [200, 211), and the active run at [300, 310),
 * written after the deletes. With deletes, t point deletes at the odd
 * timestamps 1 .. 2t - 1 are pending in the memtable: one tombstone source.
 * On the F-157 allocator when counted. */
static tl_timelog_t* f102_log(char shape, size_t t, bool deletes, bool counted) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.memtable_max_bytes = (size_t)64 << 20;
    cfg.ooo_budget_bytes = 256;   /* B: the eleventh late record seals */
    if (counted) {
        cfg.allocator.malloc_fn = f157_malloc;
        cfg.allocator.calloc_fn = f157_calloc;
        cfg.allocator.realloc_fn = f157_realloc;
        cfg.allocator.free_fn = f157_free;
    }
    tl_timelog_t* tl = NULL;
    if (tl_open(&cfg, &tl) != TL_OK) {
        return NULL;
    }
    tl_status_t st = TL_OK;
    if (shape == 'A') {
        tl_record_t* r = (tl_record_t*)malloc(2 * t * sizeof(*r));   /* the caller's: not counted */
        st = (r == NULL) ? TL_ENOMEM : TL_OK;
        for (size_t i = 0; st == TL_OK && i < 2 * t; i++) {
            r[i].ts = (tl_ts_t)i;
            r[i].handle = (tl_handle_t)i + 1;
        }
        if (st == TL_OK) {
            st = tl_append_batch(tl, r, 2 * t, 0);
        }
        free(r);
        if (st == TL_OK && (st = tl_flush(tl)) == TL_OK && (st = tl_compact(tl)) == TL_OK) {
            while ((st = tl_maint_step(tl)) == TL_OK) {
            }
            st = (st == TL_EOF) ? TL_OK : st;
        }
    } else {
        for (tl_ts_t ts = 100; st == TL_OK && ts < 110; ts++) {
            st = tl_append(tl, ts, (tl_handle_t)ts);
        }
        st = (st == TL_OK) ? tl_flush(tl) : st;
        st = (st == TL_OK) ? tl_append(tl, (tl_ts_t)1000000000000, 1) : st;
        for (tl_ts_t ts = 200; st == TL_OK && ts < 211; ts++) {
            st = tl_append(tl, ts, (tl_handle_t)ts);
        }
    }
    for (size_t i = 0; deletes && st == TL_OK && i < t; i++) {
        st = tl_delete_range(tl, (tl_ts_t)(2 * i + 1), (tl_ts_t)(2 * i + 2));
    }
    for (tl_ts_t ts = 300; shape == 'B' && st == TL_OK && ts < 310; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)ts);
    }
    if (st != TL_OK) {
        tl_close(tl);
        return NULL;
    }
    return tl;
}

/* The trigger state of an f102_log. */
static bool f102_reached(tl_timelog_t* tl, char shape, size_t t, bool deletes) {
    tl_stats_t s = func_stats(tl);
    if (s.tombstone_count != (deletes ? t : 0) || s.memtable_ooo_records != 0) {
        return false;
    }
    if (shape == 'A') {
        return s.segments_l1 > 0 && s.segments_l0 == 0 && s.memtable_sealed_runs == 0 &&
               s.memtable_active_records == 0;
    }
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return false;
    }
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    bool ok = s.segments_l1 == 0 && s.segments_l0 == 1 && s.memtable_active_records == 10 &&
              tl_memview_sealed_len(mv) == 1 && tl_memrun_ooo_run_count(tl_memview_sealed_get(mv, 0)) > 0;
    tl_snapshot_release(snap);
    return ok;
}

/* The reads of the F-102 tests: 0-3 on shape A at x = 2t - 1000 (even, so
 * [x - 5, x + 5) holds 10 records, 5 of them at deleted odd timestamps), 4-5
 * on shape B: a narrow count and iterator, next_ts, an open-ended iterator,
 * and a full count and stats over B's narrow runs. */
enum { F102_OPS = 6, F102_FIRST_B = 4 };
static const char* const f102_op_name[F102_OPS] = {
    "tl_snapshot_count_range(x - 5, x + 5)", "tl_iter_range(x - 5, x + 5) and its first record", "tl_next_ts(x)",
    "tl_iter_since(x - 5) and its first 3 records", "tl_snapshot_count_range(TL_TS_MIN, +inf) over narrow runs",
    "tl_stats over narrow runs"};

static bool f102_op(int op, const tl_snapshot_t* snap, tl_ts_t x, bool deletes) {
    tl_iter_t* it = NULL;
    tl_record_t rec;
    tl_ts_t ts = 0;
    uint64_t c = 0;
    tl_stats_t s;
    bool ok = false;
    tl_ts_t d = deletes ? 1 : 0;
    switch (op) {
    case 0: ok = tl_snapshot_count_range(snap, x - 5, x + 5, 0, &c) == TL_OK && c == (deletes ? 5u : 10u); break;
    case 1: ok = tl_iter_range(snap, x - 5, x + 5, &it) == TL_OK && tl_iter_next(it, &rec) == TL_OK &&
                 rec.ts == x - 5 + d; break;
    case 2: ok = tl_next_ts(snap, x, &ts) == TL_OK && ts == x + 1 + d; break;
    case 3:
        ok = tl_iter_since(snap, x - 5, &it) == TL_OK;
        for (tl_ts_t i = 0; ok && i < 3; i++) {
            ok = tl_iter_next(it, &rec) == TL_OK && rec.ts == x - 5 + d + i * (1 + d);
        }
        break;
    case 4: ok = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c) == TL_OK && c == (deletes ? 22u : 32u); break;
    case 5: ok = tl_stats(snap, &s) == TL_OK && s.records_estimate == (deletes ? 22u : 32u); break;
    default: break;
    }
    tl_iter_destroy(it);
    return ok;
}

/* F-102: each read collected the pending deletes over its range by scanning
 * each source's tombstones from the first, and copied them into a union; a
 * count deducted every collected delete from every source. With t point
 * deletes pending, a narrow count or iterator, next_ts and an open-ended
 * iterator walked about t intervals, a count over narrow runs about 6t. Each
 * walks as many at t = 100,000 as at 10,000 now: two binary searches find the
 * deletes over the range, one source's are read where they are, and a source
 * deducts only the deletes over its own records. */
TEST_DECLARE(f102_reads_walk_as_many_tombstones_at_10k_as_at_100k) {
    static const size_t sizes[2] = {10000, 100000};
    uint64_t v[F102_OPS][2];
    char msg[240];
    for (int k = 0; k < 2; k++) {
        for (char shape = 'A'; shape <= 'B'; shape++) {
            tl_timelog_t* tl = f102_log(shape, sizes[k], true, false);
            TEST_ASSERT_MSG(tl != NULL && f102_reached(tl, shape, sizes[k], true),
                            "trigger not reached: no F-102 log with its point deletes pending in the memtable");
            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            for (int op = (shape == 'A') ? 0 : F102_FIRST_B; op < ((shape == 'A') ? F102_FIRST_B : F102_OPS); op++) {
                f102_visits_start();
                bool ok = f102_op(op, snap, (tl_ts_t)(2 * sizes[k]) - 1000, true);
                v[op][k] = f102_visits_stop();
                snprintf(msg, sizeof(msg), "%s gave a wrong result at %zu pending deletes", f102_op_name[op], sizes[k]);
                TEST_ASSERT_MSG(ok, msg);
            }
            tl_snapshot_release(snap);
            tl_close(tl);
        }
    }
    for (int op = 0; op < F102_OPS; op++) {
        snprintf(msg, sizeof(msg), "F-102: %s walked %llu tombstone intervals at 10,000 pending deletes and %llu at "
                 "100,000", f102_op_name[op], (unsigned long long)v[op][0], (unsigned long long)v[op][1]);
        TEST_ASSERT_MSG(v[op][0] == v[op][1], msg);
    }
}

/* F-102: a read copied the pending deletes over its range into a new array:
 * 256 B for the one delete of a narrow range, and next_ts or an open-ended
 * iterator copied every delete past their start. A source that alone holds
 * the deletes over a range is read where it is now: with 100,000 point deletes
 * pending in the memtable, each read allocates as much as on the same log
 * without them, and a count allocates nothing. */
TEST_DECLARE(f102_narrow_reads_copy_no_pending_tombstones) {
    enum { T = 100000 };
    size_t bytes[F102_OPS][2];
    char msg[240];
    for (int del = 0; del < 2; del++) {
        for (char shape = 'A'; shape <= 'B'; shape++) {
            f157_live = 0;
            tl_timelog_t* tl = f102_log(shape, T, del == 1, true);
            TEST_ASSERT_MSG(tl != NULL && f102_reached(tl, shape, T, del == 1),
                            "trigger not reached: no F-102 log with its point deletes pending in the memtable");
            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            for (int op = (shape == 'A') ? 0 : F102_FIRST_B; op < ((shape == 'A') ? F102_FIRST_B : F102_OPS); op++) {
                size_t base = f157_live;
                f157_peak = base;
                bool ok = f102_op(op, snap, (tl_ts_t)(2 * T) - 1000, del == 1);
                bytes[op][del] = f157_peak - base;
                snprintf(msg, sizeof(msg), "%s gave a wrong result", f102_op_name[op]);
                TEST_ASSERT_MSG(ok, msg);
                TEST_ASSERT_EQ_SIZE(base, f157_live);
            }
            tl_snapshot_release(snap);
            tl_close(tl);
            TEST_ASSERT_EQ_SIZE(0, f157_live);
        }
    }
    for (int op = 0; op < F102_OPS; op++) {
        bool count = (op == 0 || op == 4);
        snprintf(msg, sizeof(msg), "F-102: %s allocated %zu B with 100,000 deletes pending and %zu B without%s",
                 f102_op_name[op], bytes[op][1], bytes[op][0], count ? " (want 0)" : "");
        TEST_ASSERT_MSG(bytes[op][1] == bytes[op][0] && (!count || bytes[op][1] == 0), msg);
    }
}


/* F-102 (cp7-c-4): a count of a memtable run checked every record in its range
 * against the deletes once any delete lay in the count's range, though only the
 * records under a delete can be deleted. 1,000 records in L1 with [10, 20)
 * pending, then n records in the active run: A, no delete among them; B, a
 * point delete among them; C, the run ends at TL_TS_MAX - 1, the largest
 * stamp (D5), and [TL_TS_MAX - 3, TL_TS_MAX) deleted. count(all) checked n records, now only
 * those under a delete: as many at 100,000 as at 10,000. */
TEST_DECLARE(f102_counts_check_only_the_memtable_records_under_a_delete) {
    static const tl_ts_t sizes[2] = {10000, 100000};
    char msg[220];
    for (int shape = 0; shape < 3; shape++) {
        uint64_t checks[2];
        for (int k = 0; k < 2; k++) {
            tl_ts_t n = sizes[k];
            tl_config_t cfg;
            tl_config_init_defaults(&cfg);
            cfg.maintenance_mode = TL_MAINT_DISABLED;
            cfg.memtable_max_bytes = (size_t)64 << 20;
            cfg.window_size = 1 << 20;   /* fixed: the 1,000 L1 records in one window */
            tl_timelog_t* tl = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
            for (tl_ts_t ts = 0; ts < 1000; ts++) {
                TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, 1));
            }
            TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
            TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
            tl_status_t st;
            while ((st = tl_maint_step(tl)) == TL_OK) {}
            TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 10, 20));          /* over L1 only */
            tl_ts_t base = (shape == 2) ? TL_TS_MAX - n : 1000000;
            for (tl_ts_t i = 0; i < n; i++) {
                TEST_ASSERT_STATUS(TL_OK, tl_append(tl, base + i, 2));
            }
            uint64_t want = 990 + (uint64_t)n;
            if (shape == 1) {
                TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, base + n / 2, base + n / 2 + 1));
                want -= 1;
            } else if (shape == 2) {
                TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, TL_TS_MAX - 3, TL_TS_MAX));
                want -= 3;
            }
            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            tl_stats_t s = func_stats(tl);
            TEST_ASSERT_MSG(s.memtable_active_records >= (uint64_t)n && s.segments_l1 == 1,
                            "trigger not reached: the records in the active run, a delete over L1");
            uint64_t c = 0;
            tl_atomic_store_relaxed_u64(&tl_test_record_checks, 0);
            tl_atomic_store_relaxed_u32(&tl_test_tomb_visits_on, 1);
            st = tl_snapshot_count_range(snap, TL_TS_MIN, 0, 1, &c);
            tl_atomic_store_relaxed_u32(&tl_test_tomb_visits_on, 0);
            checks[k] = tl_atomic_load_relaxed_u64(&tl_test_record_checks);
            snprintf(msg, sizeof(msg), "F-102: shape %c counted %llu of %llu records at %lld", 'A' + shape,
                     (unsigned long long)c, (unsigned long long)want, (long long)n);
            TEST_ASSERT_MSG(st == TL_OK && c == want, msg);
            if (shape == 2) {   /* the tail: TL_TS_MAX - 10 .. TL_TS_MAX - 1, three of them deleted */
                TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, TL_TS_MAX - 10, 0, 1, &c));
                TEST_ASSERT_EQ_U64(7, c);
                TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, TL_TS_MAX - 3, TL_TS_MAX, 0, &c));
                TEST_ASSERT_EQ_U64(0, c);
            }
            tl_snapshot_release(snap);
            tl_close(tl);
        }
        snprintf(msg, sizeof(msg), "F-102: shape %c's count checked %llu memtable records at 10,000 and %llu at 100,000",
                 'A' + shape, (unsigned long long)checks[0], (unsigned long long)checks[1]);
        TEST_ASSERT_MSG(checks[0] == checks[1], msg);
    }
}

/* F-102: a read takes the deletes over its range unclipped, in place when one
 * source holds them, so an interval may reach past either end of the range and
 * the filter may seek past t2. Deletes sit in an L0 segment, in a sealed
 * memrun and in the memtable, over records in L1, L0, the sealed memrun and
 * the memtable. Every range between the edges below, bounded and open-ended,
 * iterates and counts what a model keeps: a record is gone when a later delete
 * covers it. */
TEST_DECLARE(f102_unclipped_deletes_match_a_model) {
    enum { MAXR = 640 };
    static struct { tl_ts_t ts; tl_handle_t h; int seq; } rec[MAXR];
    static struct { tl_ts_t a, b; int seq; } del[8];
    size_t nr = 0, nd = 0;
    int seq = 0;
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 10;
    cfg.ooo_budget_bytes = 256;   /* the eleventh late record seals */
    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
#define F102_APPEND(t, hd) do { TEST_ASSERT_STATUS(TL_OK, tl_append(tl, (t), (hd))); \
        rec[nr].ts = (t); rec[nr].h = (hd); rec[nr++].seq = ++seq; } while (0)
#define F102_DELETE(x, y) do { TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, (x), (y))); \
        del[nd].a = (x); del[nd].b = (y); del[nd++].seq = ++seq; } while (0)
    for (tl_ts_t t = 0; t < 200; t++) {                 /* L1 */
        F102_APPEND(t, (tl_handle_t)t + 1);
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {
    }
    TEST_ASSERT_STATUS(TL_EOF, st);
    for (tl_ts_t t = 0; t < 200; t++) {                 /* L0, with two deletes */
        F102_APPEND(t, (tl_handle_t)t + 1000);
    }
    F102_DELETE(15, 35);
    F102_DELETE(150, 152);
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    F102_APPEND(1000000, 5000);                         /* a sealed memrun with a delete */
    F102_DELETE(50, 70);
    for (tl_ts_t t = 100; t < 111; t++) {
        F102_APPEND(t, (tl_handle_t)t + 2000);
    }
    F102_DELETE(60, 120);                               /* the memtable */
    F102_DELETE(180, 190);
    for (tl_ts_t t = 300; t < 310; t++) {
        F102_APPEND(t, (tl_handle_t)t + 3000);
    }
#undef F102_APPEND
#undef F102_DELETE
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t s;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &s));
    const tl_memview_t* mv = tl_snapshot_memview(snap);
    TEST_ASSERT_MSG(s.segments_l1 > 1 && s.segments_l0 == 1 && tl_memview_sealed_len(mv) == 1 &&
                    tl_memrun_tombs_imm(tl_memview_sealed_get(mv, 0)).len == 1 &&
                    tl_memview_tomb_len(mv) == 2 && s.memtable_active_records == 10,
                    "trigger not reached: deletes in an L0 segment, a sealed memrun and the memtable");

    static const tl_ts_t edge[] = {TL_TS_MIN, 0, 10, 14, 15, 16, 30, 34, 35, 36, 50, 55, 60, 65, 69, 70, 100,
                                   105, 119, 120, 121, 150, 151, 152, 185, 190, 199, 200, 305, 310, 1000000,
                                   1000001};
    const size_t ne = sizeof(edge) / sizeof(edge[0]);
    char msg[200];
    for (size_t i = 0; i < ne; i++) {
        for (size_t j = i; j <= ne; j++) {               /* j == ne: [edge[i], +inf) */
            bool unb = (j == ne);
            tl_ts_t a = edge[i];
            tl_ts_t b = unb ? 0 : edge[j];
            uint64_t want = 0;
            uint64_t hash = 0;
            for (size_t r = 0; r < nr; r++) {
                bool live = rec[r].ts >= a && (unb || rec[r].ts < b);
                for (size_t d = 0; live && d < nd; d++) {
                    live = !(del[d].seq > rec[r].seq && rec[r].ts >= del[d].a && rec[r].ts < del[d].b);
                }
                want += live;
                hash += live ? (uint64_t)rec[r].ts * 1000003u + rec[r].h : 0;
            }
            tl_iter_t* it = NULL;
            TEST_ASSERT_STATUS(TL_OK, unb ? tl_iter_since(snap, a, &it) : tl_iter_range(snap, a, b, &it));
            tl_record_t rr;
            uint64_t got = 0;
            uint64_t got_hash = 0;
            tl_ts_t prev = TL_TS_MIN;
            while ((st = tl_iter_next(it, &rr)) == TL_OK) {
                TEST_ASSERT(rr.ts >= prev && rr.ts >= a && (unb || rr.ts < b));
                prev = rr.ts;
                got++;
                got_hash += (uint64_t)rr.ts * 1000003u + rr.handle;
            }
            tl_iter_destroy(it);
            TEST_ASSERT_STATUS(TL_EOF, st);
            uint64_t c = 0;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_count_range(snap, a, b, unb, &c));
            char end[32] = "+inf";
            if (!unb) {
                snprintf(end, sizeof(end), "%lld", (long long)b);
            }
            snprintf(msg, sizeof(msg), "[%lld, %s): iterated %llu, counted %llu, model %llu", (long long)a, end,
                     (unsigned long long)got, (unsigned long long)c, (unsigned long long)want);
            TEST_ASSERT_MSG(got == want && got_hash == hash && c == want, msg);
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

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MAX - 1, 1));   /* the largest stamp (D5) */

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    tl_ts_t ts = 0;
    TEST_ASSERT_STATUS(TL_EOF, tl_next_ts(snap, TL_TS_MAX - 1, &ts));
    TEST_ASSERT_STATUS(TL_EOF, tl_next_ts(snap, TL_TS_MAX, &ts));
    TEST_ASSERT_STATUS(TL_OK, tl_next_ts(snap, TL_TS_MAX - 2, &ts));
    TEST_ASSERT_EQ(TL_TS_MAX - 1, ts);

    tl_snapshot_release(snap);
    tl_close(tl);
}


/* The most counts a backward search may make for a record gap timestamps below
 * the top of its range: 2 floor(log2(gap + 1)) + 1. */
static uint64_t f106_count_bound(uint64_t gap) {
    uint64_t k = 0;
    for (uint64_t v = gap + 1; v > 1; v >>= 1) {
        k++;
    }
    return 2 * k + 1;
}

/* The reads of the F-106 cost test, on a snapshot of an f089_l1_log of n
 * records with [100, 200) deleted and one record at TL_TS_MIN + 1 in the
 * memtable. *bound gets the most counts the read may make. */
enum { F106_OPS = 6 };
static const char* const f106_op_name[F106_OPS] = {
    "tl_max_ts", "tl_prev_ts(n)", "tl_prev_ts(n / 2)", "tl_prev_ts(200) across the delete of [100, 200)",
    "tl_prev_ts(0) down to TL_TS_MIN + 1", "100 tl_prev_ts steps back from TL_TS_MAX"};

static bool f106_op(int op, const tl_snapshot_t* snap, tl_ts_t n, uint64_t* bound) {
    tl_ts_t ts = 0;
    bool ok = false;
    *bound = f106_count_bound(0);
    switch (op) {
    case 0: ok = tl_max_ts(snap, &ts) == TL_OK && ts == n - 1; break;
    case 1: ok = tl_prev_ts(snap, n, &ts) == TL_OK && ts == n - 1; break;
    case 2: ok = tl_prev_ts(snap, n / 2, &ts) == TL_OK && ts == n / 2 - 1; break;
    case 3:
        *bound = f106_count_bound(199 - 99);
        ok = tl_prev_ts(snap, 200, &ts) == TL_OK && ts == 99;
        break;
    case 4:
        *bound = f106_count_bound((uint64_t)TL_TS_MAX - 1);   /* -1 - (TL_TS_MIN + 1) */
        ok = tl_prev_ts(snap, 0, &ts) == TL_OK && ts == TL_TS_MIN + 1;
        break;
    case 5:
        *bound = 100 * f106_count_bound(0);
        ts = TL_TS_MAX;
        ok = true;
        for (int i = 0; ok && i < 100; i++) {
            ok = tl_prev_ts(snap, ts, &ts) == TL_OK;
        }
        ok = ok && ts == n - 100;
        break;
    default: break;
    }
    return ok;
}

/* F-106: tl_max_ts and tl_prev_ts walked every visible record below their
 * bound, so each step of a walk back from the end cost O(n). They search with
 * counts now, at most 2 floor(log2(gap + 1)) + 1 a call, where gap is how far
 * the record lies below the top of the range searched. Each read takes as
 * many steps at 8,000 records as at 500, within that bound, and visits as many
 * of their one-record L1 segments. */
TEST_DECLARE(f106_backward_navigation_costs_as_much_at_500_as_at_8000_records) {
    static const size_t sizes[2] = {500, 8000};
    tl_timelog_t* tl[2] = {NULL, NULL};
    tl_snapshot_t* snap[2] = {NULL, NULL};
    for (int k = 0; k < 2; k++) {
        tl[k] = f089_l1_log(sizes[k], false);
        TEST_ASSERT_MSG(tl[k] != NULL, "trigger not reached: no log of one L1 segment per record");
        TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl[k], 100, 200));   /* pending */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl[k], TL_TS_MIN + 1, 1));
        TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl[k], &snap[k]));
    }

    char msg[240];
    for (int op = 0; op < F106_OPS; op++) {
        uint64_t steps[2];
        uint64_t visits[2];
        uint64_t bound = 0;
        for (int k = 0; k < 2; k++) {
            tl_atomic_store_relaxed_u64(&tl_test_nav_steps, 0);
            f089_visits_start();
            bool ok = f106_op(op, snap[k], (tl_ts_t)sizes[k], &bound);
            visits[k] = f089_visits_stop();
            steps[k] = tl_atomic_load_relaxed_u64(&tl_test_nav_steps);
            snprintf(msg, sizeof(msg), "%s gave a wrong result at %zu records", f106_op_name[op], sizes[k]);
            TEST_ASSERT_MSG(ok, msg);
            TEST_ASSERT_MSG(steps[k] > 0, "trigger not reached: a backward read took no counted step");
        }
        snprintf(msg, sizeof(msg), "F-106: %s took %llu steps at 500 records and %llu at 8,000 (at most %llu)",
                 f106_op_name[op], (unsigned long long)steps[0], (unsigned long long)steps[1],
                 (unsigned long long)bound);
        TEST_ASSERT_MSG(steps[0] <= bound && steps[1] <= bound, msg);
        snprintf(msg, sizeof(msg), "F-106: %s visited %llu L1 segments at 500 records and %llu at 8,000",
                 f106_op_name[op], (unsigned long long)visits[0], (unsigned long long)visits[1]);
        TEST_ASSERT_MSG(visits[0] == visits[1], msg);
    }
    for (int k = 0; k < 2; k++) {
        tl_snapshot_release(snap[k]);
        tl_close(tl[k]);
    }
}

/* F-106 (cp7-b-2): max_ts and prev_ts started their search at the snapshot's
 * upper bound, which spans pending deletes. A delete above every record made
 * max_ts take 19 counts at 500 records and 27 at 8,000, where its answer is
 * the last record; after delete_range(n - 10, TL_TS_MAX) the bound was
 * TL_TS_MAX and it took 125, where the answer lies 10 below the last record.
 * They start at the largest stored record now, within the bound of that gap. */
TEST_DECLARE(f106_max_ts_counts_from_the_largest_stored_record) {
    static const size_t sizes[2] = {500, 8000};
    char msg[240];
    for (int k = 0; k < 2; k++) {
        tl_ts_t n = (tl_ts_t)sizes[k];
        tl_timelog_t* tl = f089_l1_log(sizes[k], false);
        TEST_ASSERT_MSG(tl != NULL, "trigger not reached: no log of one L1 segment per record");
        for (int shape = 0; shape < 2; shape++) {
            /* 0: a delete above every record; 1: the newest 10 deleted up to TL_TS_MAX as well */
            TEST_ASSERT_STATUS(TL_OK, shape == 0 ? tl_delete_range(tl, 2 * n, 3 * n)
                                                 : tl_delete_range(tl, n - 10, TL_TS_MAX));
            tl_ts_t want = (shape == 0) ? n - 1 : n - 11;
            uint64_t bound = f106_count_bound((uint64_t)(n - 1 - want));
            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            TEST_ASSERT_MSG(snap->max_ts >= 3 * n - 1, "trigger not reached: the snapshot's bound spans the delete");
            for (int op = 0; op < 2; op++) {
                tl_ts_t ts = 0;
                tl_atomic_store_relaxed_u64(&tl_test_nav_steps, 0);
                f089_visits_start();
                tl_status_t st = (op == 0) ? tl_max_ts(snap, &ts) : tl_prev_ts(snap, TL_TS_MAX, &ts);
                (void)f089_visits_stop();
                uint64_t steps = tl_atomic_load_relaxed_u64(&tl_test_nav_steps);
                snprintf(msg, sizeof(msg), "F-106: %s gave %lld after %llu counts at %zu records, want %lld after at "
                         "most %llu", op == 0 ? "tl_max_ts" : "tl_prev_ts(TL_TS_MAX)", (long long)ts,
                         (unsigned long long)steps, sizes[k], (long long)want, (unsigned long long)bound);
                TEST_ASSERT_MSG(st == TL_OK && ts == want && steps <= bound, msg);
            }
            tl_snapshot_release(snap);
        }
        tl_close(tl);
    }
}

static uint64_t f106_rng;

/* xorshift64: a number in [0, n). */
static uint64_t f106_rand(uint64_t n) {
    f106_rng ^= f106_rng << 13;
    f106_rng ^= f106_rng >> 7;
    f106_rng ^= f106_rng << 17;
    return f106_rng % n;
}

/* F-106: tl_max_ts and tl_prev_ts answer as a walk of the visible records
 * does, for 2,000 probes per log, on random logs: out-of-order appends,
 * duplicates, deletes (some over the last records), flushes and compactions
 * between them, records at TL_TS_MIN + 1 and TL_TS_MAX - 1. Logs 3 and 4
 * also try TL_TS_MAX itself, which D5 rejects (TL_EINVAL, nothing stored), so
 * TL_TS_MAX - 1 is the largest stamp read. In logs 1 and 2 max_ts crosses
 * deleted tails. */
TEST_DECLARE(f106_prev_ts_and_max_ts_match_iteration) {
    enum { LOGS = 4, ROUNDS = 4, OPS = 300, PROBES = 500, MAXV = 4096 };
    static const tl_ts_t extreme[3] = {TL_TS_MIN + 1, TL_TS_MAX - 1, TL_TS_MAX};
    static const tl_ts_t edge[6] = {TL_TS_MIN, TL_TS_MIN + 1, TL_TS_MIN + 2, 0, TL_TS_MAX - 1, TL_TS_MAX};
    static tl_ts_t vis[MAXV];
    char msg[200];
    uint64_t reach[8] = {0};   /* rounds that read each state (the message below) */
    for (uint64_t seed = 1; seed <= LOGS; seed++) {
        f106_rng = seed * 0x9E3779B97F4A7C15ull;
        tl_config_t cfg;
        tl_config_init_defaults(&cfg);
        cfg.maintenance_mode = TL_MAINT_DISABLED;
        cfg.memtable_max_bytes = 4096;   /* seals every few hundred records */
        cfg.window_size = 256;
        tl_timelog_t* tl = NULL;
        TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
        tl_ts_t t = 1000;                /* the in-order front */
        for (int round = 0; round < ROUNDS; round++) {
            for (int op = 0; op < OPS; op++) {
                uint64_t r = f106_rand(100);
                tl_status_t st = TL_OK;
                if (r < 60) {
                    t += (tl_ts_t)f106_rand(3);                         /* 0: a duplicate */
                    st = tl_append(tl, t, (tl_handle_t)op + 1);
                } else if (r < 75) {
                    st = tl_append(tl, t - (tl_ts_t)f106_rand(600), (tl_handle_t)op + 1);
                } else if (r < 78) {
                    tl_ts_t x = extreme[f106_rand(seed <= 2 ? 2 : 3)];
                    st = tl_append(tl, x, (tl_handle_t)op + 1);
                    if (x == TL_TS_MAX) {                 /* D5 */
                        TEST_ASSERT_STATUS(TL_EINVAL, st);
                        st = TL_OK;
                    }
                } else if (r < 88) {
                    tl_ts_t a = t - (tl_ts_t)f106_rand(800);
                    st = tl_delete_range(tl, a, a + 1 + (tl_ts_t)f106_rand(100));
                } else if (r < 91) {
                    st = tl_delete_range(tl, t - (tl_ts_t)f106_rand(50), TL_TS_MAX);   /* the last records */
                } else if (r < 97) {
                    st = tl_flush(tl);
                } else {
                    st = tl_compact(tl);
                    while (st == TL_OK) {
                        st = tl_maint_step(tl);
                    }
                    st = (st == TL_EOF) ? TL_OK : st;
                }
                while (st == TL_EBUSY) {          /* the write is in; make room */
                    st = tl_flush(tl);
                }
                TEST_ASSERT_STATUS(TL_OK, st);
            }
            if (round % 2 == 1) {                 /* odd rounds read a deleted tail */
                TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, t - (tl_ts_t)f106_rand(50), TL_TS_MAX));
            }

            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            tl_iter_t* it = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_iter_since(snap, TL_TS_MIN, &it));
            size_t nv = 0;
            tl_record_t rec;
            while (nv < MAXV && tl_iter_next(it, &rec) == TL_OK) {
                vis[nv++] = rec.ts;
            }
            tl_iter_destroy(it);
            TEST_ASSERT(nv < MAXV);
            tl_stats_t s;
            TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &s));
            reach[0] += s.segments_l0 > 0;
            reach[1] += s.segments_l1 > 0;
            reach[2] += s.memtable_sealed_runs > 0;
            reach[3] += s.memtable_ooo_records > 0;
            reach[4] += s.tombstone_count > 0;
            reach[5] += nv > 0 && vis[0] == TL_TS_MIN + 1;
            reach[6] += nv > 0 && vis[nv - 1] == TL_TS_MAX - 1;
            reach[7] += nv > 0 && vis[nv - 1] < s.max_ts;   /* the last stored record is deleted */

            tl_ts_t got = 0;
            tl_status_t st = tl_max_ts(snap, &got);
            snprintf(msg, sizeof(msg), "F-106: log %llu round %d: tl_max_ts gave %s %lld over %zu records",
                     (unsigned long long)seed, round, tl_strerror(st), (long long)got, nv);
            TEST_ASSERT_MSG(nv == 0 ? st == TL_EOF : (st == TL_OK && got == vis[nv - 1]), msg);
            for (int p = 0; p < PROBES; p++) {
                uint64_t r = f106_rand(10);
                tl_ts_t q = t - 1200 + (tl_ts_t)f106_rand(2400);
                if (r < 4 && nv > 0) {            /* a visible record, or one past it either way */
                    q = vis[f106_rand(nv)];
                    uint64_t side = f106_rand(3);
                    q += (side == 0 && q > TL_TS_MIN) ? -1 : (side == 2 && q < TL_TS_MAX) ? 1 : 0;
                } else if (r == 4) {
                    q = edge[f106_rand(6)];
                }
                size_t lo = 0;
                size_t hi = nv;                   /* the visible records below q: vis[0, lo) */
                while (lo < hi) {
                    size_t mid = lo + (hi - lo) / 2;
                    if (vis[mid] < q) {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                st = tl_prev_ts(snap, q, &got);
                snprintf(msg, sizeof(msg), "F-106: log %llu round %d: tl_prev_ts(%lld) gave %s %lld, want %lld",
                         (unsigned long long)seed, round, (long long)q, tl_strerror(st), (long long)got,
                         lo == 0 ? -1LL : (long long)vis[lo - 1]);
                TEST_ASSERT_MSG(lo == 0 ? st == TL_EOF : (st == TL_OK && got == vis[lo - 1]), msg);
            }
            tl_snapshot_release(snap);
        }
        tl_close(tl);
    }
    for (int i = 0; i < 8; i++) {
        snprintf(msg, sizeof(msg), "trigger not reached: no round read state %d (L0, L1, sealed runs, "
                 "OOO records, deletes, TL_TS_MIN + 1, TL_TS_MAX - 1, a deleted last record)", i);
        TEST_ASSERT_MSG(reach[i] > 0, msg);
    }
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

    /* INT64_MAX - 1 is the largest stamp a record may have (D5) */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX - 1, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 2));

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Query should find the INT64_MAX - 1 record */
    tl_iter_t* it = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, INT64_MAX - 1, &it));

    tl_record_t rec;
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(INT64_MAX - 1, rec.ts);
    TEST_ASSERT_EQ(1, rec.handle);

    TEST_ASSERT_STATUS(TL_EOF, tl_iter_next(it, &rec));
    tl_iter_destroy(it);

    /* INT64_MAX itself holds nothing */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, INT64_MAX, &it));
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
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX - 2, 3)); /* Near max */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, INT64_MAX - 1, 4)); /* The largest stamp (D5) */

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));

    /* Unbounded since should get all records including INT64_MAX - 1 */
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

/* n flushes of records_per_flush records each, flush i at base_ts + i * 1000;
 * false if any append or flush fails. */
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

/* F-137: max_delta_segments is the L0 count at which compaction is due: with
 * 4, three flushed segments leave tl_maint_step() idle and the fourth makes it
 * compact. The old test only opened the log. */
TEST_DECLARE(f137_compaction_safety_valve) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.max_delta_segments = 4;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT(func_flush_n_times_checked(tl, 3, 0, 10));
    TEST_ASSERT_STATUS(TL_EOF, tl_maint_step(tl));   /* 3 < 4: not due */
    TEST_ASSERT_EQ_U64(3, func_stats(tl).segments_l0);

    TEST_ASSERT(func_flush_n_times_checked(tl, 1, 3000, 10));
    TEST_ASSERT_STATUS(TL_OK, tl_maint_step(tl));    /* 4 >= 4: compacts */
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_EQ_U64(0, s.segments_l0);
    TEST_ASSERT(s.segments_l1 > 0);
    TEST_ASSERT_EQ_U64(40, s.records_estimate);
    tl_close(tl);
}

/* F-118: the background worker flushes and compacts with no help from the
 * application. A worker that never did either passed the suite, because the
 * tests flushed or compacted themselves. Liveness poll, up to 10 s; it takes
 * milliseconds. Replaces a test that only checked maintenance_wakeup_ms. */
TEST_DECLARE(f118_background_worker_liveness) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.memtable_max_bytes = 480;   /* a seal every 30 records */
    cfg.max_delta_segments = 2;     /* two L0 segments make compaction due */
    cfg.sealed_wait_ms = 1;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    bool appended = true;
    for (tl_ts_t ts = 0; ts < 2000; ts++) {
        tl_status_t st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        appended = appended && (st == TL_OK || st == TL_EBUSY);   /* EBUSY: stored */
    }
    tl_stats_t s = func_stats(tl);
    for (int i = 0; i < 1000 && (s.flushes_total == 0 || s.compactions_total == 0); i++) {
        tl_sleep_ms(10);
        s = func_stats(tl);
    }
    uint64_t count = 0;
    tl_status_t count_st = tl_count(tl, &count);
    tl_close(tl);

    TEST_ASSERT(appended);
    TEST_ASSERT(s.flushes_total > 0);
    TEST_ASSERT(s.compactions_total > 0);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(2000, count);
}


/*===========================================================================
 * Compaction Tests
 *===========================================================================*/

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

/* tl_maint_step until it reports no work: TL_EOF, or the error. */
static tl_status_t func_drain(tl_timelog_t* tl) {
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    return st;
}

/* Request compaction, then drain: TL_EOF on success, or the error. */
static tl_status_t func_compact_to_quiescence(tl_timelog_t* tl) {
    tl_status_t st = tl_compact(tl);
    return (st != TL_OK) ? st : func_drain(tl);
}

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
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 1000, 5));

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
    TEST_ASSERT(func_flush_n_times_checked(tl, 3, 1000, 10));

    /* Run compaction */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* The compaction really ran (F-069), then validate checks its output. */
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_stats_t stats;
    TEST_ASSERT_STATUS(TL_OK, tl_stats(snap, &stats));
    TEST_ASSERT_EQ_U64(0, stats.segments_l0);
    TEST_ASSERT(stats.segments_l1 > 0);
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
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 1000, 5));
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Round 2: Create 2 more L0 segments and compact */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 2000, 5));
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));

    /* Round 3: Create 2 more L0 segments and compact */
    TEST_ASSERT(func_flush_n_times_checked(tl, 2, 3000, 5));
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
 * Test compaction handles a record at TL_TS_MAX - 1, the largest stamp (D5).
 *
 * This tests the fix for dynamic output array growth and window jumping:
 * - Records at TL_TS_MAX - 1 and ts=100 span a huge window ID range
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
    tl_append(tl, TL_TS_MAX - 1, 999);  /* The largest stamp (D5) */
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

    /* Query for record at TL_TS_MAX - 1 */
    TEST_ASSERT_STATUS(TL_OK, tl_iter_equal(snap, TL_TS_MAX - 1, &it));
    TEST_ASSERT_STATUS(TL_OK, tl_iter_next(it, &rec));
    TEST_ASSERT_EQ(TL_TS_MAX - 1, rec.ts);
    TEST_ASSERT_EQ(999, rec.handle);

    tl_iter_destroy(it);
    tl_snapshot_release(snap);
    tl_close(tl);
}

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
     * L1 non-overlap across two compactions: each one must succeed (drain to
     * TL_EOF) and add one L1 segment, then every record is readable and
     * validate passes. The adaptive freeze itself: f118_adaptive_grid_freeze.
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

    /* Compact creates the L1 segment. */
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    TEST_ASSERT_EQ_U64(1, func_stats(tl).segments_l1);

    /* Build a second L1 segment from window 1 [100, 200). */
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 110, 110));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 120, 120));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 130, 130));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 140, 140));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));

    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    tl_stats_t stats = func_stats(tl);
    TEST_ASSERT_EQ_U64(0, stats.segments_l0);
    TEST_ASSERT_EQ_U64(2, stats.segments_l1);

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

/* Appends ts = base + i * step for i < n, then flushes. */
static bool f118_feed(tl_timelog_t* tl, tl_ts_t base, tl_ts_t step, int n) {
    for (int i = 0; i < n; i++) {
        tl_status_t st = tl_append(tl, base + (tl_ts_t)i * step, (tl_handle_t)(i + 1));
        if (st != TL_OK && st != TL_EBUSY) {   /* EBUSY: stored */
            return false;
        }
    }
    return tl_flush(tl) == TL_OK;
}

/* F-118 (invariant 9, C-10): once the warm-up ends the adaptive window stays
 * put. Target 1,000, so the warm-up is 16 windows' worth, 16,000 records.
 * Phase A: 16,000 records one per 10 units, compacted: the window moves off
 * its configured 50,000 to about 10,000, and that estimate, at the warm-up's end,
 * freezes the grid. Phase B: 16,000 records one per 150 units past them double
 * the stored records: a grid still provisional would start an epoch of
 * 150,000; the frozen one keeps 10,000. A grid that never froze, an estimate
 * never made and a window never committed each passed the suite. */
TEST_DECLARE(f118_adaptive_grid_freeze) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 50000;
    cfg.adaptive.target_records = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT(f118_feed(tl, 0, 10, 16000));
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    tl_stats_t a = func_stats(tl);
    TEST_ASSERT_MSG(a.segments_l1 > 0, "trigger not reached: no L1 segment");
    TEST_ASSERT(a.adaptive_window != 50000);   /* 10,000; the EWMA took 9,999 */

    TEST_ASSERT(f118_feed(tl, 160000, 150, 16000));
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    tl_stats_t b = func_stats(tl);
    TEST_ASSERT_EQ(a.adaptive_window, b.adaptive_window);
    TEST_ASSERT_EQ_U64(32000, b.records_estimate);

    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_status_t valid = tl_validate(snap);
    tl_snapshot_release(snap);
    tl_close(tl);
    TEST_ASSERT_STATUS(TL_OK, valid);
}

/* F-118 (row S7b, guide pitfall 6): L1 inputs are chosen by window bounds, not
 * record bounds. The L1 segment of [0, 1000) holds records 900-960; new L0
 * records at 100-200 lie in the same window but below them, so the compaction
 * must merge that segment in. Chosen by record bounds it was left out, and the
 * overlapping output failed every later compaction (TL_EINVAL). */
TEST_DECLARE(f118_compact_l1_selection_by_window) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 1000;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 900, 1));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 950, 2));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 960, 3));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_EOF, func_compact_to_quiescence(tl));
    TEST_ASSERT_MSG(func_stats(tl).segments_l1 == 1, "trigger not reached: no L1 segment for [0, 1000)");

    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 4));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 5));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 150, 6));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    tl_status_t st = func_compact_to_quiescence(tl);
    tl_stats_t s = func_stats(tl);
    tl_close(tl);

    TEST_ASSERT_STATUS(TL_EOF, st);
    TEST_ASSERT_EQ_U64(0, s.segments_l0);
    TEST_ASSERT_EQ_U64(1, s.segments_l1);
    TEST_ASSERT_EQ_U64(6, s.records_estimate);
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
 * collapsed to [TL_TS_MIN, TL_TS_MIN) and every compaction failed (TL_EINVAL).
 * An explicit hour: the defect needs a window that starts below TL_TS_MIN,
 * and 3,600,000 does not divide 2^63; a picked 65,536 does (cp6d-c-2). */
TEST_DECLARE(f024_compact_record_in_lowest_window) {
    compact_window_rounds(3600000, 0, 0, 0.0, 5, TL_TS_MIN, 0, 0);
}

static size_t f087_records(tl_status_t st, tl_iter_t* it) {
    size_t n = 0;
    tl_record_t r;
    if (st == TL_OK) {
        while (tl_iter_next(it, &r) == TL_OK) {
            n++;
        }
        tl_iter_destroy(it);
    }
    return n;
}

/* The reads at the bottom of the domain: the log holds a record at TL_TS_MIN
 * (want_min, handle 1), at TL_TS_MIN + 1 (want_next) and one at 10. */
static void f087_ts_min_reads(tl_timelog_t* tl, bool want_min, bool want_next) {
    tl_snapshot_t* snap = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
    tl_ts_t min = 0, below = 0, prev = 0, next = 0;
    tl_status_t min_st = tl_min_ts(snap, &min);
    tl_status_t below_st = tl_prev_ts(snap, TL_TS_MIN, &below);
    tl_status_t prev_st = tl_prev_ts(snap, TL_TS_MIN + 1, &prev);
    tl_status_t next_st = tl_next_ts(snap, TL_TS_MIN, &next);

    /* [TL_TS_MIN, TL_TS_MIN) is empty, [TL_TS_MIN, TL_TS_MIN + 1) the record there. */
    tl_iter_t* it = NULL;
    tl_record_t rec = {0, 0};
    tl_status_t empty_st = tl_iter_until(snap, TL_TS_MIN, &it);
    if (empty_st == TL_OK) {
        empty_st = tl_iter_next(it, &rec);
        tl_iter_destroy(it);
    }
    tl_status_t until_st = tl_iter_until(snap, TL_TS_MIN + 1, &it);
    tl_status_t first_st = TL_EOF, end_st = TL_EOF;
    if (until_st == TL_OK) {
        first_st = tl_iter_next(it, &rec);
        end_st = (first_st == TL_OK) ? tl_iter_next(it, &(tl_record_t){0, 0}) : first_st;
        tl_iter_destroy(it);
    }
    uint64_t count = 0;
    tl_status_t count_st = tl_snapshot_count_range(snap, TL_TS_MIN, TL_TS_MIN + 1, false, &count);
    tl_status_t point_st = tl_iter_point(snap, TL_TS_MIN, &it);
    size_t in_point = f087_records(point_st, it);
    tl_status_t equal_st = tl_iter_equal(snap, TL_TS_MIN, &it);
    size_t in_equal = f087_records(equal_st, it);
    tl_status_t range_st = tl_iter_range(snap, TL_TS_MIN, TL_TS_MIN + 1, &it);
    size_t in_range = f087_records(range_st, it);
    tl_status_t valid_st = tl_validate(snap);
    tl_snapshot_release(snap);

    TEST_ASSERT_EQ(want_min ? 1 : 0, in_point);
    TEST_ASSERT_EQ(want_min ? 1 : 0, in_equal);
    TEST_ASSERT_EQ(want_min ? 1 : 0, in_range);
    TEST_ASSERT_STATUS(TL_OK, min_st);
    TEST_ASSERT_EQ(want_min ? TL_TS_MIN : want_next ? TL_TS_MIN + 1 : 10, min);
    TEST_ASSERT_STATUS(TL_EOF, below_st);          /* nothing below the domain */
    TEST_ASSERT_STATUS(want_min ? TL_OK : TL_EOF, prev_st);
    if (want_min) {
        TEST_ASSERT_EQ(TL_TS_MIN, prev);
    }
    TEST_ASSERT_STATUS(TL_OK, next_st);
    TEST_ASSERT_EQ(want_next ? TL_TS_MIN + 1 : 10, next);
    TEST_ASSERT_STATUS(TL_EOF, empty_st);
    TEST_ASSERT_STATUS(TL_OK, until_st);
    TEST_ASSERT_STATUS(want_min ? TL_OK : TL_EOF, first_st);
    if (want_min) {
        TEST_ASSERT_EQ(TL_TS_MIN, rec.ts);
        TEST_ASSERT_EQ_U64(1, rec.handle);
    }
    TEST_ASSERT_STATUS(TL_EOF, end_st);
    TEST_ASSERT_STATUS(TL_OK, count_st);
    TEST_ASSERT_EQ_U64(want_min ? 1 : 0, count);
    TEST_ASSERT_STATUS(TL_OK, valid_st);
}

/* Flushes, then compacts until no work is due. */
static void f087_ts_min_compact(tl_timelog_t* tl) {
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
    TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));
    tl_status_t st;
    while ((st = tl_maint_step(tl)) == TL_OK) {}
    TEST_ASSERT_STATUS(TL_EOF, st);
    tl_stats_t s = func_stats(tl);
    TEST_ASSERT_MSG(s.segments_l1 >= 1 && s.segments_l0 == 0 && s.tombstone_count == 0,
                    "trigger not reached: the data is not in L1, or a tombstone is left");
}

/* F-087 (TL_TS_MIN through the public API; the first record numpy's NaT stores):
 * a record at TL_TS_MIN appended, flushed, compacted and read back through
 * tl_prev_ts and tl_iter_until, then deleted by [TL_TS_MIN, x): first pending
 * (the tombstone hides it), then physically. An explicit window: the bottom
 * window is the shape under test (f024's rounds pin the compaction itself). */
static void f087_ts_min_end_to_end(tl_ts_t window_origin) {
    tl_config_t cfg;
    tl_config_init_defaults(&cfg);
    cfg.maintenance_mode = TL_MAINT_DISABLED;
    cfg.window_size = 3600000;
    cfg.window_origin = window_origin;

    tl_timelog_t* tl = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
    tl_record_t first[2] = { { TL_TS_MIN, 1 }, { TL_TS_MIN + 1, 2 } };   /* one write form each */
    TEST_ASSERT_STATUS(TL_OK, window_origin == 0 ? tl_append_batch(tl, first, 2, 0) : tl_append(tl, TL_TS_MIN, 1));
    if (window_origin != 0) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, TL_TS_MIN + 1, 2));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 10, 3));
    f087_ts_min_reads(tl, true, true);       /* in the memtable */
    f087_ts_min_compact(tl);
    f087_ts_min_reads(tl, true, true);       /* in L1 */

    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, TL_TS_MIN));   /* empty: a no-op */
    f087_ts_min_reads(tl, true, true);

    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, TL_TS_MIN, TL_TS_MIN + 1));
    f087_ts_min_reads(tl, false, true);      /* pending: only the record at TL_TS_MIN goes */
    f087_ts_min_compact(tl);
    f087_ts_min_reads(tl, false, true);      /* physically gone */

    TEST_ASSERT_STATUS(TL_OK, tl_delete_before(tl, 5));
    f087_ts_min_reads(tl, false, false);
    f087_ts_min_compact(tl);
    f087_ts_min_reads(tl, false, false);

    uint64_t count = 0;
    TEST_ASSERT_STATUS(TL_OK, tl_count(tl, &count));
    TEST_ASSERT_EQ_U64(1, count);
    tl_close(tl);
}

TEST_DECLARE(f087_ts_min_end_to_end_origin_zero) {
    f087_ts_min_end_to_end(0);
}

TEST_DECLARE(f087_ts_min_end_to_end_origin_1000) {
    f087_ts_min_end_to_end(1000);
}

/* F-023: non-zero origin: ts - origin overflowed for a tombstone from
 * TL_TS_MIN (origin > 0) and for a record near TL_TS_MAX (TL_TS_MAX - 1, the
 * largest stamp, D5) or a tombstone end at TL_TS_MAX (origin < 0), and
 * selection failed with TL_EOVERFLOW. */
TEST_DECLARE(f023_compact_nonzero_origin_at_domain_edges) {
    compact_window_rounds(0, 1000, 0, 0.0, 5, 5000, TL_TS_MIN, 100);
    compact_window_rounds(0, -1000, 0, 0.0, 5, TL_TS_MAX - 1, 0, 0);
    compact_window_rounds(0, -1000, 0, 0.0, 5, 5000, 2000000, TL_TS_MAX);
}

/* F-153: window_origin needs no bound: the origins at the ends of the int64
 * range compact like any other (v1.4.0 never compacted them). */
TEST_DECLARE(f153_compact_extreme_window_origin) {
    compact_window_rounds(0, TL_TS_MAX, 0, 0.0, 5, TL_TS_MAX - 1, TL_TS_MIN, 100);
    compact_window_rounds(0, TL_TS_MIN, 0, 0.0, 5, TL_TS_MIN, 2000000, TL_TS_MAX);
}

/* F-027: a top window that started exactly at TL_TS_MAX, compacted alone: its
 * L1 segment was not re-selected, and the next compaction failed (TL_EINVAL).
 * D5 stores no record there any more; the top window a record reaches now ends
 * exactly at TL_TS_MAX ([TL_TS_MAX - 1, TL_TS_MAX) and [TL_TS_MAX - 1024,
 * TL_TS_MAX)). An input with a lower timestamp hides it, so no ordinary
 * records here. */
TEST_DECLARE(f027_compact_top_window_at_ts_max) {
    compact_window_rounds(1, 0, 0, 0.0, 0, TL_TS_MAX - 1, 0, 0);
    compact_window_rounds(1024, 1023, 0, 0.0, 0, TL_TS_MAX - 1, 0, 0);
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

/* True if the log holds exactly (100, 1) (150, 4) (200, 2) (250, 5) (300, 3). */
static bool f069_rows_intact(tl_timelog_t* tl) {
    static const tl_record_t want[] = {{100, 1}, {150, 4}, {200, 2}, {250, 5}, {300, 3}};
    tl_snapshot_t* snap = NULL;
    if (tl_snapshot_acquire(tl, &snap) != TL_OK) {
        return false;
    }
    tl_iter_t* it = NULL;
    bool ok = tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
    size_t n = 0;
    tl_record_t rec;
    while (ok && tl_iter_next(it, &rec) == TL_OK) {
        ok = n < 5 && rec.ts == want[n].ts && rec.handle == want[n].handle;
        n++;
    }
    if (it != NULL) {
        tl_iter_destroy(it);
    }
    tl_snapshot_release(snap);
    return ok && n == 5;
}

/* F-069: an allocation failure anywhere in an explicit compaction step (the
 * merge or the publish) changes no record and keeps the request armed: every
 * row stays, and tl_maint_step alone, with no new tl_compact, then compacts.
 * Each allocation of the step fails in turn, on a fresh log, until the step
 * needs fewer allocations than k. The old test failed one allocation of the
 * merge and asserted nothing when its injection missed; a compaction that
 * wiped the data on ENOMEM, and one that dropped the request, passed it. */
TEST_DECLARE(f069_compaction_enomem_sweep) {
    size_t failures = 0;
    bool swept = false;
    for (size_t k = 1; k < 1000 && !swept; k++) {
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
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 100, 1));   /* two overlapping L0 segments */
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 200, 2));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 300, 3));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 150, 4));
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, 250, 5));
        TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));
        TEST_ASSERT_STATUS(TL_OK, tl_compact(tl));

        fail_ctx.alloc_count = 0;
        fail_ctx.fail_after_n = k;
        tl_status_t st = tl_maint_step(tl);
        fail_ctx.fail_after_n = 0;
        swept = !fail_ctx.failed;   /* k is past the step's last allocation */
        failures += (st == TL_ENOMEM);
        bool kept = f069_rows_intact(tl);
        tl_status_t end = func_drain(tl);
        tl_stats_t s = func_stats(tl);
        bool after = f069_rows_intact(tl);
        tl_close(tl);

        TEST_ASSERT(st == TL_OK || st == TL_ENOMEM);
        TEST_ASSERT_MSG(kept, "a failed compaction step changed the records");
        TEST_ASSERT_STATUS(TL_EOF, end);
        TEST_ASSERT_EQ_U64(0, s.segments_l0);   /* the request survived the failure */
        TEST_ASSERT(s.segments_l1 > 0);
        TEST_ASSERT_MSG(after, "the retried compaction changed the records");
    }
    TEST_ASSERT_MSG(swept, "trigger not reached: the sweep never passed the step's allocations");
    TEST_ASSERT_MSG(failures > 0, "trigger not reached: no allocation failure reached the caller");
}

/* True if the log reads the timestamps want[0, n) in order and every page of
 * its L1 segments has one holder: with no snapshot held, a reference that a
 * failed build kept shows as a count above 1. */
static bool f069_reads_held_once(tl_timelog_t* tl, const tl_ts_t* want, size_t n) {
    const tl_manifest_t* m = tl->manifest;
    bool ok = true;
    for (uint32_t i = 0; ok && i < tl_manifest_l1_count(m); i++) {
        const tl_segment_t* seg = tl_manifest_l1_get(m, i);
        for (uint32_t p = 0; ok && p < seg->page_count; p++) {
            ok = tl_atomic_load_relaxed_u32(&seg->catalog.pages[p].page->refcnt) == 1;
        }
    }
    tl_snapshot_t* snap = NULL;
    tl_iter_t* it = NULL;
    ok = ok && tl_snapshot_acquire(tl, &snap) == TL_OK;
    ok = ok && tl_validate(snap) == TL_OK && tl_iter_since(snap, TL_TS_MIN, &it) == TL_OK;
    size_t i = 0;
    tl_record_t rec;
    while (ok && tl_iter_next(it, &rec) == TL_OK) {
        ok = i < n && rec.ts == want[i];
        i++;
    }
    if (it != NULL) {
        tl_iter_destroy(it);
    }
    if (snap != NULL) {
        tl_snapshot_release(snap);
    }
    return ok && i == n;
}

/* One scenario of f069_sharing_compaction_enomem_sweep, unarmed: a window's L1
 * segment of 16-record pages, then L0 records that a pending compaction merges
 * while it keeps pages. 'A': 40 records (a short last page), 30 past them: the
 * two full pages kept. 'B': 32 records, 30 past them: every page kept, new
 * pages added. 'C': 32, then 10 past them flushed and deleted: the segment
 * stays as it is. 'D': 32, a late record in page 1 and 5 past them: page 0
 * kept. want[0, *n) gets the timestamps the log must read. */
static tl_status_t f069_sharing_setup(tl_timelog_t* tl, char sc, tl_ts_t* want, size_t* n) {
    tl_status_t st = TL_OK;
    *n = 0;
    for (tl_ts_t ts = 100; ts < (sc == 'A' ? 140 : 132) && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        want[(*n)++] = ts;
    }
    st = (st == TL_OK) ? tl_flush(tl) : st;
    st = (st == TL_OK) ? func_compact_to_quiescence(tl) : st;
    st = (st == TL_EOF) ? TL_OK : st;
    tl_ts_t from = (sc == 'D') ? 300 : 200;
    tl_ts_t past = (sc == 'A' || sc == 'B') ? 30 : (sc == 'C') ? 10 : 5;
    for (tl_ts_t ts = from; ts < from + past && st == TL_OK; ts++) {
        st = tl_append(tl, ts, (tl_handle_t)(ts + 1));
        want[*n] = ts;
        *n += (sc != 'C');
    }
    if (sc == 'C') {
        st = (st == TL_OK) ? tl_flush(tl) : st;
        st = (st == TL_OK) ? tl_delete_range(tl, from, from + past) : st;
    }
    if (sc == 'D' && st == TL_OK) {
        st = tl_append(tl, 120, 1120);   /* a twin of record 120, in page 1 */
        memmove(want + 21, want + 20, (*n - 20) * sizeof(*want));
        want[20] = 120;
        (*n)++;
    }
    st = (st == TL_OK) ? tl_flush(tl) : st;
    return (st == TL_OK) ? tl_compact(tl) : st;
}

/* F-069 over the page-sharing paths of compaction (F-103, cp6b-c-5): an
 * allocation failure anywhere in a step that keeps pages (the merge, the page
 * list build after it took its kept pages, the release of a segment that
 * stays, the publish) changes no record, leaks no page reference and keeps the
 * request armed. For each scenario every allocation of the step fails in
 * turn, on a fresh log; the retried step then shares the old page 0. LSan
 * (Debug builds) sees a leaked page at exit. */
TEST_DECLARE(f069_sharing_compaction_enomem_sweep) {
    for (const char* sc = "ABCD"; *sc != '\0'; sc++) {
        size_t failures = 0;
        size_t shared = 0;
        size_t k = 1;
        bool swept = false;
        for (; k < 1000 && !swept; k++) {
            func_targeted_fail_ctx_t fail_ctx = {0};
            tl_config_t cfg;
            tl_config_init_defaults(&cfg);
            cfg.maintenance_mode = TL_MAINT_DISABLED;
            cfg.window_size = 1000;
            cfg.target_page_bytes = 256;   /* 16 records per page */
            cfg.allocator.ctx = &fail_ctx;
            cfg.allocator.malloc_fn = func_targeted_fail_malloc;
            cfg.allocator.calloc_fn = func_targeted_fail_calloc;
            cfg.allocator.realloc_fn = func_targeted_fail_realloc;
            cfg.allocator.free_fn = func_targeted_fail_free;

            tl_timelog_t* tl = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_open(&cfg, &tl));
            tl_ts_t want[80];
            size_t n = 0;
            TEST_ASSERT_STATUS(TL_OK, f069_sharing_setup(tl, *sc, want, &n));
            TEST_ASSERT_MSG(tl_manifest_l1_count(tl->manifest) == 1 && tl_manifest_l0_count(tl->manifest) > 0,
                            "trigger not reached: no L1 segment and L0 records to compact");
            uintptr_t p0 = (uintptr_t)tl_manifest_l1_get(tl->manifest, 0)->catalog.pages[0].page;

            fail_ctx.alloc_count = 0;
            fail_ctx.fail_after_n = k;
            tl_status_t st = tl_maint_step(tl);
            fail_ctx.fail_after_n = 0;
            swept = !fail_ctx.failed;   /* k is past the step's last allocation */
            failures += (st == TL_ENOMEM);
            bool kept = f069_reads_held_once(tl, want, n);
            tl_status_t end = func_drain(tl);
            bool after = f069_reads_held_once(tl, want, n);
            uint32_t l0 = tl_manifest_l0_count(tl->manifest);
            shared += tl_manifest_l1_count(tl->manifest) == 1 &&
                      (uintptr_t)tl_manifest_l1_get(tl->manifest, 0)->catalog.pages[0].page == p0;
            tl_close(tl);

            TEST_ASSERT(st == TL_OK || st == TL_ENOMEM);
            TEST_ASSERT_MSG(kept, "a failed sharing compaction changed the records or kept a page reference");
            TEST_ASSERT_STATUS(TL_EOF, end);
            TEST_ASSERT_EQ(0, (long long)l0);   /* the request survived the failure */
            TEST_ASSERT_MSG(after, "the retried sharing compaction changed the records or kept a page reference");
        }
        TEST_ASSERT_MSG(swept, "trigger not reached: the sweep never passed the step's allocations");
        TEST_ASSERT_MSG(failures > 0, "trigger not reached: no allocation failure reached the caller");
        TEST_ASSERT_MSG(shared == k - 1, "F-103: a retried compaction did not keep the old segment's first page");
    }
}

/* F-106 (plan-a-13): tl_max_ts and tl_prev_ts search with counts, and a count
 * that fails fails the call: it never reads as TL_EOF or as another record.
 * Each allocation of the call fails in turn, on a fresh snapshot of one log
 * whose deletes come from two sources, an L0 segment and the memtable, so a
 * count over them builds a tombstone set. The records sit in an L0 segment of
 * their own, so the deletes cover the last stored record, where the search
 * starts (cp7-b-2), and both reach the windows that hold the answer. */
TEST_DECLARE(f106_backward_navigation_returns_a_count_error) {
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
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        TEST_ASSERT_STATUS(TL_OK, tl_append(tl, ts, (tl_handle_t)ts + 1));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                   /* the records in L0 */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 90, 200));
    TEST_ASSERT_STATUS(TL_OK, tl_flush(tl));                   /* a delete in another L0 segment */
    TEST_ASSERT_STATUS(TL_OK, tl_delete_range(tl, 90, 95));    /* a delete in the memtable, next to 89 */

    size_t failures = 0;
    char msg[200];
    for (int op = 0; op < 2; op++) {
        const char* name = (op == 0) ? "tl_max_ts" : "tl_prev_ts(150)";
        bool swept = false;
        for (size_t k = 1; k < 1000 && !swept; k++) {
            tl_snapshot_t* snap = NULL;
            TEST_ASSERT_STATUS(TL_OK, tl_snapshot_acquire(tl, &snap));
            tl_ts_t ts = -1;
            fail_ctx.alloc_count = 0;
            fail_ctx.failed = false;
            fail_ctx.fail_after_n = k;
            tl_status_t st = (op == 0) ? tl_max_ts(snap, &ts) : tl_prev_ts(snap, 150, &ts);
            fail_ctx.fail_after_n = 0;
            swept = !fail_ctx.failed;   /* k is past the call's last allocation */
            failures += (st == TL_ENOMEM);
            tl_snapshot_release(snap);
            snprintf(msg, sizeof(msg), "F-106: %s with allocation %zu failing gave %s %lld, want TL_ENOMEM or 89",
                     name, k, tl_strerror(st), (long long)ts);
            TEST_ASSERT_MSG(st == TL_ENOMEM ? fail_ctx.failed : (st == TL_OK && ts == 89), msg);
        }
        snprintf(msg, sizeof(msg), "trigger not reached: the sweep never passed the allocations of %s", name);
        TEST_ASSERT_MSG(swept, msg);
    }
    tl_close(tl);
    TEST_ASSERT_MSG(failures > 0, "trigger not reached: no allocation failure reached the caller");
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
    RUN_TEST(f157_unsorted_batch_memory);
    RUN_TEST(f043_capture_after_append_shares_the_run);
    RUN_TEST(f043_snapshots_keep_their_run_across_growth_and_seal);
    RUN_TEST(f043_capture_after_a_delete_shares_the_tombstones);
    RUN_TEST(f043_deletes_drop_the_cached_memview);
    RUN_TEST(f161_flush_frees_the_cached_memrun);
    RUN_TEST(f161_capture_overtaken_by_a_pop_or_delete_is_not_cached);
    RUN_TEST(f108_seal_fits_the_run);
    RUN_TEST(f089_l1_fast_paths_match_iteration);
    RUN_TEST(f089_reads_visit_as_many_l1_segments_at_500_as_at_8000);
    RUN_TEST(f089_counts_after_a_later_compaction_visit_as_many_l1_segments_at_500_as_at_8000);
    RUN_TEST(f089_open_ended_reads_allocate_as_much_at_500_as_at_8000_l1_segments);
    RUN_TEST(f089_l1_reads_with_pending_deletes_match_a_model);
    RUN_TEST(f089_l1_source_takes_each_segments_watermark);
    RUN_TEST(f233_bounded_reads_drop_as_many_records_after_another_window_is_compacted);
    RUN_TEST(f352_a_finished_l1_source_does_not_stop_a_skip);
    RUN_TEST(f352_an_l1_segment_the_read_is_inside_does_not_stop_a_skip);
    RUN_TEST(f049_point_lookup_streams_many_duplicates);
    RUN_TEST(f049_point_lookup_is_eager_up_to_its_cap);
    RUN_TEST(f109_reads_make_no_calloc);
    RUN_TEST(f102_reads_walk_as_many_tombstones_at_10k_as_at_100k);
    RUN_TEST(f102_narrow_reads_copy_no_pending_tombstones);
    RUN_TEST(f102_unclipped_deletes_match_a_model);
    RUN_TEST(f102_counts_check_only_the_memtable_records_under_a_delete);
    RUN_TEST(func_stats_active_memtable_filtered);

    /* Timestamp navigation tests (3 tests) */
    RUN_TEST(func_min_max_ts_basic);
    RUN_TEST(func_min_max_ts_empty);
    RUN_TEST(func_next_prev_ts_basic);
    RUN_TEST(func_next_ts_at_ts_max_eof);
    RUN_TEST(f106_backward_navigation_costs_as_much_at_500_as_at_8000_records);
    RUN_TEST(f106_prev_ts_and_max_ts_match_iteration);
    RUN_TEST(f106_max_ts_counts_from_the_largest_stored_record);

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
    RUN_TEST(f137_compaction_safety_valve);
    RUN_TEST(f118_background_worker_liveness);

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

    /* Window grid tests - L1 non-overlap, grid freeze, L1 selection, window edges */
    RUN_TEST(func_compact_c10_l1_nonoverlap_preserved);
    RUN_TEST(f118_adaptive_grid_freeze);
    RUN_TEST(f118_compact_l1_selection_by_window);
    RUN_TEST(f024_compact_record_in_lowest_window);
    RUN_TEST(f087_ts_min_end_to_end_origin_zero);
    RUN_TEST(f087_ts_min_end_to_end_origin_1000);
    RUN_TEST(f023_compact_nonzero_origin_at_domain_edges);
    RUN_TEST(f153_compact_extreme_window_origin);
    RUN_TEST(f027_compact_top_window_at_ts_max);
    RUN_TEST(f110_compact_window1_capped_open_delete);
    RUN_TEST(f025_delete_debt_scan_at_top_window_id);
    RUN_TEST(f155_explicit_compact_with_cap_completes);
    RUN_TEST(f155_background_compact_with_cap_completes);

    /* Failure handling tests - use allocator hooks */
    RUN_TEST(func_flush_build_survives_enomem);
    RUN_TEST(f022_failed_delete_changes_nothing);
    RUN_TEST(f069_compaction_enomem_sweep);
    RUN_TEST(f069_sharing_compaction_enomem_sweep);
    RUN_TEST(f106_backward_navigation_returns_a_count_error);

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
