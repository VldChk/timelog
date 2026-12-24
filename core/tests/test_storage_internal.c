/*===========================================================================
 * test_storage_internal.c - Storage Layer Internal Tests
 *
 * These tests verify internal invariants and internal API behavior for
 * the storage layer: windows, pages, catalogs, segments, and manifests.
 *
 * CLASSIFICATION: Internal
 * These are IMPLEMENTATION tests, not SPEC tests.
 *
 * If these tests fail, the cause could be:
 * 1. A bug in the implementation (likely)
 * 2. An intentional internal refactor (update test accordingly)
 *
 * These tests do NOT verify public API contracts - see test_functional.c.
 *===========================================================================*/

#include "test_harness.h"
#include "timelog/timelog.h"

/* Internal headers - NOT public API */
#include "internal/tl_alloc.h"
#include "internal/tl_intervals.h"
#include "tl_window.h"
#include "tl_page.h"
#include "tl_segment.h"
#include "tl_manifest.h"
#include "tl_segment_range.h"
#include "tl_count.h"

#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

static tl_status_t test_segment_build_l0(tl_alloc_ctx_t* alloc,
                                          const tl_record_t* records,
                                          size_t record_count,
                                          const tl_interval_t* tombstones,
                                          size_t tombstones_len,
                                          size_t target_page_bytes,
                                          uint32_t generation,
                                          tl_segment_t** out) {
    tl_seq_t applied_seq = (generation == 0) ? 1 : (tl_seq_t)generation;
    return tl_segment_build_l0(alloc, records, record_count,
                               tombstones, tombstones_len,
                               target_page_bytes, generation, applied_seq, out);
}

static tl_status_t test_segment_build_l1(tl_alloc_ctx_t* alloc,
                                          const tl_record_t* records,
                                          size_t record_count,
                                          size_t target_page_bytes,
                                          tl_ts_t window_start,
                                          tl_ts_t window_end,
                                          bool window_end_unbounded,
                                          uint32_t generation,
                                          tl_segment_t** out) {
    tl_seq_t applied_seq = (generation == 0) ? 1 : (tl_seq_t)generation;
    return tl_segment_build_l1(alloc, records, record_count,
                               target_page_bytes, window_start, window_end,
                               window_end_unbounded, generation, applied_seq, out);
}

#define tl_segment_build_l0 test_segment_build_l0
#define tl_segment_build_l1 test_segment_build_l1

/*===========================================================================
 * Window Mapping Tests (Internal API)
 *
 * These test the internal window ID calculation and bounds functions.
 * Window mapping is an implementation detail of how timestamps are
 * partitioned into L1 segments.
 *===========================================================================*/

TEST_DECLARE(storage_window_default_size) {
    TEST_ASSERT_EQ(TL_WINDOW_1H_S, tl_window_default_size(TL_TIME_S));
    TEST_ASSERT_EQ(TL_WINDOW_1H_MS, tl_window_default_size(TL_TIME_MS));
    TEST_ASSERT_EQ(TL_WINDOW_1H_US, tl_window_default_size(TL_TIME_US));
    TEST_ASSERT_EQ(TL_WINDOW_1H_NS, tl_window_default_size(TL_TIME_NS));
}

/* Unknown enum returns safe default */
TEST_DECLARE(storage_window_default_size_unknown_enum) {
    /* Invalid enum value should return safe default (1 hour in seconds) */
    TEST_ASSERT_EQ(TL_WINDOW_1H_S, tl_window_default_size((tl_time_unit_t)99));
    TEST_ASSERT_EQ(TL_WINDOW_1H_S, tl_window_default_size((tl_time_unit_t)-1));
}

TEST_DECLARE(storage_window_id_positive) {
    /* ts = 25, size = 10, origin = 0 => window_id = 2 */
    int64_t id;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(25, 10, 0, &id));
    TEST_ASSERT_EQ(2, id);
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(5, 10, 0, &id));
    TEST_ASSERT_EQ(0, id);
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(10, 10, 0, &id));
    TEST_ASSERT_EQ(1, id);
}

TEST_DECLARE(storage_window_id_negative) {
    /* Floor division is required for negative timestamps */
    /* ts = -1, size = 10, origin = 0 => floor(-1/10) = -1 */
    int64_t id;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(-1, 10, 0, &id));
    TEST_ASSERT_EQ(-1, id);
}

TEST_DECLARE(storage_window_id_negative_exact) {
    /* ts = -10, size = 10, origin = 0 => floor(-10/10) = -1 */
    int64_t id;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(-10, 10, 0, &id));
    TEST_ASSERT_EQ(-1, id);
}

TEST_DECLARE(storage_window_id_negative_past) {
    /* ts = -11, size = 10, origin = 0 => floor(-11/10) = -2 (C would give -1) */
    int64_t id;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(-11, 10, 0, &id));
    TEST_ASSERT_EQ(-2, id);
}

TEST_DECLARE(storage_window_id_at_origin) {
    int64_t id;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(0, 10, 0, &id));
    TEST_ASSERT_EQ(0, id);

    /* Ids are numbered from the reduced origin (100 mod 10 = 0). The grid is
     * the same: a timestamp equal to the origin starts a window. */
    tl_ts_t start, end;
    bool unbounded;
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(100, 10, 100, &id));
    TEST_ASSERT_EQ(10, id);
    tl_window_bounds(id, 10, 100, &start, &end, &unbounded);
    TEST_ASSERT_EQ(100, start);
    TEST_ASSERT_EQ(110, end);
    TEST_ASSERT(!unbounded);
}

TEST_DECLARE(storage_window_bounds_basic) {
    tl_ts_t start, end;
    bool unbounded;
    tl_window_bounds(2, 10, 0, &start, &end, &unbounded);
    TEST_ASSERT_EQ(20, start);
    TEST_ASSERT_EQ(30, end);
    TEST_ASSERT(!unbounded);
}

TEST_DECLARE(storage_window_bounds_negative_id) {
    tl_ts_t start, end;
    bool unbounded;
    tl_window_bounds(-1, 10, 0, &start, &end, &unbounded);
    TEST_ASSERT_EQ(-10, start);
    TEST_ASSERT_EQ(0, end);
    TEST_ASSERT(!unbounded);
}

TEST_DECLARE(storage_window_ts_max_unbounded) {
    /* Window containing TL_TS_MAX should be unbounded */
    tl_ts_t start, end;
    bool unbounded;
    int64_t id;
    /* Large window size that would overflow when added to start near TS_MAX */
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(TL_TS_MAX, 1000, 0, &id));
    tl_window_bounds(id, 1000, 0, &start, &end, &unbounded);
    TEST_ASSERT(unbounded);
    TEST_ASSERT_EQ(TL_TS_MAX, end);
}

/* F-351: an id past the last window's names no timestamp. Its window is
 * empty, as one below the range is; it was reported as [TL_TS_MAX, +inf). */
TEST_DECLARE(f351_window_above_the_range_is_empty) {
    tl_ts_t start, end;
    bool unbounded;
    tl_window_bounds(2, (tl_ts_t)1 << 62, 0, &start, &end, &unbounded);      /* ids 0 and 1 hold the range's top */
    TEST_ASSERT(start == end && !unbounded);
    tl_window_bounds(922337203685477581LL, 10, 3, &start, &end, &unbounded); /* one past the last id */
    TEST_ASSERT(start == end && !unbounded);
    tl_window_bounds(922337203685477580LL, 10, 3, &start, &end, &unbounded); /* the last id: unbounded, as before */
    TEST_ASSERT(start == TL_TS_MAX - 4 && end == TL_TS_MAX && unbounded);
}

TEST_DECLARE(storage_window_id_overflow_underflow) {
    int64_t id;
    tl_ts_t start, end;
    bool unbounded;

    /* ts - origin does not fit in int64: the id is still computed (a failure
     * here used to disable compaction for good) and names the exact window,
     * clipped to the int64 range. */
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(INT64_MAX, 1000, INT64_MIN, &id));
    tl_window_bounds(id, 1000, INT64_MIN, &start, &end, &unbounded);
    TEST_ASSERT(unbounded);
    TEST_ASSERT_EQ(INT64_MAX - 615, start);     /* INT64_MIN + k*1000 <= INT64_MAX */

    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(INT64_MIN, 1000, INT64_MAX, &id));
    tl_window_bounds(id, 1000, INT64_MAX, &start, &end, &unbounded);
    TEST_ASSERT(!unbounded);
    TEST_ASSERT_EQ(INT64_MIN, start);
    TEST_ASSERT_EQ(INT64_MIN + 615, end);       /* INT64_MAX - k*1000 > INT64_MIN */

    /* Valid edge case: ts = 0, origin = 0 => should work */
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(0, 1000, 0, &id));
    TEST_ASSERT_EQ(0, id);

    /* Valid edge case: large but valid subtraction */
    TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(INT64_MAX, 1000, 0, &id));
}

/* The window helpers are total and consistent over the whole int64 domain:
 * every ts has a window, that window's bounds contain it, and neighbouring
 * windows tile without gap or overlap - also at TL_TS_MIN / TL_TS_MAX and
 * for origins where ts - origin does not fit in int64. */
TEST_DECLARE(f023_f024_window_grid_total_and_consistent) {
    static const struct { tl_ts_t size, origin; } grids[] = {
        {1, 0}, {1, 1}, {1, -1}, {1, INT64_MAX}, {1, INT64_MIN},
        {10, 0}, {1000, 137}, {3600, -5000}, {3600000, 0}, {1024, 1023},
        {(tl_ts_t)1 << 62, 0}, {INT64_MAX, 0}, {INT64_MAX, INT64_MAX},
        {INT64_MAX, INT64_MIN}, {1000, INT64_MAX}, {1000, INT64_MIN},
        {1000, (tl_ts_t)1 << 62}, {1000, -((tl_ts_t)1 << 62)},
    };
    static const tl_ts_t probes[] = {   /* ascending */
        TL_TS_MIN, TL_TS_MIN + 1, TL_TS_MIN + 999, TL_TS_MIN + 1000,
        TL_TS_MIN + 3600000, -((tl_ts_t)1 << 62) - 1, -((tl_ts_t)1 << 62),
        -5001, -5000, -1001, -1000, -1, 0, 1, 136, 137, 999, 1000, 1023, 1024,
        ((tl_ts_t)1 << 62) - 1, (tl_ts_t)1 << 62, TL_TS_MAX - 5000,
        TL_TS_MAX - 1000, TL_TS_MAX - 1, TL_TS_MAX,
    };

    for (size_t g = 0; g < sizeof(grids) / sizeof(grids[0]); g++) {
        tl_ts_t w = grids[g].size, o = grids[g].origin;
        int64_t prev_id = INT64_MIN;

        for (size_t p = 0; p < sizeof(probes) / sizeof(probes[0]); p++) {
            tl_ts_t ts = probes[p], start, end, nstart, nend;
            bool unbounded, nunbounded;
            int64_t id, nid;

            TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(ts, w, o, &id));
            TEST_ASSERT(id >= prev_id);                     /* monotone */
            prev_id = id;

            /* ts lies in its own window; TL_TS_MIN therefore starts the
             * lowest window and TL_TS_MAX is in the unbounded one. */
            tl_window_bounds(id, w, o, &start, &end, &unbounded);
            TEST_ASSERT(start <= ts);
            TEST_ASSERT(unbounded ? (end == TL_TS_MAX) : (ts < end));

            /* Exact grid: no window is wider than the window size, and only
             * the clipped first and last ones are narrower. */
            if (unbounded) {
                TEST_ASSERT((uint64_t)TL_TS_MAX - (uint64_t)start < (uint64_t)w);
            } else if (start == TL_TS_MIN) {
                TEST_ASSERT((uint64_t)end - (uint64_t)start <= (uint64_t)w);
            } else {
                TEST_ASSERT_EQ(w, end - start);
            }

            if (!unbounded) {       /* next window starts where this ends */
                TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(end, w, o, &nid));
                TEST_ASSERT_EQ(id + 1, nid);
                tl_window_bounds(nid, w, o, &nstart, &nend, &nunbounded);
                TEST_ASSERT_EQ(end, nstart);
            }
            if (start > TL_TS_MIN) { /* previous window ends where this starts */
                TEST_ASSERT_STATUS(TL_OK, tl_window_id_for_ts(start - 1, w, o, &nid));
                TEST_ASSERT_EQ(id - 1, nid);
            }
        }
    }
}

/* window_size <= 0 should return TL_EINVAL or safe values. */
TEST_DECLARE(storage_window_id_zero_size_invalid) {
    int64_t id;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_window_id_for_ts(100, 0, 0, &id));
}

TEST_DECLARE(storage_window_id_negative_size_invalid) {
    int64_t id;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_window_id_for_ts(100, -10, 0, &id));
}

TEST_DECLARE(storage_window_bounds_zero_size_degenerate) {
    tl_ts_t start, end;
    bool unbounded;

    /* window_size = 0 should return degenerate window [origin, origin) */
    tl_window_bounds(5, 0, 100, &start, &end, &unbounded);
    TEST_ASSERT_EQ(100, start);
    TEST_ASSERT_EQ(100, end);
    TEST_ASSERT(!unbounded);
}

TEST_DECLARE(storage_window_bounds_negative_size_degenerate) {
    tl_ts_t start, end;
    bool unbounded;

    /* window_size < 0 should return degenerate window [origin, origin) */
    tl_window_bounds(5, -10, 50, &start, &end, &unbounded);
    TEST_ASSERT_EQ(50, start);
    TEST_ASSERT_EQ(50, end);
    TEST_ASSERT(!unbounded);
}

/* True if ts's window on g is [start, end), or [start, +inf) when unbounded. */
static bool grid_window_is(const tl_grid_t* g, tl_ts_t ts, tl_ts_t start, tl_ts_t end, bool unbounded) {
    tl_ts_t s = 0, e = 0;
    bool u = !unbounded;
    tl_grid_window(g, ts, &s, &e, &u);
    return s == start && e == end && u == unbounded;
}

/* F-104 (CP6d): the window grid. One epoch is the plain grid, the window of
 * TL_TS_MIN clipped there and the window of TL_TS_MAX unbounded. A split adds
 * an epoch of another size over [b, c), aligned at b, and resumes the old
 * grid at c; a window over an epoch's end ends at the next epoch's start,
 * even an unbounded one. A split at TL_TS_MIN makes a new epoch 0, aligned at
 * c. Spans add up across epochs and saturate. The grid holds TL_GRID_MAX
 * epochs; a split past them leaves its output unwritten. */
TEST_DECLARE(f104_the_grid_maps_and_splits) {
    tl_grid_t g, s, t;
    tl_grid_init(&g, 100, 0);
    TEST_ASSERT_EQ(1, (long long)g.n);
    TEST_ASSERT(grid_window_is(&g, 250, 200, 300, false));
    TEST_ASSERT(grid_window_is(&g, TL_TS_MIN, TL_TS_MIN, TL_TS_MIN + 8, false));
    TEST_ASSERT(grid_window_is(&g, TL_TS_MAX, TL_TS_MAX - 7, TL_TS_MAX, true));

    TEST_ASSERT(tl_grid_split(&g, 250, 1000, true, 10, &s));
    TEST_ASSERT_EQ(3, (long long)s.n);
    TEST_ASSERT_EQ(0, s.origin);
    TEST_ASSERT(grid_window_is(&s, 240, 200, 250, false));   /* ends at the next epoch's start */
    TEST_ASSERT(grid_window_is(&s, 250, 250, 260, false));
    TEST_ASSERT(grid_window_is(&s, 999, 990, 1000, false));
    TEST_ASSERT(grid_window_is(&s, 1000, 1000, 1100, false)); /* the old grid again */
    TEST_ASSERT(grid_window_is(&s, TL_TS_MAX, TL_TS_MAX - 7, TL_TS_MAX, true));
    TEST_ASSERT_EQ_U64(77, tl_grid_span(&s, 200, 1099));        /* 1 + 75 + 1 */
    TEST_ASSERT_EQ_U64(1, tl_grid_span(&s, 260, 265));
    TEST_ASSERT_EQ(1, (long long)tl_grid_epoch(&s, 999));

    TEST_ASSERT(tl_grid_split(&g, TL_TS_MAX - 5, TL_TS_MAX, false, 2, &t));
    TEST_ASSERT(grid_window_is(&t, TL_TS_MAX - 6, TL_TS_MAX - 7, TL_TS_MAX - 5, false));
    TEST_ASSERT(grid_window_is(&t, TL_TS_MAX, TL_TS_MAX - 1, TL_TS_MAX, true));

    TEST_ASSERT(tl_grid_split(&g, TL_TS_MIN, 1000, true, 7, &t));   /* a new epoch 0, aligned at c */
    TEST_ASSERT_EQ(2, (long long)t.n);
    TEST_ASSERT_EQ(1000, t.origin);
    TEST_ASSERT(grid_window_is(&t, 999, 993, 1000, false));
    TEST_ASSERT(grid_window_is(&t, 990, 986, 993, false));
    TEST_ASSERT(grid_window_is(&t, 1000, 1000, 1100, false));

    tl_grid_t one;
    tl_grid_init(&one, 1, 0);
    TEST_ASSERT_MSG(tl_grid_span(&one, TL_TS_MIN, TL_TS_MAX) == UINT64_MAX,
                    "F-110: a span of 2^64 windows does not saturate");
    TEST_ASSERT(tl_grid_split(&one, 0, TL_TS_MAX, false, 1, &t));
    TEST_ASSERT_EQ_U64((uint64_t)1 << 63, tl_grid_span(&t, TL_TS_MIN, -1));
    TEST_ASSERT_MSG(tl_grid_span(&t, TL_TS_MIN, TL_TS_MAX) == UINT64_MAX,
                    "a span across epochs does not saturate");

    tl_grid_t out[2];   /* room past out[0], so a split past the cap fails on its result alone */
    s = g;
    for (tl_ts_t k = 1; k <= 23; k++) {
        TEST_ASSERT(tl_grid_split(&s, 1000 * k + 100, 1000 * k + 200, true, 10, &out[0]));
        s = out[0];
    }
    TEST_ASSERT_EQ(47, (long long)s.n);
    memset(out, 0xA5, sizeof out);
    memcpy(&t, &out[0], sizeof t);
    TEST_ASSERT_MSG(!tl_grid_split(&s, 100000, 100100, true, 10, &out[0]),
                    "a split past TL_GRID_MAX epochs succeeded");
    TEST_ASSERT(memcmp(&t, &out[0], sizeof t) == 0);
    TEST_ASSERT(tl_grid_split(&s, 100000, TL_TS_MAX, false, 10, &out[0]));
    TEST_ASSERT_EQ(TL_GRID_MAX, (long long)out[0].n);
}

/*===========================================================================
 * Page Tests (Internal API)
 *
 * These test the internal page builder and page structure.
 * Pages are implementation details - the public API exposes iterators.
 *===========================================================================*/

TEST_DECLARE(storage_page_builder_single_page) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_record_t records[5];
    for (int i = 0; i < 5; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    tl_page_t* page = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&alloc, records, 5, &page));
    TEST_ASSERT_NOT_NULL(page);

    TEST_ASSERT_EQ(5, page->count);
    TEST_ASSERT_EQ(0, page->min_ts);
    TEST_ASSERT_EQ(40, page->max_ts);

    tl_page_destroy(page, &alloc);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_page_builder_count_zero) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_page_t* page = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_page_build(&alloc, NULL, 0, &page));
    TEST_ASSERT_NULL(page);

    tl__alloc_destroy(&alloc);
}

/* NULL records with non-zero count returns TL_EINVAL */
TEST_DECLARE(storage_page_builder_null_records_nonzero_count) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_page_t* page = NULL;
    /* NULL records with count > 0 should return TL_EINVAL, not crash */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_page_build(&alloc, NULL, 5, &page));
    TEST_ASSERT_NULL(page);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_page_capacity_tiny_target) {
    /* target_page_bytes < sizeof(tl_page_t) => returns TL_MIN_PAGE_ROWS */
    size_t cap = tl_page_builder_compute_capacity(1);
    TEST_ASSERT_EQ(TL_MIN_PAGE_ROWS, cap);
}

TEST_DECLARE(storage_page_capacity_zero_target) {
    size_t cap = tl_page_builder_compute_capacity(0);
    TEST_ASSERT_EQ(TL_MIN_PAGE_ROWS, cap);
}

TEST_DECLARE(storage_page_lower_bound_found) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_record_t records[5] = {
        {10, 0}, {20, 0}, {30, 0}, {40, 0}, {50, 0}
    };

    tl_page_t* page = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&alloc, records, 5, &page));
    TEST_ASSERT_NOT_NULL(page);

    TEST_ASSERT_EQ(0, tl_page_lower_bound(page, 5));   /* Before all */
    TEST_ASSERT_EQ(0, tl_page_lower_bound(page, 10));  /* Exact match */
    TEST_ASSERT_EQ(1, tl_page_lower_bound(page, 15));  /* Between */
    TEST_ASSERT_EQ(2, tl_page_lower_bound(page, 30));  /* Exact match */
    TEST_ASSERT_EQ(5, tl_page_lower_bound(page, 100)); /* After all */

    tl_page_destroy(page, &alloc);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_page_get_record) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_record_t records[3] = {
        {100, 0xDEAD}, {200, 0xBEEF}, {300, 0xCAFE}
    };

    tl_page_t* page = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&alloc, records, 3, &page));
    TEST_ASSERT_NOT_NULL(page);

    tl_record_t out;
    tl_page_get_record(page, 1, &out);
    TEST_ASSERT_EQ(200, out.ts);
    TEST_ASSERT_EQ(0xBEEF, out.handle);

    tl_page_destroy(page, &alloc);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_page_destroy_null) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Should be safe to call on NULL */
    tl_page_destroy(NULL, &alloc);

    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Page Catalog Tests (Internal API)
 *
 * These test the internal page catalog used for organizing pages within
 * a segment. The catalog is not exposed in the public API.
 *===========================================================================*/

TEST_DECLARE(storage_catalog_init_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_page_catalog_t cat;
    tl_page_catalog_init(&cat, &alloc);

    TEST_ASSERT_EQ(0, tl_page_catalog_count(&cat));
    TEST_ASSERT_NULL(cat.pages);

    tl_page_catalog_destroy(&cat);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_catalog_push_single) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create a page */
    tl_record_t records[3] = {{10, 0}, {20, 0}, {30, 0}};
    tl_page_t* page = NULL;
    tl_page_build(&alloc, records, 3, &page);

    /* Push to catalog */
    tl_page_catalog_t cat;
    tl_page_catalog_init(&cat, &alloc);
    TEST_ASSERT_STATUS(TL_OK, tl_page_catalog_push(&cat, page));

    TEST_ASSERT_EQ(1, tl_page_catalog_count(&cat));
    const tl_page_meta_t* meta = tl_page_catalog_get(&cat, 0);
    TEST_ASSERT_EQ(10, meta->min_ts);
    TEST_ASSERT_EQ(30, meta->max_ts);
    TEST_ASSERT_EQ(3, meta->count);

    tl_page_destroy(page, &alloc);
    tl_page_catalog_destroy(&cat);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_catalog_find_first_ge) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    /* Create 3 pages with ranges [0,10), [20,30), [40,50) */
    tl_record_t r1[2] = {{0, 0}, {9, 0}};
    tl_record_t r2[2] = {{20, 0}, {29, 0}};
    tl_record_t r3[2] = {{40, 0}, {49, 0}};

    tl_page_t *p1 = NULL, *p2 = NULL, *p3 = NULL;
    tl_page_build(&alloc, r1, 2, &p1);
    tl_page_build(&alloc, r2, 2, &p2);
    tl_page_build(&alloc, r3, 2, &p3);

    tl_page_catalog_t cat;
    tl_page_catalog_init(&cat, &alloc);
    tl_page_catalog_push(&cat, p1);
    tl_page_catalog_push(&cat, p2);
    tl_page_catalog_push(&cat, p3);

    /* Find first page with max_ts >= ts */
    TEST_ASSERT_EQ(0, tl_page_catalog_find_first_ge(&cat, 5));   /* In page 0 */
    TEST_ASSERT_EQ(1, tl_page_catalog_find_first_ge(&cat, 15));  /* After p0, before p1 */
    TEST_ASSERT_EQ(1, tl_page_catalog_find_first_ge(&cat, 25));  /* In page 1 */
    TEST_ASSERT_EQ(2, tl_page_catalog_find_first_ge(&cat, 35));  /* After p1, before p2 */
    TEST_ASSERT_EQ(3, tl_page_catalog_find_first_ge(&cat, 100)); /* After all */

    tl_page_destroy(p1, &alloc);
    tl_page_destroy(p2, &alloc);
    tl_page_destroy(p3, &alloc);
    tl_page_catalog_destroy(&cat);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Segment Tests (Internal API)
 *
 * These test the internal segment builder and segment structure.
 * Includes reference counting tests which are implementation details.
 *===========================================================================*/

TEST_DECLARE(storage_segment_build_l0_records_only) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[10];
    for (int i = 0; i < 10; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 10,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(tl_segment_is_l0(seg));
    TEST_ASSERT(!tl_segment_is_l1(seg));
    TEST_ASSERT_EQ(10, seg->record_count);
    TEST_ASSERT_EQ(0, seg->min_ts);
    TEST_ASSERT_EQ(90, seg->max_ts);
    TEST_ASSERT(!tl_segment_has_tombstones(seg));
    TEST_ASSERT_EQ(1, tl_segment_refcnt(seg));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_with_tombstones) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[5] = {
        {10, 0}, {20, 0}, {30, 0}, {40, 0}, {50, 0}
    };
    tl_interval_t tombs[1] = {{100, 200, false, 1}};

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 5,
                                                   tombs, 1,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(tl_segment_has_tombstones(seg));
    TEST_ASSERT_EQ(1, seg->tombstones->n);
    TEST_ASSERT_EQ(100, seg->tombstones->v[0].start);
    TEST_ASSERT_EQ(200, seg->tombstones->v[0].end);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_tombstone_only) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_interval_t tombs[1] = {{100, 200, false, 1}};

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, NULL, 0,
                                                   tombs, 1,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(tl_segment_is_tombstone_only(seg));
    TEST_ASSERT_EQ(0, seg->record_count);
    TEST_ASSERT_EQ(0, seg->page_count);

    /* Bounds from tombstones: min_ts = 100, max_ts = 199 (end - 1) */
    TEST_ASSERT_EQ(100, seg->min_ts);
    TEST_ASSERT_EQ(199, seg->max_ts);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_empty_invalid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_segment_t* seg = NULL;
    /* 0 records + 0 tombstones => TL_EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, NULL, 0,
                                                       NULL, 0,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

/*
 * tombstones_len > 0 with NULL pointer must return TL_EINVAL.
 * Before fix, this would cause memcpy with NULL src (undefined behavior).
 */
TEST_DECLARE(storage_segment_build_l0_null_tombstones_invalid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Some records but NULL tombstones with non-zero len */
    tl_record_t records[2] = {{100, 1}, {200, 2}};

    tl_segment_t* seg = NULL;
    /* tombstones_len=2 but tombstones=NULL => TL_EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 2,
                                                       NULL, 2,  /* NULL with len > 0 */
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

/*
 * record_count > 0 with NULL pointer must return TL_EINVAL.
 * Before fix, TL_ASSERT would catch this in debug, but release builds had UB.
 * This variant has tombstones present (records-only validation still works).
 */
TEST_DECLARE(storage_segment_build_l0_null_records_invalid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Some tombstones but NULL records with non-zero count */
    tl_interval_t tombs[1] = {{100, 200, false, 1}};

    tl_segment_t* seg = NULL;
    /* record_count=3 but records=NULL => TL_EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, NULL, 3,
                                                       tombs, 1,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

/*
 * record_count > 0 with NULL pointer, no tombstones.
 * Covers the case where records validation is the ONLY thing preventing UB.
 */
TEST_DECLARE(storage_segment_build_l0_null_records_no_tombstones_invalid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_segment_t* seg = NULL;
    /* record_count=5 but records=NULL, no tombstones => TL_EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, NULL, 5,
                                                       NULL, 0,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_unbounded_tombstone) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Unbounded interval [100, +inf) */
    tl_interval_t tombs[1] = {{100, 0, true, 1}};

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, NULL, 0,
                                                   tombs, 1,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);

    /* max_ts should be TL_TS_MAX for unbounded */
    TEST_ASSERT_EQ(100, seg->min_ts);
    TEST_ASSERT_EQ(TL_TS_MAX, seg->max_ts);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l1) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[5] = {
        {100, 0}, {110, 0}, {120, 0}, {130, 0}, {140, 0}
    };

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, records, 5,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   100, 200, false, 1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(tl_segment_is_l1(seg));
    TEST_ASSERT_EQ(100, seg->window_start);
    TEST_ASSERT_EQ(200, seg->window_end);
    TEST_ASSERT_NULL(seg->tombstones);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l1_min_below_window_start_einval) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{90, 1}, {110, 2}};
    tl_segment_t* seg = NULL;

    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1(&alloc, records, 2,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       100, 200, false, 1, &seg));
    TEST_ASSERT_NULL(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l1_max_at_or_above_window_end_einval) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{100, 1}, {200, 2}};
    tl_segment_t* seg = NULL;

    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1(&alloc, records, 2,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       100, 200, false, 1, &seg));
    TEST_ASSERT_NULL(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l1_exact_window_boundaries_ok) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{100, 1}, {199, 2}};
    tl_segment_t* seg = NULL;

    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, records, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   100, 200, false, 1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_pages_rejects_cross_page_out_of_order) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Force TL_MIN_PAGE_ROWS per page by using tiny target_page_bytes. */
    tl_record_t* records = TL_NEW_ARRAY(&alloc, tl_record_t, TL_MIN_PAGE_ROWS + 1);
    TEST_ASSERT_NOT_NULL(records);

    for (size_t i = 0; i < TL_MIN_PAGE_ROWS; i++) {
        records[i].ts = (tl_ts_t)(100 + (tl_ts_t)i);
        records[i].handle = (tl_handle_t)i;
    }
    /* Cross-page violation: first record of next page < last of previous page */
    records[TL_MIN_PAGE_ROWS].ts = 50;
    records[TL_MIN_PAGE_ROWS].handle = 999;

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1(&alloc, records,
                                                       TL_MIN_PAGE_ROWS + 1,
                                                       1,  /* tiny target_page_bytes */
                                                       0, 1000, false, 1, &seg));
    TEST_ASSERT_NULL(seg);

    TL_FREE(&alloc, records);
    tl__alloc_destroy(&alloc);
}

/* unbounded mismatch should return TL_EINVAL */
TEST_DECLARE(storage_segment_build_l1_unbounded_mismatch_invalid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{100, 1}, {200, 2}};

    tl_segment_t* seg = NULL;
    /* window_end_unbounded=true but window_end=500 (not TL_TS_MAX) => TL_EINVAL */
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1(&alloc, records, 2,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       0, 500, true, 1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

/* valid unbounded config should succeed */
TEST_DECLARE(storage_segment_build_l1_unbounded_valid) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{100, 1}, {200, 2}};

    tl_segment_t* seg = NULL;
    /* window_end_unbounded=true and window_end=TL_TS_MAX => TL_OK */
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, records, 2,
                                                    TL_DEFAULT_TARGET_PAGE_BYTES,
                                                    0, TL_TS_MAX, true, 1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(tl_segment_is_l1(seg));
    TEST_ASSERT(seg->window_end_unbounded);
    TEST_ASSERT_EQ(TL_TS_MAX, seg->window_end);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_refcnt_acquire_release) {
    /*
     * Tests internal reference counting behavior.
     * Reference counting is an implementation detail - a valid
     * implementation could use arena allocation or epoch-based reclamation.
     */
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[3] = {{10, 0}, {20, 0}, {30, 0}};

    tl_segment_t* seg = NULL;
    tl_segment_build_l0(&alloc, records, 3, NULL, 0,
                        TL_DEFAULT_TARGET_PAGE_BYTES, 1, &seg);
    TEST_ASSERT_NOT_NULL(seg);

    TEST_ASSERT_EQ(1, tl_segment_refcnt(seg));

    tl_segment_acquire(seg);
    TEST_ASSERT_EQ(2, tl_segment_refcnt(seg));

    tl_segment_acquire(seg);
    TEST_ASSERT_EQ(3, tl_segment_refcnt(seg));

    tl_segment_release(seg);
    TEST_ASSERT_EQ(2, tl_segment_refcnt(seg));

    tl_segment_release(seg);
    TEST_ASSERT_EQ(1, tl_segment_refcnt(seg));

    tl_segment_release(seg); /* Destroys */

    tl__alloc_destroy(&alloc);
}

/* F-103: an L1 segment from a page list holds its own reference to each page,
 * so it keeps the pages it shares with an older segment after that one is
 * released; it refuses pages out of order across an edge or outside its
 * window, and a refused build leaves every reference as it was. */
TEST_DECLARE(f103_segment_from_pages) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_record_t records[48];
    for (int i = 0; i < 48; i++) {
        records[i] = (tl_record_t){100 + i, (tl_handle_t)(i + 1)};
    }
    tl_segment_t* old = NULL;   /* 3 pages of 16: 100..147 */
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, records, 48, 256, 0, 1000, false, 1, &old));
    TEST_ASSERT_EQ(3, old->page_count);
    tl_page_t* tail = NULL;     /* 140..144: the new records after page 1 */
    TEST_ASSERT_STATUS(TL_OK, tl_page_build(&alloc, &records[40], 5, &tail));

    tl_page_t* list[3] = {old->catalog.pages[0].page, old->catalog.pages[1].page, tail};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1_pages(&alloc, list, 3, 0, 1000, false, 2, 2, &seg));
    TEST_ASSERT_EQ_U64(37, seg->record_count);
    TEST_ASSERT_EQ(100, seg->min_ts);
    TEST_ASSERT_EQ(144, seg->max_ts);
    TEST_ASSERT(tl_segment_validate(seg));
    TEST_ASSERT_EQ(2, tl_atomic_load_relaxed_u32(&list[0]->refcnt));
    TEST_ASSERT_EQ(2, tl_atomic_load_relaxed_u32(&tail->refcnt));

    tl_page_t* unsorted[2] = {tail, list[0]};
    tl_segment_t* bad = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1_pages(&alloc, unsorted, 2, 0, 1000, false, 3, 3, &bad));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1_pages(&alloc, list, 3, 0, 144, false, 3, 3, &bad));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l1_pages(&alloc, list, 0, 0, 1000, false, 3, 3, &bad));
    TEST_ASSERT_NULL(bad);
    TEST_ASSERT_EQ(2, tl_atomic_load_relaxed_u32(&list[0]->refcnt));
    TEST_ASSERT_EQ(2, tl_atomic_load_relaxed_u32(&tail->refcnt));

    tl_segment_release(old);
    tl_page_release(tail, &alloc);
    TEST_ASSERT_EQ(1, tl_atomic_load_relaxed_u32(&list[0]->refcnt));
    TEST_ASSERT(tl_segment_validate(seg));   /* reads the shared pages (ASan) */
    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_tombstones_imm) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_interval_t tombs[2] = {{10, 20, false, 1}, {30, 40, false, 1}};
    tl_record_t records[1] = {{5, 0}};

    tl_segment_t* seg = NULL;
    tl_segment_build_l0(&alloc, records, 1, tombs, 2,
                        TL_DEFAULT_TARGET_PAGE_BYTES, 1, &seg);

    tl_intervals_imm_t imm = tl_segment_tombstones_imm(seg);
    TEST_ASSERT_EQ(2, imm.len);
    TEST_ASSERT_EQ(10, imm.data[0].start);
    TEST_ASSERT_EQ(30, imm.data[1].start);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_l0_bounds_include_tombstones) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Records in range [100, 200] */
    tl_record_t records[3] = {{100, 0}, {150, 0}, {200, 0}};

    /* Tombstones in range [50, 80) and [300, 400) - outside records */
    tl_interval_t tombs[2] = {
        {50, 80, false, 1},   /* Earlier than records */
        {300, 400, false, 1}  /* Later than records */
    };

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 3,
                                                   tombs, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);

    /* Bounds should cover both records AND tombstones */
    /* min_ts = min(100, 50) = 50 */
    /* max_ts = max(200, 79, 399) = 399 */
    TEST_ASSERT_EQ(50, seg->min_ts);
    TEST_ASSERT_EQ(399, seg->max_ts);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_l0_bounds_tombstones_extend_max) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Records in range [100, 200] */
    tl_record_t records[2] = {{100, 0}, {200, 0}};

    /* Unbounded tombstone starting after records */
    tl_interval_t tombs[1] = {{300, 0, true, 1}};  /* [300, +inf) */

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 2,
                                                   tombs, 1,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);

    /* max_ts should be TL_TS_MAX due to unbounded tombstone */
    TEST_ASSERT_EQ(100, seg->min_ts);
    TEST_ASSERT_EQ(TL_TS_MAX, seg->max_ts);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_page_prefix_counts_built) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[40];
    for (size_t i = 0; i < 40; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 40,
                                                   NULL, 0,
                                                   1, /* force multi-page */
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT(seg->page_count >= 3);
    TEST_ASSERT_NOT_NULL(seg->page_prefix_counts);
    TEST_ASSERT_EQ(0, seg->page_prefix_counts[0]);
    TEST_ASSERT_EQ(40, seg->page_prefix_counts[seg->page_count]);
    TEST_ASSERT_EQ(40, tl_segment_page_prefix_sum(seg, 0, seg->page_count));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_count_records_in_range_no_scan) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[40];
    for (size_t i = 0; i < 40; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 40,
                                                   NULL, 0,
                                                   1, /* force multi-page */
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);

    /* [55, 325) -> ts = 60..320 => 27 records */
    TEST_ASSERT_EQ(27, tl_count_records_in_segment_range(seg, 55, 325));

    /* Empty/degenerate range */
    TEST_ASSERT_EQ(0, tl_count_records_in_segment_range(seg, 100, 100));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Manifest Tests (Internal API)
 *
 * These test the internal manifest builder and manifest structure.
 * The manifest builder is not exposed in the public API.
 *===========================================================================*/

TEST_DECLARE(storage_manifest_create_empty) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_create(&alloc, &m));
    TEST_ASSERT_NOT_NULL(m);
    TEST_ASSERT_EQ(1, m->version);

    TEST_ASSERT_EQ(0, tl_manifest_l0_count(m));
    TEST_ASSERT_EQ(0, tl_manifest_l1_count(m));
    TEST_ASSERT_EQ(1, tl_manifest_refcnt(m));

    tl_manifest_release(m);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_add_l0) {
    /*
     * Tests internal manifest builder and refcount behavior.
     * These are implementation details not exposed in public API.
     */
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create a segment */
    tl_record_t records[3] = {{10, 0}, {20, 0}, {30, 0}};
    tl_segment_t* seg = NULL;
    tl_segment_build_l0(&alloc, records, 3, NULL, 0,
                        TL_DEFAULT_TARGET_PAGE_BYTES, 1, &seg);

    /* Build manifest with segment */
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));

    TEST_ASSERT_EQ(1, tl_manifest_l0_count(m));
    TEST_ASSERT_EQ(0, tl_manifest_l1_count(m));
    TEST_ASSERT_EQ(seg, tl_manifest_l0_get(m, 0));

    /* Segment refcnt: 1 (builder) + 1 (manifest) = 2 */
    TEST_ASSERT_EQ(2, tl_segment_refcnt(seg));

    tl_manifest_builder_destroy(&mb);
    tl_manifest_release(m);  /* Releases segment ref */
    /* Segment refcnt now 1 (builder's original ref) */
    tl_segment_release(seg); /* Destroys */

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_destroy_resets_lengths) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create a segment to allocate builder arrays */
    tl_record_t records[1] = {{10, 0}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 1,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));
    TEST_ASSERT_EQ(1u, mb.add_l0_len);
    TEST_ASSERT(mb.add_l0_cap >= 1u);

    tl_manifest_builder_destroy(&mb);

    TEST_ASSERT_EQ(NULL, mb.add_l0);
    TEST_ASSERT_EQ(NULL, mb.add_l1);
    TEST_ASSERT_EQ(NULL, mb.remove_l0);
    TEST_ASSERT_EQ(NULL, mb.remove_l1);

    TEST_ASSERT_EQ(0u, mb.add_l0_len);
    TEST_ASSERT_EQ(0u, mb.add_l0_cap);
    TEST_ASSERT_EQ(0u, mb.add_l1_len);
    TEST_ASSERT_EQ(0u, mb.add_l1_cap);
    TEST_ASSERT_EQ(0u, mb.remove_l0_len);
    TEST_ASSERT_EQ(0u, mb.remove_l0_cap);
    TEST_ASSERT_EQ(0u, mb.remove_l1_len);
    TEST_ASSERT_EQ(0u, mb.remove_l1_cap);

    TEST_ASSERT_EQ(NULL, mb.alloc);
    TEST_ASSERT_EQ(NULL, mb.base);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_record_tomb_bounds) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 1}, {20, 2}};
    tl_interval_t tombs[1] = {{100, 110, false, 1}}; /* [100, 110) */

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc,
                                                   records, 2,
                                                   tombs, 1,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));
    TEST_ASSERT_NOT_NULL(seg);

    TEST_ASSERT_EQ(10, seg->record_min_ts);
    TEST_ASSERT_EQ(20, seg->record_max_ts);
    TEST_ASSERT_EQ(100, seg->tomb_min_ts);
    TEST_ASSERT_EQ(109, seg->tomb_max_ts);
    TEST_ASSERT_EQ(10, seg->min_ts);
    TEST_ASSERT_EQ(109, seg->max_ts);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_rejects_wrong_level) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 0}, {20, 0}};

    tl_segment_t* l0 = NULL;
    tl_segment_t* l1 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 2,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &l0));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, records, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   0, 100, false, 1, &l1));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_add_l0(&mb, l1));
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_add_l1(&mb, l0));
    tl_manifest_builder_destroy(&mb);

    tl_segment_release(l0);
    tl_segment_release(l1);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_rejects_duplicate_adds) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 0}, {20, 0}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 2,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, seg));

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_rejects_add_existing_in_base) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 0}, {20, 0}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 2,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));

    /* Base manifest with seg */
    tl_manifest_builder_t mb1;
    tl_manifest_builder_init(&mb1, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb1, seg));
    tl_manifest_t* base = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb1, &base));
    tl_manifest_builder_destroy(&mb1);

    /* Attempt to add same seg again */
    tl_manifest_builder_t mb2;
    tl_manifest_builder_init(&mb2, &alloc, base);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb2, seg));
    tl_manifest_t* m2 = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb2, &m2));
    TEST_ASSERT_NULL(m2);
    tl_manifest_builder_destroy(&mb2);

    tl_manifest_release(base);
    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_rejects_add_and_remove_same_segment) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 0}, {20, 0}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 2,
                                                   NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   1, &seg));

    /* Base manifest with seg */
    tl_manifest_builder_t mb1;
    tl_manifest_builder_init(&mb1, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb1, seg));
    tl_manifest_t* base = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb1, &base));
    tl_manifest_builder_destroy(&mb1);

    /* Add and remove same seg in new builder */
    tl_manifest_builder_t mb2;
    tl_manifest_builder_init(&mb2, &alloc, base);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_remove_l0(&mb2, seg));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb2, seg));
    tl_manifest_t* m2 = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb2, &m2));
    TEST_ASSERT_NULL(m2);
    tl_manifest_builder_destroy(&mb2);

    tl_manifest_release(base);
    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_add_l1_sorted) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create L1 segments with different windows (added in reverse order) */
    tl_record_t r1[2] = {{100, 0}, {150, 0}};
    tl_record_t r2[2] = {{200, 0}, {250, 0}};
    tl_record_t r3[2] = {{0, 0}, {50, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL, *s3 = NULL;
    tl_segment_build_l1(&alloc, r1, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 100, 200, false, 1, &s1);
    tl_segment_build_l1(&alloc, r2, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 200, 300, false, 1, &s2);
    tl_segment_build_l1(&alloc, r3, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 0, 100, false, 1, &s3);

    /* Add in reverse window order */
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l1(&mb, s2); /* window [200, 300) */
    tl_manifest_builder_add_l1(&mb, s1); /* window [100, 200) */
    tl_manifest_builder_add_l1(&mb, s3); /* window [0, 100) */

    tl_manifest_t* m = NULL;
    tl_manifest_builder_build(&mb, &m);

    /* Should be sorted by window_start */
    TEST_ASSERT_EQ(3, tl_manifest_l1_count(m));
    TEST_ASSERT_EQ(0, tl_manifest_l1_get(m, 0)->window_start);
    TEST_ASSERT_EQ(100, tl_manifest_l1_get(m, 1)->window_start);
    TEST_ASSERT_EQ(200, tl_manifest_l1_get(m, 2)->window_start);

    tl_manifest_builder_destroy(&mb);
    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl_segment_release(s3);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_rejects_overlapping_l1) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t r1[2] = {{0, 0}, {50, 0}};
    tl_record_t r2[2] = {{60, 0}, {90, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   0, 100, false, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   50, 150, false, 1, &s2));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l1(&mb, s1);
    tl_manifest_builder_add_l1(&mb, s2);

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_l1_adjacent_windows_allowed) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t r1[2] = {{0, 0}, {50, 0}};
    tl_record_t r2[2] = {{100, 0}, {150, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   0, 100, false, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   100, 200, false, 1, &s2));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l1(&mb, s1);
    tl_manifest_builder_add_l1(&mb, s2);

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NOT_NULL(m);
    TEST_ASSERT_EQ(2, tl_manifest_l1_count(m));

    tl_manifest_builder_destroy(&mb);
    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_l1_unbounded_rejects_subsequent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t r1[2] = {{0, 0}, {50, 0}};
    tl_record_t r2[2] = {{200, 0}, {250, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   0, TL_TS_MAX, true, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 2,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES,
                                                   200, 300, false, 1, &s2));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l1(&mb, s1);
    tl_manifest_builder_add_l1(&mb, s2);

    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_remove_l0) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create segments */
    tl_record_t r1[2] = {{10, 0}, {20, 0}};
    tl_record_t r2[2] = {{30, 0}, {40, 0}};
    tl_segment_t *s1 = NULL, *s2 = NULL;
    tl_segment_build_l0(&alloc, r1, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 1, &s1);
    tl_segment_build_l0(&alloc, r2, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 2, &s2);

    /* Create manifest with both */
    tl_manifest_builder_t mb1;
    tl_manifest_builder_init(&mb1, &alloc, NULL);
    tl_manifest_builder_add_l0(&mb1, s1);
    tl_manifest_builder_add_l0(&mb1, s2);
    tl_manifest_t* m1 = NULL;
    tl_manifest_builder_build(&mb1, &m1);
    tl_manifest_builder_destroy(&mb1);

    TEST_ASSERT_EQ(2, tl_manifest_l0_count(m1));

    /* Create new manifest removing s1 */
    tl_manifest_builder_t mb2;
    tl_manifest_builder_init(&mb2, &alloc, m1);
    tl_manifest_builder_remove_l0(&mb2, s1);
    tl_manifest_t* m2 = NULL;
    tl_manifest_builder_build(&mb2, &m2);
    tl_manifest_builder_destroy(&mb2);

    TEST_ASSERT_EQ(m1->version + 1, m2->version);
    TEST_ASSERT_EQ(1, tl_manifest_l0_count(m2));
    TEST_ASSERT_EQ(s2, tl_manifest_l0_get(m2, 0));

    tl_manifest_release(m1);
    tl_manifest_release(m2);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_l1_find_first_overlap) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create L1 segments: [0,100), [100,200), [200,300) */
    tl_record_t r1[2] = {{10, 0}, {90, 0}};
    tl_record_t r2[2] = {{110, 0}, {190, 0}};
    tl_record_t r3[2] = {{210, 0}, {290, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL, *s3 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 0, 100, false, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 100, 200, false, 1, &s2));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r3, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 200, 300, false, 1, &s3));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s2));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s3));
    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NOT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    /* Find first segment with max_ts >= ts */
    TEST_ASSERT_EQ(0, tl_manifest_l1_find_first_overlap(m, 50));   /* In s1 */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_first_overlap(m, 100));  /* Starts in s2 */
    TEST_ASSERT_EQ(2, tl_manifest_l1_find_first_overlap(m, 200));  /* Starts in s3 */
    TEST_ASSERT_EQ(3, tl_manifest_l1_find_first_overlap(m, 500));  /* After all */

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl_segment_release(s3);
    tl__alloc_destroy(&alloc);
}

/**
 * Test L1 overlap search behavior with sparse segments.
 *
 * IMPORTANT: tl_manifest_l1_find_first_overlap uses RECORD-BASED bounds (max_ts),
 * NOT window bounds. This is correct behavior because:
 * - If max_ts < query_ts, segment has no records at or after query_ts
 * - Window bounds enforce L1 non-overlap invariant, not query routing
 *
 * This test documents the actual (correct) behavior.
 */
TEST_DECLARE(storage_manifest_l1_find_first_overlap_sparse) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /*
     * Create sparse L1 segments:
     * - s1: window [0,100) but only record at ts=0 (max_ts=0)
     * - s2: window [100,200) with record at ts=150 (max_ts=150)
     */
    tl_record_t r1[1] = {{0, 1}};   /* Single record at ts=0 */
    tl_record_t r2[1] = {{150, 2}}; /* Single record at ts=150 */

    tl_segment_t *s1 = NULL, *s2 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 1, TL_DEFAULT_TARGET_PAGE_BYTES, 0, 100, false, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 1, TL_DEFAULT_TARGET_PAGE_BYTES, 100, 200, false, 2, &s2));

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s2));
    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NOT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    /*
     * Binary search: "first L1 segment where max_ts >= t1"
     *
     * ts=0: s1.max_ts=0 >= 0, return index 0
     * ts=1: s1.max_ts=0 < 1, skip; s2.max_ts=150 >= 1, return index 1
     * ts=50: s1.max_ts=0 < 50, skip; s2.max_ts=150 >= 50, return index 1
     * ts=100: s1.max_ts=0 < 100, skip; s2.max_ts=150 >= 100, return index 1
     * ts=150: s1.max_ts=0 < 150, skip; s2.max_ts=150 >= 150, return index 1
     * ts=151: s1 and s2 both have max_ts < 151, return n_l1=2 (past end)
     */
    TEST_ASSERT_EQ(0, tl_manifest_l1_find_first_overlap(m, 0));   /* s1.max_ts >= 0 */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_first_overlap(m, 1));   /* s1.max_ts < 1, s2.max_ts >= 1 */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_first_overlap(m, 50));  /* s1.max_ts < 50, s2.max_ts >= 50 */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_first_overlap(m, 100)); /* s1.max_ts < 100, s2.max_ts >= 100 */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_first_overlap(m, 150)); /* s1.max_ts < 150, s2.max_ts >= 150 */
    TEST_ASSERT_EQ(2, tl_manifest_l1_find_first_overlap(m, 151)); /* Both max_ts < 151, past end */

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

/* F-045: the L1 segment whose window holds ts, by window bounds, not by the
 * bounds of its records: windows [0, 100) holding 0, [100, 200) holding 150,
 * a gap, and the unbounded top window from 300 holding 400. */
TEST_DECLARE(f045_manifest_l1_find_window) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_record_t r1[1] = {{0, 1}};
    tl_record_t r2[1] = {{150, 2}};
    tl_record_t r3[1] = {{400, 3}};
    tl_segment_t *s1 = NULL, *s2 = NULL, *s3 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r1, 1, TL_DEFAULT_TARGET_PAGE_BYTES, 0, 100, false, 1, &s1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r2, 1, TL_DEFAULT_TARGET_PAGE_BYTES, 100, 200, false, 2, &s2));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, r3, 1, TL_DEFAULT_TARGET_PAGE_BYTES, 300, TL_TS_MAX, true, 3, &s3));

    tl_manifest_t* empty = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_create(&alloc, &empty));
    TEST_ASSERT_EQ(0, tl_manifest_l1_find_window(empty, 0));
    tl_manifest_release(empty);

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s3));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, s2));
    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    TEST_ASSERT_EQ(3, tl_manifest_l1_find_window(m, TL_TS_MIN));
    TEST_ASSERT_EQ(3, tl_manifest_l1_find_window(m, -1));
    TEST_ASSERT_EQ(0, tl_manifest_l1_find_window(m, 0));
    TEST_ASSERT_EQ(0, tl_manifest_l1_find_window(m, 99));   /* past its records, inside its window */
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_window(m, 100));
    TEST_ASSERT_EQ(1, tl_manifest_l1_find_window(m, 199));
    TEST_ASSERT_EQ(3, tl_manifest_l1_find_window(m, 200));  /* the gap */
    TEST_ASSERT_EQ(3, tl_manifest_l1_find_window(m, 299));
    TEST_ASSERT_EQ(2, tl_manifest_l1_find_window(m, 300));
    TEST_ASSERT_EQ(2, tl_manifest_l1_find_window(m, TL_TS_MAX - 1));

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl_segment_release(s3);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_bounds_cached) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t r1[2] = {{10, 0}, {50, 0}};
    tl_record_t r2[2] = {{100, 0}, {200, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL;
    tl_segment_build_l0(&alloc, r1, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 1, &s1);
    tl_segment_build_l0(&alloc, r2, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 2, &s2);

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l0(&mb, s1);
    tl_manifest_builder_add_l0(&mb, s2);
    tl_manifest_t* m = NULL;
    tl_manifest_builder_build(&mb, &m);
    tl_manifest_builder_destroy(&mb);

    TEST_ASSERT(m->has_bounds);
    TEST_ASSERT_EQ(10, m->min_ts);
    TEST_ASSERT_EQ(200, m->max_ts);

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Manifest Edge Case Tests (Internal API)
 *===========================================================================*/

TEST_DECLARE(storage_manifest_builder_remove_nonexistent) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create two segments */
    tl_record_t r1[2] = {{10, 0}, {20, 0}};
    tl_record_t r2[2] = {{30, 0}, {40, 0}};
    tl_segment_t *s1 = NULL, *s2 = NULL;
    tl_segment_build_l0(&alloc, r1, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 1, &s1);
    tl_segment_build_l0(&alloc, r2, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 2, &s2);

    /* Create manifest with only s1 */
    tl_manifest_builder_t mb1;
    tl_manifest_builder_init(&mb1, &alloc, NULL);
    tl_manifest_builder_add_l0(&mb1, s1);
    tl_manifest_t* m1 = NULL;
    tl_manifest_builder_build(&mb1, &m1);
    tl_manifest_builder_destroy(&mb1);

    /* Try to remove s2 (not in manifest) => should fail */
    tl_manifest_builder_t mb2;
    tl_manifest_builder_init(&mb2, &alloc, m1);
    tl_manifest_builder_remove_l0(&mb2, s2);
    tl_manifest_t* m2 = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb2, &m2));
    TEST_ASSERT_NULL(m2);
    tl_manifest_builder_destroy(&mb2);

    tl_manifest_release(m1);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_builder_remove_duplicate) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create segments */
    tl_record_t r1[2] = {{10, 0}, {20, 0}};
    tl_record_t r2[2] = {{30, 0}, {40, 0}};
    tl_segment_t *s1 = NULL, *s2 = NULL;
    tl_segment_build_l0(&alloc, r1, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 1, &s1);
    tl_segment_build_l0(&alloc, r2, 2, NULL, 0, TL_DEFAULT_TARGET_PAGE_BYTES, 2, &s2);

    /* Create manifest with both */
    tl_manifest_builder_t mb1;
    tl_manifest_builder_init(&mb1, &alloc, NULL);
    tl_manifest_builder_add_l0(&mb1, s1);
    tl_manifest_builder_add_l0(&mb1, s2);
    tl_manifest_t* m1 = NULL;
    tl_manifest_builder_build(&mb1, &m1);
    tl_manifest_builder_destroy(&mb1);

    /* Try to remove s1 twice => should fail */
    tl_manifest_builder_t mb2;
    tl_manifest_builder_init(&mb2, &alloc, m1);
    tl_manifest_builder_remove_l0(&mb2, s1);
    tl_manifest_builder_remove_l0(&mb2, s1); /* Duplicate removal */
    tl_manifest_t* m2 = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb2, &m2));
    TEST_ASSERT_NULL(m2);
    tl_manifest_builder_destroy(&mb2);

    tl_manifest_release(m1);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

/* One build of base with NULL-terminated removal and addition lists; the
 * manifest it builds is released at once. */
static tl_status_t f047_build(tl_alloc_ctx_t* alloc, const tl_manifest_t* base,
                              tl_segment_t* const* rm0, tl_segment_t* const* rm1,
                              tl_segment_t* const* add0, tl_segment_t* const* add1) {
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, alloc, base);
    tl_status_t st = TL_OK;
    for (; st == TL_OK && *rm0 != NULL; rm0++) st = tl_manifest_builder_remove_l0(&mb, *rm0);
    for (; st == TL_OK && *rm1 != NULL; rm1++) st = tl_manifest_builder_remove_l1(&mb, *rm1);
    for (; st == TL_OK && *add0 != NULL; add0++) st = tl_manifest_builder_add_l0(&mb, *add0);
    for (; st == TL_OK && *add1 != NULL; add1++) st = tl_manifest_builder_add_l1(&mb, *add1);
    tl_manifest_t* m = NULL;
    if (st == TL_OK) {
        st = tl_manifest_builder_build(&mb, &m);
    }
    tl_manifest_builder_destroy(&mb);
    tl_manifest_release(m);
    return st;
}

/* F-047: the sorted-list validation rejects every invalid list it rejected
 * before, at both levels: base L0 {a0, b0}, L1 {a1, b1}; c0 and c1 are new. */
TEST_DECLARE(f047_builder_rejects_every_invalid_list) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_record_t r[1] = {{10, 1}};
    tl_record_t r1[3] = {{10, 1}, {110, 2}, {210, 3}};
    tl_segment_t *a0 = NULL, *b0 = NULL, *c0 = NULL, *a1 = NULL, *b1 = NULL, *c1 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, r, 1, NULL, 0, 256, 1, &a0));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, r, 1, NULL, 0, 256, 2, &b0));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, r, 1, NULL, 0, 256, 3, &c0));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, &r1[0], 1, 256, 0, 100, false, 1, &a1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, &r1[1], 1, 256, 100, 200, false, 1, &b1));
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, &r1[2], 1, 256, 200, 300, false, 1, &c1));

    tl_segment_t* none[] = {NULL};
    tl_segment_t* base_l0[] = {a0, b0, NULL};
    tl_segment_t* base_l1[] = {a1, b1, NULL};
    tl_manifest_builder_t mb;
    tl_manifest_t* base = NULL;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    for (int i = 0; i < 2; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, base_l0[i]));
        TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, base_l1[i]));
    }
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &base));
    tl_manifest_builder_destroy(&mb);

    tl_segment_t* a0a0[] = {a0, a0, NULL};
    tl_segment_t* a1a1[] = {a1, a1, NULL};
    tl_segment_t* c0c0[] = {c0, c0, NULL};
    tl_segment_t* c1c1[] = {c1, c1, NULL};
    tl_segment_t* l_a0[] = {a0, NULL};
    tl_segment_t* l_a1[] = {a1, NULL};
    tl_segment_t* l_b1[] = {b1, NULL};
    tl_segment_t* l_c0[] = {c0, NULL};
    tl_segment_t* l_c1[] = {c1, NULL};
    /* duplicate removal */
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, a0a0, none, none, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, a1a1, none, none));
    /* removal not in the base (or not in that level's list) */
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, l_c0, none, none, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, l_c1, none, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, l_a0, none, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, NULL, l_a0, none, none, none));
    /* add in the removal set */
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, l_a0, none, l_a0, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, l_a1, none, l_a1));
    /* add already in the base */
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, none, l_a0, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, none, none, l_b1));
    /* duplicate add */
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, none, c0c0, none));
    TEST_ASSERT_STATUS(TL_EINVAL, f047_build(&alloc, base, none, none, none, c1c1));
    /* add in both levels: the add functions check the level, so plant c0 in
     * the L1 list behind their back */
    tl_manifest_builder_init(&mb, &alloc, base);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, c0));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, c1));
    mb.add_l1[0] = c0;
    tl_manifest_t* m = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_manifest_builder_build(&mb, &m));
    TEST_ASSERT_NULL(m);
    tl_manifest_builder_destroy(&mb);

    /* control: the valid mix builds, and keeps exactly what it should */
    tl_manifest_builder_init(&mb, &alloc, base);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_remove_l0(&mb, a0));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_remove_l1(&mb, a1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, c0));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, c1));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);
    TEST_ASSERT_EQ(2, tl_manifest_l0_count(m));
    TEST_ASSERT_PTR_EQ(b0, tl_manifest_l0_get(m, 0));
    TEST_ASSERT_PTR_EQ(c0, tl_manifest_l0_get(m, 1));
    TEST_ASSERT_EQ(2, tl_manifest_l1_count(m));
    TEST_ASSERT_PTR_EQ(b1, tl_manifest_l1_get(m, 0));
    TEST_ASSERT_PTR_EQ(c1, tl_manifest_l1_get(m, 1));
    TEST_ASSERT(tl_manifest_validate(m));
    tl_manifest_release(m);

    tl_manifest_release(base);
    tl_segment_t* all[] = {a0, b0, c0, a1, b1, c1};
    for (int i = 0; i < 6; i++) {
        tl_segment_release(all[i]);
    }
    tl__alloc_destroy(&alloc);
}

/* CPU seconds per build of the steady-state compaction shape over n windows
 * (V-PERF-1): a base of n one-record L1 segments, all removed and replaced by
 * n new ones. The segments are built outside the timing; the timing repeats
 * until it covers at least 20 ms, so a coarse clock() is enough. */
static double f047_readd_seconds(size_t n) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_segment_t** old_segs = malloc(n * sizeof(*old_segs));
    tl_segment_t** new_segs = malloc(n * sizeof(*new_segs));
    if (old_segs == NULL || new_segs == NULL) {
        free(old_segs);
        free(new_segs);
        return -1.0;
    }
    for (size_t i = 0; i < n; i++) {
        tl_record_t rec = {(tl_ts_t)(i * 100), (tl_handle_t)(i + 1)};
        old_segs[i] = new_segs[i] = NULL;
        (void)tl_segment_build_l1(&alloc, &rec, 1, 256, rec.ts, rec.ts + 100, false, 1, &old_segs[i]);
        (void)tl_segment_build_l1(&alloc, &rec, 1, 256, rec.ts, rec.ts + 100, false, 2, &new_segs[i]);
    }
    tl_manifest_builder_t mb;
    tl_manifest_t* base = NULL;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    for (size_t i = 0; i < n; i++) {
        (void)tl_manifest_builder_add_l1(&mb, old_segs[i]);
    }
    tl_status_t st = tl_manifest_builder_build(&mb, &base);
    tl_manifest_builder_destroy(&mb);

    double per_build = -1.0;
    if (st == TL_OK) {
        int reps = 0;
        clock_t t0 = clock();
        clock_t spent = 0;
        while (st == TL_OK && (reps == 0 || spent < CLOCKS_PER_SEC / 50)) {
            tl_manifest_t* m = NULL;
            tl_manifest_builder_init(&mb, &alloc, base);
            for (size_t i = 0; i < n; i++) {
                (void)tl_manifest_builder_remove_l1(&mb, old_segs[i]);
                (void)tl_manifest_builder_add_l1(&mb, new_segs[i]);
            }
            st = tl_manifest_builder_build(&mb, &m);
            tl_manifest_builder_destroy(&mb);
            tl_manifest_release(m);
            reps++;
            spent = clock() - t0;
        }
        if (st == TL_OK) {
            per_build = (double)spent / CLOCKS_PER_SEC / reps;
        }
    }
    tl_manifest_release(base);
    for (size_t i = 0; i < n; i++) {
        tl_segment_release(old_segs[i]);
        tl_segment_release(new_segs[i]);
    }
    free(old_segs);
    free(new_segs);
    tl__alloc_destroy(&alloc);
    return per_build;
}

/* F-047: a build that removes and re-adds n L1 segments costs O(n log n), not
 * O(n^2): one compaction across 100k one-record windows took 13 s in v1.4.0.
 * A ratio of sizes, never a wall-clock bound (PLAN 4a): O(n log n) gives about
 * 13 between n and 10n, O(n^2) about 100. Three attempts against noise. */
TEST_DECLARE(f047_builder_cost_is_flat) {
    double ratio = 0.0;
    for (int attempt = 0; attempt < 3; attempt++) {
        double small = f047_readd_seconds(1000);
        double big = f047_readd_seconds(10000);
        TEST_ASSERT_MSG(small > 0.0 && big > 0.0, "trigger not reached: a remove-and-re-add build failed");
        ratio = big / small;
        if (ratio < 40.0) {
            return;
        }
    }
    char msg[160];
    snprintf(msg, sizeof msg, "cost(10n) / cost(n) = %.1f, want < 40 (O(n log n): about 13, O(n^2): about 100)",
             ratio);
    TEST_ASSERT_MSG(0, msg);
}

#ifdef TL_TEST_HOOKS
extern tl_atomic_u64 tl_test_l1_order_compares;   /* tl_manifest.c */

/* L1 sort comparisons of one build of base that removes rm[0..n) from L1
 * and adds add[0..n) to it, plus one L0 segment l0 if not NULL (a flush). */
static uint64_t f047_order_compares(tl_alloc_ctx_t* alloc, const tl_manifest_t* base, tl_segment_t* l0,
                                    tl_segment_t* const* rm, tl_segment_t* const* add, size_t n,
                                    tl_manifest_t** out) {
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, alloc, base);
    tl_status_t st = (l0 != NULL) ? tl_manifest_builder_add_l0(&mb, l0) : TL_OK;
    for (size_t i = 0; st == TL_OK && i < n; i++) {
        st = tl_manifest_builder_remove_l1(&mb, rm[i]);
        if (st == TL_OK) {
            st = tl_manifest_builder_add_l1(&mb, add[i]);
        }
    }
    uint64_t before = tl_atomic_load_relaxed_u64(&tl_test_l1_order_compares);
    *out = NULL;
    if (st == TL_OK) {
        st = tl_manifest_builder_build(&mb, out);
    }
    uint64_t done = tl_atomic_load_relaxed_u64(&tl_test_l1_order_compares) - before;
    tl_manifest_builder_destroy(&mb);
    return st == TL_OK ? done : UINT64_MAX;
}

/* CP5-A-4 (F-047): a build merges its L1 additions into the base's L1, which
 * is sorted already, instead of sorting the whole array again: a flush (no L1
 * addition) compares no L1 window, and a compaction sorts only its additions.
 * 3b91e01 sorted all B L1 segments on every build, O(B log B) per flush, in the
 * window a flush could hit (CP5-A-1). Base: 10,000 one-record L1 segments; the
 * compaction replaces every 100th of them, its additions in reverse order. */
TEST_DECLARE(f047_build_merges_l1_instead_of_sorting) {
    enum { B = 10000, A = 100 };
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_segment_t** segs = malloc(B * sizeof(*segs));
    TEST_ASSERT_NOT_NULL(segs);
    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    for (size_t i = 0; i < B; i++) {
        tl_record_t rec = {(tl_ts_t)(i * 100), (tl_handle_t)(i + 1)};
        TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, &rec, 1, 256, rec.ts, rec.ts + 100, false, 1, &segs[i]));
        TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l1(&mb, segs[i]));
    }
    tl_manifest_t* base = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &base));
    tl_manifest_builder_destroy(&mb);

    tl_record_t r0 = {B * 100, 1};
    tl_segment_t* l0 = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, &r0, 1, NULL, 0, 256, 2, &l0));
    tl_manifest_t* flushed = NULL;
    uint64_t flush_cmps = f047_order_compares(&alloc, base, l0, NULL, NULL, 0, &flushed);

    tl_segment_t* rm[A];
    tl_segment_t* add[A];
    for (size_t k = 0; k < A; k++) {
        size_t i = (A - 1 - k) * (B / A);   /* reverse window order */
        tl_record_t rec = {(tl_ts_t)(i * 100 + 1), (tl_handle_t)(i + 1)};
        rm[k] = segs[i];
        TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l1(&alloc, &rec, 1, 256, (tl_ts_t)(i * 100),
                                                      (tl_ts_t)(i * 100 + 100), false, 3, &add[k]));
    }
    tl_manifest_t* compacted = NULL;
    uint64_t compact_cmps = f047_order_compares(&alloc, flushed, NULL, rm, add, A, &compacted);
    bool placed = compacted != NULL && tl_manifest_validate(compacted) && tl_manifest_l1_count(compacted) == B;
    for (size_t k = 0; placed && k < A; k++) {
        size_t i = (A - 1 - k) * (B / A);
        placed = tl_manifest_l1_get(compacted, (uint32_t)i) == add[k];
    }

    tl_manifest_release(compacted);
    tl_manifest_release(flushed);
    tl_manifest_release(base);
    tl_segment_release(l0);
    for (size_t k = 0; k < A; k++) {
        tl_segment_release(add[k]);
    }
    for (size_t i = 0; i < B; i++) {
        tl_segment_release(segs[i]);
    }
    free(segs);
    tl__alloc_destroy(&alloc);

    char msg[160];
    snprintf(msg, sizeof msg, "L1 sort comparisons over %d L1 segments: %llu for a flush, want 0",
             (int)B, (unsigned long long)flush_cmps);
    TEST_ASSERT_MSG(flush_cmps == 0, msg);
    /* The additions' sort alone: the heap sort's bound 2 A log2 A + 2 A is 1,529 */
    snprintf(msg, sizeof msg, "L1 sort comparisons for %d L1 additions: %llu, want < 1600",
             (int)A, (unsigned long long)compact_cmps);
    TEST_ASSERT_MSG(compact_cmps < 1600, msg);
    TEST_ASSERT_MSG(placed, "the additions are not in window order among the kept L1 segments");
}
#endif /* TL_TEST_HOOKS */

/* F-350: an L0 addition goes last, whatever its generation: L0 is in
 * publication order, which a capped compaction's prefix rests on, and the
 * 32-bit generation cannot give it (it wraps, and failed attempts move it by
 * any distance). Base L0 {MAX - 1, 1}, additions 0 and MAX, in that order:
 * F-044 placed them by generation, as {MAX - 1, MAX, 0, 1}. */
TEST_DECLARE(f350_builder_keeps_l0_in_publication_order) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);
    tl_record_t r[1] = {{10, 1}};
    const uint32_t gens[4] = {UINT32_MAX - 1, UINT32_MAX, 0, 1};   /* in generation order, across the wrap */
    tl_segment_t* s[4] = {NULL, NULL, NULL, NULL};
    for (int i = 0; i < 4; i++) {
        TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, r, 1, NULL, 0, 256, gens[i], &s[i]));
    }

    tl_manifest_builder_t mb;
    tl_manifest_t* base = NULL;
    tl_manifest_t* m = NULL;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s[0]));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s[3]));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &base));
    tl_manifest_builder_destroy(&mb);

    tl_manifest_builder_init(&mb, &alloc, base);
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s[2]));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_add_l0(&mb, s[1]));
    TEST_ASSERT_STATUS(TL_OK, tl_manifest_builder_build(&mb, &m));
    tl_manifest_builder_destroy(&mb);

    static const int order[4] = {0, 3, 2, 1};   /* the base's two, then the additions as added */
    TEST_ASSERT_EQ(4, tl_manifest_l0_count(m));
    for (uint32_t i = 0; i < 4; i++) {
        TEST_ASSERT_PTR_EQ(s[order[i]], tl_manifest_l0_get(m, i));
    }
    TEST_ASSERT(tl_manifest_validate(m));

    tl_manifest_release(m);
    tl_manifest_release(base);
    for (int i = 0; i < 4; i++) {
        tl_segment_release(s[i]);
    }
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Edge Case Tests
 *===========================================================================*/

/**
 * Invalid tombstone interval (end <= start) should be rejected.
 * Tombstone canonicalization requires half-open [start, end) with start < end.
 * Passing an invalid interval violates invariant #5.
 */
TEST_DECLARE(storage_segment_build_l0_invalid_tombstone_interval) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[2] = {{10, 1}, {20, 2}};

    /* Case 1: end < start (inverted interval) */
    tl_interval_t tombs_inverted[1] = {{100, 50, false, 1}};
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 2,
                                                       tombs_inverted, 1,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    /* Case 2: end == start (empty interval) */
    tl_interval_t tombs_empty[1] = {{100, 100, false, 1}};
    seg = NULL;
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 2,
                                                       tombs_empty, 1,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_invalid_tombstone_seq_contract) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[1] = {{10, 1}};
    tl_segment_t* seg = NULL;

    /* max_seq must be > 0 */
    tl_interval_t zero_seq[1] = {{20, 30, false, 0}};
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 1,
                                                       zero_seq, 1,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    /* max_seq must be <= applied_seq (wrapper maps generation->applied_seq) */
    tl_interval_t over_seq[1] = {{20, 30, false, 2}};
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 1,
                                                       over_seq, 1,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_build_l0_invalid_tombstone_order_contract) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[1] = {{10, 1}};
    tl_segment_t* seg = NULL;

    /* Unsorted intervals must be rejected */
    tl_interval_t unsorted[2] = {
        {30, 40, false, 1},
        {20, 25, false, 1}
    };
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 1,
                                                       unsorted, 2,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    /* Adjacent same-seq intervals must be coalesced before build */
    tl_interval_t not_coalesced[2] = {
        {20, 30, false, 1},
        {30, 40, false, 1}
    };
    TEST_ASSERT_STATUS(TL_EINVAL, tl_segment_build_l0(&alloc, records, 1,
                                                       not_coalesced, 2,
                                                       TL_DEFAULT_TARGET_PAGE_BYTES,
                                                       1, &seg));
    TEST_ASSERT_NULL(seg);

    tl__alloc_destroy(&alloc);
}

/**
 * Very small target_page_bytes should clamp to minimum page rows.
 * Building a segment with target_page_bytes=1 should still produce valid
 * pages with at least TL_MIN_PAGE_ROWS records each.
 */
TEST_DECLARE(storage_segment_build_small_page_bytes_clamped) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    /* Create enough records to fill more than one minimum page */
    size_t n = TL_MIN_PAGE_ROWS * 3;
    tl_record_t* records = TL_NEW_ARRAY(&alloc, tl_record_t, n);
    TEST_ASSERT_NOT_NULL(records);

    for (size_t i = 0; i < n; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, n,
                                                    NULL, 0,
                                                    1, /* tiny target_page_bytes */
                                                    1, &seg));
    TEST_ASSERT_NOT_NULL(seg);
    TEST_ASSERT_EQ(n, seg->record_count);

    /* Verify pages were created (should have multiple pages due to minimum) */
    TEST_ASSERT(seg->page_count >= 1);

    /* Each page should have at least TL_MIN_PAGE_ROWS
     * (except possibly the last page which may have fewer) */
    for (uint32_t p = 0; p + 1 < seg->page_count; p++) {
        const tl_page_meta_t* meta = tl_page_catalog_get(&seg->catalog, p);
        TEST_ASSERT(meta->count >= TL_MIN_PAGE_ROWS);
    }

    tl_segment_release(seg);
    TL_FREE(&alloc, records);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Segment Builder ENOMEM Fault Injection
 *
 * Sweeps the failing allocation across every allocation the builders make so
 * each consolidated segment_destroy() cleanup path runs: tombstone alloc,
 * partial page array, prefix-count alloc. Leak regressions surface under the
 * ASan/LSan Debug build.
 *===========================================================================*/

typedef struct storage_fail_alloc_ctx {
    size_t fail_after_n;   /* 1-based allocation index to fail; 0 = never */
    size_t alloc_count;
} storage_fail_alloc_ctx_t;

static bool storage_fail_should_fail(storage_fail_alloc_ctx_t* ctx) {
    ctx->alloc_count++;
    return ctx->fail_after_n > 0 && ctx->alloc_count == ctx->fail_after_n;
}

static void* storage_fail_malloc(void* ctx, size_t size) {
    storage_fail_alloc_ctx_t* fa = (storage_fail_alloc_ctx_t*)ctx;
    return storage_fail_should_fail(fa) ? NULL : malloc(size);
}

static void* storage_fail_calloc(void* ctx, size_t count, size_t size) {
    storage_fail_alloc_ctx_t* fa = (storage_fail_alloc_ctx_t*)ctx;
    return storage_fail_should_fail(fa) ? NULL : calloc(count, size);
}

static void* storage_fail_realloc(void* ctx, void* ptr, size_t size) {
    storage_fail_alloc_ctx_t* fa = (storage_fail_alloc_ctx_t*)ctx;
    return storage_fail_should_fail(fa) ? NULL : realloc(ptr, size);
}

static void storage_fail_free(void* ctx, void* ptr) {
    (void)ctx;
    free(ptr);
}

TEST_DECLARE(storage_segment_build_l0_enomem_every_alloc_cleanup) {
    tl_record_t records[TL_MIN_PAGE_ROWS * 3];
    const size_t n = sizeof(records) / sizeof(records[0]);
    for (size_t i = 0; i < n; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }
    tl_interval_t tombs[2] = {
        {5, 10, false, 1},
        {20, 25, false, 1},
    };

    for (size_t fail_n = 1;; fail_n++) {
        storage_fail_alloc_ctx_t fail_ctx = { .fail_after_n = fail_n };
        tl_allocator_t user_alloc = {
            .ctx = &fail_ctx,
            .malloc_fn = storage_fail_malloc,
            .calloc_fn = storage_fail_calloc,
            .realloc_fn = storage_fail_realloc,
            .free_fn = storage_fail_free,
        };
        tl_alloc_ctx_t alloc;
        tl__alloc_init(&alloc, &user_alloc);

        tl_segment_t* seg = NULL;
        /* Tiny target_page_bytes forces multiple pages so the failure point
         * sweeps through a partially built page array. */
        tl_status_t st = tl_segment_build_l0(&alloc, records, n, tombs, 2,
                                             1, 1, &seg);
        if (st == TL_OK) {
            /* fail_n exceeded the builder's total allocations: done. */
            TEST_ASSERT(fail_ctx.alloc_count < fail_n);
            TEST_ASSERT_NOT_NULL(seg);
            tl_segment_release(seg);
            tl__alloc_destroy(&alloc);
            break;
        }
        TEST_ASSERT_STATUS(TL_ENOMEM, st);
        TEST_ASSERT_NULL(seg);
        tl__alloc_destroy(&alloc);
    }
}

TEST_DECLARE(storage_segment_build_l1_enomem_every_alloc_cleanup) {
    tl_record_t records[TL_MIN_PAGE_ROWS * 3];
    const size_t n = sizeof(records) / sizeof(records[0]);
    for (size_t i = 0; i < n; i++) {
        records[i].ts = (tl_ts_t)(i * 10);
        records[i].handle = (tl_handle_t)(i + 1);
    }

    for (size_t fail_n = 1;; fail_n++) {
        storage_fail_alloc_ctx_t fail_ctx = { .fail_after_n = fail_n };
        tl_allocator_t user_alloc = {
            .ctx = &fail_ctx,
            .malloc_fn = storage_fail_malloc,
            .calloc_fn = storage_fail_calloc,
            .realloc_fn = storage_fail_realloc,
            .free_fn = storage_fail_free,
        };
        tl_alloc_ctx_t alloc;
        tl__alloc_init(&alloc, &user_alloc);

        tl_segment_t* seg = NULL;
        tl_status_t st = tl_segment_build_l1(&alloc, records, n, 1,
                                             0, 1000, false, 1, &seg);
        if (st == TL_OK) {
            TEST_ASSERT(fail_ctx.alloc_count < fail_n);
            TEST_ASSERT_NOT_NULL(seg);
            tl_segment_release(seg);
            tl__alloc_destroy(&alloc);
            break;
        }
        TEST_ASSERT_STATUS(TL_ENOMEM, st);
        TEST_ASSERT_NULL(seg);
        tl__alloc_destroy(&alloc);
    }
}

/*===========================================================================
 * Validation Tests (Internal API)
 *
 * They test internal invariants that may change with implementation.
 *===========================================================================*/

TEST_DECLARE(storage_page_validate_correct) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_record_t records[5] = {
        {10, 0}, {20, 0}, {30, 0}, {40, 0}, {50, 0}
    };

    tl_page_t* page = NULL;
    tl_page_build(&alloc, records, 5, &page);

    TEST_ASSERT(tl_page_validate(page));

    tl_page_destroy(page, &alloc);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_catalog_validate_correct) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);


    tl_record_t r1[2] = {{10, 0}, {20, 0}};
    tl_record_t r2[2] = {{30, 0}, {40, 0}};

    tl_page_t *p1 = NULL, *p2 = NULL;
    tl_page_build(&alloc, r1, 2, &p1);
    tl_page_build(&alloc, r2, 2, &p2);

    tl_page_catalog_t cat;
    tl_page_catalog_init(&cat, &alloc);
    tl_page_catalog_push(&cat, p1);
    tl_page_catalog_push(&cat, p2);

    TEST_ASSERT(tl_page_catalog_validate(&cat));

    tl_page_destroy(p1, &alloc);
    tl_page_destroy(p2, &alloc);
    tl_page_catalog_destroy(&cat);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_validate_l0) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[3] = {{10, 0}, {20, 0}, {30, 0}};
    tl_segment_t* seg = NULL;
    tl_segment_build_l0(&alloc, records, 3, NULL, 0,
                        TL_DEFAULT_TARGET_PAGE_BYTES, 1, &seg);

    TEST_ASSERT(tl_segment_validate(seg));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_segment_validate_l1) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[3] = {{100, 0}, {150, 0}, {199, 0}};
    tl_segment_t* seg = NULL;
    tl_segment_build_l1(&alloc, records, 3, TL_DEFAULT_TARGET_PAGE_BYTES,
                        100, 200, false, 1, &seg);

    TEST_ASSERT(tl_segment_validate(seg));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

TEST_DECLARE(storage_manifest_validate_correct) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t r1[2] = {{10, 0}, {90, 0}};
    tl_record_t r2[2] = {{110, 0}, {190, 0}};

    tl_segment_t *s1 = NULL, *s2 = NULL;
    tl_segment_build_l1(&alloc, r1, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 0, 100, false, 1, &s1);
    tl_segment_build_l1(&alloc, r2, 2, TL_DEFAULT_TARGET_PAGE_BYTES, 100, 200, false, 1, &s2);

    tl_manifest_builder_t mb;
    tl_manifest_builder_init(&mb, &alloc, NULL);
    tl_manifest_builder_add_l1(&mb, s1);
    tl_manifest_builder_add_l1(&mb, s2);
    tl_manifest_t* m = NULL;
    tl_manifest_builder_build(&mb, &m);
    tl_manifest_builder_destroy(&mb);

    TEST_ASSERT(tl_manifest_validate(m));

    tl_manifest_release(m);
    tl_segment_release(s1);
    tl_segment_release(s2);
    tl__alloc_destroy(&alloc);
}

/* F-112: the segment count clamps at 0 when deductions exceed the gross count
 * (a non-canonical list: two identical deletes over all ten records). Before,
 * a TL_ASSERT came first: Debug aborted, Release could drop the clamp and wrap. */
TEST_DECLARE(f112_count_segment_overlapping_tombstones_clamps) {
    tl_alloc_ctx_t alloc;
    tl__alloc_init(&alloc, NULL);

    tl_record_t records[10];
    for (int i = 0; i < 10; i++) {
        records[i].ts = (tl_ts_t)i;
        records[i].handle = (tl_handle_t)(i + 1);
    }
    tl_segment_t* seg = NULL;
    TEST_ASSERT_STATUS(TL_OK, tl_segment_build_l0(&alloc, records, 10, NULL, 0,
                                                   TL_DEFAULT_TARGET_PAGE_BYTES, 1, &seg));
    TEST_ASSERT(tl_segment_applied_seq(seg) < 5);

    const tl_interval_t tombs[2] = {
        {.start = 0, .end = 10, .end_unbounded = false, .max_seq = 5},
        {.start = 0, .end = 10, .end_unbounded = false, .max_seq = 5},
    };
    TEST_ASSERT_EQ(0, tl__visible_records_in_segment_range(seg, tombs, 2, 0, 10, false));
    TEST_ASSERT_EQ(0, tl__visible_records_in_segment_range(seg, tombs, 2, TL_TS_MIN, 0, true));

    tl_segment_release(seg);
    tl__alloc_destroy(&alloc);
}

/*===========================================================================
 * Test Runner
 *===========================================================================*/

void run_storage_internal_tests(void) {
    RUN_TEST(f112_count_segment_overlapping_tombstones_clamps);
    /* Window mapping tests */
    RUN_TEST(storage_window_default_size);
    RUN_TEST(storage_window_default_size_unknown_enum);
    RUN_TEST(storage_window_id_positive);
    RUN_TEST(storage_window_id_negative);
    RUN_TEST(storage_window_id_negative_exact);
    RUN_TEST(storage_window_id_negative_past);
    RUN_TEST(storage_window_id_at_origin);
    RUN_TEST(storage_window_bounds_basic);
    RUN_TEST(storage_window_bounds_negative_id);
    RUN_TEST(storage_window_ts_max_unbounded);
    RUN_TEST(f351_window_above_the_range_is_empty);
    RUN_TEST(storage_window_id_overflow_underflow);
    RUN_TEST(f023_f024_window_grid_total_and_consistent);
    RUN_TEST(storage_window_id_zero_size_invalid);
    RUN_TEST(storage_window_id_negative_size_invalid);
    RUN_TEST(storage_window_bounds_zero_size_degenerate);
    RUN_TEST(storage_window_bounds_negative_size_degenerate);
    RUN_TEST(f104_the_grid_maps_and_splits);

    /* Page tests */
    RUN_TEST(storage_page_builder_single_page);
    RUN_TEST(storage_page_builder_count_zero);
    RUN_TEST(storage_page_builder_null_records_nonzero_count);
    RUN_TEST(storage_page_capacity_tiny_target);
    RUN_TEST(storage_page_capacity_zero_target);
    RUN_TEST(storage_page_lower_bound_found);
    RUN_TEST(storage_page_get_record);
    RUN_TEST(storage_page_destroy_null);

    /* Catalog tests (3 tests) */
    RUN_TEST(storage_catalog_init_empty);
    RUN_TEST(storage_catalog_push_single);
    RUN_TEST(storage_catalog_find_first_ge);

    /* Segment tests (14 tests) */
    RUN_TEST(storage_segment_build_l0_records_only);
    RUN_TEST(storage_segment_build_l0_with_tombstones);
    RUN_TEST(storage_segment_build_l0_record_tomb_bounds);
    RUN_TEST(storage_segment_build_l0_tombstone_only);
    RUN_TEST(storage_segment_build_l0_empty_invalid);
    RUN_TEST(storage_segment_build_l0_null_tombstones_invalid);
    RUN_TEST(storage_segment_build_l0_null_records_invalid);
    RUN_TEST(storage_segment_build_l0_null_records_no_tombstones_invalid);
    RUN_TEST(storage_segment_build_l0_unbounded_tombstone);
    RUN_TEST(storage_segment_build_l1);
    RUN_TEST(storage_segment_build_l1_min_below_window_start_einval);
    RUN_TEST(storage_segment_build_l1_max_at_or_above_window_end_einval);
    RUN_TEST(storage_segment_build_l1_exact_window_boundaries_ok);
    RUN_TEST(storage_segment_build_pages_rejects_cross_page_out_of_order);
    RUN_TEST(storage_segment_build_l1_unbounded_mismatch_invalid);
    RUN_TEST(storage_segment_build_l1_unbounded_valid);
    RUN_TEST(storage_segment_refcnt_acquire_release);
    RUN_TEST(f103_segment_from_pages);
    RUN_TEST(storage_segment_tombstones_imm);
    RUN_TEST(storage_segment_l0_bounds_include_tombstones);
    RUN_TEST(storage_segment_l0_bounds_tombstones_extend_max);
    RUN_TEST(storage_segment_page_prefix_counts_built);
    RUN_TEST(storage_segment_count_records_in_range_no_scan);

    /* Manifest tests (15 tests) */
    RUN_TEST(storage_manifest_create_empty);
    RUN_TEST(storage_manifest_builder_add_l0);
    RUN_TEST(storage_manifest_builder_destroy_resets_lengths);
    RUN_TEST(storage_manifest_builder_rejects_wrong_level);
    RUN_TEST(storage_manifest_builder_rejects_duplicate_adds);
    RUN_TEST(storage_manifest_builder_rejects_add_existing_in_base);
    RUN_TEST(storage_manifest_builder_rejects_add_and_remove_same_segment);
    RUN_TEST(storage_manifest_builder_add_l1_sorted);
    RUN_TEST(storage_manifest_builder_rejects_overlapping_l1);
    RUN_TEST(storage_manifest_builder_l1_adjacent_windows_allowed);
    RUN_TEST(storage_manifest_builder_l1_unbounded_rejects_subsequent);
    RUN_TEST(storage_manifest_builder_remove_l0);
    RUN_TEST(storage_manifest_l1_find_first_overlap);
    RUN_TEST(storage_manifest_l1_find_first_overlap_sparse);
    RUN_TEST(f045_manifest_l1_find_window);
    RUN_TEST(storage_manifest_bounds_cached);
    RUN_TEST(storage_manifest_builder_remove_nonexistent);
    RUN_TEST(storage_manifest_builder_remove_duplicate);
    RUN_TEST(f047_builder_rejects_every_invalid_list);
    RUN_TEST(f047_builder_cost_is_flat);
#ifdef TL_TEST_HOOKS
    RUN_TEST(f047_build_merges_l1_instead_of_sorting);
#endif
    RUN_TEST(f350_builder_keeps_l0_in_publication_order);

    /* Edge case tests */
    RUN_TEST(storage_segment_build_l0_invalid_tombstone_interval);
    RUN_TEST(storage_segment_build_l0_invalid_tombstone_seq_contract);
    RUN_TEST(storage_segment_build_l0_invalid_tombstone_order_contract);
    RUN_TEST(storage_segment_build_small_page_bytes_clamped);
    RUN_TEST(storage_segment_build_l0_enomem_every_alloc_cleanup);
    RUN_TEST(storage_segment_build_l1_enomem_every_alloc_cleanup);

    /* Validation tests (5 tests) */
    RUN_TEST(storage_page_validate_correct);
    RUN_TEST(storage_catalog_validate_correct);
    RUN_TEST(storage_segment_validate_l0);
    RUN_TEST(storage_segment_validate_l1);
    RUN_TEST(storage_manifest_validate_correct);
}
