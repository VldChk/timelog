#ifndef TL_DEFS_H
#define TL_DEFS_H

#include "timelog/timelog.h"
#include "tl_platform.h"

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <string.h>

/*===========================================================================
 * Timestamp Bounds
 *
 * TL_TS_MIN and TL_TS_MAX are defined in the public header (timelog.h)
 * which is already included above. No redefinition here to avoid warnings.
 *===========================================================================*/

/*===========================================================================
 * Size Constants
 *===========================================================================*/

/* Sequence number type for ordered operations (monotonic). */
typedef uint64_t tl_seq_t;

/* Default configuration values (use size_t to avoid implicit widening) */
#define TL_DEFAULT_TARGET_PAGE_BYTES      ((size_t)64 * 1024)   /* 64 KiB */
#define TL_DEFAULT_MEMTABLE_MAX_BYTES     ((size_t)1024 * 1024) /* 1 MiB */
#define TL_DEFAULT_SEALED_MAX_RUNS        4
#define TL_MAX_SEALED_RUNS                ((size_t)65536) /* queue array is allocated at open */
#define TL_DEFAULT_SEALED_WAIT_MS         100
#define TL_DEFAULT_MAINTENANCE_WAKEUP_MS  100   /* Periodic wake interval */
#define TL_DEFAULT_MAX_DELTA_SEGMENTS     8
#ifndef TL_DEFAULT_OOO_RUN_LIMIT   /* the enumerator's build shrinks it (F-261) */
#define TL_DEFAULT_OOO_RUN_LIMIT          32
#endif
#define TL_MAX_DEBT_WINDOWS               1000

/* Compaction is also due once the L0 segments hold this many tombstone
 * intervals, below max_delta_segments (F-102): pending point deletes slow
 * every read until a compaction folds them. Not a knob; set at compile time
 * only so that the oracle builds (64) reach it. */
#ifndef TL_COMPACT_TOMBSTONE_TRIGGER
#define TL_COMPACT_TOMBSTONE_TRIGGER      4096
#endif

/* Branchless binary-search size gate.
 *
 * The core lower/upper-bound searches use a branchless (cmov) power-of-two-step
 * form below this size and the old branchy loop above it. The shipped advisory
 * microbenchmark exercises the five changed seams directly; it shows material
 * wins at the gated sizes, while large-size fallback timings should be treated
 * as near-parity rather than a hard CI threshold because host noise and call
 * shape dominate there. On very large arrays, the branchy form can win because
 * branch speculation prefetches both children and hides DRAM latency. Since
 * memtable_max_bytes / target_page_bytes have no upper bound, a searched array
 * can exceed that crossover under bulk-ingest config; above this gate we
 * conservatively fall back to the old branchy form. 2^18 = 262144 keeps the
 * branchless path on default-config searches (default page ~4090 records,
 * default memtable ~43,690 records) while avoiding known large-array slowdowns. */
#define TL_LOWER_BOUND_BRANCHLESS_MAX     ((size_t)1 << 18)  /* 262144 */

/* OOO run sizing (internal defaults) */
#define TL_OOO_TARGET_RUNS                16
#ifndef TL_OOO_CHUNK_MIN_RECORDS   /* the enumerator's build shrinks it (F-261) */
#define TL_OOO_CHUNK_MIN_RECORDS          1024
#endif
#define TL_OOO_CHUNK_MAX_RECORDS          16384

/* Minimum page rows to prevent degenerate pages */
#ifndef TL_MIN_PAGE_ROWS           /* the enumerator's build shrinks it (F-261) */
#define TL_MIN_PAGE_ROWS                  16
#endif

/* Record size for byte accounting (use actual struct size to handle padding) */
#define TL_RECORD_SIZE                    (sizeof(tl_record_t))

/*===========================================================================
 * Type Size/Layout Validation
 *
 * Static asserts to catch platform issues at compile time.
 * These assumptions are critical for:
 * - Memory accounting (TL_RECORD_SIZE)
 * - Page layout calculations
 * - Serialization compatibility (if added later)
 *===========================================================================*/

_Static_assert(sizeof(tl_ts_t) == 8,
    "tl_ts_t must be 8 bytes (int64_t)");
_Static_assert(sizeof(tl_handle_t) == 8,
    "tl_handle_t must be 8 bytes (uint64_t)");
_Static_assert(sizeof(tl_record_t) == 16,
    "tl_record_t must be 16 bytes (ts + handle, no padding)");
_Static_assert(_Alignof(tl_record_t) == 8,
    "timelog requires 8-byte alignment of int64_t (32-bit x86 is not supported)");

/*===========================================================================
 * Window Defaults (in time units)
 *===========================================================================*/

/* 1 hour in each time unit */
#define TL_WINDOW_1H_S   (3600LL)
#define TL_WINDOW_1H_MS  (3600LL * 1000)
#define TL_WINDOW_1H_US  (3600LL * 1000 * 1000)
#define TL_WINDOW_1H_NS  (3600LL * 1000 * 1000 * 1000)

/*===========================================================================
 * Forward Declarations (Internal Types)
 *===========================================================================*/

/* Storage layer */
typedef struct tl_page          tl_page_t;
typedef struct tl_page_meta     tl_page_meta_t;
typedef struct tl_page_catalog  tl_page_catalog_t;
typedef struct tl_segment       tl_segment_t;
typedef struct tl_manifest      tl_manifest_t;
typedef struct tl_tombstones    tl_tombstones_t;

/* Delta layer */
typedef struct tl_memtable      tl_memtable_t;
typedef struct tl_memrun        tl_memrun_t;
typedef struct tl_memview       tl_memview_t;
typedef struct tl_flush_ctx     tl_flush_ctx_t;

/* Tombstones */
typedef struct tl_interval      tl_interval_t;
typedef struct tl_intervals     tl_intervals_t;

/* Maintenance */
typedef struct tl_maint_state   tl_maint_state_t;

/*===========================================================================
 * Internal Helper Macros
 *===========================================================================*/

/**
 * Minimum/Maximum macros.
 *
 * WARNING: Arguments are evaluated multiple times!
 * NEVER pass expressions with side effects (e.g., i++, function calls).
 * Only pass simple values or variables.
 *
 * Safe:   TL_MIN(a, b)           TL_MAX(arr[i], limit)
 * UNSAFE: TL_MIN(i++, j)         TL_MAX(get_value(), 0)
 *
 * Rationale: C17 lacks typeof/generics for safe type-generic inline functions.
 * These macros work for any ordered type (int64_t, size_t, etc.) which is
 * essential for this codebase. The double-evaluation is acceptable given
 * the constraint above.
 */
#define TL_MIN(a, b) (((a) < (b)) ? (a) : (b))
#define TL_MAX(a, b) (((a) > (b)) ? (a) : (b))

/* Round up to power of 2 alignment */
#define TL_ALIGN_UP(x, align) (((x) + ((align) - 1)) & ~((align) - 1))

/**
 * Overflow-safe alignment to power-of-2 boundary.
 *
 * Unlike TL_ALIGN_UP macro, this function detects overflow when (x + align - 1)
 * would exceed SIZE_MAX.
 *
 * @param x      Value to align
 * @param align  Alignment (must be power of 2, > 0)
 * @param out    Output: aligned value on success
 * @return true on success, false if alignment would overflow
 *
 * Example:
 *   size_t aligned;
 *   if (!tl_align_up_safe(size, 4096, &aligned)) {
 *       return TL_EOVERFLOW;
 *   }
 */
TL_INLINE bool tl_align_up_safe(size_t x, size_t align, size_t* out) {
    TL_ASSERT(align > 0);
    TL_ASSERT((align & (align - 1)) == 0 && "align must be power of 2");

    size_t mask = align - 1;
    if (x > SIZE_MAX - mask) {
        return false;  /* Would overflow */
    }
    *out = (x + mask) & ~mask;
    return true;
}

/*===========================================================================
 * Internal Allocator Access
 *===========================================================================*/

/* These are defined in tl_alloc.h but forward-declared here for convenience */
struct tl_alloc_ctx;
typedef struct tl_alloc_ctx tl_alloc_ctx_t;

#endif /* TL_DEFS_H */
