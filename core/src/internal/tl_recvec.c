#include "tl_recvec.h"
#include "tl_atomic.h"
#include <string.h>

/*===========================================================================
 * Internal Helpers
 *===========================================================================*/

/* Initial capacity sized for typical batch inserts; large enough that the
 * first push avoids an immediate reallocation for batch ingestion paths. */
static const size_t RECVEC_MIN_CAPACITY = 16;

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

void tl_recvec_init(tl_recvec_t* rv, tl_alloc_ctx_t* alloc) {
    TL_ASSERT(rv != NULL);
    TL_ASSERT(alloc != NULL);

    rv->data = NULL;
    rv->len = 0;
    rv->cap = 0;
    rv->alloc = alloc;
}

void tl_recvec_destroy(tl_recvec_t* rv) {
    if (rv == NULL) {
        return;
    }

    if (rv->data != NULL) {
        tl__free(rv->alloc, rv->data);
    }

    /* Reset to the canonical empty state so destroy is idempotent. The
     * allocator pointer is borrowed and intentionally retained. */
    rv->data = NULL;
    rv->len = 0;
    rv->cap = 0;
}

void tl_recvec_clear(tl_recvec_t* rv) {
    TL_ASSERT(rv != NULL);
    rv->len = 0;
}

/*===========================================================================
 * Capacity Management
 *===========================================================================*/

tl_status_t tl_recvec_reserve(tl_recvec_t* rv, size_t min_cap) {
    TL_ASSERT(rv != NULL);

    if (min_cap <= rv->cap) {
        return TL_OK;
    }

    size_t new_cap = tl__grow_capacity(rv->cap, min_cap, RECVEC_MIN_CAPACITY);
    if (new_cap == 0 || tl__alloc_would_overflow(new_cap, sizeof(tl_record_t))) {
        return TL_ENOMEM;
    }

    tl_record_t* new_data = tl__realloc(rv->alloc, rv->data,
                                         new_cap * sizeof(tl_record_t));
    if (new_data == NULL) {
        return TL_ENOMEM;
    }

    rv->data = new_data;
    rv->cap = new_cap;
    return TL_OK;
}

/*===========================================================================
 * Insertion
 *===========================================================================*/

tl_status_t tl_recvec_push(tl_recvec_t* rv, tl_ts_t ts, tl_handle_t handle) {
    TL_ASSERT(rv != NULL);

    if (rv->len == SIZE_MAX) {
        return TL_ENOMEM;
    }

    tl_status_t s = tl_recvec_reserve(rv, rv->len + 1);
    if (s != TL_OK) {
        return s;
    }

    rv->data[rv->len].ts = ts;
    rv->data[rv->len].handle = handle;
    rv->len++;
    return TL_OK;
}

tl_status_t tl_recvec_push_n(tl_recvec_t* rv, const tl_record_t* records, size_t n) {
    TL_ASSERT(rv != NULL);

    if (n == 0) {
        return TL_OK;
    }

    TL_ASSERT(records != NULL);

    /* Overflow guard for the eventual rv->len + n addition. */
    if (n > SIZE_MAX - rv->len) {
        return TL_ENOMEM;
    }

    tl_status_t s = tl_recvec_reserve(rv, rv->len + n);
    if (s != TL_OK) {
        return s;
    }

    memcpy(&rv->data[rv->len], records, n * sizeof(tl_record_t));
    rv->len += n;
    return TL_OK;
}

/*===========================================================================*/
/* Sorting With Seq */
/*===========================================================================*/

#ifdef TL_TEST_HOOKS
/* Comparisons tl_recvec_sort_with_seqs made, its calls summed: a test pins its
 * O(n log n) bound (CP5-A-3). */
tl_atomic_u64 tl_test_recvec_sort_compares;
#endif

/* (ts, handle, seq) order of records a and b. */
static bool recseq_le(const tl_record_t* r, const tl_seq_t* s, size_t a, size_t b) {
    if (r[a].ts != r[b].ts) return r[a].ts < r[b].ts;
    if (r[a].handle != r[b].handle) return r[a].handle < r[b].handle;
    return s[a] <= s[b];
}

tl_status_t tl_recvec_sort_with_seqs(tl_recvec_t* rv, tl_seq_t* seqs) {
    TL_ASSERT(rv != NULL);
    TL_ASSERT(seqs != NULL);

    size_t n = rv->len;
    if (n <= 1) {
        return TL_OK;
    }

    /* One scratch copy of both arrays: 24 bytes per record. */
    if (tl__alloc_would_overflow(n, sizeof(tl_record_t) + sizeof(tl_seq_t))) {
        return TL_ENOMEM;
    }
    tl_record_t* buf = tl__malloc(rv->alloc, n * (sizeof(tl_record_t) + sizeof(tl_seq_t)));
    if (buf == NULL) {
        return TL_ENOMEM;
    }
    tl_record_t* r = rv->data;
    tl_seq_t* s = seqs;
    tl_record_t* r2 = buf;
    tl_seq_t* s2 = (tl_seq_t*)(buf + n);

    /* Bottom-up merge sort between the arrays and the scratch: ceil(log2 n)
     * passes of O(n) on every input (the worst case of qsort depends on the
     * platform C library). A merge whose two runs are already in order is a
     * copy. */
    uint64_t cmps = 0;
    for (size_t width = 1; width < n; width *= 2) {
        for (size_t lo = 0; lo < n; lo += 2 * width) {
            size_t mid = width < n - lo ? lo + width : n;
            size_t hi = 2 * width < n - lo ? lo + 2 * width : n;
            size_t i = lo, j = mid, k = lo;
            cmps += mid < hi;
            if (mid < hi && !recseq_le(r, s, mid - 1, mid)) {
                while (i < mid && j < hi) {
                    cmps++;
                    size_t t = recseq_le(r, s, i, j) ? i++ : j++;
                    r2[k] = r[t];
                    s2[k++] = s[t];
                }
            }
            memcpy(&r2[k], &r[i], (mid - i) * sizeof(*r));
            memcpy(&s2[k], &s[i], (mid - i) * sizeof(*s));
            k += mid - i;
            memcpy(&r2[k], &r[j], (hi - j) * sizeof(*r));
            memcpy(&s2[k], &s[j], (hi - j) * sizeof(*s));
        }
        tl_record_t* tr = r; r = r2; r2 = tr;
        tl_seq_t* ts = s; s = s2; s2 = ts;
    }

    if (r != rv->data) {   /* an odd number of passes ends in the scratch */
        memcpy(rv->data, r, n * sizeof(*r));
        memcpy(seqs, s, n * sizeof(*s));
    }

    tl__free(rv->alloc, buf);
#ifdef TL_TEST_HOOKS
    tl_atomic_fetch_add_u64(&tl_test_recvec_sort_compares, cmps, TL_MO_RELAXED);
#else
    (void)cmps;
#endif
    return TL_OK;
}

/*===========================================================================
 * Ownership Transfer
 *===========================================================================*/

tl_record_t* tl_recvec_take(tl_recvec_t* rv, size_t* out_len) {
    TL_ASSERT(rv != NULL);
    TL_ASSERT(out_len != NULL);

    tl_record_t* data = rv->data;
    *out_len = rv->len;

    rv->data = NULL;
    rv->len = 0;
    rv->cap = 0;

    return data;
}
