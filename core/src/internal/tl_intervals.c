#include "tl_intervals.h"
#include <string.h>

/*===========================================================================*/
/* Internal Helpers */
/*===========================================================================*/

static const size_t INTERVALS_MIN_CAPACITY = 8;

static tl_status_t intervals_reserve(tl_intervals_t* iv, size_t min_cap) {
    if (min_cap <= iv->cap) {
        return TL_OK;
    }

    size_t new_cap = tl__grow_capacity(iv->cap, min_cap, INTERVALS_MIN_CAPACITY);
    if (new_cap == 0 || tl__alloc_would_overflow(new_cap, sizeof(tl_interval_t))) {
        return TL_ENOMEM;
    }

    tl_interval_t* new_data = tl__realloc(iv->alloc, iv->data,
                                          new_cap * sizeof(tl_interval_t));
    if (new_data == NULL) {
        return TL_ENOMEM;
    }

    iv->data = new_data;
    iv->cap = new_cap;
    return TL_OK;
}

static void intervals_coalesce(tl_intervals_t* iv) {
    if (iv->len <= 1) {
        return;
    }

    size_t write = 0;
    for (size_t read = 0; read < iv->len; read++) {
        const tl_interval_t* cur = &iv->data[read];

        if (write == 0) {
            iv->data[write++] = *cur;
            continue;
        }

        tl_interval_t* prev = &iv->data[write - 1];
        if (prev->end_unbounded) {
            if (prev->max_seq == cur->max_seq) {
                continue;
            }
            if (cur->start <= prev->start) {
                iv->data[write - 1] = *cur;
                continue;
            }
            prev->end_unbounded = false;
            prev->end = cur->start;
        }

        if (!prev->end_unbounded &&
            prev->max_seq == cur->max_seq &&
            prev->end >= cur->start) {
            if (cur->end_unbounded) {
                prev->end_unbounded = true;
                prev->end = 0;
            } else if (cur->end > prev->end) {
                prev->end = cur->end;
            }
            continue;
        }

        iv->data[write++] = *cur;
    }

    iv->len = write;
}

/*===========================================================================*/
/* Lifecycle */
/*===========================================================================*/

void tl_intervals_init(tl_intervals_t* iv, tl_alloc_ctx_t* alloc) {
    TL_ASSERT(iv != NULL);
    TL_ASSERT(alloc != NULL);

    iv->data = NULL;
    iv->len = 0;
    iv->cap = 0;
    iv->alloc = alloc;
}

void tl_intervals_destroy(tl_intervals_t* iv) {
    if (iv == NULL) {
        return;
    }

    if (iv->data != NULL) {
        tl__free(iv->alloc, iv->data);
    }

    iv->data = NULL;
    iv->len = 0;
    iv->cap = 0;
}

void tl_intervals_clear(tl_intervals_t* iv) {
    TL_ASSERT(iv != NULL);
    iv->len = 0;
}

/*===========================================================================*/
/* Insertion */
/*===========================================================================*/

static tl_status_t intervals_union_impl(tl_intervals_t* out,
                                        const tl_interval_t* a, size_t a_len,
                                        const tl_interval_t* b, size_t b_len);

static bool interval_eq(const tl_interval_t* a, const tl_interval_t* b) {
    return a->start == b->start && a->end_unbounded == b->end_unbounded &&
           (a->end_unbounded || a->end == b->end) && a->max_seq == b->max_seq;
}

/* Room for min_cap intervals in the set iv, whose array is the refcounted
 * buffer *rc, before a splice that writes from index first on (F-043). A
 * reader holds the first iv->len intervals or fewer, so writing past them is
 * safe even while it shares the buffer; rewriting one of them moves the set to
 * a buffer of its own first (copy on write), and growth while shared copies too
 * (tl_rcbuf_reserve). On error iv and *rc are unchanged. */
static tl_status_t intervals_reserve_shared(tl_intervals_t* iv, tl_rcbuf_t** rc,
                                            size_t first, size_t min_cap) {
    if (first < iv->len && tl_rcbuf_shared(*rc)) {
        tl_rcbuf_t* b = tl_rcbuf_create(iv->alloc, TL_MAX(min_cap, iv->len),
                                        sizeof(tl_interval_t));
        if (b == NULL) {
            return TL_ENOMEM;
        }
        memcpy(b->data, iv->data, iv->len * sizeof(tl_interval_t));
        tl_rcbuf_release(*rc);   /* its readers keep it */
        *rc = b;
    } else {
        tl_status_t st = tl_rcbuf_reserve(iv->alloc, rc, iv->len, min_cap,
                                          sizeof(tl_interval_t));
        if (st != TL_OK) {
            return st;
        }
    }
    iv->data = TL_RCBUF_DATA(*rc, tl_interval_t);
    iv->cap = (*rc)->cap;
    return TL_OK;
}

/* Insert [t1, t2), or [t1, +inf) when t2_unbounded, at seq (F-048): the
 * intervals [lo, hi) that touch it are replaced by their union with it. lo is
 * the first interval ending at or after t1 and hi the first starting after
 * t2, so a touching neighbour with the same seq merges and every interval
 * outside [lo, hi) stays apart from the new pieces. Cost: two binary
 * searches, the union of the k = hi - lo touched intervals, one memmove of
 * the tail. Every allocation comes before the first write to iv, so
 * TL_ENOMEM leaves the set unchanged (F-022). rc: NULL, or the shared buffer
 * that holds iv's array (tl_intervals_insert_shared). */
static tl_status_t intervals_splice(tl_intervals_t* iv, tl_rcbuf_t** rc,
                                    tl_ts_t t1, tl_ts_t t2,
                                    bool t2_unbounded, tl_seq_t seq) {
    size_t lo = 0;
    size_t hi = iv->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (!iv->data[mid].end_unbounded && iv->data[mid].end < t1) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    hi = iv->len;
    if (!t2_unbounded) {
        size_t first = lo;
        while (first < hi) {
            size_t mid = first + (hi - first) / 2;
            if (iv->data[mid].start <= t2) {
                first = mid + 1;
            } else {
                hi = mid;
            }
        }
    }
    size_t k = hi - lo;

    /* The union of k canonical intervals and one more has at most 2k + 1
     * pieces. ponytail: up to three touched intervals (every point delete)
     * fit this stack buffer, which union_impl then never grows; wider
     * inserts take the heap. */
    tl_interval_t local[8];
    tl_intervals_t pieces = {.data = local, .len = 0, .cap = 8, .alloc = iv->alloc};
    if (k > 3) {
        pieces.data = NULL;
        pieces.cap = 0;
    }
    tl_interval_t add = {.start = t1, .end = t2_unbounded ? 0 : t2,
                         .end_unbounded = t2_unbounded, .max_seq = seq};
    tl_status_t st = intervals_union_impl(&pieces, k > 0 ? &iv->data[lo] : NULL, k,
                                          &add, 1);
    size_t n = pieces.len;
    /* Leading pieces equal to the intervals they replace are not written
     * again: a delete after the last one, even one adjacent to it (another
     * seq, so they do not merge), then only appends (F-043). */
    size_t same = 0;
    while (st == TL_OK && same < k && same < n &&
           interval_eq(&pieces.data[same], &iv->data[lo + same])) {
        same++;
    }
    if (st == TL_OK) {
        st = (rc != NULL) ? intervals_reserve_shared(iv, rc, lo + same, iv->len - k + n)
                          : intervals_reserve(iv, iv->len - k + n);
    }
    if (st == TL_OK) {
        memmove(&iv->data[lo + n], &iv->data[hi], (iv->len - hi) * sizeof(tl_interval_t));
        memcpy(&iv->data[lo + same], &pieces.data[same], (n - same) * sizeof(tl_interval_t));
        iv->len = iv->len - k + n;
    }
    if (pieces.data != local) {
        tl_intervals_destroy(&pieces);
    }
    return st;
}

tl_status_t tl_intervals_insert(tl_intervals_t* iv, tl_ts_t t1, tl_ts_t t2, tl_seq_t seq) {
    TL_ASSERT(iv != NULL);

    if (t1 == t2) {
        return TL_OK;
    }
    if (t1 > t2 || seq == 0) {
        return TL_EINVAL;
    }
    return intervals_splice(iv, NULL, t1, t2, false, seq);
}

tl_status_t tl_intervals_insert_unbounded(tl_intervals_t* iv, tl_ts_t t1, tl_seq_t seq) {
    TL_ASSERT(iv != NULL);
    if (seq == 0) {
        return TL_EINVAL;
    }
    return intervals_splice(iv, NULL, t1, 0, true, seq);
}

tl_status_t tl_intervals_insert_shared(tl_rcbuf_t** rc, size_t* len, tl_alloc_ctx_t* alloc,
                                       tl_ts_t t1, tl_ts_t t2, tl_seq_t seq) {
    TL_ASSERT(rc != NULL && len != NULL && alloc != NULL);
    TL_ASSERT(*rc != NULL || *len == 0);

    if (t1 == t2) {
        return TL_OK;
    }
    if (t1 > t2 || seq == 0) {
        return TL_EINVAL;
    }
    tl_intervals_t iv = {
        .data = (*rc != NULL) ? TL_RCBUF_DATA(*rc, tl_interval_t) : NULL,
        .len = *len,
        .cap = (*rc != NULL) ? (*rc)->cap : 0,
        .alloc = alloc
    };
    tl_status_t st = intervals_splice(&iv, rc, t1, t2, false, seq);
    *len = iv.len;
    return st;
}

/*===========================================================================*/
/* Point Containment */
/*===========================================================================*/

static tl_seq_t intervals_max_seq_internal(const tl_interval_t* data, size_t len, tl_ts_t ts) {
    if (len == 0) {
        return 0;
    }

    size_t lo = 0;
    size_t hi = len;

    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (data[mid].start <= ts) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    if (lo == 0) {
        return 0;
    }

    const tl_interval_t* cand = &data[lo - 1];
    if (cand->end_unbounded || ts < cand->end) {
        return cand->max_seq;
    }

    return 0;
}

tl_seq_t tl_intervals_imm_max_seq(tl_intervals_imm_t iv, tl_ts_t ts) {
    return intervals_max_seq_internal(iv.data, iv.len, ts);
}

/*===========================================================================*/
/* Set Operations */
/*===========================================================================*/

static tl_status_t intervals_append(tl_intervals_t* out,
                                    tl_ts_t start,
                                    tl_ts_t end,
                                    bool end_unbounded,
                                    tl_seq_t max_seq) {
    if (max_seq == 0) {
        return TL_OK;
    }
    if (!end_unbounded && start >= end) {
        return TL_OK;
    }

    if (out->len > 0) {
        tl_interval_t* prev = &out->data[out->len - 1];
        if (prev->end_unbounded) {
            return TL_OK;
        }
        if (prev->max_seq == max_seq && prev->end == start) {
            if (end_unbounded) {
                prev->end_unbounded = true;
                prev->end = 0;
            } else {
                prev->end = end;
            }
            return TL_OK;
        }
    }

    if (out->len >= out->cap) {
        tl_status_t st = intervals_reserve(out, out->len + 1);
        if (st != TL_OK) {
            return st;
        }
    }

    out->data[out->len].start = start;
    out->data[out->len].end = end;
    out->data[out->len].end_unbounded = end_unbounded;
    out->data[out->len].max_seq = max_seq;
    out->len++;
    return TL_OK;
}

static tl_status_t intervals_union_impl(tl_intervals_t* out,
                                        const tl_interval_t* a,
                                        size_t a_len,
                                        const tl_interval_t* b,
                                        size_t b_len) {
    tl_intervals_clear(out);

    if (a_len > SIZE_MAX - b_len) {
        return TL_ENOMEM;
    }
    size_t max_len = a_len + b_len;
    if (max_len > 0) {
        tl_status_t st = intervals_reserve(out, max_len);
        if (st != TL_OK) {
            return st;
        }
    }

    size_t ia = 0;
    size_t ib = 0;

    bool active_a = false;
    bool active_b = false;
    bool end_unbounded_a = false;
    bool end_unbounded_b = false;
    tl_seq_t val_a = 0;
    tl_seq_t val_b = 0;
    tl_ts_t end_a = 0;
    tl_ts_t end_b = 0;

    bool has_pos = false;
    tl_ts_t pos = 0;
    if (ia < a_len) {
        pos = a[ia].start;
        has_pos = true;
    }
    if (ib < b_len) {
        if (!has_pos || b[ib].start < pos) {
            pos = b[ib].start;
        }
        has_pos = true;
    }
    if (!has_pos) {
        return TL_OK;
    }

    for (;;) {
        if (ia < a_len && a[ia].start == pos) {
            active_a = true;
            end_unbounded_a = a[ia].end_unbounded;
            val_a = a[ia].max_seq;
            end_a = a[ia].end;
            ia++;
        }
        if (ib < b_len && b[ib].start == pos) {
            active_b = true;
            end_unbounded_b = b[ib].end_unbounded;
            val_b = b[ib].max_seq;
            end_b = b[ib].end;
            ib++;
        }

        bool has_next = false;
        tl_ts_t next = 0;

        if (ia < a_len) {
            next = a[ia].start;
            has_next = true;
        }
        if (ib < b_len) {
            if (!has_next || b[ib].start < next) {
                next = b[ib].start;
            }
            has_next = true;
        }
        if (active_a && !end_unbounded_a) {
            if (!has_next || end_a < next) {
                next = end_a;
            }
            has_next = true;
        }
        if (active_b && !end_unbounded_b) {
            if (!has_next || end_b < next) {
                next = end_b;
            }
            has_next = true;
        }

        tl_seq_t max_seq = 0;
        if (active_a && val_a > max_seq) {
            max_seq = val_a;
        }
        if (active_b && val_b > max_seq) {
            max_seq = val_b;
        }

        if (!has_next) {
            if (max_seq > 0) {
                tl_status_t st = intervals_append(out, pos, 0, true, max_seq);
                if (st != TL_OK) {
                    return st;
                }
            }
            break;
        }

        if (max_seq > 0 && pos < next) {
            tl_status_t st = intervals_append(out, pos, next, false, max_seq);
            if (st != TL_OK) {
                return st;
            }
        }

        pos = next;
        if (active_a && !end_unbounded_a && pos == end_a) {
            active_a = false;
            val_a = 0;
            end_a = 0;
            end_unbounded_a = false;
        }
        if (active_b && !end_unbounded_b && pos == end_b) {
            active_b = false;
            val_b = 0;
            end_b = 0;
            end_unbounded_b = false;
        }
    }

    return TL_OK;
}

tl_status_t tl_intervals_union_imm(tl_intervals_t* out,
                                   tl_intervals_imm_t a,
                                   tl_intervals_imm_t b) {
    TL_ASSERT(out != NULL);

    return intervals_union_impl(out, a.data, a.len, b.data, b.len);
}

void tl_intervals_clip(tl_intervals_t* iv, tl_ts_t t1, tl_ts_t t2) {
    TL_ASSERT(iv != NULL);
    TL_ASSERT(t1 < t2);

    size_t write = 0;

    for (size_t read = 0; read < iv->len; read++) {
        tl_interval_t* cur = &iv->data[read];

        tl_ts_t start = TL_MAX(cur->start, t1);
        tl_ts_t end;

        if (cur->end_unbounded) {
            end = t2;
        } else {
            end = TL_MIN(cur->end, t2);
        }

        if (start >= end) {
            continue;
        }

        iv->data[write].start = start;
        iv->data[write].end = end;
        iv->data[write].end_unbounded = false;
        iv->data[write].max_seq = cur->max_seq;
        write++;
    }

    iv->len = write;
    intervals_coalesce(iv);
}

void tl_intervals_clip_lower(tl_intervals_t* iv, tl_ts_t t1) {
    TL_ASSERT(iv != NULL);

    size_t write = 0;

    for (size_t read = 0; read < iv->len; read++) {
        tl_interval_t* cur = &iv->data[read];

        if (cur->end_unbounded) {
            iv->data[write].start = TL_MAX(cur->start, t1);
            iv->data[write].end = 0;
            iv->data[write].end_unbounded = true;
            iv->data[write].max_seq = cur->max_seq;
            write++;
        } else {
            if (cur->end <= t1) {
                continue;
            }
            iv->data[write].start = TL_MAX(cur->start, t1);
            iv->data[write].end = cur->end;
            iv->data[write].end_unbounded = false;
            iv->data[write].max_seq = cur->max_seq;
            write++;
        }
    }

    iv->len = write;
    intervals_coalesce(iv);
}

/*===========================================================================*/
/* Ownership Transfer */
/*===========================================================================*/

tl_interval_t* tl_intervals_take(tl_intervals_t* iv, size_t* out_len) {
    TL_ASSERT(iv != NULL);
    TL_ASSERT(out_len != NULL);

    tl_interval_t* data = iv->data;
    *out_len = iv->len;

    iv->data = NULL;
    iv->len = 0;
    iv->cap = 0;

    return data;
}

/*===========================================================================*/
/* Cursor Operations */
/*===========================================================================*/

tl_seq_t tl_intervals_cursor_max_seq(tl_intervals_cursor_t* cur, tl_ts_t ts) {
    while (cur->pos < cur->len) {
        const tl_interval_t* iv = &cur->data[cur->pos];

        if (iv->end_unbounded) {
            return (ts >= iv->start) ? iv->max_seq : 0;
        }

        if (ts < iv->end) {
            break;
        }

        cur->pos++;
    }

    if (cur->pos >= cur->len) {
        return 0;
    }

    const tl_interval_t* iv = &cur->data[cur->pos];
    if (ts >= iv->start && (iv->end_unbounded || ts < iv->end)) {
        return iv->max_seq;
    }

    return 0;
}

bool tl_intervals_cursor_skip_to(tl_intervals_cursor_t* cur, tl_ts_t ts,
                                 tl_ts_t* out) {
    TL_ASSERT(out != NULL);

    while (cur->pos < cur->len) {
        const tl_interval_t* iv = &cur->data[cur->pos];

        if (iv->end_unbounded) {
            if (ts >= iv->start) {
                return false;
            }
            *out = ts;
            return true;
        }

        if (ts < iv->end) {
            if (ts >= iv->start) {
                *out = iv->end;
                return true;
            }
            *out = ts;
            return true;
        }

        cur->pos++;
    }

    *out = ts;
    return true;
}

/*===========================================================================*/
/* Validation */
/*===========================================================================*/

/* Also the canonical-form EINVAL check of tl_segment_build_l0 (CLAUDE.md
 * invariant #5). */
bool tl_intervals_arr_validate(const tl_interval_t* data, size_t len) {
    if (len == 0) {
        return true;
    }

    if (data == NULL) {
        return false;
    }

    for (size_t i = 0; i < len; i++) {
        const tl_interval_t* cur = &data[i];

        if (!cur->end_unbounded && cur->start >= cur->end) {
            return false;
        }
        if (cur->max_seq == 0) {
            return false;
        }
        if (cur->end_unbounded && i < len - 1) {
            return false;
        }

        if (i > 0) {
            const tl_interval_t* prev = &data[i - 1];

            if (cur->start < prev->start) {
                return false;
            }

            if (!prev->end_unbounded && prev->end > cur->start) {
                return false;
            }

            if (!prev->end_unbounded &&
                prev->end == cur->start &&
                prev->max_seq == cur->max_seq) {
                return false;
            }
        }
    }

    return true;
}

bool tl_intervals_validate(const tl_intervals_t* iv) {
    if (iv == NULL) {
        return false;
    }

    return tl_intervals_arr_validate(iv->data, iv->len);
}
