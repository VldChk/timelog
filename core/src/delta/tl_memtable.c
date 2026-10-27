#include "tl_memtable.h"
#include "../internal/tl_locks.h"
#include <stdlib.h>
#include <string.h>

/*===========================================================================
 * Lifecycle
 *===========================================================================*/

tl_status_t tl_memtable_init(tl_memtable_t* mt,
                              tl_alloc_ctx_t* alloc,
                              size_t memtable_max_bytes,
                              size_t ooo_budget_bytes,
                              size_t sealed_max_runs) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(alloc != NULL);
    TL_ASSERT(sealed_max_runs > 0);

    memset(mt, 0, sizeof(*mt));

    mt->alloc = alloc;

    tl_recvec_init(&mt->ooo_head, alloc);
    tl_seqvec_init(&mt->ooo_head_seqs, alloc);
    tl_intervals_init(&mt->active_tombs, alloc);
    tl_recvec_init(&mt->pending_drops, alloc);

    /* Preallocated to its final capacity so the seal hot path never needs to
     * realloc and never has a partial-failure mode to roll back. */
    mt->sealed = TL_NEW_ARRAY(alloc, tl_memrun_t*, sealed_max_runs);
    if (mt->sealed == NULL) {
        tl_recvec_destroy(&mt->ooo_head);
        tl_seqvec_destroy(&mt->ooo_head_seqs);
        tl_intervals_destroy(&mt->active_tombs);
        return TL_ENOMEM;
    }
    mt->sealed_head = 0;
    mt->sealed_len = 0;
    mt->sealed_max_runs = sealed_max_runs;
    mt->sealed_epoch = 0;

    mt->memtable_max_bytes = memtable_max_bytes;
    mt->ooo_budget_bytes = ooo_budget_bytes;
    mt->ooo_chunk_records = 0;  /* Derived below */
    mt->ooo_run_limit = TL_DEFAULT_OOO_RUN_LIMIT;

    mt->last_inorder_ts = TL_TS_MIN;
    mt->active_bytes_est = 0;
    mt->epoch = 0;

    mt->ooo_runs = NULL;
    mt->ooo_head_sorted = true;
    mt->ooo_head_last_ts = TL_TS_MIN;
    mt->ooo_head_last_handle = 0;
    mt->ooo_next_gen = 0;

    /* Pick OOO chunk size so a few chunks fit within the OOO byte budget.
     * Sizing uses the head-record footprint (record + per-record seq) instead
     * of just sizeof(tl_record_t); using the smaller value would let the head
     * grow past the budget before the threshold is crossed. */
    size_t ooo_head_record_bytes = TL_RECORD_SIZE + sizeof(tl_seq_t);
    size_t budget_records = ooo_budget_bytes / ooo_head_record_bytes;
    size_t chunk = budget_records / TL_OOO_TARGET_RUNS;
    if (chunk < TL_OOO_CHUNK_MIN_RECORDS) {
        chunk = TL_OOO_CHUNK_MIN_RECORDS;
    }
    if (chunk > TL_OOO_CHUNK_MAX_RECORDS) {
        chunk = TL_OOO_CHUNK_MAX_RECORDS;
    }
    mt->ooo_chunk_records = chunk;

    return TL_OK;
}

void tl_memtable_destroy(tl_memtable_t* mt) {
    if (mt == NULL) {
        return;
    }

    for (size_t i = 0; i < mt->sealed_len; i++) {
        size_t idx = tl_memtable_sealed_index(mt, i);
        if (mt->sealed[idx] != NULL) {
            tl_memrun_release(mt->sealed[idx]);
        }
    }

    if (mt->sealed != NULL) {
        tl__free(mt->alloc, (void*)mt->sealed);
        mt->sealed = NULL;
    }
    mt->sealed_len = 0;
    mt->sealed_head = 0;
    mt->sealed_epoch = 0;

    tl_rcbuf_release(mt->run);
    tl_rcbuf_release(mt->run_seqs);
    mt->run = NULL;
    mt->run_seqs = NULL;
    mt->run_len = 0;
    tl_recvec_destroy(&mt->ooo_head);
    tl_seqvec_destroy(&mt->ooo_head_seqs);
    tl_intervals_destroy(&mt->active_tombs);
    tl_rcbuf_release(mt->tombs_snap);
    mt->tombs_snap = NULL;
    tl_recvec_destroy(&mt->pending_drops);   /* no callbacks at close */
    if (mt->ooo_runs != NULL) {
        tl_ooorunset_release(mt->ooo_runs);
        mt->ooo_runs = NULL;
    }
}

/*===========================================================================
 * Insert Operations
 *===========================================================================*/

static void memtable_add_bytes(tl_memtable_t* mt, size_t add) {
    if (add == 0) {
        return;
    }
    if (mt->active_bytes_est > SIZE_MAX - add) {
        mt->active_bytes_est = SIZE_MAX;
        return;
    }
    mt->active_bytes_est += add;
}

static void memtable_add_record_bytes(tl_memtable_t* mt, size_t count) {
    if (count == 0) {
        return;
    }
    size_t rec_bytes = TL_RECORD_SIZE + sizeof(tl_seq_t);
    if (tl__alloc_would_overflow(count, rec_bytes)) {
        mt->active_bytes_est = SIZE_MAX;
        return;
    }
    memtable_add_bytes(mt, count * rec_bytes);
}

static void memtable_sub_bytes(tl_memtable_t* mt, size_t dec) {
    if (mt->active_bytes_est < dec) {
        mt->active_bytes_est = SIZE_MAX;
    } else {
        mt->active_bytes_est -= dec;
    }
}

static void memtable_reset_ooo_head(tl_memtable_t* mt) {
    /* Appends refill the head one chunk at a time, so it keeps that capacity;
     * a batch can leave it far larger, and that is not kept for the life of
     * the log (F-157). */
    if (mt->ooo_head.cap > 2 * mt->ooo_chunk_records) {
        tl_recvec_destroy(&mt->ooo_head);
        tl_seqvec_destroy(&mt->ooo_head_seqs);
    }
    tl_recvec_clear(&mt->ooo_head);
    tl_seqvec_clear(&mt->ooo_head_seqs);
    mt->ooo_head_sorted = true;
    mt->ooo_head_last_ts = TL_TS_MIN;
    mt->ooo_head_last_handle = 0;
}

static void memtable_adjust_tomb_bytes(tl_memtable_t* mt,
                                       size_t before_len,
                                       size_t after_len) {
    if (before_len == after_len) {
        return;
    }

    size_t diff = (after_len > before_len)
                    ? (after_len - before_len)
                    : (before_len - after_len);

    if (tl__alloc_would_overflow(diff, sizeof(tl_interval_t))) {
        /* Saturate conservatively on overflow. */
        mt->active_bytes_est = SIZE_MAX;
        return;
    }

    size_t bytes = diff * sizeof(tl_interval_t);

    if (after_len > before_len) {
        memtable_add_bytes(mt, bytes);
    } else {
        if (mt->active_bytes_est < bytes) {
            mt->active_bytes_est = SIZE_MAX;
        } else {
            mt->active_bytes_est -= bytes;
        }
    }
}

static size_t memtable_ooo_bytes_est(const tl_memtable_t* mt) {
    size_t head_len = tl_recvec_len(&mt->ooo_head);
    size_t runs_len = tl_ooorunset_total_len(mt->ooo_runs);

    size_t bytes = 0;

    if (head_len > 0) {
        size_t head_bytes = TL_RECORD_SIZE + sizeof(tl_seq_t);
        if (tl__alloc_would_overflow(head_len, head_bytes)) {
            return SIZE_MAX;
        }
        bytes += head_len * head_bytes;
    }

    if (runs_len > 0) {
        if (tl__alloc_would_overflow(runs_len, TL_RECORD_SIZE)) {
            return SIZE_MAX;
        }
        if (bytes > SIZE_MAX - runs_len * TL_RECORD_SIZE) {
            return SIZE_MAX;
        }
        bytes += runs_len * TL_RECORD_SIZE;
    }

    return bytes;
}

static void ooo_head_note_append(tl_memtable_t* mt, tl_ts_t ts, tl_handle_t handle) {
    size_t head_len = tl_recvec_len(&mt->ooo_head);
    if (head_len <= 1) {
        mt->ooo_head_sorted = true;
        mt->ooo_head_last_ts = ts;
        mt->ooo_head_last_handle = handle;
        return;
    }

    if (mt->ooo_head_sorted) {
        if (ts < mt->ooo_head_last_ts ||
            (ts == mt->ooo_head_last_ts && handle < mt->ooo_head_last_handle)) {
            mt->ooo_head_sorted = false;
        }
    }

    mt->ooo_head_last_ts = ts;
    mt->ooo_head_last_handle = handle;
}

static tl_status_t memtable_count_sorted_tomb_drops(const tl_record_t* records,
                                                    const tl_seq_t* seqs,
                                                    size_t len,
                                                    tl_intervals_imm_t tombs,
                                                    size_t* out_count) {
    TL_ASSERT(out_count != NULL);

    if (len == 0 || tombs.len == 0) {
        *out_count = 0;
        return TL_OK;
    }
    if (records == NULL || seqs == NULL) {
        return TL_EINTERNAL;
    }

    tl_intervals_cursor_t cur;
    tl_intervals_cursor_init(&cur, tombs);

    size_t count = 0;
    for (size_t i = 0; i < len; i++) {
        tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, records[i].ts);
        if (tomb_seq > seqs[i]) {
            count++;
        }
    }
    *out_count = count;
    return TL_OK;
}

/*
 * Turn the OOO head into one sorted, immutable run stamped applied_seq.
 *
 * Every current tombstone is applied on the way: a record that a tombstone
 * newer than the record covers moves into mt->pending_drops, whose callbacks
 * fire at the next seal, so applied_seq is exact for the run. Without that
 * sink the opportunistic flush had to skip such a head, and every later
 * insert rescanned it (F-046).
 *
 * On error nothing has changed: the head, the runs and the sink are as they
 * were.
 */
static tl_status_t memtable_flush_ooo_head(tl_memtable_t* mt,
                                           bool required,
                                           tl_seq_t applied_seq) {
    size_t head_len = tl_recvec_len(&mt->ooo_head);
    if (head_len == 0) {
        return TL_OK;
    }

    if (!required && mt->ooo_run_limit > 0 &&
        tl_ooorunset_count(mt->ooo_runs) >= mt->ooo_run_limit) {
        return TL_EBUSY;
    }

    if (head_len > SIZE_MAX / sizeof(tl_record_t)) {
        return TL_EOVERFLOW;
    }

    size_t bytes = head_len * sizeof(tl_record_t);
    size_t seq_bytes = head_len * sizeof(tl_seq_t);
    tl_record_t* copy = tl__malloc(mt->alloc, bytes);
    if (copy == NULL) {
        return TL_ENOMEM;
    }
    tl_seq_t* copy_seqs = tl__malloc(mt->alloc, seq_bytes);
    if (copy_seqs == NULL) {
        tl__free(mt->alloc, copy);
        return TL_ENOMEM;
    }

    memcpy(copy, tl_recvec_data(&mt->ooo_head), bytes);
    memcpy(copy_seqs, tl_seqvec_data(&mt->ooo_head_seqs), seq_bytes);

    if (!mt->ooo_head_sorted && head_len > 1) {
        tl_recvec_t tmp = {
            .data = copy,
            .len = head_len,
            .cap = head_len,
            .alloc = mt->alloc
        };
        tl_status_t sort_st = tl_recvec_sort_with_seqs(&tmp, copy_seqs);
        if (sort_st != TL_OK) {
            tl__free(mt->alloc, copy_seqs);
            tl__free(mt->alloc, copy);
            return sort_st;
        }
    }

    /* Room in the sink for every record a newer tombstone covers, before
     * anything changes, so the pushes below cannot fail half way. */
    tl_intervals_imm_t tombs = tl_intervals_as_imm(&mt->active_tombs);
    size_t drops_len = tl_recvec_len(&mt->pending_drops);
    size_t n_drop = 0;
    tl_status_t st = memtable_count_sorted_tomb_drops(copy, copy_seqs, head_len,
                                                      tombs, &n_drop);
    if (st == TL_OK && n_drop > 0) {
        st = tl_recvec_reserve(&mt->pending_drops, drops_len + n_drop);
    }
    if (st != TL_OK) {
        tl__free(mt->alloc, copy_seqs);
        tl__free(mt->alloc, copy);
        return st;
    }

    size_t out_len = head_len;
    if (n_drop > 0) {
        tl_intervals_cursor_t cur;
        tl_intervals_cursor_init(&cur, tombs);
        out_len = 0;
        for (size_t i = 0; i < head_len; i++) {
            if (tl_intervals_cursor_max_seq(&cur, copy[i].ts) > copy_seqs[i]) {
                st = tl_recvec_push(&mt->pending_drops, copy[i].ts, copy[i].handle);
                TL_ASSERT(st == TL_OK);   /* reserved above */
                continue;
            }
            copy[out_len++] = copy[i];
        }
    }

    tl__free(mt->alloc, copy_seqs);

    if (out_len == 0) {
        tl__free(mt->alloc, copy);
    } else {
        uint64_t gen = ++mt->ooo_next_gen;
        tl_ooorun_t* run = NULL;
        tl_ooorunset_t* new_set = NULL;
        st = tl_ooorun_create(mt->alloc, copy, out_len, applied_seq, gen, &run);
        if (st != TL_OK) {
            tl__free(mt->alloc, copy);
        } else {
            st = tl_ooorunset_append(mt->alloc, mt->ooo_runs, run, &new_set);
            tl_ooorun_release(run);   /* the new set holds its own reference */
        }
        if (st != TL_OK) {
            mt->pending_drops.len = drops_len;   /* undo this flush's drops */
            return st;
        }

        tl_ooorunset_t* old_set = mt->ooo_runs;
        mt->ooo_runs = new_set;
        if (old_set != NULL) {
            tl_ooorunset_release(old_set);
        }
    }

    /* The run keeps no per-record seqs. Dropped records stay in the estimate
     * (they sit in the sink) until the seal resets it. */
    memtable_reset_ooo_head(mt);
    memtable_sub_bytes(mt, seq_bytes);
    mt->epoch++;
    return TL_OK;
}

/* Room for min_cap records in the run and in its seqs: in place unless a
 * memview shares a buffer (F-043). On error the run's records are unchanged. */
static tl_status_t memtable_run_reserve(tl_memtable_t* mt, size_t min_cap) {
    tl_status_t st = tl_rcbuf_reserve(mt->alloc, &mt->run, mt->run_len, min_cap,
                                      sizeof(tl_record_t));
    if (st == TL_OK) {
        st = tl_rcbuf_reserve(mt->alloc, &mt->run_seqs, mt->run_len, min_cap,
                              sizeof(tl_seq_t));
    }
    return st;
}

/* Append to the run; its room is reserved. */
static void memtable_run_push(tl_memtable_t* mt, tl_ts_t ts, tl_handle_t handle,
                              tl_seq_t seq) {
    TL_RCBUF_DATA(mt->run, tl_record_t)[mt->run_len] =
        (tl_record_t){ .ts = ts, .handle = handle };
    TL_RCBUF_DATA(mt->run_seqs, tl_seq_t)[mt->run_len] = seq;
    mt->run_len++;
    mt->last_inorder_ts = ts;
}

/* ponytail: a delete followed by a read copies all T pending tombstones once
 * more, as every capture did before F-043; give tl_intervals_t copy-on-write
 * storage if alternating deletes and reads over a large T ever matter. */
tl_status_t tl_memtable_share_tombs(tl_memtable_t* mt, tl_rcbuf_t** out) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(out != NULL);

    size_t n = tl_intervals_len(&mt->active_tombs);
    *out = NULL;
    if (n == 0) {
        return TL_OK;
    }
    if (mt->tombs_snap == NULL) {
        tl_rcbuf_t* b = tl_rcbuf_create(mt->alloc, n, sizeof(tl_interval_t));
        if (b == NULL) {
            return TL_ENOMEM;
        }
        memcpy(b->data, tl_intervals_as_imm(&mt->active_tombs).data,
               n * sizeof(tl_interval_t));
        mt->tombs_snap = b;
    }
    *out = tl_rcbuf_acquire(mt->tombs_snap);
    return TL_OK;
}

tl_status_t tl_memtable_insert(tl_memtable_t* mt, tl_ts_t ts, tl_handle_t handle,
                                tl_seq_t seq) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(seq > 0);

    tl_status_t st;

    if (mt->run_len == 0 || ts >= mt->last_inorder_ts) {
        /* In-order fast path: append to the sorted run. */
        if (mt->run_len == SIZE_MAX) {
            return TL_ENOMEM;
        }
        st = memtable_run_reserve(mt, mt->run_len + 1);
        if (st != TL_OK) {
            return st;
        }
        memtable_run_push(mt, ts, handle, seq);
    } else {
        /* Out-of-order: append to the OOO head buffer. The head stays
         * unsorted until flush or seal, keeping ingest O(1). */
        size_t head_len = tl_recvec_len(&mt->ooo_head);
        if (head_len == SIZE_MAX) {
            return TL_ENOMEM;
        }
        st = tl_recvec_reserve(&mt->ooo_head, head_len + 1);
        if (st != TL_OK) {
            return st;
        }
        st = tl_seqvec_reserve(&mt->ooo_head_seqs, head_len + 1);
        if (st != TL_OK) {
            return st;
        }
        st = tl_recvec_push(&mt->ooo_head, ts, handle);
        TL_ASSERT(st == TL_OK);
        st = tl_seqvec_push(&mt->ooo_head_seqs, seq);
        TL_ASSERT(st == TL_OK);
        ooo_head_note_append(mt, ts, handle);
    }

    mt->epoch++;
    memtable_add_record_bytes(mt, 1);

    /* Opportunistic head flush: once the head reaches the chunk size, turn it
     * into a sorted immutable run so the head buffer stays bounded. The
     * insert itself is already committed, so a flush failure only surfaces as
     * TL_EBUSY (the record IS in the log). */
    if (tl_recvec_len(&mt->ooo_head) >= mt->ooo_chunk_records) {
        tl_status_t flush_st = memtable_flush_ooo_head(mt, false, seq);
        if (flush_st != TL_OK) {
            return TL_EBUSY;
        }
    }

    return TL_OK;
}

/* Full scan: a hint of "mostly sorted" is not a guarantee, so we must verify
 * the entire batch before taking the fast-path bulk append. */
static bool batch_is_sorted(const tl_record_t* records, size_t n) {
    if (n <= 1) {
        return true;
    }
    for (size_t i = 0; i < n - 1; i++) {
        if (records[i].ts > records[i + 1].ts) {
            return false;
        }
    }
    return true;
}

tl_status_t tl_memtable_insert_batch(tl_memtable_t* mt,
                                      const tl_record_t* records, size_t n,
                                      uint32_t flags,
                                      tl_seq_t seq) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(seq > 0);
    (void)flags;

    if (n == 0) {
        return TL_OK;
    }

    TL_ASSERT(records != NULL);

    if (tl__alloc_would_overflow(n, sizeof(tl_record_t)) ||
        tl__alloc_would_overflow(n, sizeof(tl_seq_t))) {
        return TL_EOVERFLOW;
    }

    tl_status_t st;
    size_t inserted = 0;

    bool use_fast_path = false;
    bool first_fits = (mt->run_len == 0) ||
                      (records[0].ts >= mt->last_inorder_ts);

    if (first_fits) {
        if (batch_is_sorted(records, n)) {
            use_fast_path = true;
        }
    }

    if (use_fast_path) {
        /* Bulk-append straight into the sorted run. */
        size_t len = mt->run_len;

        if (n > SIZE_MAX - len) {
            return TL_EOVERFLOW;
        }

        /* Reserve up front so the copy below cannot fail partway through and
         * leave the batch in a half-inserted state. */
        st = memtable_run_reserve(mt, len + n);
        if (st != TL_OK) {
            return st;
        }

        memcpy(TL_RCBUF_DATA(mt->run, tl_record_t) + len, records, n * sizeof(tl_record_t));
        tl_seq_t* seqs = TL_RCBUF_DATA(mt->run_seqs, tl_seq_t) + len;
        for (size_t i = 0; i < n; i++) {
            seqs[i] = seq;
        }
        mt->run_len = len + n;
        mt->last_inorder_ts = records[n - 1].ts;
        inserted = n;
    } else {
        /* Per-record path. Route the batch once without storing it, so the
         * run and the OOO head each reserve exactly their share (F-157:
         * reserving n in both pinned 24 B/record for nothing). Every push
         * below is then infallible and the batch is all-or-nothing. */
        size_t run_len = mt->run_len;
        size_t ooo_len = tl_recvec_len(&mt->ooo_head);

        if (n > SIZE_MAX - run_len || n > SIZE_MAX - ooo_len) {
            return TL_EOVERFLOW;
        }

        size_t n_run = 0;
        tl_ts_t last = mt->last_inorder_ts;
        for (size_t i = 0; i < n; i++) {
            if (run_len + n_run == 0 || records[i].ts >= last) {
                last = records[i].ts;
                n_run++;
            }
        }

        st = memtable_run_reserve(mt, run_len + n_run);
        if (st != TL_OK) {
            return st;
        }

        st = tl_recvec_reserve(&mt->ooo_head, ooo_len + (n - n_run));
        if (st != TL_OK) {
            return st;
        }
        st = tl_seqvec_reserve(&mt->ooo_head_seqs, ooo_len + (n - n_run));
        if (st != TL_OK) {
            return st;
        }

        for (size_t i = 0; i < n; i++) {
            tl_ts_t ts = records[i].ts;
            tl_handle_t handle = records[i].handle;

            if (mt->run_len == 0 || ts >= mt->last_inorder_ts) {
                memtable_run_push(mt, ts, handle, seq);
            } else {
                st = tl_recvec_push(&mt->ooo_head, ts, handle);
                TL_ASSERT(st == TL_OK);
                st = tl_seqvec_push(&mt->ooo_head_seqs, seq);
                TL_ASSERT(st == TL_OK);
                ooo_head_note_append(mt, ts, handle);
            }
            inserted++;
        }
    }

    mt->epoch++;
    memtable_add_record_bytes(mt, inserted);

    if (tl_recvec_len(&mt->ooo_head) >= mt->ooo_chunk_records) {
        tl_status_t flush_st = memtable_flush_ooo_head(mt, false, seq);
        if (flush_st != TL_OK) {
            /* Records are already in the log; flush failure is signalled as
             * backpressure so the caller can retry the maintenance step. */
            return TL_EBUSY;
        }
    }

    return TL_OK;
}

tl_status_t tl_memtable_insert_tombstone(tl_memtable_t* mt, tl_ts_t t1, tl_ts_t t2,
                                          tl_seq_t seq) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(seq > 0);

    size_t before_len = tl_intervals_len(&mt->active_tombs);
    tl_status_t st = tl_intervals_insert(&mt->active_tombs, t1, t2, seq);

    /* Empty intervals (t1 == t2) succeed but are no-ops; skip bookkeeping in
     * that case so the epoch only ticks on observable state changes. */
    if (st == TL_OK && t1 < t2) {
        mt->epoch++;
        size_t after_len = tl_intervals_len(&mt->active_tombs);
        memtable_adjust_tomb_bytes(mt, before_len, after_len);
        tl_rcbuf_release(mt->tombs_snap);   /* the next capture copies the new set */
        mt->tombs_snap = NULL;
    }

    return st;
}

/*===========================================================================
 * Seal Operations
 *===========================================================================*/

bool tl_memtable_should_seal(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);

    if (mt->active_bytes_est >= mt->memtable_max_bytes) {
        return true;
    }

    if (mt->ooo_budget_bytes > 0) {
        size_t ooo_bytes = memtable_ooo_bytes_est(mt);
        if (ooo_bytes >= mt->ooo_budget_bytes) {
            return true;
        }
    }

    if (mt->ooo_run_limit > 0 &&
        tl_ooorunset_count(mt->ooo_runs) >= mt->ooo_run_limit) {
        return true;
    }

    return false;
}

bool tl_memtable_ooo_budget_exceeded(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);

    if (mt->ooo_budget_bytes == 0) {
        return false;  /* 0 means "no budget configured" */
    }

    size_t ooo_bytes = memtable_ooo_bytes_est(mt);
    return ooo_bytes >= mt->ooo_budget_bytes;
}

bool tl_memtable_is_active_empty(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);
    return mt->run_len == 0 &&
           tl_recvec_is_empty(&mt->ooo_head) &&
           tl_ooorunset_total_len(mt->ooo_runs) == 0 &&
           tl_intervals_is_empty(&mt->active_tombs);
}

tl_status_t tl_memtable_seal_ex(tl_memtable_t* mt, tl_mutex_t* mu, tl_cond_t* cond,
                                 tl_seq_t applied_seq,
                                 tl_record_t** out_dropped,
                                 size_t* out_dropped_len) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(mu != NULL);
    TL_ASSERT(applied_seq > 0);

    if (out_dropped != NULL && out_dropped_len != NULL) {
        *out_dropped = NULL;
        *out_dropped_len = 0;
    }

    if (tl_memtable_is_active_empty(mt)) {
        return TL_OK;
    }

    /* Reject quickly when the sealed queue has no room: callers must apply
     * backpressure or wait. The same check is repeated under the lock at
     * publish time because flushers can drain entries concurrently. */
    TL_LOCK(mu, TL_LOCK_MEMTABLE_MU);
    if (mt->sealed_len >= mt->sealed_max_runs) {
        TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);
        return TL_EBUSY;
    }
    TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);

    tl_status_t st = TL_OK;
    tl_memrun_t* mr = NULL;
    tl_rcbuf_t* run = NULL;        /* the run's buffer, once detached */
    tl_rcbuf_t* run_seqs = NULL;
    tl_rcbuf_t* kept = NULL;       /* survivors of a shared run */
    tl_interval_t* tombs = NULL;
    tl_ooorunset_t* ooo_runs = NULL;

    /* Allocate the memrun shell before detaching the active arrays so that an
     * ENOMEM here leaves the writer-visible state intact and retryable. */
    st = tl_memrun_alloc(mt->alloc, &mr);
    if (st != TL_OK) {
        goto cleanup;
    }

    /* A memview that captured the run reads it until it lets go: then the
     * drops are filtered into a copy and the buffer keeps its size; otherwise
     * both happen in place (F-043, F-108 part a). */
    size_t run_len = mt->run_len;
    bool shared = run_len > 0 && tl_rcbuf_shared(mt->run);

    /* The seal's drops join the sink, which holds those of earlier head
     * flushes and is handed out below. Size it BEFORE any mutation so every
     * push after the active arrays are detached cannot need a failing
     * allocation (failure-atomicity: active state is PRESERVED on
     * ENOMEM/EBUSY): the whole head as its bound (the head flush sorts it)
     * and an exact cursor count over the sorted active run. The copy of a
     * shared run's survivors is allocated here for the same reason. */
    tl_intervals_imm_t active_tombs = tl_intervals_as_imm(&mt->active_tombs);
    size_t active_drop_count = 0;
    if (active_tombs.len > 0) {
        st = memtable_count_sorted_tomb_drops(
            (run_len > 0) ? TL_RCBUF_DATA(mt->run, tl_record_t) : NULL,
            (run_len > 0) ? TL_RCBUF_DATA(mt->run_seqs, tl_seq_t) : NULL,
            run_len,
            active_tombs,
            &active_drop_count);
        if (st != TL_OK) {
            goto cleanup;
        }
        size_t drops_len = tl_recvec_len(&mt->pending_drops);
        size_t head_len = tl_recvec_len(&mt->ooo_head);
        if (head_len > SIZE_MAX - drops_len ||
            active_drop_count > SIZE_MAX - drops_len - head_len) {
            st = TL_EOVERFLOW;
            goto cleanup;
        }
        st = tl_recvec_reserve(&mt->pending_drops,
                               drops_len + head_len + active_drop_count);
        if (st != TL_OK) {
            goto cleanup;
        }
    }
    if (shared && active_drop_count > 0 && active_drop_count < run_len) {
        kept = tl_rcbuf_create(mt->alloc, run_len - active_drop_count,
                               sizeof(tl_record_t));
        if (kept == NULL) {
            st = TL_ENOMEM;
            goto cleanup;
        }
    }

    /* Drain the OOO head into a final sorted run so the sealed memrun contains
     * a complete, immutable picture of pending out-of-order writes. */
    st = memtable_flush_ooo_head(mt, true, applied_seq);
    if (st != TL_OK) {
        goto cleanup;
    }

    /* Detach the active arrays into the memrun; from this point on the
     * memtable is empty and the new memrun owns the data. */
    size_t tombs_len = 0;

    run = mt->run;
    run_seqs = mt->run_seqs;
    mt->run = NULL;
    mt->run_seqs = NULL;
    mt->run_len = 0;
    tombs = tl_intervals_take(&mt->active_tombs, &tombs_len);
    tl_rcbuf_release(mt->tombs_snap);
    mt->tombs_snap = NULL;
    ooo_runs = mt->ooo_runs;
    mt->ooo_runs = NULL;

    if (active_drop_count > 0) {
        const tl_record_t* src = TL_RCBUF_DATA(run, tl_record_t);
        const tl_seq_t* seqs = TL_RCBUF_DATA(run_seqs, tl_seq_t);
        /* No survivor when kept is NULL on a shared run. */
        tl_record_t* dst = (kept != NULL) ? TL_RCBUF_DATA(kept, tl_record_t)
                         : shared ? NULL : TL_RCBUF_DATA(run, tl_record_t);
        tl_intervals_imm_t tombs_imm = { .data = tombs, .len = tombs_len };
        tl_intervals_cursor_t cur;
        tl_intervals_cursor_init(&cur, tombs_imm);
        size_t out_len = 0;
        for (size_t i = 0; i < run_len; i++) {
            tl_seq_t tomb_seq = tl_intervals_cursor_max_seq(&cur, src[i].ts);
            if (tomb_seq > seqs[i]) {
                /* Reserved above: this push never needs to allocate. */
                st = tl_recvec_push(&mt->pending_drops, src[i].ts, src[i].handle);
                if (st != TL_OK) {
                    goto cleanup;
                }
                continue;
            }
            TL_ASSERT(dst != NULL);
            dst[out_len++] = src[i];
        }
        run_len = out_len;
        if (kept != NULL) {
            tl_rcbuf_release(run);   /* its readers keep it */
            run = kept;
            kept = NULL;
        }
    }

    /* Memruns keep no per-record seqs. */
    tl_rcbuf_release(run_seqs);
    run_seqs = NULL;

    if (run_len == 0) {
        tl_rcbuf_release(run);
        run = NULL;
    } else if (!shared && run_len < run->cap) {
        /* The doubled capacity would stay with the memrun until its flush:
         * 24 instead of 16 bytes per record (F-108 part a). A refusal keeps
         * the buffer as it is. */
        tl_rcbuf_t* fit = tl_rcbuf_resize(run, run_len, sizeof(tl_record_t));
        if (fit != NULL) {
            run = fit;
        }
    }

    st = tl_memrun_init(mr, mt->alloc,
                        (run != NULL) ? TL_RCBUF_DATA(run, tl_record_t) : NULL, run_len,
                        ooo_runs,
                        tombs, tombs_len,
                        applied_seq);
    if (st != TL_OK) {
        /* Invariant violation reaching this point means the arrays are no
         * longer reachable from the memtable: free them (via cleanup) so they
         * do not leak, even though the caller will lose the data. */
        st = TL_EINTERNAL;
        goto cleanup;
    }
    /* The memrun now owns the detached arrays. */
    mr->run_owner = run;
    run = NULL;
    tombs = NULL;
    ooo_runs = NULL;

    /* Publish: re-check capacity under the lock since concurrent flushers may
     * have changed the queue between the pre-check and now. */
    TL_LOCK(mu, TL_LOCK_MEMTABLE_MU);
    if (mt->sealed_len >= mt->sealed_max_runs) {
        TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);
        tl_memrun_release(mr);
        mr = NULL;
        st = TL_EBUSY;
        goto cleanup;
    }
    TL_ASSERT(mt->sealed_len < mt->sealed_max_runs);
    size_t idx = tl_memtable_sealed_index(mt, mt->sealed_len);
    mt->sealed[idx] = mr;
    mt->sealed_len++;
    mt->sealed_epoch++;
    TL_UNLOCK(mu, TL_LOCK_MEMTABLE_MU);

    mt->last_inorder_ts = TL_TS_MIN;
    mt->active_bytes_est = 0;
    mt->epoch++;
    memtable_reset_ooo_head(mt);
    mt->ooo_next_gen = 0;

    if (cond != NULL) {
        tl_cond_signal(cond);
    }

    if (out_dropped != NULL && out_dropped_len != NULL) {
        size_t dropped_len = 0;
        tl_record_t* dropped = tl_recvec_take(&mt->pending_drops, &dropped_len);
        if (dropped_len == 0 && dropped != NULL) {
            /* The upper-bound reservation can leave a non-NULL but empty
             * buffer; normalize so *out_dropped is NULL exactly when nothing
             * was dropped. */
            tl__free(mt->alloc, dropped);
            dropped = NULL;
        }
        *out_dropped = dropped;
        *out_dropped_len = dropped_len;
    } else {
        tl_recvec_destroy(&mt->pending_drops);
    }

    return TL_OK;

cleanup:
    /* The sink stays: it holds the drops of earlier head flushes. */
    tl_rcbuf_release(run);
    tl_rcbuf_release(run_seqs);
    tl_rcbuf_release(kept);
    if (ooo_runs != NULL) {
        tl_ooorunset_release(ooo_runs);
    }
    tl__free(mt->alloc, tombs);
    tl__free(mt->alloc, mr);
    return st;
}

/*===========================================================================
 * Sealed Queue Operations
 *===========================================================================*/

bool tl_memtable_has_sealed(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);
    return mt->sealed_len > 0;
}

bool tl_memtable_is_sealed_full(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);
    return mt->sealed_len >= mt->sealed_max_runs;
}

tl_status_t tl_memtable_peek_oldest(const tl_memtable_t* mt, tl_memrun_t** out) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(out != NULL);

    if (mt->sealed_len == 0) {
        *out = NULL;
        return TL_OK;
    }

    /* FIFO: oldest entry sits at sealed_head; pin it for the caller. */
    tl_memrun_t* mr = tl_memtable_sealed_at(mt, 0);
    *out = tl_memrun_acquire(mr);
    return TL_OK;
}

void tl_memtable_pop_oldest(tl_memtable_t* mt, tl_cond_t* cond) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(mt->sealed_len > 0);

    size_t idx = tl_memtable_sealed_index(mt, 0);
    tl_memrun_t* mr = mt->sealed[idx];
    mt->sealed[idx] = NULL;

    /* Advance ring head; reset to 0 when the queue empties to keep the
     * starting index predictable across drain cycles. */
    mt->sealed_head++;
    if (mt->sealed_head == mt->sealed_max_runs) {
        mt->sealed_head = 0;
    }
    mt->sealed_len--;
    if (mt->sealed_len == 0) {
        mt->sealed_head = 0;
    }
    mt->sealed_epoch++;

    tl_memrun_release(mr);

    /* Bump the visible epoch so memview caches recognise the queue shrank. */
    mt->epoch++;

    if (cond != NULL) {
        tl_cond_signal(cond);
    }
}

size_t tl_memtable_sealed_len(const tl_memtable_t* mt) {
    TL_ASSERT(mt != NULL);
    return mt->sealed_len;
}

/*===========================================================================
 * Backpressure
 *===========================================================================*/

bool tl_memtable_wait_for_space(const tl_memtable_t* mt, tl_mutex_t* mu,
                                 tl_cond_t* cond, uint32_t timeout_ms,
                                 const tl_atomic_u32* running) {
    TL_ASSERT(mt != NULL);
    TL_ASSERT(mu != NULL);
    TL_ASSERT(cond != NULL);

    /* Track an absolute deadline against the monotonic clock so spurious
     * wakeups cannot extend the total wait, and so that each retry only
     * blocks for the time still remaining. */
    uint64_t start_ms = tl_monotonic_ms();
    uint64_t deadline_ms = start_ms + timeout_ms;

    while (mt->sealed_len >= mt->sealed_max_runs &&
           (running == NULL || tl_atomic_load_relaxed_u32(running) != 0)) {
        uint64_t now_ms = tl_monotonic_ms();

        if (now_ms >= deadline_ms) {
            break;
        }

        uint64_t remaining = deadline_ms - now_ms;
        uint32_t wait_ms = (remaining > UINT32_MAX) ? UINT32_MAX : (uint32_t)remaining;

        bool signaled = tl_cond_timedwait(cond, mu, wait_ms);
        if (!signaled) {
            break;
        }
    }

    return (mt->sealed_len < mt->sealed_max_runs);
}
