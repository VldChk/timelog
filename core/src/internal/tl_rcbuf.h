#ifndef TL_RCBUF_H
#define TL_RCBUF_H

#include "tl_defs.h"
#include "tl_alloc.h"
#include "tl_atomic.h"
#include "tl_refcount.h"
#include <string.h>

/*===========================================================================
 * Refcounted Buffer (F-043)
 *
 * cap fixed-size elements behind a reference count. The owner (the memtable,
 * under writer_mu) only appends past every length it has handed out; a reader
 * takes a reference, only under that lock, and reads the slots [0, len) it
 * was given, which never change while it holds them. Readers therefore share
 * the owner's buffer instead of copying it.
 *
 * The owner resizes in place only while it is the sole holder: no reference
 * can appear without its lock, and a reader's release (acq_rel) happens
 * before the acquire load that sees refcnt 1. Otherwise growth moves to a new
 * buffer and the readers keep the old one until they release it.
 *===========================================================================*/

typedef struct tl_rcbuf {
    tl_atomic_u32   refcnt;
    size_t          cap;        /* elements */
    tl_alloc_ctx_t* alloc;      /* borrowed: frees the buffer at the last release */
    uint64_t        data[];     /* 8-byte aligned: records, seqs or intervals */
} tl_rcbuf_t;

#define TL_RCBUF_DATA(b, type) ((type*)(void*)(b)->data)

/* A buffer of cap elements of elem bytes with refcnt 1, or NULL. */
TL_INLINE tl_rcbuf_t* tl_rcbuf_create(tl_alloc_ctx_t* alloc, size_t cap, size_t elem) {
    if (tl__alloc_would_overflow(cap, elem) || cap * elem > SIZE_MAX - sizeof(tl_rcbuf_t)) {
        return NULL;
    }
    tl_rcbuf_t* b = (tl_rcbuf_t*)tl__malloc(alloc, sizeof(tl_rcbuf_t) + cap * elem);
    if (b != NULL) {
        tl_atomic_init_u32(&b->refcnt, 1);
        b->cap = cap;
        b->alloc = alloc;
    }
    return b;
}

/* NULL-safe. */
TL_INLINE tl_rcbuf_t* tl_rcbuf_acquire(tl_rcbuf_t* b) {
    if (b != NULL) {
        TL_REFCOUNT_ACQUIRE(&b->refcnt, "rcbuf acquire after final release",
                            "rcbuf refcount overflow");
    }
    return b;
}

/* NULL-safe; the last release frees the buffer. */
TL_INLINE void tl_rcbuf_release(tl_rcbuf_t* b) {
    if (b != NULL) {
        TL_REFCOUNT_RELEASE(&b->refcnt, tl__free(b->alloc, b),
                            "rcbuf double-release: refcnt was 0 before decrement");
    }
}

/* True while a reader shares b. Called by the owner under its lock: false
 * means the owner may write and resize b in place. */
TL_INLINE bool tl_rcbuf_shared(const tl_rcbuf_t* b) {
    return tl_atomic_load_u32(&b->refcnt, TL_MO_ACQUIRE) > 1;
}

/* Resize an unshared buffer to cap elements: the new address, or NULL with b
 * unchanged. */
TL_INLINE tl_rcbuf_t* tl_rcbuf_resize(tl_rcbuf_t* b, size_t cap, size_t elem) {
    if (tl__alloc_would_overflow(cap, elem) || cap * elem > SIZE_MAX - sizeof(tl_rcbuf_t)) {
        return NULL;
    }
    tl_rcbuf_t* nb = (tl_rcbuf_t*)tl__realloc(b->alloc, b, sizeof(tl_rcbuf_t) + cap * elem);
    if (nb != NULL) {
        nb->cap = cap;
    }
    return nb;
}

/* Room for min_cap elements in *bp (NULL: none yet), its first len kept:
 * grown in place while the owner holds it alone, else copied to a new buffer
 * and the owner's reference to the old one dropped. On error *bp is
 * unchanged. */
TL_INLINE tl_status_t tl_rcbuf_reserve(tl_alloc_ctx_t* alloc, tl_rcbuf_t** bp,
                                       size_t len, size_t min_cap, size_t elem) {
    tl_rcbuf_t* b = *bp;
    TL_ASSERT(b != NULL || len == 0);
    if (min_cap <= ((b != NULL) ? b->cap : 0)) {
        return TL_OK;
    }
    size_t cap = tl__grow_capacity((b != NULL) ? b->cap : 0, min_cap, 16);
    if (cap == 0) {
        return TL_ENOMEM;
    }
    tl_rcbuf_t* nb;
    if (b != NULL && !tl_rcbuf_shared(b)) {
        nb = tl_rcbuf_resize(b, cap, elem);
    } else {
        nb = tl_rcbuf_create(alloc, cap, elem);
        if (nb != NULL && len > 0) {
            memcpy(nb->data, b->data, len * elem);
        }
        if (nb != NULL) {
            tl_rcbuf_release(b);
        }
    }
    if (nb == NULL) {
        return TL_ENOMEM;
    }
    *bp = nb;
    return TL_OK;
}

#endif /* TL_RCBUF_H */
