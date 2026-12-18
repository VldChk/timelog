#ifndef TL_SORT_H
#define TL_SORT_H

#include "tl_platform.h"
#include <stddef.h>

/* Swap two elements of size bytes. */
TL_INLINE void tl__sort_swap(unsigned char* x, unsigned char* y, size_t size) {
    while (size-- > 0) {
        unsigned char t = *x;
        *x++ = *y;
        *y++ = t;
    }
}

/**
 * Sort n elements of size bytes in place by cmp (as qsort's: < 0, 0, > 0).
 *
 * A heap sort: at most 2 n log2 n + 2 n comparisons on every input, no
 * allocation, not stable. The C library's qsort has a worst case that depends
 * on the platform, and glibc's allocates a copy of the array outside the
 * configured allocator (F-166, F-047).
 */
TL_INLINE void tl__sort(void* base, size_t n, size_t size, int (*cmp)(const void*, const void*)) {
    unsigned char* a = (unsigned char*)base;
    size_t start = n / 2;
    size_t end = n;
    while (end > 1) {
        if (start > 0) {
            start--;   /* build the heap, last parent first */
        } else {
            end--;     /* move the largest element behind the heap */
            tl__sort_swap(a, a + end * size, size);
        }
        size_t root = start;
        for (size_t child = 2 * root + 1; child < end; child = 2 * root + 1) {   /* sift down */
            if (child + 1 < end && cmp(a + child * size, a + (child + 1) * size) < 0) {
                child++;
            }
            if (cmp(a + root * size, a + child * size) >= 0) {
                break;
            }
            tl__sort_swap(a + root * size, a + child * size, size);
            root = child;
        }
    }
}

#endif /* TL_SORT_H */
