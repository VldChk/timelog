/* choice.h: one harness source, two engines.
 *
 * CBMC (__CPROVER__ defined): choose(n) is a nondeterministic value below n,
 * CHECK(c) an assertion; cbmc --function harness proves every CHECK for every
 * choice within the harness's bounds.
 *
 * BEU, a bounded exhaustive enumeration (the default): main() runs harness()
 * once per sequence of choices, depth first, so every sequence is run exactly
 * once; choose(n) replays the current sequence and extends it with 0. A failed
 * CHECK prints its line and the choice sequence that reaches it, then aborts.
 * Build it with -fsanitize=address,undefined -DTL_DEBUG so every TL_ASSERT and
 * every memory error is checked too.
 */
#ifndef CHOICE_H
#define CHOICE_H

#include <stdio.h>
#include <stdlib.h>

void harness(void);

#ifdef __CPROVER__
unsigned nondet_unsigned(void);
static unsigned choose(unsigned n) {
    unsigned v = nondet_unsigned();
    __CPROVER_assume(v < n);
    return v;
}
#define CHECK(c) __CPROVER_assert((c), #c)
#else
#define CH_MAX 4096
static unsigned ch_val[CH_MAX], ch_lim[CH_MAX], ch_len, ch_pos;

static unsigned choose(unsigned n) {
    if (n == 0) {
        abort();
    }
    if (ch_pos == ch_len) {
        if (ch_len == CH_MAX) {
            fprintf(stderr, "choice sequence too long\n");
            abort();
        }
        ch_val[ch_len] = 0;
        ch_lim[ch_len++] = n;
    }
    if (ch_lim[ch_pos] != n) {
        fprintf(stderr, "the harness is not deterministic at choice %u\n", ch_pos);
        abort();
    }
    return ch_val[ch_pos++];
}

static void ch_fail(const char* what, int line) {
    fprintf(stderr, "FAIL line %d: %s\nchoices:", line, what);
    for (unsigned i = 0; i < ch_pos; i++) {
        fprintf(stderr, " %u", ch_val[i]);
    }
    fprintf(stderr, "\n");
    abort();
}
#define CHECK(c) do { if (!(c)) { ch_fail(#c, __LINE__); } } while (0)

int main(void) {
    unsigned long long cases = 0;
    for (;;) {
        ch_pos = 0;
        harness();
        cases++;
        ch_len = ch_pos;
        while (ch_len > 0 && ch_val[ch_len - 1] + 1 >= ch_lim[ch_len - 1]) {
            ch_len--;
        }
        if (ch_len == 0) {
            break;
        }
        ch_val[ch_len - 1]++;
    }
    printf("BEU: %llu cases, every check held\n", cases);
    return 0;
}
#endif

#endif
