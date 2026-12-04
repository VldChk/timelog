/* UB canary (F-149): a signed overflow that UBSan reports. The sanitizer Debug
 * build passes -fno-sanitize-recover=undefined, so the report ends the process
 * whatever UBSAN_OPTIONS says. If UBSan recovers instead, main returns 0, and
 * the CTest entry core_f149_ub_canary (exit non-zero with UBSan's report) fails. */
#include <limits.h>

int main(void) {
    volatile int big = INT_MAX;
    volatile int sum = big + 1;   /* INT_MAX + 1 */
    (void)sum;
    return 0;
}
