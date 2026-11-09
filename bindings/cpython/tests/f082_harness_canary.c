/* F-082 canary: py_f082_harness_tests reads what this prints. harness_fails
 * must print FAIL and no PASS, harness_passes must still run, and the run must
 * exit non-zero. */
#include "py_test_harness.h"

TEST(harness_fails)
{
    ASSERT(0);
}

TEST(harness_passes)
{
}

int main(void)
{
    tlpy_init_python();
    run_harness_fails();
    run_harness_passes();
    return tlpy_test_report();
}
