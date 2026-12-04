/* F-080 canary, never part of a normal build: py_f080_strict_warnings_tests
 * compiles it with the _timelog flags and passes only when the compiler
 * reports the -Wreturn-type warning below as an error. */
int tl_py_f080_canary(int n)
{
    if (n > 3) {
        return 1;
    }
}
