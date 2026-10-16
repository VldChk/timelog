/* C consumer smoke (F-156): uses only the installed public header. smoke.py
 * links it against an installed libtimelog.a with clang -fno-lto (no GCC LTO
 * plugin), builds it in a Debug and a Clang Release parent that embed timelog
 * (CMakeLists.txt next to this file), and links it with gcc against that
 * Clang-built archive. */
#include <stdio.h>
#include <timelog/timelog.h>

int main(void) {
    tl_timelog_t* tl = NULL;
    uint64_t n = 0;
    if (tl_open(NULL, &tl) != TL_OK) {
        return 1;
    }
    for (tl_ts_t ts = 0; ts < 100; ts++) {
        if (tl_append(tl, ts, (tl_handle_t)ts) != TL_OK) {
            return 1;
        }
    }
    if (tl_count_range(tl, 10, 20, &n) != TL_OK || n != 10) {
        return 1;
    }
    tl_close(tl);
    puts("timelog consumer: ok");
    return 0;
}
