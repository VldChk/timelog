cmake_minimum_required(VERSION 3.21)
# 3.21: C_STANDARD 17, set below, is new there (cmake --help-property C_STANDARD).
# A parent project's normal variable (set(TIMELOG_SANITIZER thread) before
# add_subdirectory) wins over the cache defaults below from the first
# configure on (CMake 3.21+); OLD dropped it once, then kept it (cp2b-a-3).
if(POLICY CMP0126)
    cmake_policy(SET CMP0126 NEW)
endif()

# The version lives only in pyproject.toml ([project] version, the one the
# release tag check reads). TIMELOG_VERSION_STRING keeps it whole (1.5.0rc1);
# project() takes its leading X.Y.Z. The extension reports it as
# _timelog.__version__ (F-130).
file(STRINGS "${CMAKE_CURRENT_SOURCE_DIR}/pyproject.toml" _timelog_version_line
     REGEX "^version = \"" LIMIT_COUNT 1)
if(NOT _timelog_version_line MATCHES "^version = \"(([0-9]+\\.[0-9]+\\.[0-9]+)[^\"]*)\"")
    message(FATAL_ERROR "pyproject.toml has no 'version = \"X.Y.Z...\"' line")
endif()
set(TIMELOG_VERSION_STRING "${CMAKE_MATCH_1}")
project(timelog VERSION ${CMAKE_MATCH_2} LANGUAGES C)
# A version bump re-runs the configure step of an existing build tree.
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS pyproject.toml)

# =============================================================================
# Build Configuration
# =============================================================================

set(CMAKE_C_STANDARD 17)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)

# TL_THREAD_LOCAL (core/src/internal/tl_platform.h) picks the spelling of
# thread-local storage by compiler: __declspec(thread) for MSVC and clang-cl,
# C11's _Thread_local elsewhere. Since F-337 the core defines such
# variables in every build, so a compiler that takes neither spelling stops
# here, by name. Compiles only, with the standard set above; cached per build
# tree.
include(CheckCSourceCompiles)
function(_timelog_thread_local_probe)
    set(CMAKE_REQUIRED_INCLUDES "${CMAKE_CURRENT_SOURCE_DIR}/core/src/internal")
    set(CMAKE_TRY_COMPILE_TARGET_TYPE STATIC_LIBRARY)
    check_c_source_compiles("#include \"tl_platform.h\"
extern TL_THREAD_LOCAL const void* tl_probe;
TL_THREAD_LOCAL const void* tl_probe = 0;
int main(void) { return tl_probe != 0; }" TIMELOG_THREAD_LOCAL_COMPILES)
endfunction()
_timelog_thread_local_probe()
if(NOT TIMELOG_THREAD_LOCAL_COMPILES)
    message(FATAL_ERROR
        "timelog: TL_THREAD_LOCAL of core/src/internal/tl_platform.h does not "
        "compile with this C compiler; the configure log has its error")
endif()

# Option for native architecture optimizations (off by default for portability)
option(TIMELOG_NATIVE_OPT "Enable -march=native for maximum local performance" OFF)
# Option to build shared library (exports symbols)
option(TIMELOG_BUILD_SHARED "Build timelog as a shared library" OFF)
option(TIMELOG_BUILD_PYTHON "Build CPython bindings from the top-level build" ON)
option(TIMELOG_BUILD_PY_TESTS "Build C-level tests for Python bindings" ON)
option(TIMELOG_STAGE_PYTHON_MODULE
    "Copy built _timelog extension into python/timelog for in-repo imports" ON)
option(TIMELOG_STRICT_WARNINGS
    "Treat compiler warnings as errors (core; binding too except on MSVC)" ON)
option(TIMELOG_BUILD_CORE_TESTS
    "Build core C test executable and register core CTest entry" ON)
option(TIMELOG_BUILD_DEMOS "Build demo executables (a repository checkout only: demo/ is not in the sdist)" OFF)

# A top-level build defaults to Release and to sanitized Debug builds, except
# with MinGW, whose GCC ships no sanitizer runtime (F-160). A project that
# embeds timelog with add_subdirectory() keeps its own build type and gets no
# sanitizer: sanitizer flags on the library alone break the parent's link
# (F-156).
set(_timelog_default_sanitizer none)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    if(NOT MINGW)
        set(_timelog_default_sanitizer address-undefined)
    endif()
    if(NOT CMAKE_BUILD_TYPE)
        set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
    endif()
endif()
set(TIMELOG_SANITIZER "${_timelog_default_sanitizer}" CACHE STRING
    "Sanitizer set for non-MSVC Debug builds: address-undefined, thread, or none")
set_property(CACHE TIMELOG_SANITIZER PROPERTY STRINGS
    address-undefined thread none)

# =============================================================================
# Compiler Flags
# =============================================================================

if(MSVC)
    # MSVC flags
    set(_timelog_msvc_warn_flags /W4)
    if(TIMELOG_STRICT_WARNINGS)
        list(APPEND _timelog_msvc_warn_flags /WX)
    endif()

    add_compile_options(
        ${_timelog_msvc_warn_flags}
        /wd4100                 # Unreferenced formal parameter (allow)
        /wd4127                 # Conditional expression is constant (assert macros, while(1))
        /wd4130                 # Logical operation on a string literal's address (TL_ASSERT(x && "text"))
        /wd4189                 # Local variable initialized but not referenced
        /wd4200                 # Zero-sized array (flexible array member)
        /experimental:c11atomics # <stdatomic.h> backend for tl_atomic.h (D1);
                                 # the Windows wheel has required this flag for
                                 # the binding since v1.0.0 (VS2022 17.5+ floor)
        /D_CRT_SECURE_NO_WARNINGS
    )

    # Release optimizations
    set(CMAKE_C_FLAGS_RELEASE "/O2 /Ob2 /DNDEBUG /GL")
    set(CMAKE_EXE_LINKER_FLAGS_RELEASE "/LTCG")
    set(CMAKE_STATIC_LINKER_FLAGS_RELEASE "/LTCG")

    # Debug flags
    set(CMAKE_C_FLAGS_DEBUG "/Od /Zi /RTC1 /DTL_DEBUG=1")

else()
    # GCC/Clang flags
    set(_timelog_gcc_warn_flags
        -Wall -Wextra -Wpedantic
        -Wno-unused-parameter
        -fvisibility=hidden
    )
    if(TIMELOG_STRICT_WARNINGS)
        list(APPEND _timelog_gcc_warn_flags -Werror)
    endif()
    if(APPLE AND CMAKE_C_COMPILER_ID MATCHES "Clang")
        # A call newer than the deployment target fails to compile, also in a wheel build without strict warnings.
        # Apple weak-links it, so on an older macOS the call jumps to null (F-369). The binding inherits this.
        list(APPEND _timelog_gcc_warn_flags -Werror=unguarded-availability-new)
    endif()
    if(TIMELOG_SANITIZER STREQUAL "thread" AND
       CMAKE_C_COMPILER_ID STREQUAL "GNU")
        # GCC reports C11 fences as unsupported by TSan. Keep the diagnostic
        # visible without making the TSan build uncompilable.
        list(APPEND _timelog_gcc_warn_flags -Wno-error=tsan)
    endif()

    add_compile_options(
        ${_timelog_gcc_warn_flags}
    )

    # Enable POSIX APIs (clock_gettime, pthread_condattr_setclock, nanosleep, etc.)
    # _POSIX_C_SOURCE=200809L enables POSIX.1-2008 features
    add_compile_definitions(_POSIX_C_SOURCE=200809L)

    # Hardening (F-085), Release only (FORTIFY needs optimisation):
    # -fstack-protector-strong unless the compiler or the flags already give
    # -strong or -all, and _FORTIFY_SOURCE=2 unless they already give 2 or
    # more: Ubuntu's GCC and Fedora's flags give 3, which a forced 2 lowered,
    # and a packager's -fstack-protector-all became -strong (F-202). The
    # probes see what a source here gets, compiling only: the flags and this
    # directory's definitions and options, a parent project's included; what
    # they add comes after every option, so no -D_FORTIFY_SOURCE redefines
    # another under -Werror (cp2b-v-4). The wheels' manylinux GCC gives
    # neither.
    # ponytail: an entry with a generator expression or SHELL: is left out
    # (try_compile would pass it raw), so a level set inside one is not seen
    # (it ends at 2); cached per build tree, so changed flags need a fresh one.
    include(CheckCSourceCompiles)
    function(_timelog_hardening_probes)
        get_directory_property(defs COMPILE_DEFINITIONS)
        get_directory_property(opts COMPILE_OPTIONS)
        list(TRANSFORM defs PREPEND -D)
        set(CMAKE_REQUIRED_DEFINITIONS ${defs} ${opts})
        list(FILTER CMAKE_REQUIRED_DEFINITIONS EXCLUDE REGEX "\\$<|^SHELL:")
        set(CMAKE_REQUIRED_FLAGS "${CMAKE_C_FLAGS_RELEASE}")
        set(CMAKE_TRY_COMPILE_TARGET_TYPE STATIC_LIBRARY)
        check_c_source_compiles("#if !defined(_FORTIFY_SOURCE) || _FORTIFY_SOURCE < 2
#error FORTIFY_SOURCE below 2
#endif
int main(void) { return 0; }" TIMELOG_FORTIFY_PRESET)
        check_c_source_compiles("#if !defined(__SSP_STRONG__) && !defined(__SSP_ALL__)
#error stack protector below strong
#endif
int main(void) { return 0; }" TIMELOG_SSP_PRESET)
    endfunction()
    _timelog_hardening_probes()
    if(NOT TIMELOG_SSP_PRESET)
        add_compile_options($<$<CONFIG:Release>:-fstack-protector-strong>)
    endif()
    if(NOT TIMELOG_FORTIFY_PRESET)
        add_compile_options($<$<CONFIG:Release>:-U_FORTIFY_SOURCE> $<$<CONFIG:Release>:-D_FORTIFY_SOURCE=2>)
    endif()

    # Release optimizations, appended: a packager's flags and CMake's
    # -O3 -DNDEBUG stay. (The static library adds fat LTO objects below.)
    string(APPEND CMAKE_C_FLAGS_RELEASE " -flto")

    # Full RELRO for the shared objects on Linux (F-085).
    if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
        string(APPEND CMAKE_SHARED_LINKER_FLAGS_RELEASE " -Wl,-z,relro,-z,now")
        string(APPEND CMAKE_MODULE_LINKER_FLAGS_RELEASE " -Wl,-z,relro,-z,now")
    endif()

    # Optional native architecture tuning
    if(TIMELOG_NATIVE_OPT)
        set(CMAKE_C_FLAGS_RELEASE "${CMAKE_C_FLAGS_RELEASE} -march=native")
    endif()

    # Debug flags. -Og, not -O0: the always_inline atomic wrappers then see a
    # constant memory order, so Debug and sanitizer runs use the shipped
    # orders instead of seq_cst (F-159). Frame pointers stay, as at -O0:
    # ASan's malloc stacks need them, and the LSan suppressions match on the
    # test functions in those stacks.
    set(CMAKE_C_FLAGS_DEBUG "-Og -g3 -fno-omit-frame-pointer -DTL_DEBUG=1")
    if(TIMELOG_SANITIZER STREQUAL "address-undefined")
        # No recovery: a UBSan report ends the run whatever UBSAN_OPTIONS says,
        # so a local run fails the way CI does (F-149).
        set(_timelog_sanitizer_flags "-fsanitize=address,undefined -fno-sanitize-recover=undefined")
    elseif(TIMELOG_SANITIZER STREQUAL "thread")
        set(_timelog_sanitizer_flags "-fsanitize=thread")
    elseif(TIMELOG_SANITIZER STREQUAL "none")
        set(_timelog_sanitizer_flags "")
    else()
        message(FATAL_ERROR
            "Unsupported TIMELOG_SANITIZER='${TIMELOG_SANITIZER}'. "
            "Use address-undefined, thread, or none.")
    endif()

    if(NOT _timelog_sanitizer_flags STREQUAL "")
        set(_timelog_sanitizer_build_types Debug)
        if(TIMELOG_SANITIZER STREQUAL "thread")
            # The free-threaded TSan CI leg uses RelWithDebInfo to keep runtime
            # manageable. Apply TSan there as well so the job cannot silently
            # produce an uninstrumented "TSan" build.
            list(APPEND _timelog_sanitizer_build_types RelWithDebInfo)
        endif()

        foreach(_timelog_sanitizer_build_type IN LISTS _timelog_sanitizer_build_types)
            string(TOUPPER "${_timelog_sanitizer_build_type}" _timelog_sanitizer_build_type_upper)
            set(CMAKE_C_FLAGS_${_timelog_sanitizer_build_type_upper}
                "${CMAKE_C_FLAGS_${_timelog_sanitizer_build_type_upper}} ${_timelog_sanitizer_flags}")
            set(CMAKE_EXE_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}
                "${CMAKE_EXE_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}} ${_timelog_sanitizer_flags}")
            set(CMAKE_SHARED_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}
                "${CMAKE_SHARED_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}} ${_timelog_sanitizer_flags}")
            set(CMAKE_MODULE_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}
                "${CMAKE_MODULE_LINKER_FLAGS_${_timelog_sanitizer_build_type_upper}} ${_timelog_sanitizer_flags}")
        endforeach()

    endif()
endif()

# =============================================================================
# Library Target
# =============================================================================

set(TIMELOG_SOURCES
    # Phase 0
    core/src/internal/tl_alloc.c
    core/src/internal/tl_log.c
    core/src/tl_timelog.c
    # Phase 1
    core/src/internal/tl_sync.c
    core/src/internal/tl_test_hooks.c
    # Phase 2
    core/src/internal/tl_recvec.c
    core/src/internal/tl_seqvec.c
    core/src/internal/tl_intervals.c
    core/src/internal/tl_heap.c
    # Phase 3
    core/src/storage/tl_window.c
    core/src/storage/tl_page.c
    core/src/storage/tl_segment.c
    core/src/storage/tl_manifest.c
    # Phase 4
    core/src/delta/tl_memrun.c
    core/src/delta/tl_ooorun.c
    core/src/delta/tl_memtable.c
    core/src/delta/tl_flush.c
    # Phase 5
    core/src/delta/tl_memview.c
    core/src/query/tl_snapshot.c
    core/src/query/tl_segment_iter.c
    core/src/query/tl_delta_iter.c
    core/src/query/tl_iter_build.c
    core/src/query/tl_submerge.c
    core/src/query/tl_plan.c
    core/src/query/tl_merge_iter.c
    core/src/query/tl_filter.c
    core/src/query/tl_point.c
    core/src/query/tl_pagespan_iter.c
    # Phase 8
    core/src/maint/tl_compaction.c
    # Adaptive Segmentation (V-Next)
    core/src/maint/tl_adaptive.c
)

if(TIMELOG_BUILD_SHARED)
    set(TIMELOG_LIB_TYPE SHARED)
else()
    set(TIMELOG_LIB_TYPE STATIC)
endif()

add_library(timelog ${TIMELOG_LIB_TYPE} ${TIMELOG_SOURCES})
set_target_properties(timelog PROPERTIES POSITION_INDEPENDENT_CODE ON)

# The tests' copy of the library (F-040): the same sources with the test seams
# of TL_TEST_HOOKS (failpoints, counters, the tl_test_* functions). The core
# tests, the binding's C tests and the oracles link it; libtimelog and the
# extension never carry the seams. Built only for a target that links it.
add_library(timelog_hooks STATIC EXCLUDE_FROM_ALL ${TIMELOG_SOURCES})
target_compile_definitions(timelog_hooks PRIVATE TL_TEST_HOOKS)

# Fat LTO objects (machine code next to the LTO bytecode) let an installed or
# embedded libtimelog.a link without the compiler's LTO plugin, from GCC and
# Clang 17+ alike (F-156). Only the static archive needs them: a wheel
# (scikit-build) ships none and keeps its slim-LTO objects (F-204). The probe
# compiles as a Release object does, -flto included: clang for a Darwin or a
# MinGW target takes -ffat-lto-objects alone and refuses it beside -flto, so
# those builds keep slim objects.
if(NOT MSVC AND NOT SKBUILD AND NOT TIMELOG_BUILD_SHARED)
    include(CheckCCompilerFlag)
    function(_timelog_fat_lto_probe)
        set(CMAKE_REQUIRED_FLAGS "${CMAKE_C_FLAGS_RELEASE}")
        set(CMAKE_TRY_COMPILE_TARGET_TYPE STATIC_LIBRARY)
        check_c_compiler_flag(-ffat-lto-objects TIMELOG_FAT_LTO)
    endfunction()
    _timelog_fat_lto_probe()
    if(TIMELOG_FAT_LTO)
        target_compile_options(timelog PRIVATE $<$<CONFIG:Release>:-ffat-lto-objects>)
    endif()
endif()

if(NOT WIN32)
    find_package(Threads REQUIRED)
endif()
foreach(_tl_lib IN ITEMS timelog timelog_hooks)
    target_include_directories(${_tl_lib}
        PUBLIC  $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/core/include>
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/storage
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/delta
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/query
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/maint
    )
    if(NOT MSVC)
        # A function with external linkage has its prototype in a header (F-115)
        target_compile_options(${_tl_lib} PRIVATE -Wmissing-prototypes)
    endif()
    # Link pthread on POSIX systems. Adaptive code uses llround; export libm so
    # all timelog consumers link cleanly on Unix.
    if(NOT WIN32)
        target_link_libraries(${_tl_lib} PUBLIC m PRIVATE Threads::Threads)
    endif()
endforeach()

# Export/import macros for shared builds. The soname carries MAJOR.MINOR: a
# minor release may change the C ABI (1.5.0 appends maint_failures to
# tl_stats_t), so C code linked against libtimelog.so.X.Y needs that release.
if(TIMELOG_BUILD_SHARED)
    target_compile_definitions(timelog
        PUBLIC  TL_BUILD_SHARED
        PRIVATE TL_EXPORTS
    )
    set_target_properties(timelog PROPERTIES
        VERSION ${PROJECT_VERSION}
        SOVERSION ${PROJECT_VERSION_MAJOR}.${PROJECT_VERSION_MINOR}
    )
endif()

# =============================================================================
# Test Target
# =============================================================================

enable_testing()

if(TIMELOG_BUILD_CORE_TESTS)
    # Test files organized by category
    set(TEST_SOURCES
        core/tests/test_main.c
        # Internal implementation tests (LLD-driven)
        core/tests/test_internal_sync.c
        core/tests/test_internal_data_structures.c
        core/tests/test_storage_internal.c
        core/tests/test_search_branchless.c
        core/tests/test_delta_internal.c
        core/tests/test_compaction_internal.c
        # Functional tests (public API behavior)
        core/tests/test_functional.c
        core/tests/test_api_semantics.c
        core/tests/test_snapshot_lifetime.c
        core/tests/test_invariants.c
        core/tests/test_alloc_sweep.c
        # Concurrency and stress tests
        core/tests/test_concurrency.c
        core/tests/test_stress.c
        # PageSpan core API tests
        core/tests/test_pagespan_iter.c
        # Adaptive Segmentation tests
        core/tests/test_adaptive_internal.c
    )

    add_executable(test_timelog ${TEST_SOURCES})
    target_link_libraries(test_timelog PRIVATE timelog_hooks)
    target_include_directories(test_timelog
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/storage
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/delta
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/query
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src/maint
    )

    # Enable test hooks for deterministic failpoint testing (Phase 9)
    target_compile_definitions(test_timelog PRIVATE TL_TEST_HOOKS)

    # Link pthread on POSIX systems
    if(NOT WIN32)
        target_link_libraries(test_timelog PRIVATE Threads::Threads)
    endif()

    # test_timelog carries its LeakSanitizer suppressions (test_main.c), so a
    # bare ctest or a direct run on a Debug (ASan) tree passes (F-055).
    add_test(NAME timelog_tests COMMAND test_timelog)

    # Per-group CTest entries (CI runs `ctest -L core_group -j <n>`).
    # Group names MUST match the k_test_suites[] table in
    # core/tests/test_main.c; test_timelog exits nonzero when
    # TL_TEST_GROUPS names an unknown group, so drift fails loudly.
    set(TIMELOG_TEST_GROUPS
        internal_sync internal_data storage delta compaction pagespan
        adaptive functional api_semantics snapshot_lifetime invariants
        alloc_sweep concurrency stress
    )
    foreach(_tl_group IN LISTS TIMELOG_TEST_GROUPS)
        set(_tl_env "TL_TEST_GROUPS=${_tl_group}")
        if(_tl_group STREQUAL "stress")
            # Short mode: 4 tests, about 10 s. Without the switch the group
            # runs no test, which test_timelog reports as a failure.
            list(APPEND _tl_env TIMELOG_STRESS_TESTS=1 TIMELOG_SHORT_STRESS=1)
        endif()
        add_test(NAME core_group_${_tl_group} COMMAND test_timelog)
        set_tests_properties(core_group_${_tl_group} PROPERTIES
            ENVIRONMENT "${_tl_env}"
            LABELS core_group
            TIMEOUT 600
        )
    endforeach()

    # A selection that runs no test fails (F-060): test_timelog must exit
    # non-zero with its message, not just die (expect_fail.cmake).
    set(_tl_expect_fail -P ${CMAKE_CURRENT_SOURCE_DIR}/core/tests/expect_fail.cmake)
    add_test(NAME core_f060_empty_selection COMMAND ${CMAKE_COMMAND}
        -DCMD=$<TARGET_FILE:test_timelog> "-DREGEX=no tests ran" ${_tl_expect_fail})
    set_tests_properties(core_f060_empty_selection PROPERTIES
        ENVIRONMENT "TL_TEST_FILTER=f060_no_such_test"
        LABELS core_group
        TIMEOUT 60
    )

    # Bidirectional drift guard: fails if this list and test_main.c's
    # k_test_suites table ever disagree in either direction.
    string(REPLACE ";" "," _tl_groups_csv "${TIMELOG_TEST_GROUPS}")
    add_test(NAME core_group_sync COMMAND test_timelog)
    set_tests_properties(core_group_sync PROPERTIES
        ENVIRONMENT "TL_TEST_EXPECT_GROUPS=${_tl_groups_csv}"
        LABELS core_group
        TIMEOUT 60
    )

    # Undefined behaviour ends a sanitizer Debug run whatever UBSAN_OPTIONS
    # says (F-149): the canary overflows an int and returns 0 only if UBSan
    # recovers; it must die with UBSan's report. Built with test_timelog, so
    # `ctest -L core_group` finds it.
    if(NOT MSVC AND CMAKE_BUILD_TYPE STREQUAL "Debug" AND
       TIMELOG_SANITIZER STREQUAL "address-undefined")
        add_executable(ub_canary core/tests/ub_canary.c)
        add_dependencies(test_timelog ub_canary)
        add_test(NAME core_f149_ub_canary COMMAND ${CMAKE_COMMAND} -DCMD=$<TARGET_FILE:ub_canary>
            "-DREGEX=runtime error: signed integer overflow" ${_tl_expect_fail})
        set_tests_properties(core_f149_ub_canary PROPERTIES
            ENVIRONMENT "UBSAN_OPTIONS=halt_on_error=0"
            LABELS core_group
            TIMEOUT 60
        )
    endif()

    # A 32-bit x86 build stops with a sentence that says so (F-160). Clang
    # checks tl_defs.h for i686 without 32-bit libc headers: glibc's stdlib.h
    # and string.h are skipped by their include guards.
    find_program(TIMELOG_CLANG clang)
    if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND TIMELOG_CLANG)
        add_test(NAME core_f160_i686_unsupported
            COMMAND ${TIMELOG_CLANG} --target=i686-linux-gnu -ffreestanding -D_STDLIB_H -D_STRING_H
                    -fsyntax-only -x c -I ${CMAKE_CURRENT_SOURCE_DIR}/core/include
                    ${CMAKE_CURRENT_SOURCE_DIR}/core/src/internal/tl_defs.h)
        set_tests_properties(core_f160_i686_unsupported PROPERTIES
            PASS_REGULAR_EXPRESSION "32-bit x86 is not supported"
            LABELS core_group
            TIMEOUT 60
        )
    endif()

    add_executable(bench_search_lower_bound EXCLUDE_FROM_ALL
        core/tests/bench_search_lower_bound.c
    )
    target_link_libraries(bench_search_lower_bound PRIVATE timelog)
    target_include_directories(bench_search_lower_bound
        PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src
    )
endif()

# Differential oracles and fuzzers (core/tests/oracle/), built on demand by the
# matrix legs `oracle` and `fuzz` (demo/ci/validate_matrix.py). The libFuzzer
# target needs Clang, with CFLAGS=-fsanitize=fuzzer-no-link for the library.
# enum_ops' small configurations need the build that shrinks the sizing
# constants (validate_matrix.ENUM_CFLAGS).
if(NOT WIN32)
    set(_tl_oracles diff_model fuzz_ops enum_ops)
    if(CMAKE_C_COMPILER_ID MATCHES "Clang")
        list(APPEND _tl_oracles lf_ops)
    endif()
    foreach(_tl_oracle IN LISTS _tl_oracles)
        add_executable(oracle_${_tl_oracle} EXCLUDE_FROM_ALL core/tests/oracle/${_tl_oracle}.c)
        target_link_libraries(oracle_${_tl_oracle} PRIVATE timelog_hooks Threads::Threads)
        target_include_directories(oracle_${_tl_oracle} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/core/src)
    endforeach()
    if(TARGET oracle_lf_ops)
        target_link_options(oracle_lf_ops PRIVATE -fsanitize=fuzzer)
    endif()
endif()

# =============================================================================
# Demo Targets
# =============================================================================

if(TIMELOG_BUILD_DEMOS)
    add_executable(timelog_native_benchmark demo/timelog_native_benchmark.c)
    target_link_libraries(timelog_native_benchmark PRIVATE timelog)

endif()

# =============================================================================
# Python Bindings (Integrated Build)
# =============================================================================

if(TIMELOG_BUILD_PYTHON)
    # Expose repository root to the bindings/cpython subdirectory.
    set(TIMELOG_ROOT "${CMAKE_CURRENT_SOURCE_DIR}")
    if(NOT DEFINED TIMELOG_PYTHON_PACKAGE_DIR)
        set(TIMELOG_PYTHON_PACKAGE_DIR
            "${CMAKE_CURRENT_SOURCE_DIR}/python/timelog"
            CACHE PATH "Directory where built _timelog extension is staged"
        )
    endif()

    add_subdirectory(bindings/cpython)

    # Linux Release builds link the extension with full RELRO (F-085). The
    # stack protector and FORTIFY are checked on the manylinux wheel
    # (packaging-pr): Ubuntu's GCC enables both by default.
    if(TIMELOG_BUILD_PY_TESTS AND CMAKE_SYSTEM_NAME STREQUAL "Linux" AND
       CMAKE_BUILD_TYPE STREQUAL "Release")
        add_test(NAME py_f085_full_relro_tests COMMAND readelf -d $<TARGET_FILE:_timelog>)
        set_tests_properties(py_f085_full_relro_tests PROPERTIES PASS_REGULAR_EXPRESSION "BIND_NOW" TIMEOUT 300)
    endif()

    set(_timelog_e2e_build_deps timelog _timelog)
    if(TIMELOG_BUILD_CORE_TESTS)
        list(APPEND _timelog_e2e_build_deps test_timelog)
    endif()

    if(TIMELOG_BUILD_PY_TESTS)
        list(APPEND _timelog_e2e_build_deps
            test_py_handle
            test_py_timelog
            test_py_iter
            test_py_span
            test_py_maint_b5
            test_py_errors
            test_py_module
            test_py_module_exec
            f082_harness_canary
        )
    endif()

    add_custom_target(timelog_e2e_build
        DEPENDS ${_timelog_e2e_build_deps}
        COMMENT "Build core library/tests plus CPython extension"
    )

    add_custom_target(timelog_e2e_test
        COMMAND ${CMAKE_CTEST_COMMAND} -C $<CONFIG> --output-on-failure
        DEPENDS timelog_e2e_build
        WORKING_DIRECTORY ${CMAKE_BINARY_DIR}
        COMMENT "Run all registered core and binding tests"
    )
endif()

# =============================================================================
# Installation (optional)
# =============================================================================

# A sanitized build is for tests: every program that links its libtimelog.a
# would need the sanitizer runtime, so its core component refuses to install,
# before anything is copied (F-156, cp2b-a-10). Debug builds stay sanitized.
# A single-config tree holds the build type it was configured with, whatever
# `cmake --install --config` names (cp2b-v-3).
if(_timelog_sanitizer_build_types)
    string(TOUPPER "${_timelog_sanitizer_build_types}" _tl_san_configs)
    string(REPLACE ";" "|" _tl_san_configs "${_tl_san_configs}")
    get_property(_tl_multi_config GLOBAL PROPERTY GENERATOR_IS_MULTI_CONFIG)
    set(_tl_built "${CMAKE_BUILD_TYPE}")
    if(_tl_multi_config)
        set(_tl_built "\${CMAKE_INSTALL_CONFIG_NAME}")
    endif()
    install(CODE "string(TOUPPER \"${_tl_built}\" _tl_config)
if(_tl_config MATCHES \"^(${_tl_san_configs})$\")
    message(FATAL_ERROR \"timelog: this ${_tl_built} build is sanitized (TIMELOG_SANITIZER=${TIMELOG_SANITIZER}); a program that links its libtimelog.a would need the sanitizer runtime. Install a Release build, or configure with -DTIMELOG_SANITIZER=none.\")
endif()" COMPONENT core)
endif()

# COMPONENT after each kind: written once at the end it binds to the last kind
# only, and `cmake --install --component core` skipped libtimelog.a (F-156).
install(TARGETS timelog
    ARCHIVE DESTINATION lib COMPONENT core
    LIBRARY DESTINATION lib COMPONENT core
    RUNTIME DESTINATION bin COMPONENT core
)

install(DIRECTORY core/include/timelog DESTINATION include COMPONENT core)
