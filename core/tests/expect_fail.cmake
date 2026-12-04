# An expected failure that must be the right one: CMD exits non-zero AND prints
# REGEX. WILL_FAIL alone passed on any non-zero exit, a crash before main
# included (F-060, F-149).
#   cmake -DCMD=<program> -DREGEX=<what it must print> -P expect_fail.cmake
execute_process(COMMAND ${CMD} RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE out)
message("${out}")
if(rc EQUAL 0 OR NOT out MATCHES "${REGEX}")
    message(FATAL_ERROR "expected a failing exit that prints '${REGEX}'; got exit ${rc}")
endif()
