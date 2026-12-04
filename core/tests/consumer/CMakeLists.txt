# C consumer smoke (F-156): a parent project that embeds timelog with
# add_subdirectory(). timelog must keep the parent's build type and add no
# sanitizer unless the parent names one: in a Debug parent, sanitizer flags on
# the library alone leave the parent's link with undefined __asan/__ubsan
# references.
cmake_minimum_required(VERSION 3.15)
project(timelog_consumer C)

set(TIMELOG_BUILD_PYTHON OFF)
set(TIMELOG_BUILD_CORE_TESTS OFF)
set(TIMELOG_BUILD_DEMOS OFF)
set(_consumer_build_type "${CMAKE_BUILD_TYPE}")
# -DCONSUMER_SANITIZER=X: the parent sets TIMELOG_SANITIZER as a normal
# variable, which timelog must use from the first configure on (CMP0126).
if(DEFINED CONSUMER_SANITIZER)
    set(TIMELOG_SANITIZER "${CONSUMER_SANITIZER}")
else()
    set(CONSUMER_SANITIZER none)  # the embedded default
endif()
add_subdirectory(../../.. timelog EXCLUDE_FROM_ALL)
get_directory_property(_tl_sanitizer DIRECTORY ../../.. DEFINITION TIMELOG_SANITIZER)
if(NOT _tl_sanitizer STREQUAL CONSUMER_SANITIZER OR
   NOT "${CMAKE_BUILD_TYPE}" STREQUAL "${_consumer_build_type}")
    message(FATAL_ERROR "timelog changed its parent: TIMELOG_SANITIZER=${_tl_sanitizer} "
        "(the parent's: ${CONSUMER_SANITIZER}), CMAKE_BUILD_TYPE '${_consumer_build_type}' -> '${CMAKE_BUILD_TYPE}'")
endif()

add_executable(consumer main.c)
target_link_libraries(consumer PRIVATE timelog)
