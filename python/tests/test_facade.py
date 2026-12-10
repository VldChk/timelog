"""Tests for the Python facade layer."""

from pathlib import Path
import gc
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
import weakref
import pytest


# =============================================================================
# Category 1: Re-exports (Foundation)
# =============================================================================


class TestReexports:
    """Verify that re-exports are identical objects from _timelog."""

    def test_exceptions_identical(self):
        """TimelogError must be same object as _timelog.TimelogError."""
        from timelog import TimelogError
        from timelog._timelog import TimelogError as _CTimelogError

        assert TimelogError is _CTimelogError

    def test_busy_error_identical(self):
        """TimelogBusyError must be same object."""
        from timelog import TimelogBusyError
        from timelog._timelog import TimelogBusyError as _CBusyError

        assert TimelogBusyError is _CBusyError

    def test_types_identical(self):
        """All exported types must match extension types."""
        from timelog import TimelogIter, PageSpan, PageSpanIter, PageSpanObjectsView
        from timelog._timelog import (
            TimelogIter as _CIter,
            PageSpan as _CSpan,
            PageSpanIter as _CSpanIter,
            PageSpanObjectsView as _CObjView,
        )

        assert TimelogIter is _CIter
        assert PageSpan is _CSpan
        assert PageSpanIter is _CSpanIter
        assert PageSpanObjectsView is _CObjView

    def test_all_exported(self):
        """Every item in __all__ must exist in module."""
        import timelog

        for name in timelog.__all__:
            assert hasattr(timelog, name), f"{name} in __all__ but not in module"

    def test_f126_star_import_exports_the_documented_names(self):
        """from timelog import * brings TL_TS_MIN and TL_TS_MAX, which the docs use; 1.4.0 left them out of __all__."""
        ns: dict = {}
        exec("from timelog import *", ns)
        assert (ns.get("TL_TS_MIN"), ns.get("TL_TS_MAX")) == (-2**63, 2**63 - 1)
        assert {"TimelogOptions", "AdaptiveConfig", "CompactionConfig", "__version__"} <= ns.keys()


# =============================================================================
# Category 1b: Typing (F-120) and introspection (F-132)
# =============================================================================

TYPING = Path(__file__).parent / "typing"


def _package_dir():
    """The directory that holds the package under test (the staged or installed one, not the source tree)."""
    import timelog
    return str(Path(timelog.__file__).resolve().parents[1])


def _check_clients(tool):
    """mypy --strict or pyright (as installed for this interpreter) on the two typing clients, run as a user's project:
    the package under test comes from PYTHONPATH, as an installed one would, so the checkers apply their rules for a
    typed library (pyright: names not in __all__ are private). Returns (exit status, files checked, report)."""
    pytest.importorskip(tool, reason=f"{tool} is not installed here; the typing job and the py-313 leg run this test")
    # pyright: this interpreter's search paths, not those of the first python on PATH
    args = ["--strict", "--cache-dir", os.devnull] if tool == "mypy" else ["--outputjson", "--pythonpath", sys.executable]
    proc = subprocess.run([sys.executable, "-m", tool, *args, "client_ok.py", "client_bad.py"], capture_output=True,
                          text=True, cwd=TYPING, env={**os.environ, "PYTHONPATH": _package_dir()}, timeout=600)
    if tool == "mypy":
        m = re.search(r"(\d+) source files?\)?$", proc.stdout.strip())
        return proc.returncode, int(m.group(1)) if m else 0, proc.stdout + proc.stderr
    try:
        report = json.loads(proc.stdout)
    except ValueError:
        return proc.returncode, 0, proc.stdout + proc.stderr
    diags = [f"{d['file']}:{d['range']['start']['line'] + 1}: {d['message']}" for d in report["generalDiagnostics"]]
    return proc.returncode, report["summary"]["filesAnalyzed"], "\n".join(diags)


class TestTyping:

    @pytest.mark.parametrize("tool", ["mypy", "pyright"])
    def test_f120_type_checkers_accept_client_ok_and_flag_every_line_of_client_bad(self, tool):
        """client_ok.py (the README and getting-started code, assert_type on each facade type) gets no error, and each
        line of client_bad.py the error its targeted ignore names: an ignore that a loosened type leaves unused is an
        error. On 1.4.0 the facade was untyped: mypy --strict rejected the constructor and nine methods, pyright the
        README loop, and both accepted Timelog(time_unit=5, bogus=True)."""
        rc, checked, out = _check_clients(tool)
        assert checked == 2, f"trigger not reached: {tool} checked {checked} files\n{out[-4000:]}"
        assert rc == 0, out[-4000:]

    def test_f012_the_allowlist_hides_only_appends_positional_only_parameters(self, tmp_path):
        """stubtest-allowlist.txt hides every stubtest error on Timelog.append: here, without it, only the positional-
        only check is off, so append's stub must match the runtime in names, defaults and kinds (CP3-C-8). The first
        1.5 drafts named the stub's parameters obj and ts: 5 errors."""
        pytest.importorskip("mypy", reason="mypy is not installed here; the typing job and the py-313 leg run this test")
        proc = subprocess.run([sys.executable, "-m", "mypy.stubtest", "timelog._timelog", "--ignore-disjoint-bases",
                               "--ignore-positional-only"], capture_output=True, text=True, cwd=tmp_path,
                              env={**os.environ, "PYTHONPATH": _package_dir()}, timeout=600)
        assert proc.returncode == 0, proc.stdout + proc.stderr


class TestIntrospection:

    def test_f132_every_c_method_has_a_signature(self):
        """inspect.signature works on every method of the C types: each C docstring starts with its text signature.
        1.4.0 raised ValueError for the 16 listed here on 3.13 and 3.14, and for 46 methods on 3.12."""
        import inspect
        import types
        from timelog import _timelog

        listed = {"Timelog." + m for m in ("range", "since", "until", "point", "equal", "next_ts", "prev_ts",
                                           "delete_range", "delete_before", "bulk_append", "page_spans", "extend")}
        listed |= {t + ".__exit__" for t in ("Timelog", "TimelogIter", "PageSpanIter", "PageSpan")}
        seen, missing = set(), []
        for t in (_timelog.Timelog, _timelog.TimelogIter, _timelog.PageSpan, _timelog.PageSpanIter,
                  _timelog.PageSpanObjectsView):
            for name, attr in vars(t).items():
                if isinstance(attr, types.MethodDescriptorType):
                    seen.add(f"{t.__name__}.{name}")
                    try:
                        inspect.signature(attr)
                    except ValueError:
                        missing.append(f"{t.__name__}.{name}")
        assert listed <= seen, f"trigger not reached: no C method {sorted(listed - seen)}"
        assert missing == []

    def test_f132_exceptions_are_documented_and_named_timelog(self):
        """The exceptions carry their contract and live in timelog: tracebacks print timelog.TimelogError and pickle
        finds the class through the facade. 1.4.0: no docstring, module timelog._timelog."""
        import pickle
        import traceback
        from timelog import TimelogBusyError, TimelogError

        assert (TimelogError.__module__, TimelogBusyError.__module__) == ("timelog", "timelog")
        assert TimelogError.__doc__ and "WAS committed" in TimelogBusyError.__doc__
        assert traceback.format_exception_only(TimelogError("boom")) == ["timelog.TimelogError: boom\n"]
        err = pickle.loads(pickle.dumps(TimelogBusyError("x")))
        assert type(err) is TimelogBusyError and err.args == ("x",)


# =============================================================================
# Category 2: Version and Metadata
# =============================================================================


def _copy_package(dst):
    """Copy the timelog package this process imported, with its extension, to dst/timelog; returns dst."""
    import timelog
    from timelog import _timelog

    shutil.copytree(Path(timelog.__file__).parent, dst / "timelog", ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copy2(_timelog.__file__, dst / "timelog")  # an editable install keeps the extension elsewhere
    return dst


def _fresh_python(code, path, cwd):
    """Run code in a fresh interpreter that imports timelog from path. -S: no site, so no .pth finder (an editable
    install) redirects the import, and nothing is imported before code runs."""
    return subprocess.run([sys.executable, "-S", "-c", code], capture_output=True, text=True, check=False,
                          env={**os.environ, "PYTHONPATH": str(path)}, cwd=cwd, timeout=60)


def _installed_metadata():
    """The metadata of the distribution this process imported timelog from. A source-tree import (PYTHONPATH, as the
    matrix's py legs run) has no distribution, so no metadata defect can exist there: the pkg leg, packaging-pr and
    cibuildwheel run these tests against an installed sdist or wheel."""
    import importlib.metadata

    import timelog

    try:
        dist = importlib.metadata.distribution("timelog-lib")
    except importlib.metadata.PackageNotFoundError:
        pytest.skip("timelog is imported from a source tree, not an installed distribution: no metadata to check")
    if Path(dist.locate_file("timelog/__init__.py")).resolve() != Path(timelog.__file__).resolve():
        pytest.skip("the installed timelog-lib is not the timelog this process imported")
    return dist.metadata


class TestVersion:

    def test_version_defined(self):
        """__version__ must be a non-empty string."""
        from timelog import __version__

        assert isinstance(__version__, str)
        assert len(__version__) > 0

    def test_version_in_all(self):
        """__version__ must be in __all__."""
        import timelog

        assert "__version__" in timelog.__all__

    def test_f014_version_is_the_extension_version(self):
        """timelog.__version__ is the version the extension was built from (test_f130 ties that to pyproject.toml)."""
        import timelog
        from timelog import _timelog

        assert timelog.__version__ == _timelog.__version__

    @pytest.mark.parametrize("app_pyproject", [
        b'[project]\nname = "my-service"\nversion = "9.9.9"\n',
        b'project = "x"\n',
        b'[project]\nname = "caf\xe9"\n',
    ], ids=["other-version", "project-not-a-table", "not-utf8"])
    def test_f014_app_pyproject_does_not_change_version(self, tmp_path, app_pyproject):
        """A --target install in app/deps ignores app/pyproject.toml: 1.4.0 read it and reported 9.9.9, or failed to
        import with AttributeError or UnicodeDecodeError."""
        from timelog import _timelog

        deps = _copy_package(tmp_path / "app" / "deps")
        (tmp_path / "app" / "pyproject.toml").write_bytes(app_pyproject)
        proc = _fresh_python("import timelog; print(timelog.__file__); print(timelog.__version__)", deps, tmp_path)
        assert proc.returncode == 0, proc.stderr[-2000:]
        path, version = proc.stdout.splitlines()
        assert Path(path).parent == deps / "timelog", "trigger not reached: the child did not import the copy"
        assert version == _timelog.__version__

    def test_f122_import_loads_no_version_lookup_stdlib(self, tmp_path):
        """import timelog loads neither importlib.metadata (with its email parser) nor tomllib; 1.4.0 imported both
        to compute __version__, most of its import time."""
        code = ("import sys; before = set(sys.modules); import timelog\n"
                "print(*sorted(before)); print(*sorted(set(sys.modules) - before))")
        proc = _fresh_python(code, _copy_package(tmp_path / "deps"), tmp_path)
        assert proc.returncode == 0, proc.stderr[-2000:]
        before, loaded = (set(line.split()) for line in proc.stdout.splitlines())
        watch = {"importlib.metadata", "tomllib"}
        assert "timelog._timelog" in loaded and not watch & before, "trigger not reached"
        assert not watch & loaded, f"import timelog loaded {sorted(watch & loaded)}"

    def test_f130_extension_version_single_source(self):
        """The extension carries the version CMake read from pyproject.toml."""
        from timelog import _timelog

        # The tests live in <project>/python/tests in every layout that runs them
        # (source tree, CI, cibuildwheel's {project}), installed wheel or not.
        pyproject = Path(__file__).resolve().parents[2] / "pyproject.toml"
        expected = tomllib.loads(pyproject.read_text(encoding="utf-8"))["project"]["version"]
        assert _timelog.__version__ == expected

    def test_f018_metadata_declares_the_license_in_the_pep_639_form(self):
        """License-Expression and License-File, with no License field and no licence classifier (PEP 639 forbids one
        next to an expression); 1.4.0's wheel had Metadata-Version 2.2 with the whole LICENSE text in License:."""
        meta = _installed_metadata()
        assert (meta.get("License-Expression"), meta.get_all("License-File")) == ("MIT", ["LICENSE"])
        assert "License" not in meta
        assert [c for c in meta.get_all("Classifier", []) if c.startswith("License ::")] == []

    def test_f081_the_wheel_holds_only_the_package(self):
        """wheel.packages copies a stray file under python/timelog into every wheel, and no sdist check reads a wheel
        (cp9b-b-4). Installs only: RECORD lists what the wheel put there, and pip adds the bytecode."""
        import importlib.metadata

        _installed_metadata()
        names = [f.name for f in importlib.metadata.files("timelog-lib")
                 if f.parts[0] == "timelog" and "__pycache__" not in f.parts]
        assert sorted(re.sub(r"^_timelog\..*\.(so|pyd)$", "the extension", n) for n in names) == [
            "__init__.py", "_api.py", "_timelog.pyi", "py.typed", "the extension"]

    def test_f088_metadata_has_the_numpy_extra_the_typing_classifiers_and_the_docs(self):
        """pip install timelog-lib[numpy] brings to_numpy() its numpy; the classifiers say typed (py.typed ships),
        CPython only and free-threaded; the project links its docs and changelog. 1.4.0 had none of these."""
        meta = _installed_metadata()
        assert "numpy" in meta.get_all("Provides-Extra", [])
        assert [r for r in meta.get_all("Requires-Dist", []) if r.startswith("numpy") and 'extra == "numpy"' in r]
        classifiers = meta.get_all("Classifier", [])
        assert {"Typing :: Typed", "Programming Language :: Python :: Implementation :: CPython"} <= set(classifiers)
        assert [c for c in classifiers if c.startswith("Programming Language :: Python :: Free Threading :: ")]
        assert {"Documentation", "Changelog"} <= {u.split(",")[0] for u in meta.get_all("Project-URL", [])}
        assert "time series" in meta.get("Keywords", "")  # cp9b-b-11: PyPI's search reads them


# =============================================================================
# Category 3: Coercion
# =============================================================================


class TestCoercion:
    """Test _coerce_ts timestamp coercion."""

    def test_coerce_int(self):
        """Plain int passes through unchanged."""
        from timelog._api import _coerce_ts

        assert _coerce_ts(42) == 42
        assert _coerce_ts(-1) == -1
        assert _coerce_ts(0) == 0

    def test_coerce_numpy_int64(self):
        """numpy.int64 should work via __index__."""
        from timelog._api import _coerce_ts

        np = pytest.importorskip("numpy")
        val = np.int64(12345)
        assert _coerce_ts(val) == 12345

    def test_coerce_bool_rejected(self):
        """bool must be explicitly rejected."""
        from timelog._api import _coerce_ts

        with pytest.raises(TypeError, match="bool"):
            _coerce_ts(True)
        with pytest.raises(TypeError, match="bool"):
            _coerce_ts(False)

    def test_coerce_non_int_rejected(self):
        """float and str must be rejected."""
        from timelog._api import _coerce_ts

        with pytest.raises(TypeError):
            _coerce_ts(3.14)
        with pytest.raises(TypeError):
            _coerce_ts("123")

    def test_coerce_int64_bounds_checked(self):
        """Values outside signed int64 range must raise OverflowError."""
        from timelog._api import _coerce_ts, TL_TS_MIN, TL_TS_MAX

        assert _coerce_ts(TL_TS_MIN) == TL_TS_MIN
        assert _coerce_ts(TL_TS_MAX) == TL_TS_MAX

        with pytest.raises(OverflowError, match="outside int64 range"):
            _coerce_ts(TL_TS_MIN - 1)
        with pytest.raises(OverflowError, match="outside int64 range"):
            _coerce_ts(TL_TS_MAX + 1)


class TestWriteOverheads:
    """F-107: log[ts] = obj is the C append(ts, obj); extend() reuses the caller's exact (int, obj) tuples."""

    def test_f107_setitem_is_the_c_append(self):
        import timelog

        assert timelog.Timelog.__setitem__ is timelog._timelog.Timelog.append

    def test_f107_setitem_coerces_guards_and_inserts(self):
        from timelog import Timelog

        log = Timelog(min_ts=100)
        with pytest.raises(TypeError, match="bool not allowed"):
            log[True] = "x"
        with pytest.raises(TypeError, match="not float"):
            log[1.5] = "x"
        with pytest.raises(ValueError, match="min_ts"):
            log[50] = "x"
        log.close()
        log = Timelog()
        log[5] = "a"
        assert log.at(5) == ["a"]
        log.close()

    def test_f107_extend_reuses_exact_int_tuples(self):
        from timelog import Timelog

        log = Timelog()
        batch = [(1, "a"), (2, "b")]
        assert all(a is b for a, b in zip(Timelog._valid_pairs(log, batch, None, []), batch, strict=True))
        log.close()


# =============================================================================
# Category 4: Slicing
# =============================================================================


class TestSlicing:
    """Test __getitem__ slice syntax."""

    def test_slice_range(self):
        """log[t1:t2] maps to log.range(t1, t2)."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(10)])
            result = list(log[3:7])
            expected = list(log.range(3, 7))
            assert result == expected
            assert len(result) == 4

    def test_slice_since(self):
        """log[t1:] maps to log.since(t1)."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(10)])
            result = list(log[7:])
            expected = list(log.since(7))
            assert result == expected
            assert len(result) == 3  # 7, 8, 9

    def test_slice_until(self):
        """log[:t2] maps to log.until(t2)."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(10)])
            result = list(log[:3])
            expected = list(log.until(3))
            assert result == expected
            assert len(result) == 3  # 0, 1, 2

    def test_slice_all(self):
        """log[:] maps to log.all()."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(5)])
            result = list(log[:])
            expected = list(log.all())
            assert result == expected
            assert len(result) == 5

    def test_slice_step_none(self):
        """Step None is allowed (equivalent to default)."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "a")
            result = list(log[None:None:None])
            assert len(result) == 1

    def test_slice_step_one(self):
        """Step 1 is allowed (same as default)."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, i) for i in range(5)])
            result = list(log[1:4:1])
            expected = list(log[1:4])
            assert result == expected

    def test_slice_step_error(self):
        """Step != None/1 raises ValueError."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(0, "x")
            with pytest.raises(ValueError, match="step"):
                log[0:10:2]

    def test_slice_step_bool_rejected(self):
        """Step=True (which equals 1) must be rejected for type consistency."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(0, "x")
            with pytest.raises(ValueError, match="step"):
                log[0:10:True]

    def test_slice_step_float_rejected(self):
        """Step=1.0 (which equals 1) must be rejected for type consistency."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(0, "x")
            with pytest.raises(ValueError, match="step"):
                log[0:10:1.0]


    def test_slice_iter_len_reports_remaining_snapshot_rows(self):
        """len(log[t1:t2]) returns remaining rows for that iterator snapshot."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(6)])
            it = log[1:5]

            assert len(it) == 4
            assert next(it) == (1, "item1")
            assert len(it) == 3

            # Iterator length tracks the snapshot captured at iterator creation,
            # not subsequent live appends.
            log.append(2, "late")
            assert len(it) == 3

            assert list(it) == [(2, "item2"), (3, "item3"), (4, "item4")]
            assert len(it) == 0


    def test_slice_iter_len_closed_iterator_is_zero(self):
        """len(iter) is 0 after close() because no rows remain yieldable."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(4)])
            it = log[1:4]
            assert len(it) == 3
            it.close()
            assert len(it) == 0

    def test_f089_len_counted_on_first_use_is_exact(self):
        """F-089: an iterator counts its range on the first len() or repr(), not at creation (the counted test is
        test_py_iter.c's f089_iterator_creation_does_not_count). Asked first after k rows were consumed, through
        next() or next_batch(), len() and repr() report the n - k left. Records in L1, L0 and the memtable, with
        duplicates and a delete; to_dict() loops on the same len() (test_export.py checks to_numpy()'s sizes)."""
        from timelog import Timelog

        with Timelog(maintenance="disabled", busy_policy="flush") as log:
            log.extend((ts, ts) for ts in range(0, 300, 3))
            log.flush()
            log.compact()
            while log.maint_step():
                pass
            log.extend((ts, ts) for ts in range(1, 300, 3))
            log.flush()
            log.extend((ts, ts) for ts in range(2, 300, 3))
            log.extend([(150, "dup"), (150, "dup2")])
            del log[10:20]
            s = log.stats()["storage"]
            assert s["segments_l1"] > 0 and s["segments_l0"] > 0, f"trigger not reached: {s}"
            makes = [lambda: log[:], lambda: log[5:200], lambda: log.since(100), lambda: log.until(100),
                     lambda: log.point(150), lambda: log.equal(11), lambda: log[400:]]
            for make in makes:
                rows = list(make())
                n = len(rows)
                for k in sorted({0, min(1, n), n // 2, n}):
                    for first in ("len", "repr"):
                        it = make()
                        if k == 1:
                            next(it)
                        elif k:
                            it.next_batch(k)
                        if first == "repr":
                            assert f"remaining={n - k}>" in repr(it)
                        assert len(it) == n - k
                        assert f"remaining={n - k}>" in repr(it)
                        assert list(it) == rows[k:]
                        assert len(it) == 0 and repr(it) == "<TimelogIter closed>"
            rows = list(log[:])
            assert len(rows) == 300 - 10 + 2
            assert len(log.to_dict()) == len({t for t, _ in rows})



    def test_point_max_timestamp_len_matches_equal(self):
        """len(log.point(TL_TS_MAX)) handles max timestamp without range overflow; TL_TS_MAX - 1 is the largest
        stamp a record may have (D5)."""
        from timelog import Timelog
        from timelog._api import TL_TS_MAX

        with Timelog(time_unit="ms") as log:
            log.append(TL_TS_MAX - 1, "max")
            assert len(log.point(TL_TS_MAX - 1)) == 1
            assert len(log.equal(TL_TS_MAX - 1)) == 1
            assert len(log.point(TL_TS_MAX)) == 0
            assert len(log.equal(TL_TS_MAX)) == 0

    def test_int_key_returns_list(self):
        """log[t] returns list of objects at that timestamp."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "x")
            log.append(100, "y")
            result = log[100]
            assert isinstance(result, list)
            assert set(result) == {"x", "y"}

    def test_int_key_empty(self):
        """log[t] returns empty list when no records at timestamp."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "x")
            assert log[999] == []


# =============================================================================
# Category 5: Iteration
# =============================================================================



class TestIteration:
    """Test __iter__ protocol."""

    def test_iter_all(self):
        """iter(log) is equivalent to log.all()."""
        from timelog import Timelog

        with Timelog() as log:
            log.extend([(i, f"item{i}") for i in range(5)])
            via_iter = list(log)
            via_all = list(log.all())
            assert via_iter == via_all

    def test_iter_sequence(self):
        """Results from iteration match expected sequence."""
        from timelog import Timelog

        with Timelog() as log:
            expected = [(100, "a"), (200, "b"), (300, "c")]
            for ts, obj in expected:
                log.append(ts, obj)
            result = list(log)
            assert result == expected

    def test_iter_empty(self):
        """Empty log yields no records."""
        from timelog import Timelog

        with Timelog() as log:
            result = list(log)
            assert result == []

    def test_f096_next_batch_allocates_for_the_rows_it_returns(self):
        """1.4.0 preallocated n slots: next_batch(10**7) on 3 rows peaked at 160 MB (the list, then the trim's copy of
        its empty slots), next_batch(sys.maxsize) raised MemoryError."""
        import tracemalloc
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(i, i) for i in range(3)])
        rows = [(0, 0), (1, 1), (2, 2)]
        it = log[:]
        tracemalloc.start()
        try:
            assert it.next_batch(10**7) == rows
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        assert peak < 1 << 20, f"next_batch(10**7) on 3 rows peaked at {peak:,} bytes"
        assert log[:].next_batch(sys.maxsize) == rows
        log.close()

    def test_f096_next_batch_frees_the_rows_past_its_first_4096(self):
        """next_batch fills 4096 preallocated slots, then appends: every row it returns is freed with its list."""
        from timelog import Timelog

        payload = object()
        base = sys.getrefcount(payload)
        log = Timelog(maintenance="disabled")
        log.extend((i, payload) for i in range(5000))
        assert len(log[:].next_batch(5000)) == 5000
        log.close()
        assert sys.getrefcount(payload) == base


# =============================================================================
# Category 6: at() Method
# =============================================================================


class TestDeleteRanges:
    def test_f090_reversed_and_empty_ranges(self):
        """docs/python-api.md, Delete API: a reversed delete or view raises, a reversed slice is empty, an empty delete
        is a no-op with no tombstone."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend((ts, ts) for ts in range(10))
        log.flush()
        for reversed_call in (lambda: log.__delitem__(slice(8, 7)), lambda: log.delete(8, 7), lambda: log.views(5, 1),
                              lambda: log.page_spans(5, 1), lambda: log.range(8, 7)):
            with pytest.raises(ValueError, match=r"t1 \(\d\) must be <= t2 \(\d\)"):
                reversed_call()
        assert list(log[8:7]) == []
        del log[7:7]
        log.delete(7, 7)
        assert log.stats()["storage"]["tombstone_count"] == 0
        assert len(log) == 10
        log.close()


class TestAt:
    """Test at() convenience method."""

    def test_at_basic(self):
        """at(ts) returns list of objects at that timestamp."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "x")
            log.append(200, "y")
            via_at = log.at(100)
            assert via_at == ["x"]

    def test_at_with_duplicates(self):
        """at(ts) returns all objects at that timestamp."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "a")
            log.append(100, "b")
            log.append(100, "c")
            log.append(200, "d")
            result = log.at(100)
            assert set(result) == {"a", "b", "c"}
            assert len(result) == 3

    def test_at_empty(self):
        """at(ts) with no match returns empty list."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(100, "x")
            result = log.at(999)
            assert result == []


# =============================================================================
# Category 7: Integration
# =============================================================================


class TestIntegration:
    """Integration tests combining multiple features."""

    def test_context_manager(self):
        """Timelog works as context manager."""
        from timelog import Timelog

        with Timelog() as log:
            log.append(1, "test")
            assert not log.closed
        assert log.closed

    def test_subclass_relationship(self):
        """Timelog is subclass of _timelog.Timelog."""
        from timelog import Timelog
        from timelog._timelog import Timelog as _CTimelog

        assert issubclass(Timelog, _CTimelog)

    def test_isinstance_check(self):
        """Timelog instance passes isinstance checks."""
        from timelog import Timelog
        from timelog._timelog import Timelog as _CTimelog

        with Timelog() as log:
            assert isinstance(log, Timelog)
            assert isinstance(log, _CTimelog)

    def test_pagespan_accessible(self):
        """PageSpan is accessible through facade."""
        from timelog import Timelog, PageSpan, PageSpanIter

        # Verify types are importable (re-export test)
        assert PageSpan is not None
        assert PageSpanIter is not None
        # Verify actual usage
        with Timelog() as log:
            log.extend([(i, i) for i in range(100)])
            log.flush()
            with log.views(0, 100) as spans_iter:
                assert isinstance(spans_iter, PageSpanIter)

    @pytest.mark.parametrize("level", ["l0", "l1"])
    def test_f010_unbounded_span_queries_include_the_largest_stamp(self, level):
        """views(), all()/since()/point(TL_TS_MAX - 1).view() and page_spans(t1, None) include a record at
        TL_TS_MAX - 1, the largest stamp (D5), alone in the top L1 window too; with nothing at TL_TS_MAX a bounded
        t2 = TL_TS_MAX gives the same rows."""
        from timelog import Timelog
        from timelog._api import TL_TS_MAX

        def rows(spans):
            with spans:
                return sorted(t for s in spans for t in s.copy_timestamps())

        def view(it):
            with it:
                return rows(it.view())

        top = TL_TS_MAX - 1
        with Timelog(maintenance="disabled", window_size=1000, time_unit="ms") as log:
            log.append(0, "zero")
            log.append(top, "max")
            log.flush()
            if level == "l1":  # the top record alone in the top L1 window
                log.compact()
                while log.maint_step():
                    pass
            storage = log.stats()["storage"]
            assert (storage["segments_l0"], storage["segments_l1"]) == {"l0": (1, 0), "l1": (0, 2)}[level], \
                "trigger not reached"
            assert rows(log.views()) == rows(log.views(0, TL_TS_MAX)) == [0, top]
            assert view(log.all()) == view(log.since(0)) == view(log.range(0, TL_TS_MAX)) == [0, top]
            assert view(log.point(top)) == [top]
            assert view(log.point(TL_TS_MAX)) == []
            assert rows(log.page_spans(0, None)) == rows(log.page_spans(0, TL_TS_MAX)) == [0, top]

    def test_f010_deletes_reach_every_record(self):
        """D5 (F-010's delete side): no record is stored at TL_TS_MAX, so every half-open delete can reach every
        record. 1.4.0 stored one there, and only close() dropped it."""
        from timelog import Timelog
        from timelog._api import TL_TS_MAX

        def fill(log):
            log.append(0, "zero")
            log.append(TL_TS_MAX - 1, "top")
            with pytest.raises(ValueError, match="TL_TS_MAX"):
                log.append(TL_TS_MAX, "max")
            assert len(log) == 2

        with Timelog(maintenance="disabled", time_unit="ms") as log:
            for delete in (lambda: log.__delitem__(slice(None)), lambda: log.__delitem__(slice(0, None)),
                           lambda: log.cutoff(TL_TS_MAX), lambda: log.delete(0, TL_TS_MAX)):
                fill(log)
                delete()
                assert list(log) == []
            with pytest.raises(ValueError, match="TL_TS_MAX"):
                log.delete(TL_TS_MAX)

    def test_f010_writes_at_ts_max_raise_and_store_nothing(self):
        """D5: append(), log[ts] = obj, extend() and bulk_append() refuse TL_TS_MAX (sys.maxsize on 64-bit) with a
        ValueError that names the limit; a query bound of TL_TS_MAX stays valid and reaches every record."""
        import array
        import sys
        import warnings
        from timelog import Timelog
        from timelog._api import TL_TS_MAX, TL_TS_MIN

        assert sys.maxsize == TL_TS_MAX or sys.maxsize < 2**32
        with Timelog(maintenance="disabled", time_unit="ms") as log:
            log.append(TL_TS_MAX - 1, "top")
            writes = [lambda: log.append(TL_TS_MAX, "x"), lambda: log.append("x", ts=TL_TS_MAX),
                      lambda: log.__setitem__(TL_TS_MAX, "x"),
                      lambda: log.extend([(1, "a"), (TL_TS_MAX, "x")]),
                      lambda: log.extend(iter([(1, "a"), (TL_TS_MAX, "x")])),
                      lambda: log.extend([1, TL_TS_MAX], ["a", "x"]),
                      lambda: log.bulk_append(array.array("q", [1, TL_TS_MAX, 2]), ["a", "x", "b"])]
            for write in writes:
                with pytest.raises(ValueError, match=r"TL_TS_MAX, which no record may have.*9223372036854775806"):
                    write()
            assert list(log) == [(TL_TS_MAX - 1, "top")]
            with warnings.catch_warnings(record=True) as caught:   # the deprecated skip treats it as invalid
                warnings.simplefilter("always")
                log.extend([(1, "a"), (TL_TS_MAX, "x"), (2, "b")], insert_on_error=True)
            assert [w.category for w in caught] == [DeprecationWarning, RuntimeWarning]
            assert [t for t, _ in log] == [1, 2, TL_TS_MAX - 1]
            assert [t for t, _ in log.range(TL_TS_MIN, TL_TS_MAX)] == [1, 2, TL_TS_MAX - 1]

    def test_runtime_error_matches_reexported_exception(self):
        """Runtime TL_ESTATE translation still uses the facade TimelogError."""
        from timelog import Timelog, TimelogError

        log = Timelog()
        log.close()

        with pytest.raises(TimelogError):
            log.flush()

    def test_type_aliases_defined(self):
        """Type aliases are defined and have correct types."""
        from timelog import Record, RecordIter, RecordBatch
        from typing import get_origin, Iterator

        assert get_origin(Record) is tuple
        assert get_origin(RecordBatch) is list
        # RecordIter is Iterator[Record], so origin is Iterator (or collections.abc.Iterator)
        origin = get_origin(RecordIter)
        assert origin is Iterator or (
            origin is not None and origin.__name__ == "Iterator"
        )


# =============================================================================
# Category 8: PageSpan buffer protocol
# =============================================================================


class TestPageSpanBuffers:
    """Buffer protocol behavior for PageSpan objects."""

    def test_direct_memoryview_over_pagespan(self):
        """memoryview(span) exposes the timestamp buffer directly."""
        from timelog import Timelog

        with Timelog(maintenance="disabled") as log:
            log.extend([(i, f"v{i}") for i in range(8)])
            log.flush()
            span = next(log.views(0, 8))
            mv = memoryview(span)
            try:
                assert mv.readonly
                assert mv.ndim == 1
                assert mv.format == "q"
                assert mv.tolist() == list(range(len(mv)))
            finally:
                mv.release()
                span.close()

    def test_multiple_buffer_exports_block_close_until_all_release(self):
        """Every active buffer export must release before PageSpan.close()."""
        from timelog import Timelog

        with Timelog(maintenance="disabled") as log:
            log.extend([(i, i) for i in range(8)])
            log.flush()
            span = next(log.views(0, 8))

            mv1 = memoryview(span)
            mv2 = span.timestamps
            try:
                with pytest.raises(BufferError):
                    span.close()

                mv1.release()
                with pytest.raises(BufferError):
                    span.close()

                mv2.release()
                span.close()
                with pytest.raises(ValueError, match="closed"):
                    memoryview(span)
            finally:
                try:
                    mv1.release()
                except ValueError:
                    pass
                try:
                    mv2.release()
                except ValueError:
                    pass

    def test_objects_view_operations_raise_after_parent_span_close(self):
        """A lazy objects view is invalid once its parent PageSpan is closed."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        span_iter = span = objects_view = objects_iter = None
        try:
            log.extend([(i, f"v{i}") for i in range(4)])
            log.flush()
            span_iter = log.views(0, 4)
            span = next(span_iter)
            objects_view = span.objects()
            objects_iter = iter(objects_view)

            assert len(objects_view) == 4
            assert objects_view[0] == "v0"

            span.close()

            for operation in (
                lambda: len(objects_view),
                lambda: objects_view[0],
                objects_view.copy,
                lambda: next(objects_iter),
            ):
                with pytest.raises(ValueError, match="PageSpan is closed"):
                    operation()
        finally:
            if span is not None:
                span.close()
            if span_iter is not None:
                span_iter.close()
            log.close()

    def test_f009_objects_view_negative_index_out_of_range_raises(self):
        """CPython adds len() to a negative index before the view sees it; 1.4.0 added it again: view[-4] was 'c'."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(0, "a"), (1, "b"), (2, "c")])
        log.flush()
        span = next(log.views())
        try:
            view = span.objects()
            assert len(view) == 3, "trigger not reached: the 3 records are not in one span"
            assert (view[-1], view[-3], view[2]) == ("c", "a", "c")
            for i in (-4, -6, 3):
                with pytest.raises(IndexError):
                    view[i]
        finally:
            span.close()
            log.close()

    def test_f013_exhausted_objects_iterator_stays_exhausted_after_close(self):
        """StopIteration is final; 1.4.0 raised ValueError('PageSpan is closed') once the span closed."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(0, "a"), (1, "b"), (2, "c")])
        log.flush()
        span = next(log.views())
        try:
            it = iter(span.objects())
            assert list(it) == ["a", "b", "c"]
            span.close()
            assert next(it, "STOP") == "STOP"
        finally:
            span.close()
            log.close()


# =============================================================================
# Category 9: Weakrefs
# =============================================================================


class TestWeakrefs:
    """Only Timelog supports weak references."""

    def test_timelog_weakref_proxy_and_callbacks(self):
        """Timelog weakrefs, proxies, and callbacks keep CPython semantics."""
        from timelog import Timelog

        calls = []
        log = Timelog(maintenance="disabled")
        proxy = weakref.proxy(log)
        ref1 = weakref.ref(log, lambda ref: calls.append(("a", ref)))
        ref2 = weakref.ref(log, lambda ref: calls.append(("b", ref)))

        proxy.append(1, "x")
        assert ref1() is log
        assert ref2() is log

        del log
        gc.collect()
        gc.collect()

        assert ref1() is None
        assert ref2() is None
        assert len(calls) == 2
        assert sorted(label for label, _ in calls) == ["a", "b"]
        with pytest.raises(ReferenceError):
            proxy.closed

    def test_factory_types_reject_weakrefs(self):
        """Factory-only extension types do not expose weakref slots."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        objects_iter = None
        try:
            log.extend([(i, i) for i in range(8)])
            log.flush()

            row_iter = log.all()
            span_iter = log.views(0, 8)
            span = next(span_iter)
            objects_view = span.objects()
            objects_iter = iter(objects_view)

            for obj in (row_iter, span_iter, span, objects_view, objects_iter):
                with pytest.raises(TypeError):
                    weakref.ref(obj)
        finally:
            objects_view = locals().get("objects_view")
            span = locals().get("span")
            span_iter = locals().get("span_iter")
            row_iter = locals().get("row_iter")
            if span is not None:
                span.close()
            if span_iter is not None:
                span_iter.close()
            if row_iter is not None:
                row_iter.close()
            del objects_iter
            log.close()


# =============================================================================
# Category 10: Non-context-manager lifecycle
# =============================================================================


class TestNonContextManagerLifecycle:
    """The common `log = Timelog()` usage must auto-clean safely."""

    def test_scope_style_auto_close_releases_payload_objects(self):
        """Dropping a plain Timelog variable releases engine-owned objects."""
        from timelog import Timelog

        class Obj:
            pass

        payload_refs = []

        def run_scope():
            log = Timelog(maintenance="disabled")
            payloads = [Obj() for _ in range(4)]
            payload_refs.extend(weakref.ref(obj) for obj in payloads)

            for ts, obj in enumerate(payloads):
                log.append(ts, obj)
            del payloads

            log.flush()
            rows = list(log.all())
            assert [ts for ts, _ in rows] == [0, 1, 2, 3]
            assert all(ref() is not None for ref in payload_refs)
            del rows
            return weakref.ref(log)

        log_ref = run_scope()
        gc.collect()
        gc.collect()

        assert log_ref() is None
        assert all(ref() is None for ref in payload_refs)

    def test_default_background_auto_close_releases_payload_objects(self):
        """Default `log = Timelog()` usage releases objects without close()."""
        from timelog import Timelog

        class Obj:
            pass

        payload_refs = []

        def run_scope():
            log = Timelog(maintenance_wakeup_ms=1)
            payloads = [Obj() for _ in range(32)]
            payload_refs.extend(weakref.ref(obj) for obj in payloads)

            log.extend((ts, obj) for ts, obj in enumerate(payloads))
            del payloads

            log.flush()
            assert len(list(log.all())) == 32
            assert all(ref() is not None for ref in payload_refs)
            return weakref.ref(log)

        log_ref = run_scope()
        gc.collect()
        gc.collect()

        assert log_ref() is None
        assert all(ref() is None for ref in payload_refs)

    def test_iterator_survives_after_user_log_reference_is_dropped(self):
        """A row iterator keeps data valid without user-held Timelog refs."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(i, f"v{i}") for i in range(4)])
        log.flush()
        iterator = log.all()
        log_ref = weakref.ref(log)

        del log
        gc.collect()

        assert log_ref() is not None
        assert list(iterator) == [(0, "v0"), (1, "v1"), (2, "v2"), (3, "v3")]
        iterator.close()
        del iterator
        gc.collect()
        gc.collect()

        assert log_ref() is None

    def test_large_iterator_survives_plain_scope_with_background_maintenance(self):
        """A large iterator remains valid after `del log` in normal usage."""
        from timelog import Timelog

        n = 5000
        log = Timelog(
            maintenance="background",
            maintenance_wakeup_ms=1,
            memtable_max_bytes=65536,
            target_page_bytes=512,
        )
        log.extend((i, f"v{i}") for i in range(n))
        log.flush()
        iterator = log.range(0, n)
        log_ref = weakref.ref(log)

        del log
        gc.collect()

        assert log_ref() is not None
        assert list(iterator) == [(i, f"v{i}") for i in range(n)]
        iterator.close()
        del iterator
        gc.collect()
        gc.collect()

        assert log_ref() is None

    def test_pagespan_survives_after_user_log_reference_is_dropped(self):
        """PageSpan buffers and object views remain valid after `del log`."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.extend([(i, f"v{i}") for i in range(4)])
        log.flush()
        span_iter = log.views(0, 4)
        span = next(span_iter)
        objects_view = span.objects()
        log_ref = weakref.ref(log)

        del log
        gc.collect()

        assert log_ref() is not None
        mv = memoryview(span)
        try:
            assert mv.tolist() == [0, 1, 2, 3]
        finally:
            mv.release()
        assert list(objects_view) == ["v0", "v1", "v2", "v3"]

        del objects_view
        span.close()
        span_iter.close()
        del span, span_iter
        gc.collect()
        gc.collect()

        assert log_ref() is None

    def test_iterator_cycle_auto_close_releases_payload_objects(self):
        """A Timelog -> payload -> iterator -> Timelog cycle must collect."""
        from timelog import Timelog

        class Box:
            pass

        log = Timelog(maintenance="disabled")
        box = Box()
        log.append(1, box)
        log.flush()
        iterator = log.all()
        box.iterator = iterator

        log_ref = weakref.ref(log)
        box_ref = weakref.ref(box)
        del log, box, iterator
        gc.collect()
        gc.collect()

        assert log_ref() is None
        assert box_ref() is None
        assert not gc.garbage

    def test_large_background_iterator_cycle_auto_closes_safely(self):
        """A multi-page background Timelog cycle must collect with active pins."""
        from timelog import Timelog

        class Box:
            pass

        n = 5000
        log = Timelog(
            maintenance="background",
            maintenance_wakeup_ms=1,
            memtable_max_bytes=65536,
            target_page_bytes=512,
        )
        box = Box()
        log.extend([(0, box), *((i, f"v{i}") for i in range(1, n))])
        log.flush()
        iterator = log.range(0, n)
        box.iterator = iterator

        log_ref = weakref.ref(log)
        box_ref = weakref.ref(box)
        del log, box, iterator
        gc.collect()
        gc.collect()

        assert log_ref() is None
        assert box_ref() is None
        assert not gc.garbage

    def test_pagespan_cycle_auto_close_releases_payload_objects(self):
        """A Timelog -> payload -> PageSpan graph must collect."""
        from timelog import Timelog

        class Box:
            pass

        log = Timelog(maintenance="disabled")
        box = Box()
        log.append(1, box)
        log.flush()
        span_iter = log.views(0, 10)
        span = next(span_iter)
        objects_view = span.objects()
        box.refs = [span_iter, span, objects_view]

        log_ref = weakref.ref(log)
        box_ref = weakref.ref(box)
        del log, box, span_iter, span, objects_view
        gc.collect()
        gc.collect()

        assert log_ref() is None
        assert box_ref() is None
        assert not gc.garbage

    def test_f101_uninitialised_instance_reports_closed(self):
        """__new__ without __init__ has no engine and every method raises 'Timelog is closed'; 1.4.0's closed read
        False."""
        import timelog
        from timelog import _timelog

        assert _timelog.Timelog.__new__(_timelog.Timelog).closed is True
        log = timelog.Timelog.__new__(timelog.Timelog)
        assert log.closed is True and repr(log) == "<Timelog closed>"

    def test_f101_never_opened_facade_has_no_unit(self):
        """A never-opened object read time_unit 's', the zero enum (1.4.0 too; CP3-B-10); an opened log keeps its
        unit after close()."""
        import timelog

        assert timelog.Timelog.__new__(timelog.Timelog).time_unit is None
        opened = timelog.Timelog(time_unit="us", maintenance="disabled")
        opened.close()
        assert opened.time_unit == "us"

    def test_f101_never_opened_facade_reopen_raises_closed(self):
        """The first 1.5 drafts raised AttributeError on the unset _options slot (CP3-B-10)."""
        import timelog

        with pytest.raises(timelog.TimelogError, match="^Timelog is closed$"):
            timelog.Timelog.__new__(timelog.Timelog).reopen()


# =============================================================================
# Category 11: Error Messages
# =============================================================================


class TestErrorMessages:
    """Test that error messages provide good guidance."""

    def test_bool_error_clear(self):
        """Bool rejection error is clear about the issue."""
        from timelog._api import _coerce_ts

        with pytest.raises(TypeError) as exc_info:
            _coerce_ts(True)
        assert "bool" in str(exc_info.value).lower()

    def test_f125_constructor_errors_name_timelog(self):
        """1.4.0: "this function got an unexpected keyword argument 'foo'", and the raw type took positionals."""
        from timelog import Timelog
        from timelog._timelog import Timelog as RawTimelog

        with pytest.raises(TypeError, match=r"^Timelog\(\) got an unexpected keyword argument 'foo'$"
                                            r"|^'foo' is an invalid keyword argument for Timelog\(\)$"):  # 3.12
            Timelog(foo=1)
        with pytest.raises(TypeError, match=r"^Timelog\(\) takes no positional arguments$"):
            RawTimelog("ms")


# =============================================================================
# Category 12: Finalization (Auto-close)
# =============================================================================


class TestFinalization:
    """Validate best-effort cleanup on GC when close() is not called."""

    def test_gc_finalizes_timelog(self):
        """Dropping Timelog should release engine-owned object refs."""
        from timelog import Timelog

        class Obj:
            pass

        obj = Obj()
        ref = weakref.ref(obj)

        log = Timelog()
        log.append(1, obj)

        # Timelog should own a strong reference after append
        del obj
        assert ref() is not None

        # Drop the timelog and force GC
        log = None
        gc.collect()
        gc.collect()

        assert ref() is None

    def test_gc_cycle_with_live_iterator_releases_safely(self):
        """A cycle through a live row iterator must not close the engine first."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        holder = []
        log.append(1, holder)
        log.flush()
        iterator = log.all()
        holder.append(iterator)
        ref = weakref.ref(log)

        del log, holder, iterator
        gc.collect()
        gc.collect()

        assert ref() is None
        assert not gc.garbage

    def test_f006_cycle_through_live_iterator_frees_the_log(self):
        """The weakref test above passes even when the log leaks: count objects."""
        from timelog import Timelog

        class Log(Timelog):
            pass

        class Box:
            pass

        log = Log(maintenance="disabled")
        box = Box()
        log.append(1, box)
        box.iterator = log.all()            # payload -> pinned reader -> log

        del log, box
        gc.collect()
        gc.collect()

        assert not [o for o in gc.get_objects() if type(o) is Log]

    def test_f093_log_resurrected_by_its_finalizer_stays_gc_tracked(self):
        """A payload __del__ run by the finalizer's close() resurrects the log."""
        from timelog._timelog import Timelog as RawTimelog

        saved = []
        log = RawTimelog(maintenance="disabled")
        log_ref = weakref.ref(log)

        class Payload:
            def __del__(self):
                obj = log_ref()
                if obj is not None:
                    saved.append(obj)

        log.append(1, Payload())
        del log
        assert saved, "the finalizer did not resurrect the log"
        assert gc.is_tracked(saved[0])
        saved.clear()
        gc.collect()

    def test_f006_reopen_refuses_while_old_readers_live(self):
        """A log its finalizer closed with a reader open refuses reopen() until the reader is gone."""
        from timelog import Timelog, TimelogError

        keep = []

        class Box:
            def __del__(self):
                keep.append(self)            # resurrects the box, its reader and the log

        log = Timelog(maintenance="disabled")
        box = Box()
        log.append(1, box)
        p = object()
        log.append(2, p)
        box.it, box.log = iter(log[0:10]), log
        del log, box
        gc.collect()
        assert keep, "the finalizer did not run"
        log, it = keep[0].log, keep[0].it
        keep.clear()

        with pytest.raises(TimelogError, match="Cannot reopen: 1 reader"):
            log.reopen()
        assert [ts for ts, _ in it] == [1, 2]  # the old reader still works
        del it
        gc.collect()
        held = sys.getrefcount(p)            # the closed log still holds p...
        log.close()                          # ...until close() releases what it kept
        assert sys.getrefcount(p) == held - 1
        log.reopen()
        log.append(2, "x")
        assert list(log) == [(2, "x")]
        log.close()

    def test_gc_cycle_with_live_pagespan_releases_safely(self):
        """A cycle through PageSpan/objects() must preserve snapshot lifetime."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        holder = []
        log.append(1, holder)
        log.flush()
        span_iter = log.views(0, 10)
        span = next(span_iter)
        objects_view = span.objects()
        holder.extend([span_iter, span, objects_view])
        ref = weakref.ref(log)

        del log, holder, span_iter, span, objects_view
        gc.collect()
        gc.collect()

        assert ref() is None
        assert not gc.garbage


# =============================================================================
# Category 13: reopen() / configure() keep the configuration (F-121, F-127)
# =============================================================================


def _window_after(log):
    """20,000 records one tick apart, flushed and compacted: the window (F-213)."""
    for t in range(20_000):
        log.append(t, None)
    log.flush()
    log.compact()
    while log.maint_step():
        pass
    return log.stats()["adaptive"]["window"]


class TestReopenConfig:
    """reopen() and configure() reopen with the previous options, updated by the ones passed."""

    def test_f121_reopen_and_configure_keep_the_options_not_passed(self):
        """1.4.0 reset every option but min_ts and mostly_ordered_default: ms, a worker, raise."""
        from timelog import Timelog

        want = {"time_unit": "ns", "maintenance": "disabled", "busy_policy": "silent", "min_ts": 100,
                "mostly_ordered_default": False}
        log = Timelog(time_unit="ns", maintenance="disabled", busy_policy="silent", min_ts=100,
                      mostly_ordered_default=False)
        log.close()
        log.configure(memtable_max_bytes=64 << 20)
        assert log.stats()["config"] == want
        log.close()
        log.reopen(time_unit="ms")
        assert log.stats()["config"] == {**want, "time_unit": "ms"}
        log.close()
        with pytest.raises(ValueError):
            log.reopen(memtable_max_bytes=-1)       # a failed reopen keeps the options
        log.reopen(min_ts=None)
        assert log.stats()["config"] == {**want, "time_unit": "ms", "min_ts": None}
        log.close()

    def test_f121_configure_keeps_the_memtable_size(self):
        """20,000 appends seal a 64 KiB memtable; 1.4.0's configure() reset it to the default and none sealed."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled", busy_policy="silent", memtable_max_bytes=64 << 10)
        log.close()
        log.configure(time_unit="us")
        for t in range(20_000):
            log.append(t, t)
        assert log.stats()["operational"]["seals_total"] > 0
        log.close()

    def test_f121_reopen_replaces_a_group_dict_whole(self):
        """adaptive and compaction: kept as they were at open when not passed, replaced as a whole when passed."""
        from timelog import Timelog

        adaptive = {"target_records": 1000}
        log = Timelog(maintenance="disabled", adaptive=adaptive)
        adaptive["target_records"] = 0                 # the caller reuses its dict
        log.close()
        log.reopen(time_unit="us")
        assert _window_after(log) == 1000              # the stored target_records, not the caller's later 0
        log.close()
        with pytest.warns(DeprecationWarning):
            log.reopen(adaptive={"alpha": 0.5})        # replaced whole: no target_records, the default 65,536
        assert _window_after(log) == 65_536
        log.close()

    def test_f121_a_flat_key_changes_one_key_of_the_stored_group(self):
        """reopen(adaptive_alpha=...) keeps the rest of the stored adaptive dict; the first 1.5 drafts replaced the
        group with {'alpha': ...}, which turned adaptive sizing off (CP3-A-6, CP3-B-6)."""
        from timelog import Timelog

        with pytest.warns(DeprecationWarning):
            log = Timelog(maintenance="disabled", adaptive={"target_records": 100, "alpha": 0.5})
        log.close()
        with pytest.warns(DeprecationWarning):
            log.reopen(adaptive_alpha=0.3)
        assert _window_after(log) == 100, "the default window: target_records was lost"
        log.close()
        with pytest.warns(DeprecationWarning), pytest.raises(ValueError, match="Cannot specify both"):
            log.reopen(adaptive={"alpha": 0.1}, adaptive_alpha=0.3)   # both ways in one call is still an error

    def test_f300_a_reopen_that_raises_leaves_the_log_closed_with_its_options(self):
        """F-300: the facade copied the group dicts after the native open, so a reopen() that raised there left the
        log open on the new engine with the saved options of the old one: the next reopen() refused, and after a
        close() it brought the old options back. Each call the open makes into a group dict fails in turn here (a
        dict subclass's __iter__, keys and __getitem__), through reopen(), configure() and __init__, and so does the
        native open: the log is closed after each, and a reopen() with no argument opens it with the options it
        had."""
        from timelog import Timelog

        class Group(dict):
            calls = fail_at = 0

            def _tick(self):
                Group.calls += 1
                if Group.calls == Group.fail_at:
                    raise RuntimeError("the options dict fails")

            def __iter__(self):
                self._tick()
                return super().__iter__()

            def keys(self):
                self._tick()
                return super().keys()

            def __getitem__(self, key):
                self._tick()
                return super().__getitem__(key)

        log = Timelog(maintenance="disabled", adaptive={"target_records": 500})
        log.close()
        log.reopen(adaptive=Group(target_records=1000))   # no failure: counts the calls
        total = Group.calls
        log.close()
        log.reopen(adaptive={"target_records": 500})
        log.close()
        assert total >= 2, "trigger not reached: the open made no call into the group dict"
        fails = [("reopen", k) for k in range(1, total + 1)] + [("configure", total), ("reopen", "the native open")]
        for method, k in fails:
            bad = k == "the native open"
            Group.calls, Group.fail_at = 0, 0 if bad else k
            with pytest.raises(TypeError if bad else RuntimeError):
                getattr(log, method)(adaptive=Group(target_records="x" if bad else 1000))
            Group.fail_at = 0
            assert log.closed, f"{method}, call {k}: the log is open"
            log.reopen()
            assert _window_after(log) == 500, f"{method}, call {k}: not the options before the call"
            log.close()
        fresh = Timelog.__new__(Timelog)
        Group.calls, Group.fail_at = 0, total
        with pytest.raises(RuntimeError):
            fresh.__init__(maintenance="disabled", adaptive=Group(target_records=1000))
        Group.fail_at = 0
        assert fresh.closed, "__init__: the log is open"
        fresh.__init__(maintenance="disabled")
        fresh.close()

    def test_f300_a_refused_min_ts_leaves_the_log_closed_with_its_floor(self):
        """F-300: the facade converts min_ts itself, before the native open, so a reopen() or configure() whose
        min_ts it refuses opens nothing and saves nothing: the log stays closed with the floor it had, and a reopen()
        with no argument opens it with that floor. A good min_ts with an option the native open refuses keeps the
        floor and the skip counter too: an edit that stored either before that open passed every other test."""
        import warnings

        from timelog import Timelog

        log = Timelog(maintenance="disabled", min_ts=5)
        log.close()
        for method, bad in (("reopen", "x"), ("configure", 1.5), ("reopen", 2**63)):
            with pytest.raises((TypeError, OverflowError)):
                getattr(log, method)(min_ts=bad)
            assert log.closed, f"{method}(min_ts={bad!r}): the log is open"
            assert log._options["min_ts"] == 5, f"{method}(min_ts={bad!r}): the saved floor changed"
            log.reopen()
            assert log.min_ts_floor == 5
            log.close()
        log.reopen()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            log.extend([(6, "a"), ("bad", "b")], insert_on_error=True)
        log.close()
        with pytest.raises(ValueError):   # min_ts is good; the native open refuses window_size
            log.reopen(min_ts=10, window_size=-5)
        assert log.closed and (log.min_ts_floor, log._options["min_ts"]) == (5, 5), "the refused reopen() set its floor"
        with pytest.warns(DeprecationWarning):   # the closed log still reads it, docs/python-api.md
            assert log.extend_skipped == 1, "the refused reopen() reset the skip counter"

    def test_f300_a_reopen_that_raises_leaves_another_call_s_log_open(self):
        """F-300: a reopen() whose native open raised opened nothing and closes nothing. Another thread's reopen() can
        open the log between this call's last look at it and its native open, which then raises "already
        initialized", or after that open refused this call's option. Round 2's first try closed any log that read
        open when the call raised: the other reopen() and its append had returned, and the row was gone, on 3.14t
        in 61 and 309 of two runs of 2,000 unforced races. A class between the facade and the native type runs
        the other thread at each of the two points and joins it."""
        import threading

        from timelog import Timelog, _timelog

        class Between(_timelog.Timelog):
            __slots__ = ()
            other = None   # (when, what the other thread does): before this call's native open, or after it raised

            def __init__(self, **kwargs):
                when, run = Between.other or (None, None)
                Between.other = None   # the other thread's own reopen() passes straight through

                def other():
                    t = threading.Thread(target=run)
                    t.start()
                    t.join(60)
                    assert not t.is_alive()

                if when == "before":
                    other()
                try:
                    super().__init__(**kwargs)
                except BaseException:
                    if when == "after":
                        other()
                    raise

        class Log(Timelog, Between):
            __slots__ = ()

        for when, kwargs, error in (("before", {}, TypeError), ("after", {"window_size": -5}, ValueError)):
            log = Log(maintenance="disabled")
            log.close()
            Between.other = (when, lambda log=log: (log.reopen(), log.append(42, "the other call's row")))
            with pytest.raises(error):
                log.reopen(**kwargs)
            assert not log.closed, f"{when}: the reopen() that raised closed the log another thread opened"
            assert log.at(42) == ["the other call's row"]
            log.close()

    def test_f300_an_exception_after_the_open_closes_no_log(self):
        """F-300: only stores follow the native open, and an exception among them, such as a signal handler's at
        the floor's call, leaves the log open: the call cannot tell its own engine from one that another call's
        close() and reopen() put there meanwhile. Round 2's first try closed the log there, and with it that other
        call's log and the row it had appended. A property that closes, reopens, appends and raises at the first
        store after the open stands in for both. __init__ on an open log raises and leaves it open."""
        from timelog import Timelog

        class Signal(BaseException):   # not KeyboardInterrupt, which would stop pytest itself if it escaped
            pass

        class Sub(Timelog):
            fail = False

            @property
            def _extend_skipped(self):
                return 0

            @_extend_skipped.setter
            def _extend_skipped(self, value):
                if Sub.fail:
                    Sub.fail = False
                    self.close()
                    self.reopen()
                    self.append(42, "the other call's row")
                    raise Signal("after the native open")

        log = Sub(maintenance="disabled", window_size=7000)
        with pytest.raises(TypeError, match="already initialized"):
            log.__init__(maintenance="disabled")
        assert not log.closed, "__init__ on an open log closed it"
        log.close()
        Sub.fail = True
        with pytest.raises(Signal):
            log.reopen(window_size=5000)
        assert not log.closed, "the reopen() that raised closed the log another call opened after its open"
        assert log.at(42) == ["the other call's row"]
        log.close()

    def test_f302_reopen_reads_no_option_it_was_not_passed(self):
        """F-302: the log saved each option as it was passed, so a reopen() that did not pass it converted it again:
        an object with __index__ or __float__ was asked a second time, and the log reopened with another value or
        failed on an option the call never named. The log saves what the open read. Here every provider is read once
        by the open, then answers -5, which the open refuses: reopen() and configure() ask none again and open with
        the values read; one passed again is read again. An int, float or str subclass with a conversion of its own
        is saved as what the open read too. The open's own refusals keep their words."""
        from timelog import Timelog

        class Provider:
            calls = 0

            def __init__(self, value):
                self.value = value

            def __index__(self):
                Provider.calls += 1
                return self.value

            def __float__(self):
                Provider.calls += 1
                return float(self.value)

        class IntWithFloat(int):
            def __float__(self):
                Provider.calls += 1
                return 0.25

        class FloatWithIndex(float):
            def __index__(self):
                Provider.calls += 1
                return 8

        class StrWithIndex(str):
            def __index__(self):
                Provider.calls += 1
                return 64 << 20

        providers = [Provider(v) for v in (1, 100, 1, 4)]
        debt, target, alpha, inputs = providers
        with pytest.warns(DeprecationWarning):   # adaptive alpha does nothing since 1.5 (F-213)
            log = Timelog(maintenance="disabled", time_unit=StrWithIndex("us"), memtable_max_bytes=StrWithIndex("x"),
                          max_delta_segments=FloatWithIndex(1.5), delete_debt_threshold=debt,
                          adaptive={"target_records": target, "alpha": alpha},
                          compaction={"max_inputs": inputs, "target_bytes": IntWithFloat(0)})
        assert Provider.calls == 6, "trigger not reached: the open reads each of the six once"
        for p in providers:
            p.value = -5                          # what each says now: the open refuses it
        log.close()
        log.reopen()
        assert (Provider.calls, log.time_unit) == (6, "us")
        assert _window_after(log) == 100          # target_records as the open read it
        log.close()
        log.configure(busy_policy="silent")
        assert Provider.calls == 6
        log.close()
        with pytest.raises(ValueError, match="delete_debt_threshold"):
            log.reopen(delete_debt_threshold=debt)   # passed again: read again, and refused by what it says now
        assert Provider.calls == 7
        log.reopen()                                 # the refused call saved nothing
        log.close()
        for kwargs, words in (({"time_unit": debt}, "time_unit: argument must be str, not Provider"),
                              ({"delete_debt_threshold": b"0.5"}, "delete_debt_threshold: must be real number, not bytes"),
                              ({"window_size": 1.5}, "window_size: 'float' object cannot be interpreted")):
            with pytest.raises(TypeError, match=words):
                log.reopen(**kwargs)

    def test_f302_a_float_option_saves_the_float_the_open_read(self):
        """F-302: _ReadOnce.__float__ reads a float subclass by its value, anything else by float(), as the native
        open reads them, and saves a float. Two edits of that line passed every test of the merge check: one read
        an int subclass with float.__float__, which refuses it, where BASE and the tip open; one kept the float
        subclass itself, which CPython warns about at each open (numpy's float64 is one) and the log then saved."""
        import enum
        import warnings

        from timelog import Timelog

        class Level(enum.IntEnum):
            ZERO = 0

        class Says(int):   # the native open reads an int subclass by its __float__
            def __float__(self):
                return 0.25

        class Sub(float):
            pass

        for value, want in ((Level.ZERO, 0.0), (Says(0), 0.25), (Sub(0.5), 0.5)):
            with warnings.catch_warnings():
                warnings.simplefilter("error")
                log = Timelog(maintenance="disabled", delete_debt_threshold=value)
            saved = log._options["delete_debt_threshold"]
            assert type(saved) is float and saved == want, (value, saved)
            log.close()

    def test_f302_a_float_subclass_is_read_by_its_value(self):
        """F-302: the native open reads a float subclass by its value, as PyFloat_AsDouble does, and never calls its
        __float__. The facade's one-time reader called float(), which does: a value the open refuses opened when its
        __float__ said a good one, NaN among them, and a good one was refused. At the top level and in adaptive alike;
        the binding's own type is the control. An object whose __class__ says float is no float subclass: the open
        reads it by its __float__, and so must the facade, where isinstance() would believe it."""
        import warnings

        from timelog import Timelog, _timelog

        class Says(float):
            calls = 0

            def __float__(self):
                Says.calls += 1
                return self.said

        def says(value, said):
            x = Says(value)
            x.said = said
            return x

        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)   # adaptive alpha does nothing since 1.5 (F-213)
            for kwargs in ({"delete_debt_threshold": says(5.0, 0.5)},
                           {"delete_debt_threshold": says(float("nan"), 0.5)}, {"adaptive": {"alpha": says(5.0, 0.5)}}):
                for make in (_timelog.Timelog, Timelog):
                    with pytest.raises(ValueError, match="must be"):
                        make(maintenance="disabled", **kwargs)
            log = Timelog(maintenance="disabled", delete_debt_threshold=says(0.5, 5.0),
                          adaptive={"alpha": says(0.25, 7.0)})
        assert Says.calls == 0
        assert (log._options["delete_debt_threshold"], log._options["adaptive"]["alpha"]) == (0.5, 0.25)
        log.close()
        log.reopen()
        assert Says.calls == 0
        log.close()

        class ClaimsFloat:
            @property
            def __class__(self):
                return float

            def __float__(self):
                return 0.5

        _timelog.Timelog(maintenance="disabled", delete_debt_threshold=ClaimsFloat()).close()   # the open takes it
        log = Timelog(maintenance="disabled", delete_debt_threshold=ClaimsFloat())
        assert log._options["delete_debt_threshold"] == 0.5
        log.close()

    def test_f300_a_reopen_that_min_ts_runs_keeps_the_log_it_opened(self):
        """F-300, docs/python-api.md: the facade converts min_ts before the native open, so a reopen() that its
        __index__ calls opens the log, and the outer call raises TypeError("Timelog already initialized"). The
        outer call opened nothing and closes nothing: the inner call's log stays open with its row and options.
        Two edits passed every test of the merge check and closed that log: the closed state read before min_ts
        runs, and min_ts converted after the native open. Two more, the floor or the mostly_ordered_default set
        before the native open, put the outer call's value on that log."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.close()

        class Floor:
            def __index__(self):
                log.reopen(window_size=5000)
                log.append(42, "the inner call's row")
                return 5

        with pytest.raises(TypeError, match="already initialized"):
            log.reopen(min_ts=Floor(), mostly_ordered_default=False)
        assert not log.closed, "the outer reopen() closed the log its min_ts reopened"
        assert log.at(42) == ["the inner call's row"]
        assert log._options["window_size"] == 5000
        assert log.min_ts_floor is None, "the outer reopen() set its floor on the log its min_ts reopened"
        assert log.stats()["config"]["mostly_ordered_default"] is True, "the outer reopen() set its default there"
        log.close()

    def test_f127_min_ts_plants_no_tombstone(self):
        """The engine is empty at open: 1.4.0's delete_before(min_ts) there only left a [TL_TS_MIN, min_ts) tombstone."""
        from timelog import Timelog

        log = Timelog(min_ts=100, maintenance="disabled")
        for _ in range(2):                             # open, then reopen
            assert log.stats()["storage"]["tombstone_count"] == 0
            assert log.min_ts() is None and "[" not in repr(log)
            log.append(150, "y")
            log.flush()
            assert log.stats()["storage"]["tombstone_count"] == 0
            assert log.min_ts() == 150 and repr(log).endswith(" [150..150]>")
            log.close()
            log.reopen()
        log.close()


# =============================================================================
# Category 14: pickling, copying and truthiness (F-133, F-020)
# =============================================================================


class TestProtocols:
    """A log and its readers refuse pickling and copying at dump time; bool(log) means open and non-empty."""

    @pytest.mark.parametrize("name", ["Timelog", "TimelogIter", "PageSpanIter", "PageSpan", "PageSpanObjectsView"])
    def test_f133_pickle_and_copy_refuse_at_dump_time(self, name):
        """Every protocol, copy.copy and copy.deepcopy raise one TypeError naming the type. 1.4.0: the readers'
        protocols 0-1 wrote a payload that failed only at pickle.loads, possibly in another process, and the log's
        said "argument 1 must be str"."""
        import copy
        import pickle
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        log.append(0, "a")
        log.flush()
        it, spans = log.all(), log.views()
        span = next(spans)
        obj = {type(o).__name__: o for o in (log, it, spans, span, span.objects())}[name]
        for protocol in range(pickle.HIGHEST_PROTOCOL + 1):
            with pytest.raises(TypeError, match=rf"^cannot pickle '{name}' object$"):
                pickle.dumps(obj, protocol)
        for clone in (copy.copy, copy.deepcopy):
            with pytest.raises(TypeError, match=rf"^cannot pickle '{name}' object$"):
                clone(obj)
        for reader in (it, spans, span):
            reader.close()
        log.close()

    def test_f020_bool_is_open_and_non_empty(self):
        """1.4.0: bool() of a closed log raised TimelogError, so `if log: log.close()` raised after a close."""
        from timelog import Timelog

        log = Timelog(maintenance="disabled")
        assert not log                          # empty: container truthiness, as for list and dict
        log.append(0, "a")
        assert log
        log.close()
        assert not log
        if log:
            log.close()

    def test_f049_contains_reads_one_record_and_never_counts(self):
        """F-049: `ts in log` asks whether point(ts) yields a record. 1.4.0 asked len(point(ts)), which counts
        every match in every source. Counted: the len() calls on the point iterator, through a subclass whose
        point() returns a counting wrapper."""
        from timelog import Timelog

        wrappers = []

        class Counted:
            def __init__(self, it):
                self.it, self.lens = it, 0
                wrappers.append(self)

            def __len__(self):
                self.lens += 1
                return len(self.it)

            def __iter__(self):
                return self

            def __next__(self):
                return next(self.it)

            def close(self):
                self.it.close()

        class Spy(Timelog):
            def point(self, ts):
                return Counted(super().point(ts))

        with Spy(maintenance="disabled") as log:
            log.extend([(5, None)] * 1000)
            assert 5 in log
            assert 6 not in log
        assert len(wrappers) == 2, "trigger not reached: `in` did not call point()"
        assert [w.lens for w in wrappers] == [0, 0], "`in` asked the point iterator's len()"

    def test_f049_contains_in_every_layer(self):
        """F-049: `ts in log` is True for 1 and 1,000 records at ts (a None payload included) and False for none and
        for a deleted ts, with the records in L1, in L0 and in the memtable, and the deletes pending above them."""
        from timelog import Timelog

        bases = (0, 10_000, 20_000)                 # L1, L0, memtable
        # a fixed window: CP6d sizes a default one from the data, and the L1 records would fill three windows
        with Timelog(maintenance="disabled", busy_policy="flush", window_size=3_600_000) as log:
            for base in bases:
                log.append(base + 1, None)
                log.extend([(base + 2, k) for k in range(1000)])
                log.append(base + 3, "deleted")
                if base != bases[2]:
                    log.flush()
                if base == bases[0]:
                    log.compact()
                    while log.maint_step():
                        pass
            for base in bases:
                del log[base + 3]
            s = log.stats()["storage"]
            assert s["segments_l1"] == 1 and s["segments_l0"] == 1, f"trigger not reached: {s}"
            for base in bases:
                assert [base + k in log for k in (1, 2, 3, 4)] == [True, True, False, False], base

    def test_f133_views_is_the_facade_name_only(self):
        """1.4.0: _timelog.Timelog.views was a second name of page_spans, and a views() error named page_spans."""
        from timelog import Timelog
        from timelog._timelog import Timelog as RawTimelog

        assert not hasattr(RawTimelog, "views")
        with Timelog() as log:
            with pytest.raises(ValueError, match=r"^kind must be 'segment', got 'other'$"):
                log.views(kind="other")
            with pytest.raises(TypeError, match=r"^views\(\) kind must be str, not int$"):   # was page_spans()'s
                log.views(kind=1)
