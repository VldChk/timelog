"""The documentation runs: the examples do what they say, and python-api.md names the public surface (F-053, F-131)."""

from array import array
from pathlib import Path
import contextlib
import inspect
import io
import re
import time

import pytest

import timelog
from timelog import PageSpan, PageSpanIter, PageSpanObjectsView, Timelog, TimelogIter, TimelogOptions

ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"
needs_docs = pytest.mark.skipif(not DOCS.is_dir(), reason="an sdist holds no docs/ (F-081): no text to check")


def run_examples(path: Path) -> dict:
    """Exec the file's ```python blocks in order in one namespace, as a reader pastes them. Each print states its output:
    `print(x)  # y` must print the line y, in order. A wrong comment on a line that prints nothing stays prose."""
    namespace: dict = {}
    text = path.read_text(encoding="utf-8")
    assert set(re.findall(r"^ *```(.*)$", text, re.M)) <= {"", "python", "bash", "text"}, "a block no test would run"
    blocks = re.findall(r"^```python\n(.*?)^```", text, re.M | re.S)
    assert blocks, f"trigger not reached: no python block in {path}"
    for n, block in enumerate(blocks, 1):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            exec(compile(block, f"{path.name}, block {n}", "exec"), namespace)
        lines = iter(out.getvalue().splitlines())
        for call in re.findall(r"^\s*print\(.*$", block, re.M):
            stated = re.search(r"\)\s+# (.+)$", call)
            assert stated, f"{path.name}, block {n}: {call} states no output"
            assert stated[1] in lines, f"{path.name}, block {n}: {call}, in order, not in {out.getvalue()!r}"
    return namespace


def code_words(path: Path) -> set[str]:
    """The words in the file's `code spans`. A span ends with its line, so a fence or a stray backtick inverts nothing."""
    return set(re.findall(r"\w+", " ".join(re.findall(r"`([^`\n]+)`", path.read_text(encoding="utf-8")))))


def test_f053_readme_examples_run():
    run_examples(ROOT / "README.md")


@needs_docs
def test_f053_getting_started_examples_run():
    namespace = run_examples(DOCS / "getting-started.md")
    assert namespace.get("first") == 0, "trigger not reached: the views() example met no span"
    assert namespace["rows"] and namespace["at_t"], "the read examples read nothing"


@needs_docs
def test_f290_the_retry_recipe_counts_the_window_before_the_call():
    """F-290 (dur-m-3): the recipe for an error that does not prove nothing was stored resumes after the rows the call
    stored, the window's count now minus its count before the call, not after the count now. F-293 (dur-r-3): both
    counts and both extend() calls sit in its `with lock:` block, so no other writer's row lands between the counts."""
    path = DOCS / "errors-and-retry-semantics.md"
    assert run_examples(path)["stored"] == 1024, "trigger not reached"
    lines = next(b for b in re.findall(r"^```python\n(.*?)^```", path.read_text(encoding="utf-8"), re.M | re.S)
                 if "with lock:" in b).splitlines()
    at = next(n for n, line in enumerate(lines) if line.strip() == "with lock:")
    depth = len(lines[at]) - len(lines[at].lstrip())
    body = []
    for line in lines[at + 1:]:
        if line.strip() and len(line) - len(line.lstrip()) <= depth:
            break
        body.append(line)
    for step in ("before = len(log[", "log.extend(source())", "stored = len(log[", "log.extend(rows[stored:])"):
        assert step in "\n".join(body), f"the recipe's {step} runs outside its lock"


@needs_docs
def test_rel150_the_upgrade_steps_run():  # 2.0 removes what this block shows: that release deletes the block's old steps
    """The 1.5.0 entry's upgrade block does what its lines say; 1.4.0 fails its first print."""
    assert "hourly" in run_examples(DOCS / "release-notes.md"), "trigger not reached: the block stopped early"


def test_f131_a_fence_does_not_invert_the_spans_after_it(tmp_path):
    page = tmp_path / "page.md"
    page.write_text("- item:\n\n   ```python\n   in_a_block = 1\n   ```\n\na ` stray\n\nprose `span` prose\n", encoding="utf-8")
    assert code_words(page) == {"span"}


@needs_docs
def test_f131_python_api_doc_mentions_public_surface():
    names = set(timelog.__all__)
    for cls in (Timelog, TimelogIter, PageSpan, PageSpanIter, PageSpanObjectsView):
        names |= {n for n in dir(cls) if not n.startswith("_")}
    with Timelog(maintenance="disabled") as log:
        names |= {key for group, keys in log.stats().items() for key in (group, *keys)}
    assert len(names) > 90, "trigger not reached: the public surface came back small"
    assert sorted(names - code_words(DOCS / "python-api.md")) == []


@needs_docs
def test_f131_configuration_doc_mentions_constructor_options():
    # The flat adaptive_<key> keywords are deprecated and documented under that one spelling.
    options = {k for k in TimelogOptions.__annotations__ if not k.startswith("adaptive_")}
    assert "drain_batch_limit" in options and "maintenance_wakeup_ms" in options, "trigger not reached"
    assert sorted(options - code_words(DOCS / "configuration.md")) == []


@needs_docs
def test_f131_documented_signatures_are_the_real_ones():
    """A bullet that gives defaults is the signature. append and extend list overloads: test_f131_documented_call_forms calls them."""
    seen = set()
    for name, args in re.findall(r"^- `(\w+)\(([^`]*=[^`]*)\)`", (DOCS / "python-api.md").read_text(encoding="utf-8"), re.M):
        if name in ("append", "extend"):
            continue
        real, star = [], False
        for p in list(inspect.signature(getattr(Timelog, name)).parameters.values())[1:]:
            if p.kind is p.KEYWORD_ONLY and not star:
                real.append("*")
                star = True
            real.append(p.name if p.default is p.empty else f"{p.name}={p.default!r}")
        assert args.replace('"', "'") == ", ".join(real), name
        seen.add(name)
    assert seen == {"bulk_append", "to_dict", "to_numpy", "views", "page_spans"}, "trigger not reached"


def test_f131_documented_call_forms():
    """What docs/python-api.md says of the signatures, the skip rule, the iterator and the span."""
    log = Timelog(maintenance="disabled", time_unit="ms")
    stamps, objects = array("q", [0, 1, 2]), ["a", "b", "c"]
    log.bulk_append(stamps, objects, mostly_ordered=True)
    with pytest.raises(TypeError):
        log.bulk_append(stamps, objects, True)
    log.extend([3, 4], ["d", "e"])
    log.flush()

    assert [(s.start_ts, s.end_ts) for s in log.views(0, 3, kind="segment")] == [(0, 2)]
    with pytest.raises(TypeError):
        log.views(0, 3, "segment")
    with pytest.raises(ValueError):
        log.views(0)
    assert [s.start_ts for s in log.page_spans(3, None)] == [3]
    assert (log.closed, log.time_unit, log.busy_policy) == (False, "ms", "raise")

    it = log.range(0, 5)
    assert it.next_batch(2) == [(0, "a"), (1, "b")] and it.next_batch(0) == [] and not it.closed
    with pytest.raises(ValueError):
        it.next_batch(-1)
    assert [(s.start_ts, s.end_ts) for s in it.view()] == [(0, 4)]
    assert it.next_batch(9) == [(2, "c"), (3, "d"), (4, "e")] and it.next_batch(1) == [] and it.closed
    with pytest.raises(ValueError):
        it.view()
    with log.range(0, 5) as it:
        assert next(it) == (0, "a")
    assert it.closed

    with log.views() as spans:
        span = next(spans)
    assert spans.closed
    assert (span.start_ts, span.end_ts, span.last_ts, len(span)) == (0, 4, 4, 5)
    assert span.copy_timestamps() == [0, 1, 2, 3, 4]
    view = span.objects()
    assert (len(view), view[0], view[-1], view.copy(), list(view)) == (5, "a", "e", list("abcde"), list("abcde"))
    with span.timestamps as stamps_view:
        assert (stamps_view.format, stamps_view.readonly, stamps_view[4]) == ("q", True, 4)
        with pytest.raises(BufferError):
            span.close()
    span.close()
    assert span.closed
    span.close()
    with next(log.views()) as span:
        assert not span.closed
    assert span.closed
    log.close()

    with pytest.warns(DeprecationWarning), pytest.warns(RuntimeWarning):
        log = Timelog(maintenance="disabled")
        log.extend([(2**70, "big"), (1, "kept"), (True, "bool"), ("x", "str"), (None, "none"), (1.5, "float"),
                    (timelog.TL_TS_MAX, "top")], insert_on_error=True)
    assert list(log) == [(1, "kept")]
    assert log.stats()["operational"]["extend_skipped"] == 6
    log.close()


def test_f131_auto_timestamp_clock():
    """Auto timestamps: the Unix-epoch UTC wall clock in time_unit; an earlier stamp is out-of-order input."""
    with Timelog(maintenance="disabled", time_unit="ms") as log:
        log.append("now")
        stamp = log.min_ts()
        assert abs(stamp - time.time_ns() // 10**6) < 60_000   # the epoch and the unit, not a timing bound
        log.append(stamp - 1000, "stepped back")
        assert log.stats()["memtable"]["ooo_records"] == 1
        assert [obj for _, obj in log] == ["stepped back", "now"]
