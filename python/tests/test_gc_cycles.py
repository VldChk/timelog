"""What a dropped or failed log gives back: its engine, its worker thread and its payloads.

Each case runs in a child interpreter with a timeout, so a hang fails instead of stalling the suite. Leaks are
counted, never timed: live objects in gc.get_objects() and OS threads in /proc/self/task (a background log owns one
worker thread). A dead weakref proves nothing here: the collector clears weakrefs before it runs finalizers (F-006).
"""
from __future__ import annotations

import json
import subprocess
import sys
import textwrap

import pytest

_CENSUS = textwrap.dedent("""
    import gc, json, os, sys, threading, time
    # F-066: a thread that raises ends the child with rc 70, so its test fails (conftest's THREADS_FAIL)
    threading.excepthook = lambda a: (sys.__excepthook__(a.exc_type, a.exc_value, a.exc_traceback), sys.stderr.flush(),
                                      os._exit(70))
    from timelog import Timelog, TimelogError

    def threads(want=None):  # OS threads, None without /proc; a joined thread stays listed a moment: wait for `want`
        if not os.path.isdir("/proc/self/task"):
            return None
        for _ in range(100):
            n = len(os.listdir("/proc/self/task"))
            if want is None or n == want:
                break
            time.sleep(0.05)
        return n

    def base_threads():  # count once a first thread has come and gone (a TSan runtime adds a helper with it)
        t = threading.Thread(target=int)
        t.start()
        t.join()
        for _ in range(100):
            if not os.path.exists(f"/proc/self/task/{t.native_id}"):
                break
            time.sleep(0.05)
        return threads()

    def extra(n, base):
        return None if base is None else n - base
""")


def _child(script: str, *args: str) -> dict:
    """Run script in a fresh interpreter; return the JSON of its last stdout line."""
    proc = subprocess.run([sys.executable, "-c", _CENSUS + textwrap.dedent(script), *args], capture_output=True,
                          text=True, timeout=60, check=False)
    assert proc.returncode == 0, f"child failed (rc={proc.returncode}):\n{proc.stderr[-3000:]}"
    return json.loads(proc.stdout.strip().splitlines()[-1])


# 50 garbage cycles log -> payload -> log, each through a payload type without tp_clear, on a subclass whose __del__
# replaces the C finalizer: only the log's own tp_clear can break the cycle.
_F097 = """
    dels = []

    class Sub(Timelog):
        def __del__(self):
            dels.append(self.closed)

    kind = sys.argv[1]
    base = base_threads()
    gc.disable()  # every cycle stays alive until the collection below
    for _ in range(50):
        log = Sub()
        log.append(1, (log,) if kind == "tuple" else log.flush if kind == "method" else log)
        del log
    dropped = [sum(type(o) is Sub for o in gc.get_objects()), extra(threads(), base)]
    gc.collect()
    gc.collect()
    left = [sum(type(o) is Sub for o in gc.get_objects()), extra(threads(base), base)]
    print(json.dumps({"dropped": dropped, "dels": dels, "left": left}))
"""


@pytest.mark.parametrize("payload", ["tuple", "method", "self"])
def test_f097_subclass_del_cycle_frees_engine_and_worker(payload):
    # v1.4.0: tp_clear left an open log alone, so the 50 logs and their 50 worker threads leaked.
    out = _child(_F097, payload)
    assert out["dropped"][0] == 50 and out["dropped"][1] in (50, None), f"trigger not reached: {out}"
    assert out["dels"] == [False] * 50, f"trigger not reached (the subclass __del__ must run on an open log): {out}"
    assert out["left"][0] == 0 and out["left"][1] in (0, None), out


# A `with` body that raises while a reader is open: close() in __exit__ refuses (a pinned reader).
_F098 = """
    base = base_threads()
    refused = False
    try:
        with Timelog() as log:
            log.append(1, "a")
            it = log.all()
            try:
                log.close()
            except TimelogError:
                refused = True
            raise KeyError("body")
    except KeyError as e:
        raised = repr(e)
    out = {"refused": refused, "raised": raised, "closed": log.closed, "rows": list(it)}
    it.close()
    del it
    gc.collect()
    out["threads"] = extra(threads(base), base)
    try:  # the body succeeded: the close() error propagates and the log stays open
        with Timelog(maintenance="disabled") as ok:
            it = ok.all()
        out["ok"] = "no error"
    except TimelogError as e:
        out["ok"] = str(e)
    out["ok_closed"] = ok.closed
    print(json.dumps(out))
"""


def test_f098_raising_with_body_closes_the_log_despite_a_pinned_reader():
    # v1.4.0: __exit__ cleared the close() error and left the log open (worker alive) after the body's exception.
    out = _child(_F098)
    assert out["refused"], f"trigger not reached (close() must refuse while the reader is open): {out}"
    assert out["raised"] == "KeyError('body')", out
    assert out["closed"] is True, out
    assert out["rows"] == [[1, "a"]], out  # the open reader keeps its snapshot
    assert out["threads"] in (0, None), out  # the engine and its worker go with the last reader
    assert "active reader" in out["ok"] and out["ok_closed"] is False, out
