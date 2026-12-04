#!/usr/bin/env python3

from __future__ import annotations

import contextlib
import importlib.util
import itertools
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import benchmark_runner as br  # noqa: E402
import timelog_demo as td  # noqa: E402
from benchmark_scenarios import build_scenario_registry  # noqa: E402
from benchmark_schema import BenchmarkCaseContext  # noqa: E402
from hft_synthetic import generate_csv  # noqa: E402


class _DropsEverySecondRow(td.Timelog):
    """An engine whose reads lose every second row (verify-codex-ci's C mutant iter-drops-every-second)."""

    def __iter__(self):
        return itertools.islice(super().__iter__(), 0, None, 2)

    def __getitem__(self, key):
        got = super().__getitem__(key)
        return itertools.islice(got, 0, None, 2) if isinstance(key, slice) else got


class _DeleteWipesAll(td.Timelog):
    """An engine whose range delete removes every row (verify-codex-ci's C mutant delete-wipes-all)."""

    def delete(self, t1, t2=None):
        self.cutoff(2**63 - 1)


class _SpansEmpty(td.Timelog):
    """An engine whose views() yields no span, while a scan returns every row."""

    def views(self, *args, **kwargs):
        @contextlib.contextmanager
        def empty():
            yield iter(())

        return empty()


class _SmallPages(td.Timelog):
    """4 KiB pages (256 rows each): the tiny data set spans several pages."""

    def __init__(self, **kwargs):
        super().__init__(**{**kwargs, "target_page_bytes": 4096})


def _ctx(data: str, code: str) -> BenchmarkCaseContext:
    return BenchmarkCaseContext(data_path=data, quick=True, csv_mode="validated", preload_csv=False,
                                ingest_mode="all", reuse_obj=False, track_memory=False, track_gc=False, seed=1,
                                feature_code=code)


class BenchmarkScenarioRegistryTests(unittest.TestCase):
    def test_registry_contains_features(self) -> None:
        reg = build_scenario_registry()
        self.assertIn("A2", reg)
        self.assertIn("D3", reg)
        self.assertIn("J3", reg)

    def test_required_fields_present(self) -> None:
        reg = build_scenario_registry()
        for spec in reg.values():
            self.assertTrue(spec.measurement_type)
            self.assertTrue(spec.primary_unit)
            self.assertIsNotNone(spec.setup_fn)
            self.assertIsNotNone(spec.measure_fn)
            self.assertIsNotNone(spec.teardown_fn)

    def test_corrected_cases_use_custom_boundaries(self) -> None:
        reg = build_scenario_registry()
        for code in ("A2B", "A6", "D3", "D4", "E3", "E4", "F4"):
            spec = reg[code]
            self.assertNotEqual(spec.setup_fn.__name__, "_default_setup")
            self.assertNotEqual(spec.measure_fn.__name__, "_default_measure")

    def test_corrected_case_units(self) -> None:
        reg = build_scenario_registry()
        expected = {
            "A2B": "records_in_per_sec",
            "D1": "ms_per_op",
            "D2": "ms_per_op",
            "D3": "ms_per_op",
            "D4": "records_out_per_sec",
            "E3": "records_in_per_sec",
            "E4": "records_in_per_sec",
            "F4": "timestamps_per_sec",
        }
        for code, unit in expected.items():
            self.assertEqual(reg[code].primary_unit, unit)

    def test_numpy_optional_correctness_hook(self) -> None:
        reg = build_scenario_registry()
        for code in ("F4", "F5"):
            ok, _ = reg[code].correctness_assert_fn({"error": "numpy not installed"})  # type: ignore[misc]
            self.assertTrue(ok)


class BenchmarkGateTests(unittest.TestCase):
    """The harness's gates on a tiny generated data set, with the engine swapped for Python-level mutants."""

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.data = str(Path(cls._tmp.name) / "tiny.csv")
        generate_csv(cls.data, rows=3_000, ooo_rate=0.05, seed=7)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def run_code(self, code: str, engine: type | None = None, runs: int = 2) -> dict:
        spec = build_scenario_registry()[code]
        with mock.patch.object(td, "Timelog", engine or td.Timelog):
            return br.run_scenario(spec, _ctx(self.data, code), 0, runs)

    def test_f076_the_pristine_engine_passes_every_correctness_gate(self) -> None:
        for code in ("B4", "I3", "F4", "J1", "D1", "D2", "D3", "D4", "E1", "E2"):
            out = self.run_code(code)
            self.assertEqual(out["gates"]["correctness"], "pass", (code, out["gates"]["details"]))

    def test_f076_an_engine_that_drops_rows_fails_the_correctness_gate(self) -> None:
        # verify-codex-ci: B4 returned 50,000 of 100,000 rows and J1 reported "O(M)" on half of each window: both passed
        for code in ("B4", "J1", "D4"):
            self.assertEqual(self.run_code(code, _DropsEverySecondRow)["gates"]["correctness"], "fail", code)

    def test_f076_an_engine_whose_delete_wipes_the_log_fails_the_correctness_gate(self) -> None:
        # verify-codex-ci: D4 passed with 0 rows left
        for code in ("D1", "D3", "D4"):
            self.assertEqual(self.run_code(code, _DeleteWipesAll)["gates"]["correctness"], "fail", code)

    def test_f076_an_engine_with_empty_spans_fails_f4(self) -> None:
        # cp9b-b-1: the read after F4 counts by a scan, so an engine whose spans hold nothing passed
        if td.np is None:
            self.skipTest("numpy not installed: F4 cannot run")
        self.assertEqual(self.run_code("F4", _SpansEmpty)["gates"]["correctness"], "fail")

    def test_f076_j2_and_j3_judge_scaling_not_noise(self) -> None:
        # cp9b-c-12: on a pristine engine J2 read over 1.2 in 12 of 300 runs, J3 read 3.5 or more in 18 of 300
        def clock(*elapsed):  # a timed scan reads the clock twice: 0, then the time it took
            return mock.patch.object(td.time, "perf_counter_ns", side_effect=[v for e in elapsed for v in (0, e)])

        for power, verified in ((1.3, True), (2.0, False)):
            with clock(*(round(size**power) for size in (1000, 2000, 4000, 8000, 16000))):
                self.assertEqual(td.demo_j2_scaling_test(None)["complexity_verified"], verified, power)
        with clock(10, 100, 100, 100, 20, 100, 100, 100, 40, 80, 100, 100):  # one scan per size reads a ratio of 4
            self.assertEqual(td.demo_j3_no_quadratic(None)["avg_ratio"], 2.0)
        with clock(*(t for t in (10, 40, 160, 640) for _ in range(3))):
            self.assertFalse(td.demo_j3_no_quadratic(None)["complexity_verified"], "a true N squared must still fail")

    def test_f076_complexity_is_judged_on_every_measured_run(self) -> None:
        calls = []

        def measure(ctx, state):  # the first of three runs scales quadratically, the last one does not
            calls.append(1)
            bad = len(calls) == 1
            return {"records": 1, "avg_ratio": 4.0 if bad else 2.0, "is_quadratic": bad, "complexity_verified": not bad}

        spec = replace(build_scenario_registry()["J3"], setup_fn=lambda ctx: None, warmup_fn=lambda ctx, s: None,
                       measure_fn=measure, teardown_fn=lambda ctx, s: None)
        out = br.run_scenario(spec, _ctx(self.data, "J3"), 0, 3)
        self.assertEqual(len(calls), 3, "trigger not reached: three measured runs")
        self.assertEqual(out["gates"]["complexity"], "fail")

    def test_f077_a_single_operation_is_timed_alone_in_ms_per_op(self) -> None:
        # verify-codex-ci, from a CI artifact: D1 reported 160,847 "ops_per_sec" for one delete timed together with
        # loading its rows, and E1 310 ms_per_op with a setup of 0.000 s
        for code in ("D1", "D2", "D3", "E1", "E2"):
            spec, real, loads, measuring = build_scenario_registry()[code], td.load_orders, [], [False]

            def counted(*args, **kwargs):  # one entry per load: True when inside the timed measure
                loads.append(measuring[0])
                return real(*args, **kwargs)

            def measure(ctx, state, inner=spec.measure_fn):
                measuring[0] = True
                try:
                    return inner(ctx, state)
                finally:
                    measuring[0] = False

            with mock.patch.object(td, "load_orders", counted):
                out = br.run_scenario(replace(spec, measure_fn=measure), _ctx(self.data, code), 0, 1)
            self.assertEqual(out["primary_unit"], "ms_per_op", code)
            self.assertEqual(out["last_result"]["ops"], 1, code)
            self.assertEqual(loads, [False], f"{code}: its rows must load once, in the untimed setup")

    def test_f077_a2b_is_not_labelled_end_to_end(self) -> None:
        # its CSV load runs in setup, so the timed window holds extend() alone (CI labelled it e2e/full_stack)
        spec = build_scenario_registry()["A2B"]
        self.assertNotEqual(spec.measurement_type, "e2e")
        self.assertNotEqual(spec.timing_boundary, "full_stack")

    def test_f077_f4_reads_every_span_of_the_loaded_range(self) -> None:
        if td.np is None:
            self.skipTest("numpy not installed: F4 cannot run")
        # F4 read one span (0.14 ms) and reported its rate
        out = self.run_code("F4", _SmallPages, runs=1)
        self.assertEqual(out["last_result"]["timestamps"], 3_000)
        self.assertGreater(out["last_result"]["spans"], 1, "trigger not reached: the data fits one span")

    def test_f078_no_throughput_gate_and_the_exit_codes_hold(self) -> None:
        # the baseline was never committed nor matched (throughput "na" for 59 of 59 rows on main): the comparison is
        # gone, medians stay in the JSON
        import timelog_benchmark as tb

        self.assertIsNone(importlib.util.find_spec("benchmark_baseline"))  # nothing left to import
        with tempfile.TemporaryDirectory() as d:
            args = tb.build_parser().parse_args(["--profile", "pr", "--scenarios", "B4", "--data", self.data,
                                                 "--export-json", f"{d}/m.json", "--export-md", f"{d}/m.md"])
            rc, payload = tb.run_methodology(args)
            self.assertEqual(rc, 0)
            self.assertNotIn("throughput", payload["summary"]["gate_counts"])
            self.assertNotIn("baseline_path", payload["config"])
            (scenario,) = payload["scenarios"]
            self.assertNotIn("throughput", scenario["gates"])
            self.assertNotIn("apples_contract", scenario)
            self.assertGreater(scenario["median"], 0)
            for gates, want in (({"correctness": "fail", "complexity": "pass"}, 2),
                                ({"correctness": "pass", "complexity": "fail"}, 3),
                                ({"correctness": "pass", "complexity": "na"}, 0)):
                with mock.patch.object(tb, "run_benchmark_suite", return_value=[{"gates": gates}]):
                    self.assertEqual(tb.run_methodology(args)[0], want, gates)


if __name__ == "__main__":
    unittest.main()
