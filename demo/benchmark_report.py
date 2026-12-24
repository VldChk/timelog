#!/usr/bin/env python3
"""Reporting helpers for methodology benchmark artifacts."""

from __future__ import annotations

from datetime import datetime
from pathlib import Path
from typing import Any


def _fmt_gate(g: str) -> str:
    return g.upper()


def build_markdown_report(payload: dict[str, Any]) -> str:
    ts = payload.get("timestamp", datetime.now().isoformat())
    profile = payload.get("profile", "unknown")
    system = payload.get("system", {})
    summary = payload.get("summary", {})
    scenarios = payload.get("scenarios", [])

    lines: list[str] = []
    lines.append("# Timelog Methodology Benchmark Report")
    lines.append("")
    lines.append(f"- Timestamp: `{ts}`")
    lines.append(f"- Profile: `{profile}`")
    lines.append(f"- Platform: `{payload.get('platform', 'unknown')}`")
    lines.append(f"- Python: `{payload.get('python_version', 'unknown')}`")
    lines.append(f"- CPU Count: `{system.get('cpu_count', 'unknown')}`")
    lines.append(f"- Data Path: `{payload.get('config', {}).get('data_path', 'unknown')}`")
    lines.append("")

    gate_counts = summary.get("gate_counts", {})
    lines.append("## Gate Summary")
    lines.append("")
    lines.append("| Gate | pass | fail | na |")
    lines.append("|---|---:|---:|---:|")
    for gate in ("correctness", "complexity"):
        c = gate_counts.get(gate, {})
        lines.append(f"| {gate} | {c.get('pass', 0)} | {c.get('fail', 0)} | {c.get('na', 0)} |")

    lines.append("")
    lines.append("## Scenario Results")
    lines.append("")
    lines.append(
        "| Scenario | Name | Type | Unit | Median | p95 | p99 | Correctness | Complexity |"
    )
    lines.append("|---|---|---|---|---:|---:|---:|---|---|")

    num = lambda v: "-" if v is None else f"{v:,.3f}"  # noqa: E731  (p95 and p99 need 10 samples)
    for s in scenarios:
        stats = s.get("stats", {})
        gates = s.get("gates", {})
        lines.append(
            f"| {s.get('scenario_id')} | {s.get('name')} | {s.get('measurement_type')} | {s.get('primary_unit')} "
            f"| {num(stats.get('median_rate', 0.0))} | {num(stats.get('p95_rate'))} | {num(stats.get('p99_rate'))} "
            f"| {_fmt_gate(gates.get('correctness', 'na'))} "
            f"| {_fmt_gate(gates.get('complexity', 'na'))} |"
        )

    lines.append("")
    lines.append("Throughput is reported, not gated: judge a regression with an interleaved A/B on one machine.")
    lines.append("")
    return "\n".join(lines)


def write_markdown_report(payload: dict[str, Any], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(build_markdown_report(payload))
