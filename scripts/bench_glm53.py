#!/usr/bin/env python3
"""Run native and JSON Lines workloads in fresh processes (stdlib only)."""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess

from bench import ROOT, report, run
from bench_pipe import measure

NATIVE = ROOT / ".lake/build/bin/glm53_bench"
CLI = ROOT / ".lake/build/bin/glm53"


def pipes(repeats, rounds):
    data = json.loads((ROOT / "tests/glm53/coding.json").read_text())
    rows = []
    print("JSON Lines on the coding workload, round-trip latency per feed or per parse")
    print("mode     width     tok/s   p50 µs   p95 µs   p99 µs")
    for width in (0, 1, 16, 64):
        work = []
        n = rounds if width else rounds * 10
        for row in data["cases"]:
            ids = row["tokens"]
            parts = [ids[i:i+width] for i in range(0, len(ids), width)] if width else [ids]
            work.append((parts, len(row["expected"]["calls"])))
        samples = [measure(work, data["tools"], width, n, binary=CLI,
                           vocab=ROOT / "data/glm53.bpe", reason="eof") for _ in range(repeats)]
        m = {k: int(statistics.median(x[k] for x in samples)) for k in samples[0]}
        mode = "stream" if width else "batch"
        print(f'{mode:8} {width:4} {m["tokensPerSecond"]:10,}',
              *(f'{m[k]/1000:8.2f}' for k in ("p50ns", "p95ns", "p99ns")), flush=True)
        rows.append(dict(mode=mode, width=width, rounds=n, samples=samples, median=m))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--rounds", type=int, default=2000)
    ap.add_argument("--large", type=int, default=1_000_000)
    ap.add_argument("--pipe-rounds", type=int, default=5)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()
    if min(args.repeats, args.rounds, args.large, args.pipe_rounds) <= 0:
        ap.error("counts must be positive")
    native = []
    print(f"{args.repeats} runs, median by column. Per feed or per batch turn. Peak process RSS.")
    print("input     mode      ids    tokens       tok/s   p50 µs   p95 µs   p99 µs   tail µs     MiB")
    modes = [("batch", 1), ("stream", 1), ("stream", 8), ("stream", 16),
             ("stream", 64), ("collect", 1), ("collect", 16), ("sink", 16)]
    for name in ("turns", "coding"):
        n = args.rounds if name == "turns" else max(1, args.rounds // 14)
        for mode, width in modes:
            native.append(run(name, mode, width, n, args.repeats, NATIVE))
            report(native[-1])
    for case, mode in [(s, "stream") for s in ("text", "string", "array", "nullable", "ambiguous", "fallback")] + [
            ("string", "collect"), ("string", "batch"), ("ambiguous", "collect")]:
        for size in [args.large // 100 or 1, args.large]:
            native.append(run(case, mode, 16, size, args.repeats, NATIVE))
            report(native[-1])
    pipe = pipes(args.repeats, args.pipe_rounds)
    if args.json:
        cpu = platform.processor()
        cpuinfo = Path("/proc/cpuinfo")
        if cpuinfo.exists():
            cpu = next((line.split(":", 1)[-1].strip() for line in cpuinfo.read_text().splitlines()
                        if line.startswith("model name")), cpu)
        result = dict(platform=platform.platform(), python=platform.python_version(), cpu=cpu,
                      affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                      lean=subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(),
                      native=native, pipe=pipe)
        args.json.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
