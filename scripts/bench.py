#!/usr/bin/env python3
"""Repeat native measurements in fresh processes. No dependencies outside Python."""
import argparse
import json
import os
import platform
import statistics
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake" / "build" / "bin" / "glimmer_bench"


def run(case, mode, width, n, repeats, binary=BINARY):
    command = [binary, case, mode, str(width), str(n)]
    samples = [json.loads(subprocess.check_output(command, cwd=ROOT)) for _ in range(repeats)]
    first = samples[0]
    assert all(x["outputBytes"] == first["outputBytes"] and x["tokens"] == first["tokens"]
               for x in samples)
    row = {k: int(statistics.median(x[k] for x in samples)) for k in first}
    return dict(case=case, mode=mode, width=width, count=n, median=row, samples=samples)


def report(entry):
    m = entry["median"]
    lat = [f"{m[k]/1000:8.3f}" if m["timedOperations"] else "       -"
           for k in ("p50ns", "p95ns", "p99ns")]
    tail = f"{m['tailNs']/1000:9.3f}" if m["tailNs"] else "        -"
    print(f'{entry["case"]:9} {entry["mode"]:8} {entry["width"]:4} {m["tokens"]:9,}  '
          f'{m["tokensPerSecond"]:10,}', *lat, tail, f'{m["peakKiB"]/1024:7.2f}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=2000)
    parser.add_argument("--large", type=int, default=1_000_000)
    parser.add_argument("--json", type=Path, help="also write all raw measurements")
    args = parser.parse_args()
    if min(args.repeats, args.rounds, args.large) <= 0:
        parser.error("arguments must be positive")
    rows = []
    print(f"{args.repeats} runs, median by column. Latency per feed (batch per turn). Peak process RSS.")
    print("input     mode      ids    tokens       tok/s   p50 µs   p95 µs   p99 µs   tail µs     MiB")
    for mode, width in [("batch", 1), ("stream", 1), ("stream", 8), ("stream", 16),
                        ("stream", 64), ("collect", 16), ("sink", 16)]:
        rows.append(run("corpus", mode, width, args.rounds, args.repeats))
        report(rows[-1])
    for mode, width in [("batch", 1), ("stream", 1), ("stream", 16), ("collect", 16)]:
        rows.append(run("coding", mode, width, max(1, args.rounds // 14), args.repeats))
        report(rows[-1])
    for case, mode in [("text", "stream"), ("string", "stream"), ("unknown", "stream"), ("json", "stream"),
                       ("nullable", "stream"), ("string", "collect"), ("string", "batch")]:
        for size in [args.large // 100 or 1, args.large]:
            rows.append(run(case, mode, 16, size, args.repeats))
            report(rows[-1])
    if args.json:
        cpuinfo = Path("/proc/cpuinfo")
        cpu = platform.processor()
        if cpuinfo.exists():
            cpu = next((line.split(":", 1)[-1].strip() for line in cpuinfo.read_text().splitlines()
                        if line.startswith("model name")), cpu)
        data = dict(platform=platform.platform(), cpu=cpu,
                    affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                    lean=subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(),
                    measurements=rows)
        args.json.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
