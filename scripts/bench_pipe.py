#!/usr/bin/env python3
"""End-to-end JSONL client benchmark. All data comes from the coding fixtures."""
import argparse
import json
import os
import platform
import statistics
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/glimmer"
if not BINARY.is_file():
    BINARY = ROOT / "bin/glimmer"


def request(proc, **data):
    proc.stdin.write(json.dumps(data, separators=(",", ":")).encode() + b"\n")
    proc.stdin.flush()
    packet = json.loads(proc.stdout.readline())
    if "error" in packet:
        raise RuntimeError(packet)
    return packet


def measure(work, tools, width, rounds, *, binary=BINARY, vocab=ROOT / "data/glimmer.bpe", reason="eot"):
    latency = []
    ids = 0
    cmd = [binary, "--vocab", vocab]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        request(p, tokens=[])  # exclude loading the vocabulary
        start = time.perf_counter_ns()
        for _ in range(rounds):
            for parts, closed in work:
                if width:
                    request(p, op="start", tools=tools, collect=False)
                for part in parts:
                    before = time.perf_counter_ns()
                    if width:
                        result = request(p, op="feed", tokens=part)
                    else:
                        result = request(p, tools=tools, tokens=part)
                    latency.append(time.perf_counter_ns() - before)
                    ids += len(part)
                if width:
                    result = request(p, op="finish")
                assert result["status"]["closed"] == closed and not result["status"]["fault"]
                assert result["status"]["reason"] == reason
        elapsed = time.perf_counter_ns() - start
    assert p.returncode == 0
    latency.sort()
    percent = lambda q: latency[(len(latency) * q + 99) // 100 - 1]
    return dict(tokens=ids, elapsedNs=elapsed, timedOperations=len(latency),
                tokensPerSecond=ids*10**9//elapsed, p50ns=percent(50), p95ns=percent(95),
                p99ns=percent(99), maxNs=latency[-1])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--repeats", type=int, default=3)
    args = ap.parse_args()
    if min(args.repeats, args.rounds) <= 0:
        ap.error("arguments must be positive")
    data = json.loads((ROOT / "tests/coding.json").read_text())
    rows = []
    print("mode    width      tok/s     p50 µs   p95 µs   p99 µs")
    for width in (0, 1, 16, 64):
        n = args.rounds if width else args.rounds * 10
        work = []
        for example in data["cases"]:
            ids = example["tokens"]
            parts = [ids[i:i+width] for i in range(0, len(ids), width)] if width else [ids]
            work.append((parts, len(example["expected"]["calls"])))
        samples = [measure(work, data["tools"], width, n) for _ in range(args.repeats)]
        median = {k: int(statistics.median(x[k] for x in samples)) for k in samples[0]}
        mode = "stream" if width else "batch"
        print(f'{mode:8} {width:4}  {median["tokensPerSecond"]:9,}',
              *(f'{median[k]/1000:8.2f}' for k in ("p50ns", "p95ns", "p99ns")), flush=True)
        rows.append(dict(mode=mode, width=width, rounds=n, samples=samples, median=median))
    if args.json:
        report = dict(platform=platform.platform(), python=platform.python_version(),
                      affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                      measurements=rows)
        args.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
