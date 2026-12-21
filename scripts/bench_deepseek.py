#!/usr/bin/env python3
"""Native and end-to-end DeepSeek measurements, each in fresh processes."""
import argparse
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import time

from bench import report
from bench_pipe import request

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
DATA = ROOT / "tests/deepseek"


def repeated(case, mode, width, count, run, n):
    samples = [run() for _ in range(n)]
    assert all(row["tokens"] == samples[0]["tokens"] for row in samples)
    assert all(row.get("outputBytes") == samples[0].get("outputBytes") for row in samples)
    med = {k: int(median(row[k] for row in samples)) for k in samples[0]}
    return dict(case=case, mode=mode, width=width, count=count, median=med, samples=samples)


def native(case, mode, width, count, n):
    cmd = [BIN / "deepseek_bench", case, mode, str(width), str(count)]

    def run():
        return json.loads(subprocess.check_output(cmd, cwd=ROOT))

    return repeated(case, mode, width, count, run, n)


def pipe(corpus, width, rounds, n):
    """Time a synchronous Python JSONL client. Include tool setup per turn."""
    work = []
    for case in corpus["cases"]:
        ids = case["tokens"]
        parts = [ids[i:i+width] for i in range(0, len(ids), width)] if width else [ids]
        work.append((case["mode"], parts, len(case["expected"]["calls"])))

    def run():
        latencies = []
        total = 0
        with subprocess.Popen([BIN / "deepseek"], cwd=ROOT, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            request(proc, mode="chat", tokens=[])  # exclude process and table startup
            start = time.perf_counter_ns()
            for _ in range(rounds):
                for mode, parts, want in work:
                    if width:
                        request(proc, op="start", mode=mode, tools=corpus["tools"], collect=False)
                    for ids in parts:
                        before = time.perf_counter_ns()
                        if width:
                            result = request(proc, op="feed", tokens=ids)
                        else:
                            result = request(proc, mode=mode, tokens=ids, tools=corpus["tools"])
                        latencies.append(time.perf_counter_ns() - before)
                        total += len(ids)
                    if width:
                        result = request(proc, op="finish")
                    st = result["status"]
                    assert st["normalEnd"] and st["reason"] == "eos" and st["closed"] == want
            elapsed = time.perf_counter_ns() - start
        assert proc.returncode == 0
        latencies.sort()
        percent = lambda p: latencies[(p * len(latencies) + 99) // 100 - 1]
        return dict(tokens=total, elapsedNs=elapsed, timedOperations=len(latencies),
                    tokensPerSecond=total * 10**9 // elapsed, p50ns=percent(50),
                    p95ns=percent(95), p99ns=percent(99), maxNs=latencies[-1])

    return repeated("coding", "stream" if width else "batch", width, rounds, run, n)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--json", type=Path, help="also write raw results to this file")
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--rounds", type=int, default=1000, help="short corpus repetitions")
    ap.add_argument("--large", type=int, default=1_000_000, help="large body size in tokens")
    ap.add_argument("--pipe-rounds", type=int, default=3, help="use 0 to skip IPC")
    args = ap.parse_args()
    if min(args.repeats, args.rounds, args.large) <= 0 or args.pipe_rounds < 0:
        ap.error("expected positive counts, --pipe-rounds can also be zero")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    cpu = platform.processor()
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        cpu = next((line.split(":", 1)[1].strip() for line in cpuinfo.read_text().splitlines()
                    if line.startswith("model name")), cpu)
    data = dict(platform=platform.platform(), cpu=cpu, python=platform.python_version(),
                lean=subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(),
                threads=os.environ["LEAN_NUM_THREADS"],
                affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                native=[], pipe=[])
    print(f'Native parser, {args.repeats} runs, median by column. Per feed or per batch turn.')
    print('input     mode      ids    tokens       tok/s   p50 µs   p95 µs   p99 µs   tail µs     MiB')
    for case, count in [("corpus", args.rounds), ("coding", max(1, args.rounds // 7))]:
        for mode, width in [("batch", 1), ("stream", 1), ("stream", 8), ("stream", 16),
                            ("stream", 64), ("collect", 16), ("sink", 16)]:
            row = native(case, mode, width, count, args.repeats)
            data["native"].append(row)
            report(row)
    for case, mode in [("text", "stream"), ("cjk", "stream"), ("string", "stream"), ("json", "stream"),
                       ("string", "collect"), ("string", "batch")]:
        for count in [max(args.large // 100, 1), args.large]:
            row = native(case, mode, 16, count, args.repeats)
            data["native"].append(row)
            report(row)
    if args.pipe_rounds:
        print("Python JSONL client")
        print("mode    width      tok/s     p50 µs   p95 µs   p99 µs")
        corpus = json.loads((DATA / "coding.json").read_text())
        for width in [0, 1, 16, 64]:
            row = pipe(corpus, width, args.pipe_rounds * (1 if width else 10), args.repeats)
            data["pipe"].append(row)
            m = row["median"]
            print(f'{row["mode"]:8} {width:4}  {m["tokensPerSecond"]:9,}',
                  *(f'{m[k]/1000:8.2f}' for k in ("p50ns", "p95ns", "p99ns")), flush=True)
    data["delivery"] = json.loads(subprocess.check_output(["python3", DATA / "latency.py"], cwd=ROOT))
    if args.json:
        args.json.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
