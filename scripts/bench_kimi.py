#!/usr/bin/env python3
"""Time native Kimi APIs and an unbuffered JSON Lines client separately."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/kimi"))
from support import BIN, VOCAB, Client, corpus  # noqa: E402


def native(case, mode, width, count):
    command = [BIN / "kimi_bench", case, mode, str(width or 1), str(count)]
    return json.loads(subprocess.check_output(command, cwd=ROOT,
                      env=dict(os.environ, KIMI_VOCAB=str(VOCAB))))


def pipe(case, width, rounds):
    data = corpus(case)
    turns = []
    for row in data["cases"]:
        xs = row["tokens"]
        chunks = [xs[i:i + width] for i in range(0, len(xs), width)] if width else [xs]
        turns.append((chunks, row["thinking"], len(row["expected"]["calls"])))
    times = []
    count = peak = 0
    clock = time.perf_counter_ns
    t0 = clock()
    with Client() as cli:
        cli.send(tokens=[])
        start = clock()
        for _ in range(rounds):
            for chunks, thinking, closed in turns:
                if width:
                    cli.send("start", tools=data["tools"], thinking=thinking, collect=False)
                for x in chunks:
                    a = clock()
                    if width:
                        reply = cli.send("feed", tokens=x)
                    else:
                        reply = cli.send(tokens=x, tools=data["tools"], thinking=thinking)
                    times.append(clock() - a)
                    count += len(x)
                if width:
                    reply = cli.send("finish")
                status = reply["status"]
                assert status["reason"] == "eom" and not status["fault"] and status["closed"] == closed
        elapsed = clock() - start
        status_file = Path(f"/proc/{cli.p.pid}/status")
        if status_file.exists():
            peak = next(int(line.split()[1]) for line in status_file.read_text().splitlines()
                        if line.startswith("VmHWM:"))
    times.sort()

    def percentile(q):
        return times[(len(times) * q + 99) // 100 - 1]

    return dict(tokens=count, elapsedNs=elapsed, tokensPerSecond=count*10**9//elapsed,
                timedOperations=len(times), p50ns=percentile(50), p95ns=percentile(95),
                p99ns=percentile(99), maxNs=times[-1], peakKiB=peak, startupNs=start-t0)


def measure(case, mode, width, count, repeats):
    samples = [pipe(case, width, count) if mode == "pipe" else native(case, mode, width, count)
               for _ in range(repeats)]
    for k in ["tokens", "outputBytes", "timedOperations"]:
        assert all(x.get(k) == samples[0].get(k) for x in samples)
    m = {k: int(statistics.median(x[k] for x in samples)) for k in samples[0]}
    lat = [f"{m[k]/1000:9.3f}" if m.get(k, 0) else f"{'-':>9}"
           for k in ("p50ns", "p95ns", "p99ns", "tailNs")]
    print(f"{case:8} {mode:8} {width or 'all':>4} {m['tokens']:10,}  {m['tokensPerSecond']:11,}",
          *lat, f"{m['peakKiB']/1024:7.2f}", flush=True)
    return dict(case=case, mode=mode, width=width, count=count, median=m, samples=samples)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repeats", type=int, default=3)
    ap.add_argument("--rounds", type=int, default=1300, help="turns rounds, coding uses 1/13")
    ap.add_argument("--large", type=int, default=1_000_000)
    ap.add_argument("--pipe-rounds", type=int, default=3)
    ap.add_argument("--json", type=Path, help="write the individual measurements as well")
    opt = ap.parse_args()
    if min(opt.repeats, opt.rounds, opt.large, opt.pipe_rounds) <= 0:
        ap.error("measurements require positive counts")
    rows = []

    def run(*args):
        rows.append(measure(*args, opt.repeats))

    print(f"{opt.repeats} runs per row, column medians. Latency per feed or batch, process RSS.")
    print("input    mode      ids     tokens        tok/s    p50 µs    p95 µs    p99 µs   tail µs     MiB")
    for case, n in [("turns", opt.rounds), ("coding", max(1, opt.rounds//13))]:
        for mode, width in [("batch", 0), ("stream", 1), ("stream", 16), ("stream", 64),
                            ("collect", 1), ("collect", 16), ("sink", 1), ("sink", 16)]:
            run(case, mode, width, n)
    for case, mode in [("text", "stream"), ("string", "stream"), ("json", "stream"),
                       ("raw", "stream"), ("string", "collect"), ("string", "batch"),
                       ("auto", "stream"), ("header", "stream")]:
        for n in [max(1, opt.large//100), opt.large]:
            run(case, mode, 0 if mode == "batch" else 16, n)
    for width in (0, 1, 16, 64):
        run("coding", "pipe", width, opt.pipe_rounds * (10 if width == 0 else 1))
    if opt.json:
        cpu = platform.processor()
        if Path("/proc/cpuinfo").exists():
            cpu = next((line.split(":", 1)[1].strip() for line in
                        Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), cpu)
        report = dict(cpu=cpu, platform=platform.platform(), repeats=opt.repeats,
                      affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                      lean=subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(),
                      python=platform.python_version(), vocabulary=hashlib.sha256(VOCAB.read_bytes()).hexdigest(),
                      measurements=rows)
        opt.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
