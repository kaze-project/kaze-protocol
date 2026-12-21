#!/usr/bin/env python3
"""Use one Lean process for streaming. Python standard library only."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/glimmer"
if not BINARY.is_file():
    BINARY = ROOT / "bin/glimmer"


def request(process, **obj):
    process.stdin.write(json.dumps(obj).encode() + b"\n")
    process.stdin.flush()
    line = process.stdout.readline()
    if not line:
        raise RuntimeError("glimmer process terminated")
    result = json.loads(line)
    if "error" in result:
        raise ValueError(result["error"])
    return result


def turn(process, tools, chunks, end="eof"):
    """Yield all deltas, including the final flush. Pass newly generated IDs only."""
    request(process, op="start", tools=tools, collect=True)
    for ids in chunks:
        packet = request(process, op="feed", tokens=ids)
        yield packet
        if packet["status"]["terminal"]:
            break
    yield request(process, op="finish", end=end)


def display(packets):
    pieces = []
    for packet in packets:
        for ev in packet["events"]:
            kind = ev["type"]
            if kind == "text":
                if ev["channel"] in {"commentary", "user", "plain"}:
                    print(ev["text"], end="", flush=True)
                continue  # never print private reasoning
            if kind == "blockClosed":
                print(f"\nBlock closed through {ev['count']} calls", flush=True)
                continue
            i = ev["index"]
            if kind == "call":
                assert i == len(pieces)
                pieces.append([])
                print(f"\nCall {i}  {ev['name']!r}", flush=True)
            if ev["arguments"]:
                pieces[i].append(ev["arguments"])
            if kind == "parameter":
                print(f"  {ev['key']!r}  ", end="", flush=True)
            elif kind == "data":
                print(ev["raw"], end="", flush=True)  # preview only, never add twice
            elif kind == "endParameter":
                print(flush=True)
            elif kind == "close":
                print(f"  Complete JSON  {''.join(pieces[i])}", flush=True)
        if "output" in packet:
            status = packet["status"]
            print(f"\nEnd {status['reason']}  fault={status['fault']}  current={status['current']}")
            for call in packet["output"]["calls"]:
                i = call["index"]
                assert "".join(pieces[i]) == call["arguments"]
                # Never execute data received here. Review schema and permissions separately.
                if call["clean"]:
                    print(f"Call {i} ready for validation  {call['name']} {json.loads(call['arguments'])!r}")
                else:
                    print(f"Call {i} withheld  complete={call['complete']}  issues={call['issues']!r}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cut", action="store_true", help="stop during the second invocation")
    args = ap.parse_args()
    fixture = ROOT / "examples" / ("cutoff.jsonl" if args.cut else "stream.jsonl")
    rows = [json.loads(s) for s in fixture.read_text().splitlines()]
    chunks = (r["tokens"] for r in rows if r["op"] == "feed")
    cmd = [BINARY, "--vocab", ROOT / "data/glimmer.bpe"]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        display(turn(proc, rows[0]["tools"], chunks, rows[-1].get("end", "eof")))
    if proc.returncode != 0:
        raise SystemExit(proc.returncode)


if __name__ == "__main__":
    main()
