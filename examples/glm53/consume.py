#!/usr/bin/env python3
"""Minimal append-only client of the native Lean parser. Never executes a tool."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXE = ROOT / ".lake/build/bin/glm53"
if not EXE.is_file():
    EXE = ROOT / "bin/glm53"


def request(p, **payload):
    p.stdin.write(json.dumps(payload, ensure_ascii=False) + "\n")
    p.stdin.flush()
    row = json.loads(p.stdout.readline())
    if "error" in row:
        raise ValueError(row["error"])
    return row


def turn(p, tools, chunks, end="stop"):
    """Use the service's per-turn registry and an iterator of fresh ID arrays."""
    request(p, op="start", tools=tools, collect=False)
    calls = []
    for ids in chunks:
        message = request(p, op="feed", tokens=ids)
        for event in message["events"]:
            kind = event["type"]
            if kind == "text":
                if event["channel"] == "content":
                    print(event["text"], end="", flush=True)
                continue
            i = event["index"]
            if kind == "call":
                calls.append(dict(name=event["name"], pieces=[], complete=False,
                                  issues=[] if event["registered"] else ["unknownTool"]))
                print(f"\n#{i} {event['name']}", flush=True)
            c = calls[i]
            c["pieces"].append(event["arguments"])
            if kind == "parameter":
                print(f"  {event['key']} = ", end="", flush=True)
                if event["unexpected"]:
                    c["issues"].append("unexpected")
            elif kind == "data":
                # Includes previews. commitString never needs to be displayed again.
                print(event["raw"], end="", flush=True)
            elif kind == "endParameter":
                print()
                if event["mismatch"]:
                    c["issues"].append("typeMismatch")
            elif kind == "duplicate":
                c["issues"].append("duplicate")
            elif kind == "close":
                c["complete"] = True
                if event["missing"]:
                    c["issues"].append("missing")
                print(f"  #{i} closed", flush=True)
        if message["status"]["terminal"]:
            break
    status = request(p, op="finish", end=end)["status"]
    for c in calls:
        c["arguments"] = "".join(c.pop("pieces"))
        if c["complete"] and not c["issues"]:
            c["decoded"] = json.loads(c["arguments"])
            # Validate the full schema and permissions before any tool execution.
    return status, calls


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cut", action="store_true")
    args = ap.parse_args()
    file = HERE / ("cutoff.jsonl" if args.cut else "stream.jsonl")
    rows = [json.loads(line) for line in file.read_text().splitlines()]
    chunks = (row["tokens"] for row in rows[1:-1])
    with subprocess.Popen([EXE, "--vocab", ROOT / "data/glm53.bpe"], stdin=-1, stdout=-1,
                          text=True, encoding="utf-8") as p:
        status, calls = turn(p, rows[0]["tools"], chunks, rows[-1]["end"])
    assert p.returncode == 0
    print("\n", status["reason"], status["fault"], sep=" ")
    for i, call in enumerate(calls):
        print(f"#{i} {call['name']} complete={call['complete']} {call['arguments']}")
    assert calls[0]["decoded"] == {"path": "src/lib.py", "lines": [1, 20]}
    assert calls[1]["complete"] != args.cut and len(calls) == 2
    if args.cut:
        assert status["fault"] == "incompleteTool" and "decoded" not in calls[1]
    else:
        assert calls[1]["decoded"] == {"path": "tests/test_main.py"}


if __name__ == "__main__":
    main()
