#!/usr/bin/env python3
"""Display a streaming turn. Standard library only. No tools are executed."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BINARY = ROOT / ".lake/build/bin/deepseek"
if not BINARY.is_file():
    BINARY = ROOT / "bin/deepseek"


def request(proc, **message):
    proc.stdin.write(json.dumps(message).encode() + b"\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    if not line:
        raise RuntimeError("deepseek terminated unexpectedly")
    response = json.loads(line)
    if "error" in response:
        raise ValueError(response["error"])
    return response


def turn(proc, tools, chunks, *, prompt_tokens, end="eof", collect=False):
    """Pass an iterator of newly generated ID arrays. Reuse proc across turns."""
    request(proc, op="start", tools=tools, prompt_tokens=prompt_tokens, collect=collect)
    for ids in chunks:
        packet = request(proc, op="feed", tokens=ids)
        yield packet
        if packet["status"]["terminal"]:
            break
    # A final flush can carry text, e.g. a withheld '<'.
    yield request(proc, op="finish", end=end)


def display(packets):
    calls = []
    sealed = 0
    for packet in packets:
        for e in packet["events"]:
            kind = e["type"]
            if kind == "text":
                if e["channel"] == "content":
                    print(e["text"], end="", flush=True)
                continue  # keep reasoning private
            if kind == "blockClosed":
                sealed = e["count"]
                continue
            i = e["index"]
            if kind == "call":
                assert i == len(calls)
                print(f"\n[{i}] {e['qualifiedName']}", end="", flush=True)
                calls.append(dict(name=e["qualifiedName"], registered=e["registered"],
                                  chunks=[], issues=[], closed=False, complete=False))
            call = calls[i]
            call["chunks"].append(e["arguments"])
            call["issues"].extend(e.get("issues", []))
            if kind == "parameter":
                print(f"\n  {e['key']} = ", end="", flush=True)
            elif kind == "data":
                print(e["raw"], end="", flush=True)  # do not append raw to JSON a second time
            elif kind == "close":
                call.update(closed=True, complete=e["complete"])
    status = packet["status"]
    print(f"\nEnd {status['reason']}  fault={status['fault']}")
    for i, c in enumerate(calls):
        arguments = "".join(c["chunks"])
        candidate = (status["normalEnd"] and i < sealed and c["registered"]
                     and c["complete"] and not c["issues"])
        if "output" in packet:  # optional cross-check with the materialized result
            full = packet["output"]["calls"][i]
            assert arguments == full["arguments"] and candidate == full["candidate"]
        print(f"[{i}] closed={c['closed']} complete={c['complete']} candidate={candidate}")
        if candidate:
            print("  Pending schema and permission checks", json.loads(arguments))
        elif c["issues"]:
            print("  Diagnostics", c["issues"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", action="store_true", help="stop during the second call")
    parser.add_argument("--collect", action="store_true", help="also check the final snapshot")
    args = parser.parse_args()
    example = HERE / ("cutoff.jsonl" if args.cut else "stream.jsonl")
    start, *parts, final = map(json.loads, example.read_text(encoding="utf-8").splitlines())
    with subprocess.Popen([BINARY], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        display(turn(proc, start["tools"], (part["tokens"] for part in parts),
                     prompt_tokens=start["prompt_tokens"], end=final["end"], collect=args.collect))


if __name__ == "__main__":
    main()
