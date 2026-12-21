#!/usr/bin/env python3
"""Example JSON Lines client. Never executes a model-generated command."""
import argparse
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BINARY = ROOT / ".lake/build/bin/kimi"
if not BINARY.is_file():
    BINARY = ROOT / "bin/kimi"


def ask(p, **request):
    p.stdin.write(json.dumps(request, ensure_ascii=False) + "\n")
    p.stdin.flush()
    reply = json.loads(p.stdout.readline())
    if "error" in reply:
        raise ValueError(reply["error"])
    return reply


def turn(p, tools, chunks, thinking, end):
    """Use one start per new assistant turn. Keep only the deltas we need."""
    ask(p, op="start", tools=tools, thinking=thinking, collect=False)
    calls = []
    reasoning = []
    for chunk in chunks:
        packet = ask(p, op="feed", tokens=chunk)
        for e in packet["events"]:
            if e["type"] == "text":
                if e["channel"] == "response":
                    print(e["text"], end="", flush=True)
                else:
                    reasoning.append(e["text"])
                continue
            if e["type"] == "blockClosed":
                print(f'\nTools section ended after {e["count"]} calls.')
                continue
            i = e["index"]
            if e["type"] == "call":
                assert i == len(calls)
                calls.append(dict(name=e["name"], parts=[], complete=False, candidate=False,
                                  registered=e["registered"], index_matches=e["indexMatches"]))
                print(f'\n[{i}] {e["name"]} ', end="", flush=True)
            c = calls[i]
            if e["arguments"]:
                c["parts"].append(e["arguments"])
                print(e["arguments"], end="", flush=True)
            if e["type"] == "close":
                c["complete"] = e["complete"]
                c["candidate"] = e["complete"] and c["registered"] and c["index_matches"]
                if c["candidate"]:
                    # Also check your service's schema and permissions before any side effect.
                    assert isinstance(json.loads("".join(c["parts"])), dict)
        if packet["status"]["terminal"]:
            break
    result = ask(p, op="finish", end=end)
    assert not result["events"]
    return result["status"], "".join(reasoning), calls


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--cut", action="store_true", help="stop during the second path")
    cut = options.parse_args().cut
    row = json.loads((HERE / "kimi-batch.jsonl").read_text(encoding="utf-8"))
    ids = row["tokens"][:78] if cut else row["tokens"]
    with subprocess.Popen([BINARY], stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=ROOT,
                          text=True, encoding="utf-8") as p:
        status, private, calls = turn(p, row["tools"], ([t] for t in ids), row["thinking"],
                                      "length" if cut else "eof")
        assert private == "先查看文件。"
        assert [c["complete"] for c in calls] == [True, not cut]
        assert [c["candidate"] for c in calls] == [True, not cut]
        assert status["closed"] == (1 if cut else 2)
        assert status["current"] == (1 if cut else None)
        assert status["fault"] == ("incompleteCall" if cut else None)
        assert "".join(calls[0]["parts"]) == '{"path":"A.lean"}'
        print()
        for i, c in enumerate(calls):
            print(f'[{i}] complete={c["complete"]} candidate={c["candidate"]}')
        print(f'End {status["reason"]}, current={status["current"]}, fault={status["fault"]}')
    assert p.returncode == 0


if __name__ == "__main__":
    main()
