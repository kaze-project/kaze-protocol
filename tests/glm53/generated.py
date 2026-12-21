#!/usr/bin/env python3
"""Exercise local template and tokenizer on additional seeded assistant turns."""
import argparse
import json
from pathlib import Path
from random import Random

from protocol import Client, ROOT, batches, canonical, stream, piece
from render import assistant, render, user


def groups(n):
    rng = Random(0x53EA)
    parts = [" ", "\r\n", "\x00", '"', "\t", "null", "🦉", "👩🏽‍💻", "一个例子", "ß",
             "Δ", "⟨x⟩", "\\", "a_b.", " 001", "1.20e+04", "[]", "&lt;", "&", "α",
             "</tool_call>", "<arg_key>", "</arg_key>", "<think>", "</think>", "<tool_call>",
             "<tool_response>", "<arg_value>", "<|code_prefix|>", "/nothink", "<|end_of_box|>"]
    for i in range(n):
        s = "".join(rng.choices(parts, k=rng.randint(0, 42)))
        t = "".join(rng.choices(parts[:20], k=rng.randint(0, 16)))
        seq = [rng.randrange(-10**18, 10**18) for _ in range(i % 9)]
        d = {t: [None, s, False, {"k": [i, t, {}]}], "numbers": seq}
        possible = [
            ("fs.read", {"path": s, "lines": seq}),
            ("apply_patch", {"patch": s}),
            ("run", {"cmd": s, "wait": bool(i % 2), "env": d,
                     "timeout": rng.choice([0, -0.0, 33.5, 3.14e22])}),
            ("字典", {t: s, f"位置{i}": t}),
            ("status", {}),
            ("save", {"tag": s, "id": i, "phase": str(i % 3 + 1)}),
            ("report", {"ids": seq, "data": d, "name": s, "empty": None, "ok": True,
                        "optional": None if i % 2 else "⟨" + s, "version": i if i % 2 else "v" + t,
                        "misc": rng.choice([True, None, d, seq, i, "Q" + t])}),
        ]
        calls = [possible[i % len(possible)], *rng.choices(possible, k=i % 5)]
        # Delimiter-bearing strings only occur in payloads where they are literal.
        yield f"seed-{i}", dict(clear_thinking=bool(i % 2)), [
            user("previous"), assistant(f"old {i}", f"earlier turn {i}"), user(f"case {i}"),
            assistant(t, t + ("\n💻" if i % 3 else ""), *calls),
        ]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--model", type=Path, default=Path("/models/target"))
    ap.add_argument("--dialogs", type=int, default=200)
    args = ap.parse_args()
    doc = render(args.model, groups(args.dialogs))
    p = Client(ROOT / ".lake/build/bin/glm53")
    tools = doc["tools"]
    size = 0
    calls = 0
    try:
        for row in doc["cases"]:
            ids = row["tokens"]
            assert b"".join(map(piece, ids)).decode() == row["wire"]
            r = p.parse(ids, tools)
            assert not r["status"]["fault"], (row["case"], r["status"])
            o = r["output"]
            assert all(c["clean"] for c in o["calls"]), (row["case"], o["calls"])
            result = dict(o, calls=[dict(name=c["name"], arguments=json.loads(c["arguments"]))
                                    for c in o["calls"]])
            assert canonical(result) == canonical(row["expected"]), row["case"]
            log = stream(p, tools, batches(ids), "eof", r, collect=False)
            stream(p, tools, [ids], "eof", r, log)
            size += len(ids)
            calls += len(o["calls"])
    finally:
        p.close()
    print(f"GLM-5.3 generated template cases OK • {len(doc['cases'])} turns • {calls} calls • {size} IDs")


if __name__ == "__main__":
    main()
