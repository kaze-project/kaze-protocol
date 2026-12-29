"""Replay GLM-4.7 calls and distinguish recovery from an ambiguity policy."""

import argparse
import itertools
import json
import random
import re
import subprocess
import sys
from collections import Counter
from contextlib import closing
from pathlib import Path

from compare import ROOT, canonical, decode, replay, request

sys.path.insert(0, str(ROOT / "tests"))
from glm53.protocol import Client, check, piece
from glm53.render import load_renderer


def cases():
    # None denotes an omitted key. Keep both sources of identical payloads.
    values = [
        None,
        "12",
        12,
        "",
        "0",
        0,
        "-0",
        "-2",
        -2,
        "012",
        " 12 ",
        "12\n",
        "\t-10",
        "1e0",
        "0.0",
        "-0.0",
        "10x",
        "null",
        "a:b",
        "+12",
        "１２",
        "😀",
        "\\n",
        '"12"',
        2**128 + 1,
        -(2**513),
        "9" * 220,
    ]
    rng = random.Random(47)
    values.extend(
        "".join(rng.choices("01234567890-+.E: \t\n__", k=rng.randrange(1, 32))) for _ in range(70)
    )
    for reverse, any_of, empty in itertools.product([False, True], repeat=3):
        types = ["integer", "string"] if reverse else ["string", "integer"]
        field = {"anyOf": [{"type": t} for t in types]} if any_of else {"type": types}
        schema = {"type": "object", "properties": {"path": field}, "required": ["path"]}
        if empty:
            schema["allOf"] = [{}]
        for v in values:
            if v is None:
                label = "missing"
            elif re.fullmatch(r"0|-?[1-9][0-9]*", str(v)):
                label = "ambiguous"
            else:
                label = "unique"
            yield label, {"name": "read", "parameters": schema}, [{} if v is None else {"path": v}]

    string = {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}
    for schema in [string, {**string, "allOf": [{}]}]:
        yield "string", {"name": "read", "parameters": schema}, [{"path": "12"}]
    for label in ["url", "separator", "unknown"]:
        yield label, {"name": "read", "parameters": string}, [{"path": "https://x:81/a:b"}]
    for n in [2, 3]:
        yield (
            "parallel",
            {"name": "f", "parameters": {"type": "object", "properties": {}}},
            [{}] * n,
        )


def verdict(label, outcomes, want):
    if len(outcomes) > 1:
        return "diverged"
    if label in ("separator", "unknown", "missing"):
        return "unscored"
    if label == "ambiguous":
        raw = str(want[0][1]["path"])
        if canonical([["read", {"path": raw}]]) in outcomes:
            return "string"
    if canonical(want) in outcomes:
        return "integer" if label == "ambiguous" else "match"
    return "mismatch"


def run(model, lean, rust, output):
    template, tok = load_renderer(model)
    user = {"role": "user", "content": "read"}
    counts = Counter()
    first = {}
    failed = False
    for label, fn, args in cases():
        tools = [{"type": "function", "function": fn}]
        opts = {"tools": tools, "enable_thinking": False}
        calls = [{"function": {"name": fn["name"], "arguments": a}} for a in args]
        assistant = {"role": "assistant", "content": "", "tool_calls": calls}
        prefix = template.render(messages=[user], add_generation_prompt=True, **opts)
        full = template.render(messages=[user, assistant], add_generation_prompt=False, **opts)
        assert full.startswith(prefix)
        wire = full[len(prefix) :]
        if label == "separator":
            wire = wire.replace("</arg_key>", "</arg_key>:")
        if label == "unknown":
            wire = wire.replace("<tool_call>read", "<tool_call>read:")

        ids = tok.encode(wire, add_special_tokens=False).ids
        # Glm47.reindex for the pinned tokenizer pair. Verify the bytes on every turn.
        mapped = [i if i < 151329 else i + 3491 for i in ids]
        assert b"".join(map(piece, mapped)) == wire.encode()
        fault = "expectedValue" if label == "separator" else None
        result, status = check(lean, mapped, tools=tools, fault=fault)
        parsed = result["calls"]
        want = [[fn["name"], a] for a in args]
        if label == "ambiguous":
            want = [["read", {"path": int(args[0]["path"])}]]
        if label in ("missing", "unknown", "separator"):
            assert len(parsed) == 1 and not parsed[0]["clean"]
        if label == "missing":
            assert parsed[0]["issues"] == [{"type": "missing", "key": "path"}]
        elif label == "unknown":
            assert parsed[0]["issues"] == [{"type": "unknownTool"}]
        elif label != "separator":
            assert all(c["clean"] for c in parsed)
            got = [[c["name"], json.loads(c["arguments"])] for c in parsed]
            assert canonical(got) == canonical(want), (wire, got, want)

        results = {b: replay("glm47", b, wire, [fn], rust) for b in ("python", "rust")}
        if label == "parallel":
            # Stop can accompany the last text or arrive in its own empty update.
            reply = request(
                rust, {"parser": "glm47", "tools": [fn], "chunks": [wire], "finish_with_text": True}
            )
            results["rust"]["last"] = decode(reply["Ok"])
        grades = {}
        for backend, modes in results.items():
            outcomes = {canonical(x) for x in modes.values()}
            grade = verdict(label, outcomes, want)
            # Within a group only equivalent schemas share the same wire.
            encoded = canonical(modes)
            if first.setdefault((label, backend, wire), encoded) != encoded:
                grade = "schema_changed"
            grades[backend] = grade
            counts[label, backend, grade] += 1
            failed |= grade in ("diverged", "mismatch", "schema_changed")
        row = {
            "label": label,
            "tool": fn,
            "source": args,
            "wire": wire,
            "tokens": ids,
            "lean": parsed,
            "fault": status["fault"],
            "results": results,
            "grades": grades,
        }
        print(json.dumps(row, ensure_ascii=False), file=output)
    for key, count in sorted(counts.items()):
        print(*key, count)
    return failed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["model", "driver", "output"]:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    with (
        subprocess.Popen([args.driver], stdin=-1, stdout=-1, text=True) as rust,
        closing(Client(ROOT / ".lake/build/bin/glm53")) as lean,
        args.output.open("w") as output,
    ):
        failed = run(args.model, lean, rust, output)
        rust.stdin.close()
        if rust.wait():
            raise RuntimeError(rust.args)
    print("Completed all inputs. Both ambiguous candidates are accepted.")
    raise SystemExit(int(failed))
