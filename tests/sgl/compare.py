"""Compare structured calls, independently of the transport's JSON formatting."""

import argparse
import base64
import json
import random
import subprocess
from collections import Counter, defaultdict
from contextlib import ExitStack
from pathlib import Path

from sglang.srt.entrypoints.openai.protocol import Tool
from sglang.srt.function_call.function_call_parser import FunctionCallParser
from sglang.srt.parser.deepseek_recipe_output import DeepSeekRecipeOutputParser
from sglang.srt.parser.deepseek_recipe_renderer import DeepSeekRecipe
from tokenizers import Tokenizer

ROOT = Path(__file__).resolve().parents[2]
PARSERS = {"glimmer": "muse", "glm53": "glm47", "kimi": "kimi_k3", "deepseek": "deepseekv41"}


def corpus(extra):
    for model in PARSERS:
        folder = ROOT / "tests" / ("" if model == "glimmer" else model)
        for suite in ["turns", "coding"]:
            data = json.loads((folder / f"{suite}.json").read_text())
            for i, c in enumerate(data["cases"]):
                c.setdefault("tools", data["tools"])
                yield model, suite, c.get("case", c.get("label", str(i))), c
    with extra.open() as f:
        for line in f:
            m, c = json.loads(line)
            yield m, "extra", c["label"], c


def flatten(tools):
    for t in tools:
        if t.get("type") == "namespace":
            for sub in t["tools"]:
                yield dict(sub["function"], name=t["name"] + "." + sub["function"]["name"])
        else:
            f = t.get("function", t)
            ns = t.get("namespace", f.get("namespace"))
            if isinstance(ns, dict):
                ns = ns["name"]
            yield dict(f, name=(ns + "::" if ns else "") + f["name"])


def tool_text(model, c, vocab):
    # Text detectors are downstream of reasoning separation. Use only wire data.
    if model == "kimi":
        ids = c["tokens"]
        assert ids[-4:] == [163588, 2778, 163589, 163586]
        if c["thinking"]:
            start = next(i for i in range(len(ids)) if ids[i : i + 3] == [163587, 12092, 163589])
            ids = ids[start + 3 :]
        return b"".join(vocab[i] for i in ids[:-4]).decode()
    w = c["wire"]
    if model == "glimmer":
        return w
    if c.get("mode") != "chat":
        _, sep, w = w.partition("</think>")
        assert sep
    return w.removesuffix("<｜end▁of▁sentence｜>")


def chunks(x, mode):
    if mode in ["batch", "whole"]:
        return [x]
    rng = random.Random(53)
    parts = []
    pos = 0
    while pos < len(x):
        n = rng.randint(1, 31) if mode == "mixed" else int(mode)
        parts.append(x[pos : pos + n])
        pos += n
    return parts


def detector(parser, tools, parts, batch):
    p = FunctionCallParser([Tool(function=f) for f in tools], parser)
    if batch:
        return [(i, z.name, z.parameters) for i, z in enumerate(p.parse_non_stream(parts[0])[1])]
    calls = [z for part in parts for z in p.parse_stream_chunk(part)[1]]
    calls.extend(p.parse_stream_end()[1])
    return [(z.tool_index, z.name, z.parameters) for z in calls]


def recipe_output(recipe, parts, thinking, eos):
    p = DeepSeekRecipeOutputParser(
        recipe,
        thinking_stage=recipe.parse_start(thinking=thinking),
        parse_tool_calls=True,
    )
    calls = [z for part in parts for z in p.feed(part).tool_calls]
    calls.extend(p.finish([eos], {"type": "stop", "matched": eos}).tool_calls)
    return [(z.index, z.name, z.arguments) for z in calls]


def request(proc, payload):
    print(json.dumps(payload), file=proc.stdin, flush=True)
    line = proc.stdout.readline()
    if not line:
        raise RuntimeError(f"{proc.args[0]} terminated")
    return json.loads(line)


def decode(deltas):
    calls = []
    for i, name, part in deltas:
        if i == len(calls):
            calls.append(["", ""])
        if not 0 <= i < len(calls):
            return {"invalid_index": i}
        calls[i][0] += name or ""
        calls[i][1] += part or ""
    for pair in calls:
        try:
            pair[1] = json.loads(pair[1])
        except json.JSONDecodeError:
            return {"invalid_json": pair[1]}
    return calls


def canonical(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, allow_nan=False)


def replay(parser, backend, text, tools, rust, *, c=None, recipe=None):
    token_mode = parser == "deepseekv41" and backend != "python"
    results = {}
    for mode in ["batch", "whole", "1", "17", "mixed"]:
        if token_mode and mode == "batch":
            continue
        if token_mode:
            assert c["tokens"][-1] == 1
            data = {
                "ids": chunks(c["tokens"][:-1], mode),
                "tools": c["tools"],
                "thinking": c["mode"] == "thinking",
                "eos": 1,
            }
        else:
            data = {
                "chunks": chunks(text, mode),
                "tools": tools,
                "batch": mode == "batch",
            }
        if backend == "rust":
            answer = request(rust, dict(parser=parser, **data))
            results[mode] = decode(answer["Ok"]) if "Ok" in answer else answer
        elif token_mode:
            results[mode] = decode(
                recipe_output(recipe, data["ids"], data["thinking"], data["eos"])
            )
        else:
            results[mode] = decode(detector(parser, tools, data["chunks"], data["batch"]))
    return results


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ["vocab", "tokenizer", "driver", "extra", "output"]:
        ap.add_argument("--" + name, required=True, type=Path)
    args = ap.parse_args()
    vocab = [base64.b64decode(line.split()[0]) for line in args.vocab.read_bytes().splitlines()]
    assert len(vocab) == 163584
    vocab.extend(
        x.encode()
        for x in [
            "[BOS]",
            "[EOS]",
            "<|end_of_msg|>",
            "<|open|>",
            "<|close|>",
            "<|sep|>",
        ]
    )
    recipe = DeepSeekRecipe("dsv41", Tokenizer.from_file(str(args.tokenizer)))
    stats = defaultdict(Counter)
    with ExitStack() as stack:

        def launch(*cmd):
            return stack.enter_context(
                subprocess.Popen(
                    cmd,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    text=True,
                    cwd=ROOT,
                )
            )

        rust = launch(args.driver.resolve(), args.tokenizer.resolve())
        lean = {
            m: launch(
                ROOT / ".lake/build/bin" / m,
                *(["--vocab", args.vocab.resolve()] if m == "kimi" else []),
            )
            for m in PARSERS
        }
        out = stack.enter_context(args.output.open("w"))
        for model, suite, label, c in corpus(args.extra):
            want = [
                [
                    (z.get("namespace") + "::" if z.get("namespace") else "") + z["name"],
                    json.loads(z["arguments"])
                    if isinstance(z["arguments"], str)
                    else z["arguments"],
                ]
                for z in c["expected"]["calls"]
            ]
            text = tool_text(model, c, vocab)
            tools = list(flatten(c["tools"]))
            reply = request(
                lean[model],
                {k: c[k] for k in ["tokens", "tools", "mode", "thinking"] if k in c},
            )
            ref = decode(
                (z["index"], z.get("qualifiedName", z["name"]), z["arguments"])
                for z in reply["output"]["calls"]
            )
            backends = ["python"]
            if model != "glimmer":
                backends.append("rust")
            if model == "deepseek":
                backends.append("python-recipe")
            row = {
                "model": model,
                "suite": suite,
                "label": label,
                "expected": want,
                "lean": ref,
                "results": {},
            }
            for backend in backends:
                results = replay(PARSERS[model], backend, text, tools, rust, c=c, recipe=recipe)
                row["results"][backend] = results
                stat = stats[model, backend, "extra" if suite == "extra" else "fixed"]
                stat["n"] += 1
                stat["lean"] += canonical(ref) == canonical(want)
                stat["match"] += all(canonical(o) == canonical(want) for o in results.values())
                stat["split"] += len({canonical(o) for k, o in results.items() if k != "batch"}) > 1
                stat["batch_diff"] += "batch" in results and canonical(
                    results["batch"]
                ) != canonical(results["whole"])
            print(json.dumps(row, ensure_ascii=False), file=out, flush=True)
        for proc in [rust, *lean.values()]:
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError(proc.args)
    print("Completed all inputs. Match requires the original calls in every mode.")
    for group, count in sorted(stats.items()):
        print(*group, dict(count))
    if any(c["match"] != c["n"] or c["lean"] != c["n"] for c in stats.values()):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
