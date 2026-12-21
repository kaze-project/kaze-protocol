"""Randomized round trips via the local, official K3 tokenizer and Lean CLI."""
from __future__ import annotations

import argparse
import json
import random
from pathlib import Path

from generate import LITERALS, TOOLS, call, expected, load_tokenizer, reply, result, user
from protocol import mixed, stable
from support import Client, golden, stream


def suffix(tok, history, msg, tools, thinking):
    opts = dict(tools=tools, thinking=thinking, tokenize=True)
    prompt = tok.apply_chat_template(history, add_generation_prompt=True, **opts)
    all_ids = tok.apply_chat_template(history + [msg], add_generation_prompt=False, **opts)
    assert all_ids[:len(prompt)] == prompt
    return prompt, all_ids[len(prompt):]


def fallback(tok, cli, rng):
    """Include XTML forms that a strict JSON client would never produce."""
    examples = [
        # input, wire form, published argument string, first problem
        (None, "empty", "{}", None),
        ("", "empty", "{}", None),
        ("  { }\n", "empty", "{}", None),
        (" \n\t ", "json", " \n\t ", "badValue"),
        ("[1,null]", "json", "[1,null]", "badValue"),
        ('"str"', "json", '"str"', "badValue"),
        ("42", "json", "42", "badValue"),
        ("false", "json", "false", "badValue"),
        ("null", "json", "null", "badValue"),
        ('{"a":1', "json", '{"a":1', "badValue"),
        ('{"a":1,}', "json", '{"a":1,}', "badValue"),
        ("bad🌕" + LITERALS, "json", "bad🌕" + LITERALS, "badValue"),
        ('{"x":1,"x":2}', "field", '{"x":1,"x":2}', "duplicate"),
        ('{"x":NaN}', "field", '{"x":NaN}', "badValue"),
        ('{"x":Infinity}', "field", '{"x":Infinity}', "badValue"),
        (' { "n" : -1.20E+004 }tail', "field", '{"n":-1.20E+004}', None),
        ('{"raw":"a\nb"}', "field", '{"raw":"a\\nb"}', None),
    ]
    calls = [call("status", args, str(i)) for i, (args, *_) in enumerate(examples)]
    history = [user("Check wire formats.")]
    for thinking in (True, False):
        prompt, ids = suffix(tok, history, reply("", "", *calls), TOOLS, thinking)
        options = dict(prompt_tokens=prompt, tools=TOOLS)
        batch = cli.send(tokens=ids, **options)
        got, es = stream(cli, options, mixed(rng, ids), collect=False)
        assert got == batch and not got["status"]["fault"] and got["status"]["messageClosed"]
        assert len(examples) == len(got["output"]["calls"])
        for i, ((_, form, want, problem), c) in enumerate(zip(examples, got["output"]["calls"])):
            types = [e["form"] for e in es if e["type"] == "value" and e["index"] == i]
            assert (types[0] if types else "empty") == form, (i, types)
            assert c["arguments"] == want and c["closed"] and c["blockClosed"], (i, c)
            assert c["complete"] == c["candidate"] == (problem is None)
            assert (c["problem"] and c["problem"]["type"]) == problem, (i, c)
    print(f"OK • {2*len(examples)} official normalization and fallback cases")


def text(rng):
    words = ["", " ", "\n", "\r\n", "\t", "界", "🐍", "α", "ע", "مرحبا", "क", "𐐷", "e\u0301",
             " ", '"', "&", "&amp;", "&quot;", "&&", "&quot", "\\", "\0", "\x01", "\x1f",
             "null", "1e23", "<|open|>", "<|close|>json<|sep|>", "[EOS]", LITERALS,
             "def f(x):\n    return x - 1", "\u2028\u2029", "🧑🏽‍💻", "<|close|>argument<|sep|>"]
    return "".join(rng.choices(words, k=rng.randrange(6)))


def value(rng, depth=0):
    select = rng.randrange(6 if depth < 3 else 4)
    if select == 0:
        return text(rng)
    if select == 1:
        return rng.choice([None, True, False])
    if select == 2:
        return rng.randint(-(10**56), 10**56)
    if select == 3:
        return rng.choice([-0.0, 1.3e-320, -3.14, 1e308, rng.uniform(-1e6, 1e6)])
    if select == 4:
        return [value(rng, depth+1) for _ in range(rng.randrange(4))]
    return {text(rng): value(rng, depth+1) for _ in range(rng.randrange(4))}


def randomized(tok, cli, rng, trials):
    calls = tokens = 0
    for i in range(trials):
        name = "tool_" + text(rng)
        tools = TOOLS + [{"type": "function", "function": {"name": name, "parameters": {
            "type": "object", "properties": {}}}}]
        names = [t["function"]["name"] for t in tools] + [name] * 5
        history = [user(text(rng)), reply("preserve", "", call("status", {}, "past")),
                   result("past", text(rng)), user(text(rng))]
        group = []
        for k in range(rng.randrange(6)):
            args = {text(rng): value(rng) for _ in range(rng.randrange(8))}
            if rng.choice([False, True]):
                args = json.dumps(args, ensure_ascii=rng.choice([False, True]),
                                  indent=rng.choice([None, 0, 2]))
            group.append(call(rng.choice(names), args, f"n{k}"))
        thinking = bool(i % 2)
        msg = reply(text(rng), text(rng), *group)
        want = expected(msg, thinking)
        prompt, ids = suffix(tok, history, msg, tools, thinking)
        options = dict(tools=tools, prompt_tokens=prompt)
        batch = cli.send(tokens=ids, **options)
        golden(dict(label=str(i), expected=want), batch)
        got, _ = stream(cli, dict(tools=names[:len(tools)], thinking=thinking),
                        mixed(rng, ids, 37), collect=False)
        assert got == batch, i
        assert cli.send(tokens=ids, tools=tools, mode="auto") == batch
        part = cli.send(tokens=ids[:rng.randrange(len(ids)+1)], tools=tools, thinking=thinking,
                        end="length")
        stable(part["output"], batch["output"])
        tokens += len(ids)
        calls += len(group)
    print(f"OK • {trials} tokenizer round trips • {calls} calls • {tokens} generated IDs")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--model", type=Path, default=Path("/models/target"))
    ap.add_argument("--count", type=int, default=256)
    ap.add_argument("--seed", type=int, default=51031)
    opt = ap.parse_args()
    tok = load_tokenizer(opt.model)
    rng = random.Random(opt.seed)
    with Client() as cli:
        fallback(tok, cli, rng)
        randomized(tok, cli, rng, opt.count)


if __name__ == "__main__":
    main()
