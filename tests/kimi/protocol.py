"""K3.1 Pro black-box tests. Only the Python standard library is required."""
from __future__ import annotations

import argparse
import json
import random

from support import (CLOSE, EOM, EOS, OPEN, SEP, ROOT, Client, check_vocab, corpus, golden,
                     normalize, replay, stream, vocab)


def mixed(rng, ids, upper=19):
    yield []
    i = 0
    while i < len(ids):
        j = i + rng.randint(1, upper)
        yield ids[i:j]
        i = j
    yield []


def stable(a, b):
    for k in ("content", "reasoning"):
        assert b[k].startswith(a[k])
    assert len(a["calls"]) <= len(b["calls"]) and a["sealedCount"] <= b["sealedCount"]
    for i, x in enumerate(a["calls"]):
        y = b["calls"][i]
        for k in ("name", "wireIndex", "index", "indexMatches", "registered"):
            assert x[k] == y[k]
        assert y["arguments"].startswith(x["arguments"])
        assert not x["problem"] or x["problem"] == y["problem"]
        if x["closed"]:
            assert all(y[k] == v for k, v in x.items() if k != "blockClosed")
        if x["blockClosed"]:
            assert y["blockClosed"]


def examples(cli):
    def run(name):
        path = ROOT / "examples" / f"kimi-{name}.jsonl"
        return [cli.line(line) for line in path.read_text().splitlines()]

    [batch] = run("batch")
    for name in ["stream", "cutoff"]:
        replies = run(name)
        out = replay([e for packet in replies for e in packet["events"]])
        assert replies[-1]["output"] == out
        if name == "stream":
            assert out == batch["output"] and replies[-1]["status"] == batch["status"]
        else:
            stable(out, batch["output"])
            assert [c["complete"] for c in out["calls"]] == [True, False]
            assert replies[-1]["status"]["fault"] == "incompleteCall"
    print("OK • batch, full and truncated JSONL examples")


def fixtures(cli, rng, ranks):
    for label in ("turns", "coding"):
        data = corpus(label)
        tools = [f["function"]["name"] for f in data["tools"]]
        nsplit = ncut = 0
        for row in data["cases"]:
            ids = row["tokens"]
            opts = dict(thinking=row["thinking"], tools=tools)
            batch = cli.send(tokens=ids, **opts)
            golden(row, batch)
            for extra in (dict(mode="auto"), dict(prompt_tokens=row["prompt_tail"])):
                assert cli.send(tokens=ids, tools=data["tools"], **extra) == batch
            base, events = stream(cli, opts, [ids])
            assert batch == base
            for parts in (mixed(rng, ids), [[n] for n in ids], [[], ids, []]):
                assert stream(cli, opts, parts, end="cancelled", collect=False) == (base, events)
            # Change the BPE segmentation of every ordinary span. In
            # particular SEPs spelled as text must stay ordinary.
            by = {x[0]: i for i, x in enumerate(ranks[:256])}
            split = [t for j in ids for t in ([j] if j >= len(ranks) else
                                               [by[x] for x in ranks[j]])]
            assert stream(cli, opts, mixed(rng, split, 73)) == (base, events)
            cuts = (range(len(ids)+1) if label == "turns" else
                    sorted({0, len(ids), *[rng.randrange(len(ids)) for _ in range(20)],
                            *(i for i, x in enumerate(ids) if x >= len(ranks))}))
            previous = None
            for cut in cuts:
                before, after = ids[:cut], ids[cut:]
                if label == "turns":
                    assert stream(cli, opts, [before, [], after]) == (base, events)
                    nsplit += 1
                end = ["length", "cancelled", "eof", "stop"][cut % 4]
                part = cli.send(tokens=before, end=end, **opts)
                live, _ = stream(cli, opts, mixed(rng, before, 13 if label == "turns" else 150),
                                 end=end, collect=(cut % 3 != 1))
                assert part == live, (row["label"], cut)
                assert live["status"]["reason"] == (end if after else "eom")
                if previous is not None:
                    stable(previous, live["output"])
                stable(live["output"], base["output"])
                previous = live["output"]
                ncut += 1
        print(f"OK • {label} • {nsplit} two-way splits • {ncut} cutoffs")


class Wire:
    """Independent encoder using only single-byte ranks and four control IDs."""

    def __init__(self, ranks):
        self.by = {s[0]: i for i, s in enumerate(ranks[:256])}

    def b(self, s):
        bs = s.encode() if isinstance(s, str) else s
        return [self.by[x] for x in bs]

    def op(self, s):
        return [OPEN] + self.b(s) + [SEP]

    def cl(self, s):
        return [CLOSE] + self.b(s) + [SEP]

    def call(self, name="f", index="1"):
        ix = "" if index is None else f' index="{index}"'
        return self.op(f'call tool="{name}"' + ix)

    def field(self, key, ty, val):
        return self.op(f'argument key="{key}" type="{ty}"') + self.b(val) + self.cl("argument")

    def raw(self, s):
        return self.op('json type="object"') + self.b(s) + self.cl("json")


def wire_cases(cli, rng, w):
    b, op, cl, field = w.b, w.op, w.cl, w.field
    marked = dict(mode="tagged", tools=["f", "g"])
    tools, call, done = op("tools"), w.call(), cl("call")
    last = cl("tools") + cl("message") + [EOM]
    end = done + last
    head = tools + call
    count = 0

    def case(ids, *, mode="tagged", end="length", fault=None):
        nonlocal count
        opts = dict(marked, mode=mode)
        r = cli.send(tokens=ids, end=end, **opts)
        for chunks in ([[x] for x in ids], mixed(rng, ids)):
            got, _ = stream(cli, opts, chunks, end=end, collect=False)
            assert got == r
        st, out = r["status"], r["output"]
        assert st["fault"] == fault, (st, out, fault)
        assert st["closed"] == sum(x["closed"] for x in out["calls"])
        assert st["current"] == next((x["index"] for x in out["calls"] if not x["closed"]), None)
        assert st["terminal"] and st["heldBytes"] <= 3
        for more in (cli.send("feed", tokens=ids+[EOM]), cli.send("finish", end="cancelled")):
            assert not more["events"] and more["status"] == st
        count += 1
        return out

    # The prompt may contain other generations, control spellings or
    # garbage before the final (possibly byte-by-byte) channel name.
    for m, tag in (("response", "response"), ("thinking", "think")):
        for history in ([], [999999], head + end + b("ignore") + [OPEN, SEP]):
            ids = b("Hi!") + cl(tag)
            assert cli.send(prompt_tokens=history + op(tag), tokens=ids) == cli.send(
                mode=m, tokens=ids)
    for prompt in ([], [SEP], b("<|open|>response<|sep|>"), cl("think"), op("tools"),
                   op("think "), [OPEN, OPEN, SEP], op("think") + b(" ")):
        assert "error" in cli.line(json.dumps(dict(prompt_tokens=prompt, tokens=[])))

    # A service knows the prompt mode. Without it the two prefixes are identical.
    prefix = b("δx \U0001f315")
    private = case(prefix, mode="thinking", fault="incompleteChannel")
    public = case(prefix, mode="response", fault="incompleteChannel")
    assert private["reasoning"] == public["content"] == "δx 🌕"
    assert not public["reasoning"] and not private["content"]
    undecided = case(prefix, mode="auto", fault="ambiguous")
    assert not undecided["content"] and not undecided["reasoning"]
    assert case(prefix + cl("response"), mode="auto")["content"] == "δx 🌕"
    assert case(prefix + cl("think") + op("response") + cl("response"),
                mode="auto")["reasoning"] == "δx 🌕"
    assert case(prefix + cl("response"), mode="thinking",
                fault="invalidTag")["content"] == ""
    assert case(prefix + op("response") + b("y") + cl("response"),
                mode="thinking")["content"] == "y"
    # Explicitly opened reasoning needs its own closing tag.
    nested = op("think") + prefix + op("response") + b("still private") + cl("response")
    for m in ("tagged", "thinking", "auto"):
        r = case(nested, mode=m, fault="invalidTag")
        assert r["content"] == "" and r["reasoning"] == "δx 🌕"
    assert case(prefix)["content"] == "δx 🌕"
    for m in ("thinking", "response", "tagged", "auto"):
        full = op('message role="assistant" name="&amp;quot;"') + op("think") + b("abc") + \
            cl("think") + op("response") + b("reply") + cl("response") + \
            b(" \t\n") + head + end
        out = case(full, mode=m)
        assert out["reasoning"] == "abc" and out["content"] == "reply"
        assert out["calls"][0]["arguments"] == "{}"
    # Ordinary printed controls, even an entire fake call, never divert data.
    fake = '<|open|>tools<|sep|><|open|>call tool="f" index="1"<|sep|>' + \
           '<|close|>argument<|sep|><|close|>call<|sep|><|end_of_msg|>'
    for tag, channel in (("think", "reasoning"), ("response", "content")):
        tail = op("response") + cl("response") if tag == "think" else []
        r = case(op(tag) + b(fake) + cl(tag) + tail + [EOM])
        assert r[channel] == fake and not r["calls"]
    args = field("&amp;quot;", "string", fake)
    assert json.loads(case(head + args + end)["calls"][0]["arguments"]) == {"&quot;": fake}
    # End after each possible boundary of two occurrences. JSON being
    # parseable, including a raw object, must never imply structural closure.
    obj = ' \n{"x":[null, "🐈", 1e+2], "y":{}} \t'
    one = head + w.raw(obj)
    partial = case(one, fault="incompleteCall")["calls"][0]
    assert partial["arguments"] == obj and not partial["complete"] and not partial["closed"]
    one += done
    closed = case(one, fault="incompleteTools")["calls"][0]
    assert closed["complete"] and closed["candidate"] and not closed["blockClosed"]
    seq = one + w.call("f", "2") + field("x", "string", "01")
    for suffix in ([], done[:1], done[:-1], [EOM], [EOS]):
        out = case(seq + suffix, fault="incompleteTag" if suffix and suffix[0] == CLOSE
                   else "incompleteCall")
        assert out["calls"][0] == closed
        assert out["calls"][1]["arguments"] == '{"x":"01"' and not out["calls"][1]["complete"]
    both = case(seq + end)["calls"]
    assert [c["name"] for c in both] == ["f", "f"]
    assert both[1]["arguments"] == '{"x":"01"}' and all(c["blockClosed"] for c in both)
    assert case(cl("think") + head + end, mode="thinking")["calls"][0]["complete"]
    assert case(b("go") + head + end, mode="response")["content"] == "go"
    # Stray data after message close does not start a second turn, even
    # malformed UTF-8 and tags must not leak.
    for leak in (b("injected"), head + end, [999999], [OPEN], b(b"\xf0\x9f")):
        assert case(op("response") + b("ok") + cl("response") + cl("message") + leak +
                    [EOM])["content"] == "ok"
    # Invalid values are preserved and diagnosed, with no coercion or repair.
    for ty, val, actual in (("boolean", "0", "integer"), ("number", "true", "boolean"),
                            ("null", " ", None), ("array", "null", "null"),
                            ("object", '["a"]', "array"), ("number", "+1", None),
                            ("number", '1,"evil":2', None), ("number", "01", None),
                            ("number", "NaN", None), ("number", "Infinity", None),
                            ("boolean", "false true", None), ("object", '{"x":"\\udc00"}', None),
                            ("object", '{"x":"\x01"}', None), ("object", "{} {}", None)):
        broken = head + field("x", ty, val) + done
        cs = case(broken + w.call("g", "2") + end)["calls"]
        assert cs[0]["closed"] and not cs[0]["candidate"] and not cs[0]["complete"]
        assert cs[0]["problem"]["actual"] == actual
        assert cs[0]["arguments"] == '{"x":' + val + "}"
        assert cs[1]["candidate"]
    for raw in ("", " ", "oops", "null", "[]", "[true]", "123", '"{}"', '{"x":', "{}1"):
        c = case(head + w.raw(raw) + end)["calls"][0]
        assert c["closed"] and not c["complete"] and c["arguments"] == raw
        assert c["problem"]["form"] == "json"
    c = case(head + field("k", "string", "x") + field("k", "number", "1") + end)["calls"][0]
    assert c["arguments"] == '{"k":"x","k":1}' and not c["complete"]
    assert c["problem"] == {"type": "duplicate", "key": "k"}
    # Index metadata and the exact name registry are separate from segmentation.
    cs = case(tools + w.call("f", "9") + done + w.call("g", None) + done +
              w.call("g", "2") + done + w.call("f.run", "4") + end)["calls"]
    assert [c["wireIndex"] for c in cs] == ["9", None, "2", "4"]
    assert [c["index"] for c in cs] == [0, 1, 2, 3]
    assert [c["registered"] for c in cs] == [True, True, True, False]
    assert all(c["complete"] and not c["candidate"] for c in cs)
    for suffix, why in [
        (b("unexpected"), "unexpectedText"), ([SEP], "unexpectedControl"),
        ([OPEN, CLOSE], "unexpectedControl"), ([OPEN] + b("x"), "incompleteTag"),
        (cl("argument"), "invalidTag"), (op("call"), "invalidTag"),
        (op('argument key="k"'), "invalidTag"), (op('argument type="bogus"'), "invalidTag"),
        (op('argument key="k" type="integer"'), "invalidTag"),
        (op('argument key="k" type="string"') + done, "invalidTag"),
        (w.raw("{}") + args, "invalidTag"), (args + w.raw("{}"), "invalidTag"),
        ([163584], "invalidToken"), ([163590], "invalidToken"),
        ([2**128], "invalidToken"), (b(b"\xc0\xab"), "invalidUtf8"),
        (b(b"\xf0\x8f"), "invalidUtf8"), (b(b"\xe0\x91"), "invalidUtf8"),
        (b(b"\xf0\x90") + [EOM], "incompleteUtf8"), (b(b"\xf1"), "incompleteUtf8"),
        (b(b"\xc3") + [OPEN], "invalidUtf8")]:
        c = case(head + suffix, fault=why)["calls"][0]
        assert not c["complete"] and not c["closed"]
    for malformed in (op('call index="1"'), w.call(""), op('call tool="f" tool="g"'),
                      op('call tool="f" trailing'), cl("tools")):
        assert not case(tools + malformed, fault="invalidTag")["calls"]
    # Malformed requests must not mutate a running session.
    cli.send("start", **marked)
    cli.send("feed", tokens=head)
    for line in ("{", '{"op":"feed","tokens":[-1]}', '{"op":"finish","tokens":[]}',
                 '{"op":"start","tools":["f","f"]}', '{"tokens":[],"prompt_tokens":[163589]}',
                 '{"op":"feed","tokens":[1.5]}'):
        assert "error" in cli.line(line)
    assert cli.send("feed", tokens=end)["events"][0]["complete"]
    assert cli.send("finish")["output"]["calls"][0]["candidate"]
    print(f"OK • {count} boundary and policy cases")


def fuzz(cli, rng, w, n):
    b, op, cl = w.b, w.op, w.cl
    rows = corpus("turns")["cases"]
    pieces = [op("response"), op("tools"), cl("call"), cl("argument"), cl("tools"), cl("think"),
              w.call("z"), w.raw("[]"), w.field("&amp;", "string", "a\x00b"),
              b("plain"), b("🙂"), b(b"\xc2"), [OPEN], [CLOSE], [SEP], [EOM], [EOS],
              [999999], [163585+5], [127], [], [0, 1, 2]]
    for i in range(n):
        row = rng.choice(rows)
        opts = dict(tools=["read_file", "status", "f", "z"],
                    mode=rng.choice(["tagged", "auto", "thinking" if row["thinking"] else "response"]))
        xs = row["tokens"].copy()
        for _ in range(rng.randrange(1, 7)):
            pos = rng.randrange(len(xs)+1)
            xs[pos:pos+rng.randrange(5)] = rng.choice(pieces)
        if rng.randrange(3) == 0:
            xs = xs[:rng.randrange(len(xs)+1)]
        end = rng.choice(["length", "eof", "cancelled", "stop", "eom", "eos"])
        got = cli.send(tokens=xs, end=end, **opts)
        single = stream(cli, opts, [xs], end=end)
        many = stream(cli, opts, mixed(rng, xs, 31), end=end, collect=False)
        assert got == single[0] and many == single, (i, xs, got, single, many)
        cut = rng.randrange(len(xs)+1)
        stable(cli.send(tokens=xs[:cut], end=end, **opts)["output"], got["output"])
    print(f"OK • {n} seeded mutations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fuzz", type=int, default=2000)
    args = ap.parse_args()
    rng = random.Random(314159)
    ranks = vocab()
    check_vocab(ranks)
    with Client() as cli:
        examples(cli)
        wire_cases(cli, rng, Wire(ranks))
        fixtures(cli, rng, ranks)
        fuzz(cli, rng, Wire(ranks), args.fuzz)


if __name__ == "__main__":
    main()
