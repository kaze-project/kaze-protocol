"""Render K3.1 Pro continuations using only the local checkpoint tokenizer.

Expectations come from assistant messages before rendering. No inference.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORPUS = HERE.parent / "corpus"
ODD = 'tool "A"&quot;&<|sep|>中'
TOOLS = [
    {"type": "function", "function": {"name": name, "parameters": {
        "type": "object", "properties": {k: {"type": t} for k, t in params.items()}}}}
    for name, params in [
        ("read_file", {"path": "string", "start": "integer", "end": "integer"}),
        ("search", {"pattern": "string", "paths": "array", "literal": "boolean"}),
        ("apply_patch", {"patch": "string"}),
        ("write_file", {"path": "string", "content": "string"}),
        ("run_tests", {"argv": "array", "options": "object"}),
        ("status", {}), (ODD, {}),
    ]
]
LITERALS = "<|close|>think<|sep|><|open|>tools<|sep|><|end_of_msg|>"


def call(name, args, key):
    return {"id": key, "type": "function", "function": {"name": name, "arguments": args}}


def reply(reasoning, text, *calls):
    return {"role": "assistant", "reasoning_content": reasoning, "content": text,
            "tool_calls": list(calls)}


def result(key, text):
    return {"role": "tool", "tool_call_id": key, "content": text}


def user(text):
    return {"role": "user", "content": text}


def conversations(coding):
    if coding:
        # Real source text, including a unified diff, a literal marker and
        # a large nested JSON object. No generated code is executed.
        def source(name):
            return (CORPUS / (name + ".lean.txt")).read_text()

        def patch(name):
            body = source(name)
            changed = body.replace("namespace Glimmer", "namespace Demo").replace(
                "end Glimmer", "end Demo")
            return "".join(difflib.unified_diff(
                body.splitlines(True), changed.splitlines(True),
                "a/Glimmer/" + name + ".lean", "b/Demo/" + name + ".lean", n=10000))

        history = [user("把这两个模块移入 Demo，先确认改动范围。")]
        a = reply("需要检查参数分类和转义是否使用了相同的命名空间。\n" + source("Event"),
                  "我先对照两个文件的接口。",
                  call("read_file", {"path": "Glimmer/JsonText.lean", "start": 1}, "r1"),
                  call("read_file", {"path": "Glimmer/Schema.lean"}, "r2"))
        yield "read-pair", True, history, a
        history = history + [a, result("r2", source("Schema")), result("r1", source("JsonText"))]
        a = reply("两个模块都有同名命名空间。保留数值的原始拼写。", "",
                  call("apply_patch", {"patch": patch("JsonText") + patch("Schema")}, "patch"),
                  call("write_file", {"path": "Demo/check.lean", "content":
                       "-- 保留文本 " + LITERALS + "\n" + source("Reader")}, "write"))
        yield "edit-long", True, history, a
        history = history + [a, result("patch", "ok"), result("write", "ok"),
                             user("运行一次测试并收集边界数据")]
        a = reply("the prompt left response open", "Running the checks.\n",
                  call("run_tests", {"argv": ["lake", "test"], "options": {
                      "files": [source("Proof/JsonPrefix"), source("Proof/Attributes")],
                      "env": {"LANG": "zh_CN.UTF-8", "TRACE": None},
                      "matrix": [[n, n % 2 == 0, "🌒", {"size": n*n}] for n in range(96)]
                  }}, "tests"))
        yield "nested-json", False, history, a
        history = history + [a, result("tests", "ok"), user("给出两段代码和说明")]
        a = reply("只展示接口和读入逻辑。", "调用和解析示例\n\n~~~lean\n" +
                  source("Reader") + source("Parser") + "~~~\n\n完成。")
        yield "code-answer", True, history, a
        return

    history = [{"role": "system", "content": "You can use the provided tools."},
               user("检查解析器，注意标记文本 " + LITERALS)]
    a = reply("先看源码。 " + LITERALS, "正在查找 🔎\n",
              call("read_file", {"path": "α/试验.lean", "start": 1, "end": 64}, "opaque:A"),
              call("search", {"pattern": '<|close|>argument<|sep|>"\\\n',
                              "paths": ["a", {"name": "𐐷💫"}], "literal": True}, "opaque:B"))
    yield "parallel", True, history, a
    history = history + [a, result("opaque:B", LITERALS), result("opaque:A", "line 1\nline 2")]
    a = reply("", "", call("status", None, "id0"),
              call("read_file", '{"path":"true","start":1e2,"end":1.50}', "id1"),
              call("read_file", {"path": ""}, "id2"))
    yield "empty-and-repeated", True, history, a
    history = history + [a, result("id0", "ok"), result("id2", ""), result("id1", "ok")]
    a = reply("  \n\t", "结果 " + LITERALS + " 原样显示。\n")
    yield "preserve", True, history, a
    history = history + [a, user("不需要解释，写入补丁。")]
    a = reply("this channel is omitted", "好的🙂",
              call("apply_patch", {"patch": 'a\nb\r\n\t\\\u0000"\b\f\u001f<|end_of_msg|>'}, "p"))
    yield "instruct", False, history, a
    history = history + [a, result("p", "applied"), user("给我结果")]
    yield "instruct-text", False, history, reply(None, LITERALS + " Done")
    yield "empty", False, history, reply(None, "")
    yield "no-content", True, history, reply(None, None)
    yield "quoted-attrs", True, history, reply("test", "test", call(ODD, {
        '"&\n<>\\&amp;&quot;<|sep|>': "null", "": '"ab"', "n": None, "bool": False,
        "number": -12.5, "a": [], "object": {"a": [False, None, 1]}, "普通": "🙂"
    }, "weird"))
    raw = ('{"huge":1234567890123456789012345678901234567890,"d":-0.000E+050,'
           '"x":[0,  1,{"x":"\\u4e2d"}],"code":"a\\n\\ud83d\\udca1",'
           '"y":{ "b" :false, "a":null }}')
    yield "lexemes", True, history, reply("accept literals", "", call(ODD, raw, "ll"))
    yield "parts", True, history, reply("多段", [{"type": "text", "text": "x"},
        {"type": "text", "text": "🌨️\n~~~js\ntrue\n~~~"}])


def quote(x):
    return json.dumps(x, ensure_ascii=False)


def object_text(args):
    """Splice top-level member lexemes independently of the XTML encoder."""
    if args is None or args == "":
        return "{}"
    if isinstance(args, dict):
        return "{" + ",".join(quote(k) + ":" + quote(v) for k, v in args.items()) + "}"
    dec = json.JSONDecoder()
    body = args.strip()
    assert body[0] == "{" and body[-1] == "}"
    body = body[1:-1].lstrip()
    out = []
    while body:
        key, n = dec.raw_decode(body)
        body = body[n:].lstrip()
        assert body[0] == ":"
        body = body[1:].lstrip()
        val, n = dec.raw_decode(body)
        out.append(quote(key) + ":" + (quote(val) if isinstance(val, str) else body[:n]))
        body = body[n:].lstrip()
        if body:
            assert body[0] == ","
            body = body[1:].lstrip()
    return "{" + ",".join(out) + "}"


def expected(assistant, thinking):
    content = assistant["content"] or ""
    if isinstance(content, list):
        content = "".join(x["text"] for x in content)
    calls = []
    for tc in assistant["tool_calls"]:
        fn = tc["function"]
        value = object_text(fn["arguments"])
        source = fn["arguments"]
        assert json.loads(value) == (json.loads(source) if isinstance(source, str) else source or {})
        calls.append({"name": fn["name"], "arguments": value})
    return {"reasoning": (assistant["reasoning_content"] or "") if thinking else "",
            "content": content, "calls": calls}


def generate(tok, coding):
    rows = []
    for label, thinking, history, msg in conversations(coding):
        want = expected(msg, thinking)
        kw = dict(thinking=thinking, tools=TOOLS, tokenize=True)
        prefix = tok.apply_chat_template(history, add_generation_prompt=True, **kw)
        full = tok.apply_chat_template(history + [msg], add_generation_prompt=False, **kw)
        assert full[:len(prefix)] == prefix
        ids = full[len(prefix):]
        assert ids[-4:] == [163588, 2778, 163589, 163586]
        assert prefix[-3:] == [163587, 39964 if thinking else 12092, 163589]
        rows.append(dict(label=label, thinking=thinking, prompt_tail=prefix[-10:],
                         tokens=ids, expected=want))
    return {"tools": TOOLS, "cases": rows}


def load_tokenizer(model):
    os.environ["HF_HUB_OFFLINE"] = "1"
    sys.path.insert(0, str(model.resolve()))
    from tokenization_kimi import TikTokenTokenizer
    return TikTokenTokenizer.from_pretrained(str(model.resolve()), local_files_only=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--model", type=Path, default=Path("/models/target"))
    p.add_argument("--check", action="store_true")
    opt = p.parse_args()
    tok = load_tokenizer(opt.model)
    for coding in (False, True):
        path = HERE / ("coding.json" if coding else "turns.json")
        corpus = generate(tok, coding)
        data = (json.dumps(corpus, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
        if opt.check:
            assert path.read_bytes() == data, f"stale fixture {path}"
        else:
            path.write_bytes(data)
        print(path.name, len(corpus["cases"]), "turns",
              sum(len(x["tokens"]) for x in corpus["cases"]), "tokens",
              hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
