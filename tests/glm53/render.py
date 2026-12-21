#!/usr/bin/env python3
"""Render local GLM-5.3 chat turns. Expected data comes from the messages.

The only external inputs are the template and the tokenizer. The parser
under test is never called by this generator.
"""
import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from jinja2.sandbox import ImmutableSandboxedEnvironment
from tokenizers import Tokenizer

HERE = Path(__file__).resolve().parent
CORPUS = HERE.parent / "corpus"


def tool(name, params, *, required=(), wrap=True, deferred=False, extra=False):
    schema = dict(type="object", properties=params, additionalProperties=extra)
    if required:
        schema["required"] = list(required)
    function = dict(name=name, parameters=schema, strict=True)
    if deferred:
        function["defer_loading"] = True
    return dict(type="function", function=function) if wrap else function


S = {"type": "string"}
I = {"type": "integer"}
B = {"type": "boolean"}
TOOLS = [
    tool("fs.read", {"path": S, "lines": {"type": "array", "items": I}}, required=["path"]),
    tool("run", {"cmd": S, "cwd": S, "timeout": {"type": "number"}, "wait": B,
                 "env": {"type": "object"}}, required=["cmd"]),
    tool("search", {"query": S, "limit": I}, wrap=False),
    tool("apply_patch", {"patch": S}, required=["patch"], deferred=True),
    tool("status", {}),
    tool("report", {"ids": {"items": I}, "data": {"type": "object"},
                    "ok": B, "empty": {"type": "null"}, "cost": {"type": "number"},
                    "name": S, "optional": {"type": ["string", "null"]},
                    "version": {"anyOf": [S, I]}, "misc": {}}),
    tool("字典", {}, wrap=False, extra=S),
    {"name": "save", "parameters": {
        "$defs": {"path/item": S, "config": {"type": "object", "properties": {
            "tag": {"$ref": "#/$defs/path~1item"}, "id": {"type": "integer"},
            "phase": {"enum": ["1", "2", "3"]}}, "required": ["id"]}},
        "$ref": "#/$defs/config"}},
]


def user(content):
    return dict(role="user", content=content)


def assistant(reasoning, content="", *calls):
    return dict(role="assistant", reasoning_content=reasoning, content=content,
                tool_calls=[dict(id=f"call_{i}", type="function", function=dict(name=n, arguments=a))
                            if i % 2 == 0 else dict(id=f"call_{i}", name=n, arguments=a)
                            for i, (n, a) in enumerate(calls)])


def obs(idx, content):
    return dict(role="tool", tool_call_id=f"call_{idx}", content=content)


def conversations():
    patch = ('*** Begin Patch\n*** Update File: lib/io.py\n@@\n'
             '-    return f.read().strip()\n+    return f.read()\n*** End Patch\n')
    yield "editing", dict(reasoning_effort="high"), [
        dict(role="system", content="Keep edits small. Check behavior before editing."),
        user("读取时丢掉了末尾空格。先定位问题。"),
        assistant("先比对实现与测试。\n", " 我会并行查看实现和测试。 ",
                  ("fs.read", dict(path="lib/io.py", lines=[4, 18])),
                  ("fs.read", dict(path="tests/test_io.py"))),
        obs(1, 'assert read_text(p) == "ok  "'), obs(0, "    return f.read().strip()"),
        assistant("需要加载编辑工具。", "", ("search", dict(query="apply_patch", limit=1))),
        obs(0, [{"type": "tool_reference", "name": "apply_patch"}]),
        assistant("保留尾部空格。", "", ("apply_patch", dict(patch=patch))),
        obs(0, "Applied successfully."),
        assistant("运行回归测试，顺便看一下变更。", "已移除 `.strip()`。",
                  ("run", dict(cmd="python3 -m unittest -v", cwd="./", timeout=15.25,
                               wait=True, env={"LANG": "C.UTF-8", "FLAGS": ["a", "b"]})),
                  ("run", dict(cmd="git diff --check", wait=False)), ("status", {})),
        dict(role="tool", content=[dict(id="call_2", output="clean"),
                                   dict(id="call_1", output=""),
                                   dict(id="call_0", output=[dict(type="text", text="OK")])]),
        assistant("确认测试正常。", "测试通过，读出的文本保留了末尾空格。\n"),
        user([dict(type="text", text="只给出修正后的关键一行"), "，谢谢。"]),
        assistant("", "\n```python\n    return f.read()\n```\n"),
    ]
    yield "types", dict(clear_thinking=True, reasoning_effort="low"), [
        user("保存这些值，不能把文本转成数字。"),
        assistant("Check JSON types 🎯", " 	 ", ("report", {
            "ids": [0, -1, 9007199254740993123456789], "data": {
                "字": "👩🏽‍💻", "values": [None, True, False, {"key": '"\\'}]},
            "ok": False, "empty": None, "cost": -1.234e-22, "name": "null",
            "optional": None, "version": 3, "misc": ["☃", {}, 42]}),
            ("save", {"tag": "01234", "id": 128, "phase": "2"})),
        obs(0, "stored"), obs(1, "saved"),
        assistant("Done.\n", "值已按原类型保存。"),
        user("再处理空键和控制字符。"),
        assistant("Keys and values are literal.", "", ("字典", {
            "": "", "  x\n": " true\t", 'a"b\\c': '"str"', "\x00": "\x01\n\r\b\f\t\x1f",
            "ñ": "e\u0301", "数字": "-1.0e+01", "code": "A &amp; B < C\r\n💡",
            "<think>": "<tool_call></tool_call><arg_key></arg_key><arg_value>"
                         "<think></think><tool_response></tool_response>/nothink",
        }), ("report", {"optional": " false ", "version": "3.1.2", "misc": "  a\n"})),
        obs(0, "ok"), obs(1, "ok"),
        assistant("\n", "完成 🦊\u200d❄️"),
    ]
    yield "history", dict(clear_thinking=True), [
        user("Name the first test suite."),
        dict(role="assistant", content="<think>See test names.</think>  io_test  "),
        user("Now list the status."),
        assistant("No arguments needed.", "", ("status", {}), ("status", {})),
        obs(1, "ok"), obs(0, "ok"),
        assistant("", ""),
    ]
    yield "text", dict(no_tools=True), [
        user("Does text mode preserve formatting?"),
        assistant("Check.\n", "  A\n\nB  \n🙂  中\t文\n/​nothink /nothink <|code_middle|>  "),
        user("And a response with no reasoning?"),
        dict(role="assistant", content="Yes."),
    ]


def coding():
    # Actual source code from the shared library, rendered as GLM arguments.
    code = (CORPUS / "JsonText.lean.txt").read_text()
    other = (CORPUS / "Schema.lean.txt").read_text()
    patch = ("*** Begin Patch\n*** Add File: Scratch.lean\n" +
             "".join("+" + s for s in code.splitlines(keepends=True)) + "*** End Patch\n")
    yield "coding", {}, [
        user("在新文件里复现实验，先给出完整的类型提示实现。"),
        assistant("检查字段与类型对照。", "```lean\n" + other + "```"),
        user("再加上 JSON 识别器，给出补丁并检查构建。"),
        assistant("以原始源码为准。\n", "正在写入识别器。", ("apply_patch", {"patch": patch})),
        obs(0, "ok"),
        assistant("", "", ("run", dict(cmd="lake env lean Scratch.lean", wait=True, timeout=60)),
                  ("fs.read", dict(path="Scratch.lean", lines=[1, 10]))),
        obs(0, "ok"), obs(1, code[:400]),
        assistant("统计文件每一行的长度。", "", ("report", {
            "ids": [len(x) for x in code.splitlines()], "data": {"source": other, "line": 1},
            "misc": [{"file": "Scratch.lean", "chars": len(code), "bytes": len(code.encode())}]})),
        obs(0, "ok"),
        assistant("已校验。", "构建通过，统计结果已保存。"),
    ]


def expected(m):
    content = m["content"]
    reasoning = m.get("reasoning_content", "")
    if "reasoning_content" not in m and "</think>" in content:
        reasoning = content.split("</think>")[0].split("<think>")[-1]
        content = content.split("</think>")[-1]
    calls = []
    for tc in m.get("tool_calls", []):
        fn = tc.get("function", tc)
        calls.append(dict(name=fn["name"], arguments=fn["arguments"]))
    return dict(reasoning=reasoning, content=content.strip(), calls=calls)


@lru_cache(maxsize=1)
def load_renderer(model):
    env = ImmutableSandboxedEnvironment(trim_blocks=True, lstrip_blocks=True,
                                       extensions=["jinja2.ext.loopcontrols"])
    env.filters["tojson"] = json.dumps
    template = env.from_string((model / "chat_template.jinja").read_text())
    tok = Tokenizer.from_file(str(model / "tokenizer.json"))

    return template, tok


def render(model, groups, *, tools=TOOLS):
    template, tok = load_renderer(model)

    def encode(text):
        return tok.encode(text, add_special_tokens=False).ids

    rows = []
    for label, options, history in groups:
        opts = options.copy()
        no_tools = opts.pop("no_tools", False)
        active_tools = [] if no_tools else tools
        for index, msg in enumerate(history):
            if msg["role"] != "assistant":
                continue
            prompt = template.render(messages=history[:index], tools=active_tools,
                                     add_generation_prompt=True, **opts)
            full = template.render(messages=history[:index + 1], tools=active_tools,
                                   add_generation_prompt=False, **opts)
            assert prompt.endswith("<|assistant|><think>") and full.startswith(prompt)
            wire = full[len(prompt):]
            ids = encode(wire)
            assert encode(prompt) + ids == encode(full)
            assert tok.decode(ids, skip_special_tokens=False) == wire
            row = dict(case=f"{label}-{index}", prompt_sha256=hashlib.sha256(prompt.encode()).hexdigest(),
                       tokens=ids, wire=wire, expected=expected(msg))
            if no_tools:
                row["tools"] = []
            rows.append(row)
    return dict(tools=tools, cases=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--model", type=Path, default=Path("/models/target"))
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    for name, groups in [("turns", conversations()), ("coding", coding())]:
        path = HERE / f"{name}.json"
        corpus = render(args.model, groups)
        raw = json.dumps(corpus, ensure_ascii=False, separators=(",", ":")) + "\n"
        if args.check:
            if path.read_text() != raw:
                raise SystemExit(f"fixture mismatch at {path}")
        else:
            path.write_text(raw)
        rows = corpus["cases"]
        print(f"{name}: {len(rows)} turns, {sum(len(r['tokens']) for r in rows)} GLM tokens")


if __name__ == "__main__":
    main()
