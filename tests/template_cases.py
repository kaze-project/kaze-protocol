#!/usr/bin/env python3
"""Render actual prompt/completion pairs and re-tokenize with the supplied model.

The dialogue is an authored coding session. Only the assistant continuation
is extracted. No strings representing protocol headers or ATEM are constructed
here. Dependencies are only required to *regenerate* these golden examples.
"""
import argparse
from functools import lru_cache
import json
import re
from pathlib import Path

from jinja2.sandbox import ImmutableSandboxedEnvironment
from tokenizers import Tokenizer

HERE = Path(__file__).resolve().parent

STR = {"type": "string"}
INT = {"type": "integer"}
BOOL = {"type": "boolean"}


def tool(name, props, required=(), **extra):
    return {"type": "function", "function": {
        "name": name,
        "description": f"Use {name} in the current repository.",
        "parameters": {"type": "object", "properties": props, "required": list(required),
                       "additionalProperties": False, **extra},
    }}


TOOLS = [
    {"type": "namespace", "name": "repo", "description": "Repository operations",
     "tools": [
         tool("read", {"path": STR, "lines": {"type": "array", "items": INT}}, ["path"]),
         tool("apply", {"path": STR, "patch": {"$ref": "#/$defs/Text"}, "dryRun": BOOL,
                        "context": {"type": "object"}, "comment": {"type": ["string", "null"]}},
              ["path", "patch"], **{"$defs": {"Text": STR}}),
     ]},
    tool("shell", {"command": STR, "timeout": INT, "cwd": STR,
                   "env": {"type": "object"}, "label": {"anyOf": [STR, {"type": "null"}]}},
         ["command"]),
    tool("probe", {}),
    tool("echo", {'a & <"\'>': STR, 'value': STR, 'n': {"type": "number"}}),
]


def invoke(i, name, **kwargs):
    return {"type": "function", "id": f"call_{i}", "function": {"name": name, "arguments": kwargs}}


def result(i, body):
    return {"role": "tool", "tool_call_id": f"call_{i}", "content": body}


def assistant(thought, body, *calls):
    return {"role": "assistant", "reasoning_content": thought, "content": body,
            "tool_calls": list(calls)}


def dialogue():
    yield {"role": "system", "content": "Work in the project root. Keep the user informed."}
    yield {"role": "user", "content": "修复计时器的空输入崩溃，并在本机验证。"}
    yield assistant(
        "Inspect the entry point and the tests. 一起检查 🌌",
        "我会先看实现和现有测试。\n",
        invoke(0, "repo.read", path="src/timer.py", lines=[1, 90]),
        invoke(1, "shell", command='python -m pytest -q "tests/test_timer.py"\n',
               timeout=30, cwd=".", env={"LANG": "zh_CN.UTF-8", "WITH": [None, False]}, label=None))
    yield result(0, 'def duration(xs):\n    return xs[-1] - xs[0]\n')
    yield result(1, "2 passed. No empty-input test.")
    yield assistant(
        "The subtraction needs endpoints. Keep the existing path for nonempty inputs.",
        "空输入会访问不存在的元素。我会补上这个分支和回归测试。",
        invoke(2, "repo.apply", path="src/timer.py",
               patch="@@ def duration(xs):\n+    if not xs:\n+        return 0\n     return xs[-1] - xs[0]\n",
               dryRun=False, context={"old": [1, 1], "flags": {"tests": True}}, comment="1984"),
        invoke(3, "repo.apply", path="tests/test_timer.py",
               patch="@@\n+def test_empty():\n+    assert duration([]) == 0\n", dryRun=False))
    yield result(2, "Updated src/timer.py.")
    yield result(3, "Updated tests/test_timer.py.")
    yield assistant("Run the focused suite.", "",
                    invoke(4, "shell", command="python -m pytest -q", timeout=60),
                    invoke(5, "probe"))
    yield result(4, "3 passed in 0.01s")
    yield result(5, "No unexpected changes.")
    yield assistant("Check the reported test count.", "空输入现在返回 `0`。三个测试都已通过。✅")
    yield {"role": "user", "content": "再帮我检查字符串边界。"}
    yield assistant("Keep string whitespace and escape names.", "正在检查。",
                    invoke(6, "echo", **{'a & <"\'>': '  true ', 'value': '"line 1"\n\tline 2\\a\n', 'n': -1.25}))
    yield result(6, "Received.")
    yield assistant("", "换行和空格均已保留。")


def coding_dialogue():
    """Long coding inputs from a fixed snapshot of the Lean source."""
    root = HERE / "corpus"

    def source(name):
        return (root / (name + ".lean.txt")).read_text()

    def add_file(name):
        path = f"Glimmer/{name}.lean"
        lines = source(name).splitlines()
        patch = f"--- /dev/null\n+++ b/{path}\n@@ -0,0 +1,{len(lines)} @@\n"
        return patch + "".join("+" + line + "\n" for line in lines)

    yield {"role": "system", "content": "Write Lean 4 code. Keep patches and tests separate."}
    yield {"role": "user", "content": "Add the incremental reader and the schema-aware event sink."}
    yield assistant(
        "Implement the state transitions first. Preserve the distinction between raw data and JSON. "
        "Use a single writer per turn and keep only the active field's undecided characters. "
        "The public API will support direct folds and per-batch events.",
        "我会把读取和参数输出拆开，最后用相同的 token 检查流式与批处理结果。\n",
        *[invoke(i, "repo.apply", path=f"Glimmer/{name}.lean", patch=add_file(name),
                 dryRun=False, comment=None) for i, name in enumerate(["Reader", "Emit", "Parser"])])
    for i in range(3):
        yield result(i, "Applied.")
    yield {"role": "user", "content": "Prepare an update to JSON validation and include the interfaces it uses."}
    context = {"language": "lean", "context": [
        {"name": name, "lines": source(name).splitlines(), "readOnly": True}
        for name in ["Event", "Result", "Input", "Utf8"]], "flags": [None, True, False, 10]}
    yield assistant(
        "The recognizer needs a stack for containers and finite states for number and string syntax.",
        "我会在补丁里加入 JSON 识别逻辑，并附上接口定义。",
        invoke(3, "repo.apply", path="Glimmer/JsonText.lean", patch=add_file("JsonText"),
               dryRun=True, context=context))
    yield result(3, "Patch applies cleanly.")
    yield assistant("Run the target tests and check that the native binary links.", "",
                    invoke(4, "shell", command="lake build glimmer && lake test", timeout=120))
    yield result(4, "OK")
    yield assistant(
        "Report the interface and include the small complete implementation requested by the reviewer.",
        "检查通过。下面给出调用接口和 UTF-8 解码器的代码。\n\n" +
        "\n\n".join(f"### {n}.lean\n\n```lean\n{source(n)}```" for n in ["Parser", "Utf8"]))


def boundary_dialogue():
    """EOM alone is not an EOS token. A user message may also be empty."""
    yield {"role": "user", "content": "审阅运行结果。"}
    yield assistant("Compare the outputs. Keep this literal to=user", "")
    yield {"role": "user", "content": "告诉我进度。"}
    yield {**assistant("", "正在比较两个文件。 to=check"), "recipient": "commentary"}
    yield {"role": "user", "content": "现在可以结束了。"}
    yield assistant("", "")


@lru_cache(maxsize=1)
def load_renderer(model):
    template = (model / "chat_template.jinja").read_text()
    # HF's generation extension tracks token spans and otherwise emits the body.
    template = re.sub(r"\{%-?\s*(?:end)?generation\s*-?%\}", "", template)
    env = ImmutableSandboxedEnvironment(trim_blocks=True, lstrip_blocks=True)
    env.filters["tojson"] = lambda v, **kw: json.dumps(v, ensure_ascii=False, **kw)

    def fail(message):
        raise ValueError(message)

    env.globals["raise_exception"] = fail
    compiled = env.from_string(template)
    tok = Tokenizer.from_file(str(model / "tokenizer.json"))

    return compiled, tok


def render_cases(model, dialogue_fn=dialogue, tools=TOOLS):
    compiled, tok = load_renderer(model)

    def render(messages, prompt):
        return compiled.render(messages=messages, tools=tools, add_generation_prompt=prompt,
                               bos_token="<|begin_of_text|>", current_date="2026-05-03")

    examples = []
    messages = []
    for m in dialogue_fn():
        if m["role"] == "assistant":
            prompt = render(messages, True)
            whole = render([*messages, m], False)
            assert whole.startswith(prompt)
            continuation = whole[len(prompt):]
            prefix_ids = tok.encode(prompt, add_special_tokens=False).ids
            full_ids = tok.encode(whole, add_special_tokens=False).ids
            assert full_ids[:len(prefix_ids)] == prefix_ids
            ids = full_ids[len(prefix_ids):]
            assert tok.decode(ids, skip_special_tokens=False) == continuation
            expected = {"reasoning": m["reasoning_content"], "content": m["content"],
                        "calls": [tc["function"] for tc in m["tool_calls"]]}
            examples.append({"turn": len(examples), "history": len(messages),
                             "wire": continuation, "tokens": ids, "expected": expected})
        messages.append(m)
    return {"tools": tools, "cases": examples}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", type=Path, default=Path("/models/glimmer"))
    ap.add_argument("--check", action="store_true")
    kind = ap.add_mutually_exclusive_group()
    kind.add_argument("--coding", action="store_true", help="use longer source-code patches and nested arguments")
    kind.add_argument("--boundaries", action="store_true", help="EOM-only messages and empty user answer")
    args = ap.parse_args()
    if args.coding:
        path, generator = HERE / "coding.json", coding_dialogue
    elif args.boundaries:
        path, generator = HERE / "boundaries.json", boundary_dialogue
    else:
        path, generator = HERE / "turns.json", dialogue
    data = render_cases(args.model, generator)
    if args.check:
        assert data == json.loads(path.read_text())
    else:
        path.write_text(json.dumps(data, ensure_ascii=False, indent=None if args.coding else 2) + "\n")
    sizes = [len(c["tokens"]) for c in data["cases"]]
    print(f"Matched template and ByteLevel tokenizer for {len(sizes)} continuations: {sizes}")


if __name__ == "__main__":
    main()
