"""Render the same typed tool calls with four official local templates."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import template_cases as muse
from deepseek import fixtures as ds
from glm53 import render as glm
from kimi import generate as kimi


def cases():
    big = 9007199254740993123456789
    for i, value in enumerate(
        [
            "abc",
            "",
            "1984",
            "  true ",
            "false",
            "null",
            "[]",
            "{}",
            '"quoted"',
            "  line 1\nline 2\t",
            "你好🚀",
            'a\\b"c',
            "1e2",
        ]
    ):
        yield f"string-{i}", {"text": value}
    for i, key in enumerate(
        [
            "x&y",
            " x ",
            "a<b",
            "x&amp;y",
            "中文",
            "x.y",
            "file path",
            "file-path",
            "file_path",
            "a:b",
        ]
    ):
        yield f"key-{i}", {key: "ok"}
    for i, value in enumerate(
        [
            True,
            False,
            0,
            -7,
            1.25,
            big,
            [big],
            {"id": big},
            [1, None, "a"],
            {"nested": [True, {"n": 3}]},
        ]
    ):
        yield f"typed-{i}", {"value": value}
    for i, value in enumerate(
        ["<|close|>argument<|sep|>", "<|sep|>", "</arg_value>", "</atem:parameter>"]
    ):
        yield f"literal-{i}", {"pattern": "a" + value + "b"}
    args = {"path": "file.py", "count": 12, "dry": False}
    yield "ordered", args
    yield "reversed", dict(reversed(list(args.items())))
    yield "empty", {}


def generate(args):
    refs = ds.load_reference(args.deepseek)
    tok = kimi.load_tokenizer(args.kimi)
    kinds = {
        str: "string",
        bool: "boolean",
        int: "integer",
        float: "number",
        list: "array",
        dict: "object",
    }
    for label, obj in cases():
        props = {k: {"type": kinds[type(v)]} for k, v in obj.items()}
        tools = [muse.tool("echo", props, props.keys())]
        user = {"role": "user", "content": "Check the arguments."}
        message = muse.assistant("Plan.", "", muse.invoke(0, "echo", **obj))
        history = [user, message]
        gl = muse.render_cases(args.glimmer, lambda history=history: history, tools)["cases"][0]
        gm = glm.render(args.glm, [(label, {}, history)], tools=tools)["cases"][0]
        rows = [{"role": "system", "content": "Use tools.", "tools": tools}, *history]
        deep = next(ds.render(rows, "thinking", "encoding", refs))
        opts = {"thinking": True, "tools": tools, "tokenize": True}
        pre = tok.apply_chat_template([user], add_generation_prompt=True, **opts)
        full = tok.apply_chat_template(history, add_generation_prompt=False, **opts)
        assert full[: len(pre)] == pre
        km = {"tokens": full[len(pre) :], "thinking": True}
        for model, row in [
            ("glimmer", gl),
            ("glm53", gm),
            ("deepseek", deep),
            ("kimi", km),
        ]:
            row.update(
                label=label,
                tools=tools,
                expected={"calls": [{"name": "echo", "arguments": obj}]},
            )
            yield model, row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["glimmer", "glm", "deepseek", "kimi"]:
        parser.add_argument("--" + name, required=True, type=Path)
    for item in generate(parser.parse_args()):
        print(json.dumps(item, ensure_ascii=False))
