"""Synthetic long turns and process reuse. No model execution or tool execution."""
import argparse

from protocol import Wire
from support import EOM, Client, stream, vocab


def chunks(xs, n):
    for i in range(0, len(xs), n):
        yield xs[i:i+n]


def repeated(cli, w, count):
    ids = w.op("tools")
    for i in range(count):
        ids += w.call(index=str(i+1))
        ids += w.field("k", "number", str(i))
        ids += w.cl("call")
    ids += w.cl("tools") + w.cl("message") + [EOM]
    opts = dict(tools=["f"], mode="tagged")
    final = cli.send(tokens=ids, **opts)
    assert final["status"]["closed"] == count
    assert final["output"]["sealedCount"] == count
    for i, c in enumerate(final["output"]["calls"]):
        assert c["name"] == "f" and c["index"] == i and c["candidate"]
        assert c["arguments"] == '{"k":' + str(i) + "}"
    assert stream(cli, opts, chunks(ids, 257))[0] == final
    print(f"OK • {count} same-name calls in one block • {len(ids)} IDs")


def compare(cli, opts, ids, arguments, success):
    # Only decode the outer transport. The nested value can exceed Python
    # json's recursion depth or the host limit on integer digit count.
    final = cli.send(tokens=ids, **opts)
    call, = final["output"]["calls"]
    assert call["arguments"] == arguments
    assert call["closed"] and call["candidate"] is success
    assert call["complete"] is success and call["blockClosed"]
    assert final["status"]["reason"] == "eom" and final["status"]["fault"] is None
    cli.send("start", **opts)
    pieces = []
    closes = 0
    for part in chunks(ids, 79):
        for e in cli.send("feed", tokens=part)["events"]:
            pieces.append(e.get("arguments", ""))
            if e["type"] == "close":
                closes += 1
                assert e["complete"] is success
    assert closes == 1 and "".join(pieces) == arguments
    assert cli.send("finish", end="cancelled") == dict(events=[], **final)


def deep(cli, w, depth):
    opts = dict(mode="tagged", tools=["f"])
    first = w.op("tools") + w.call()
    last = w.cl("call") + w.cl("tools") + w.cl("message") + [EOM]
    for success in (True, False):
        raw = '{"k":' + "[" * depth + "0" + "]" * (depth - int(not success)) + "}"
        ids = first + w.raw(raw) + last
        compare(cli, opts, ids, raw, success)
        digits = "9" * depth + ("e-" + "3" * depth if success else "e-")
        ids = first + w.field("n", "number", digits) + last
        compare(cli, opts, ids, '{"n":' + digits + "}", success)
    print(f"OK • valid and malformed values at depth {depth} and {depth}-digit numbers")


def keys(cli, w, count):
    body = w.op("tools") + w.call()
    fields = []
    for i in range(count):
        body += w.field(str(i), "boolean", "true")
        fields.append(f'"{i}":true')
    opts = dict(mode="tagged", tools=["f"])
    last = w.cl("call") + w.cl("tools") + w.cl("message") + [EOM]
    compare(cli, opts, body + last, "{" + ",".join(fields) + "}", True)
    body += w.field("0", "string", "x")
    compare(cli, opts, body + last, "{" + ",".join(fields) + ',"0":"x"}', False)
    print(f"OK • {count} distinct keys, then a duplicate of the first")


def reuse(cli, w, count):
    ids = w.op("tools") + w.call() + w.cl("call") + w.cl("tools") + [EOM]
    for n in range(count):
        # Replacing an unfinished or failed generation must also reset its
        # UTF-8 prefix, registry, call counter and optional collector.
        enabled = n % 2 == 0
        cli.send("start", tools=["f"] if enabled else [], mode="tagged")
        cli.send("feed", tokens=ids)
        res = cli.send("finish")
        c, = res["output"]["calls"]
        assert c["index"] == 0 and c["candidate"] == enabled and c["complete"]
        cli.send("start", mode="auto", collect=False)
        cli.send("feed", tokens=[999999] if n % 3 == 0 else w.b(b"x\xf0\x9f"))
    print(f"OK • {count} complete and {count} abandoned turns in a shared process")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--count", type=int, default=512)
    ap.add_argument("--depth", type=int, default=4096)
    args = ap.parse_args()
    if min(args.count, args.depth) <= 0:
        ap.error("count and depth must be positive")
    w = Wire(vocab())
    with Client() as cli:
        repeated(cli, w, args.count)
        keys(cli, w, args.count)
        deep(cli, w, args.depth)
        reuse(cli, w, args.count)


if __name__ == "__main__":
    main()
