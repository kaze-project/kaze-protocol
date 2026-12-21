#!/usr/bin/env bash
# Run from the repository root with local tokenizers and a working SGLang environment.
set -euo pipefail
if [[ $# != 6 ]]; then
  echo "Usage: $0 SGLANG_CHECKOUT SGLANG_PYTHON GLIMMER_DIR KIMI_DIR GLM_DIR DEEPSEEK_DIR" >&2
  exit 2
fi
sgl=$(realpath "$1")
out=runs/sgl
mkdir -p "$out"
snapshot=$(mktemp -d "$out/source.XXXXXX")
trap 'rm -rf "$snapshot"' EXIT
rev=$(git -C "$sgl" rev-parse HEAD)
echo "$rev" | tee "$out/revision"
git -C "$sgl" archive "$rev" rust python | tar -x -C "$snapshot"
mkdir -p "$snapshot/rust/sglang-processor/examples"
cp tests/sgl/check_tools.rs "$snapshot/rust/sglang-processor/examples/"
export CARGO_TARGET_DIR="$PWD/$out/rust/target"
(cd "$snapshot/rust" && cargo build --locked -p sglang-processor --no-default-features \
  --features openai,parser,render --example check_tools)
lake build glimmer kimi glm53 deepseek
uv run --no-project --with-requirements tests/requirements.txt --with-requirements tests/kimi/requirements.txt \
  python tests/sgl/render.py --glimmer "$3" --kimi "$4" --glm "$5" --deepseek "$6" > "$out/generated.jsonl"
PYTHONPATH="$PWD/$snapshot/python" uv run --no-project --python "$2" python tests/sgl/compare.py \
  --vocab "$4/tiktoken.model" --tokenizer "$6/tokenizer.json" \
  --driver "$CARGO_TARGET_DIR/debug/examples/check_tools" --extra "$out/generated.jsonl" \
  --output "$out/report.jsonl" | tee "$out/summary"
