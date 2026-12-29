#!/usr/bin/env bash
# Run from the repository root with local tokenizers and a working SGLang environment.
set -euo pipefail
if [[ $# != 6 && $# != 3 ]]; then
  echo "Usage: $0 SGLANG_CHECKOUT SGLANG_PYTHON {GLM47_DIR | GLIMMER_DIR KIMI_DIR GLM53_DIR DEEPSEEK_DIR}" >&2
  exit 2
fi
sgl=$(realpath "$1")
rev=$(git -C "$sgl" rev-parse --verify "${SGLANG_REV:-HEAD}^{commit}")
out=runs/sgl
if [[ $# == 3 ]]; then
  out="runs/sgl-glm47-${rev:0:9}"
elif [[ -n ${SGLANG_REV:-} ]]; then
  out="runs/sgl-${rev:0:9}"
fi
mkdir -p "$out"
snapshot=$(mktemp -d "$out/source.XXXXXX")
trap 'rm -rf "$snapshot"' EXIT
echo "$rev" | tee "$out/revision"
git -C "$sgl" archive "$rev" rust python | tar -x -C "$snapshot"
mkdir -p "$snapshot/rust/sglang-processor/examples"
cp tests/sgl/check_tools.rs "$snapshot/rust/sglang-processor/examples/"
export CARGO_TARGET_DIR
CARGO_TARGET_DIR=$(realpath -m "${CARGO_TARGET_DIR:-runs/sgl/rust/target}")
(cd "$snapshot/rust" && cargo build --locked -p sglang-processor --no-default-features \
  --features openai,parser,render --example check_tools)
if [[ $# == 3 ]]; then
  lake build glm53
  PYTHONPATH="$PWD/$snapshot/python" uv run --no-project --python "$2" python tests/sgl/glm47.py \
    --model "$3" --driver "$CARGO_TARGET_DIR/debug/examples/check_tools" \
    --output "$out/report.jsonl" | tee "$out/summary"
  exit
fi
lake build glimmer kimi glm53 deepseek
uv run --no-project --with-requirements tests/requirements.txt --with-requirements tests/kimi/requirements.txt \
  python tests/sgl/render.py --glimmer "$3" --kimi "$4" --glm "$5" --deepseek "$6" > "$out/generated.jsonl"
PYTHONPATH="$PWD/$snapshot/python" uv run --no-project --python "$2" python tests/sgl/compare.py \
  --vocab "$4/tiktoken.model" --tokenizer "$6/tokenizer.json" \
  --driver "$CARGO_TARGET_DIR/debug/examples/check_tools" --extra "$out/generated.jsonl" \
  --output "$out/report.jsonl" | tee "$out/summary"
