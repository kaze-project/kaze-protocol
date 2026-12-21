#!/bin/sh
# Run in the checkout or an extracted source archive. Model data is optional.
set -eu
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [local-tokenizer-directory]" >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then model=$(cd "$1" && pwd); fi
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

lake build Glm53 glm53 glm53_test glm53_bench
lake exe glm53_test
lake env lean scripts/AuditGlm53.lean
lake env leanchecker Glm53
lake env lean --run examples/glm53/Use.lean
python3 examples/glm53/consume.py
python3 examples/glm53/consume.py --cut
python3 tests/glm53/protocol.py --full
.lake/build/bin/glm53_bench coding stream 1 2

if [ "$#" -eq 1 ]; then
    python3 scripts/export_glm53.py --check "$model"
    python3 tests/glm53/vocabulary.py --model "$model"
    python3 tests/glm53/render.py --check --model "$model"
    python3 tests/glm53/generated.py --model "$model"
else
    python3 tests/glm53/vocabulary.py
fi
