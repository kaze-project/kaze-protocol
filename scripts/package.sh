#!/bin/sh
# Build a source archive and a matching native archive using GNU tar.
set -eu
cd "$(dirname "$0")/.."
out=${1:-dist}
mkdir -p "$out"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
src="kaze-protocol-lean"
native="kaze-protocol-$(uname -s | tr '[:upper:]' '[:lower:]')-$(uname -m)"
lake build
mkdir -p "$build/$src"
tar --exclude='tests/vllm' --exclude='differential.py' --exclude='tests/generated.py' --exclude='__pycache__' --exclude='*.pyc' -cf "$build/files.tar" \
    .gitignore lean-toolchain lakefile.toml lake-manifest.json \
    *.lean README.md README.zh-CN.md Kaze Glimmer Kimi KimiChecks Glm53 DeepSeek \
    data/*.bpe data/LICENSE data/*NOTICE docs examples scripts tests
tar -xf "$build/files.tar" -C "$build/$src"
pack_archive() {
    tar --sort=name --owner=0 --group=0 --numeric-owner --mtime='@0' \
        -C "$build" -czf "$out/$1.tar.gz" "$1"
}
pack_archive "$src"
mv "$build/$src" "$build/$native"
mkdir -p "$build/$native/bin" "$build/$native/licenses/lean"
for exe in glimmer kimi glm53 deepseek; do
    cp ".lake/build/bin/$exe" "$build/$native/bin/"
done
prefix=$(lean --print-prefix)
cp "$prefix/LICENSE" "$prefix/LICENSES" "$build/$native/licenses/lean/"
pack_archive "$native"
(cd "$out" && sha256sum "$src.tar.gz" "$native.tar.gz" > SHA256SUMS)
