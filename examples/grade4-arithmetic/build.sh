#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lean_bin="${LEAN:-lean}"
build_dir="$project_dir/.lean-build"
mkdir -p "$build_dir"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

cd "$project_dir"
for module in Tasks Arithmetic Methods; do
    "$lean_bin" -o "$build_dir/$module.olean" "$module.lean"
done
"$lean_bin" Examples.lean
"$lean_bin" Graph.lean
./build-ink.sh "$@"
