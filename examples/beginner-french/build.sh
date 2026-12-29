#!/usr/bin/env bash
# Checks this example and the parts of the library that it uses. Takes about a minute.
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library_dir="$(cd -- "$project_dir/../../src/lean" && pwd)"
build_dir="$project_dir/.lean-build"
lean_bin="${LEAN:-lean}"
mkdir -p "$build_dir"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

for module in Board Looks DataRepresentation TaskContract Machine Filling Effort Helping; do
    (cd "$library_dir" && "$lean_bin" -o "$build_dir/$module.olean" "$module.lean")
done
for module in Verbs Skills; do
    (cd "$project_dir" && "$lean_bin" -o "$build_dir/$module.olean" "$module.lean")
done
