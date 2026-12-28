#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
library_dir="$(cd -- "$project_dir/../../src/lean" && pwd)"
build_dir="$project_dir/.lean-build"
lean_bin="${LEAN:-lean}"
mkdir -p "$build_dir/Controls"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

declare -A compiled
compile() {
    local module="$1" source_dir="$project_dir" dependency
    if [[ "${compiled[$module]:-}" == yes ]]; then
        return
    fi
    if [[ ! -f "$source_dir/$module.lean" ]]; then
        source_dir="$library_dir"
    fi
    while read -r dependency; do
        if [[ -f "$project_dir/$dependency.lean" || -f "$library_dir/$dependency.lean" ]]; then
            compile "$dependency"
        fi
    done < <(sed -n 's/^import \([^ ]*\).*$/\1/p' "$source_dir/$module.lean")
    (cd "$source_dir" && "$lean_bin" -o "$build_dir/$module.olean" "$module.lean")
    compiled[$module]=yes
}

for source in "$library_dir"/*.lean "$library_dir"/Controls/*.lean; do
    module="${source#"$library_dir/"}"
    compile "${module%.lean}"
done
for module in Examples InkTallyAddition InkSuiteSheets ColumnAddition Divisibility; do
    compile "$module"
done
cd "$project_dir"
"$lean_bin" Graph.lean
