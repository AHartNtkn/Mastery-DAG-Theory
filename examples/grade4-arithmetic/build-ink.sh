#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mastery_dir="${1:-"$project_dir/../.."}"
build_dir="${INK_BUILD_DIR:-"$project_dir/.ink-build"}"
lean_bin="${LEAN:-lean}"
mkdir -p "$build_dir"
build_dir="$(cd -- "$build_dir" && pwd)"
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

declare -A compiled
compile() {
    local source_dir="$1" module="$2" name="${2//./\/}"
    if [[ "${compiled[$module]:-}" == yes ]]; then
        return
    fi
    while read -r dependency; do
        local dependency_file="${dependency//./\/}.lean"
        if [[ -f "$source_dir/$dependency_file" ]]; then
            compile "$source_dir" "$dependency"
        elif [[ -f "$mastery_dir/src/lean/$dependency_file" ]]; then
            compile "$mastery_dir/src/lean" "$dependency"
        fi
    done < <(sed -n 's/^import \([^ ]*\).*$/\1/p' "$source_dir/$name.lean")
    mkdir -p "$(dirname -- "$build_dir/$name.olean")"
    (cd "$source_dir" && "$lean_bin" -o "$build_dir/$name.olean" "$name.lean")
    compiled[$module]=yes
}

compile "$project_dir" InkFactReuse
compile "$project_dir" InkProductReuse
compile "$project_dir" InkAdditionRepresentation
compile "$project_dir" InkJointSharedDisplay
compile "$project_dir" InkBand
compile "$project_dir" InkStandingSuite
compile "$project_dir" InkStandingAddition
compile "$project_dir" InkTallyAddition
compile "$project_dir" InkStandingProduct
compile "$project_dir" InkLcmWorksheet
compile "$project_dir" InkSuiteSheets
