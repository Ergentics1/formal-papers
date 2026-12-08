#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Idempotent workspace bootstrapper for Formal Papers / PaperLib (`Mathlib -> TauCeti -> PaperLib`).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN="$(tr -d '[:space:]' < "$REPO_ROOT/lean-toolchain")"
TOOLCHAIN_DIR="$HOME/.elan/toolchains/${TOOLCHAIN//\//--}"
export ELAN_TOOLCHAIN="$TOOLCHAIN"
export PATH="/usr/local/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
[[ -d "${TOOLCHAIN_DIR/:/---}/bin" ]] && export PATH="${TOOLCHAIN_DIR/:/---}/bin:$PATH"

mkdir -p "$REPO_ROOT/.lake"

MATHLIB_MARKER="$REPO_ROOT/.lake/packages/mathlib/Mathlib.lean"
OLEAN_MARKER="$REPO_ROOT/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Push.olean"
TAUCETI_MARKER="$REPO_ROOT/.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti.olean"
META_OLEAN="$REPO_ROOT/.lake/build/lib/lean/PaperLib/Meta.olean"
LINTERS_OLEAN="$REPO_ROOT/.lake/build/lib/lean/PaperLib/Meta/Linters.olean"
LINTER_BIN="$REPO_ROOT/.lake/build/bin/runLinter"
DECL_INDEX="$REPO_ROOT/.lake/horizon_decl_index.tsv"

ensure_decl_index() {
  if [[ "${FORMAL_PAPERS_SKIP_DECL_INDEX:-0}" == "1" || -f "$DECL_INDEX" ]]; then
    return 0
  fi
  if [[ "$(git -C "$REPO_ROOT" config --bool core.sparseCheckout 2>/dev/null || echo false)" == "true" ]]; then
    return 0
  fi
  if [[ -d "$REPO_ROOT/PaperLib" && -f "$REPO_ROOT/scripts/search_paper_lib.py" ]] && command -v python3 >/dev/null 2>&1; then
    echo "Building PaperLib declaration search index (.lake/horizon_decl_index.tsv)..."
    python3 "$REPO_ROOT/scripts/search_paper_lib.py" --repo-root "$REPO_ROOT" --build-index
  fi
}

is_ready() {
  [[ -f "$MATHLIB_MARKER" && -f "$OLEAN_MARKER" && -f "$META_OLEAN" && -f "$LINTERS_OLEAN" && -x "$LINTER_BIN" ]]
}
if is_ready; then
  ensure_decl_index
  echo "Workspace ready: Mathlib cache, TauCeti, PaperLib.Meta, runLinter, and search index verified."
  exit 0
fi

seed_from_donor() {
  local donor_lake="$1" donor_repo sub
  [[ -d "$donor_lake" ]] || return 1
  donor_repo="$(cd "$donor_lake/.." && pwd)"
  [[ "$donor_repo" != "$REPO_ROOT" ]] \
    && cmp -s "$REPO_ROOT/lean-toolchain" "$donor_repo/lean-toolchain" 2>/dev/null \
    && cmp -s "$REPO_ROOT/lake-manifest.json" "$donor_repo/lake-manifest.json" 2>/dev/null \
    && [[ -f "$donor_lake/packages/mathlib/Mathlib.lean" ]] \
    && [[ -f "$donor_lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Push.olean" ]] \
    || return 1

  echo "Seeding .lake from compatible local cache: $donor_lake"
  [[ -e "$REPO_ROOT/.lake/packages" ]] || ln -s "$(realpath "$donor_lake/packages")" "$REPO_ROOT/.lake/packages"
  [[ -d "$donor_lake/config" && ! -e "$REPO_ROOT/.lake/config" ]] && cp -a "$donor_lake/config" "$REPO_ROOT/.lake/config"
  if [[ -d "$donor_lake/build" && ! -e "$REPO_ROOT/.lake/build" ]]; then
    cp -al "$donor_lake/build" "$REPO_ROOT/.lake/build"
    # Unshare local PaperLib & executable artifacts so Lake never mutates the donor cache.
    for sub in {lib/lean,ir}/{PaperLib,ModuleSystem,Axioms,KernelCheck,runLinter}; do
      rm -rf "$REPO_ROOT/.lake/build/${sub}"*
      if compgen -G "$donor_lake/build/${sub}*" >/dev/null; then
        mkdir -p "$(dirname "$REPO_ROOT/.lake/build/${sub}")"
        cp -a "$donor_lake/build/${sub}"* "$(dirname "$REPO_ROOT/.lake/build/${sub}")/"
      fi
    done
    rm -rf "$REPO_ROOT/.lake/build/bin"
    [[ -d "$donor_lake/build/bin" ]] && cp -a "$donor_lake/build/bin" "$REPO_ROOT/.lake/build/bin"
  fi
  for idx_f in horizon_decl_index.tsv horizon_decl_index.commit horizon_decl_index.delta.tsv; do
    [[ -f "$donor_lake/$idx_f" && ! -e "$REPO_ROOT/.lake/$idx_f" ]] && cp -a "$donor_lake/$idx_f" "$REPO_ROOT/.lake/$idx_f"
  done
}

seeded=0
if [[ ! -f "$OLEAN_MARKER" ]]; then
  if [[ -n "${FORMAL_PAPERS_LAKE_CACHE:-}" ]] && seed_from_donor "$FORMAL_PAPERS_LAKE_CACHE"; then
    seeded=1
  else
    echo "Fetching precompiled Mathlib cache via 'lake exe mathlib/cache get'..."
    env -C "$REPO_ROOT" lake exe mathlib/cache get
  fi
fi

if [[ "$seeded" -eq 0 && ( ! -f "$TAUCETI_MARKER" || ! -f "$META_OLEAN" ) && "${FORMAL_PAPERS_SKIP_TAUCETI_R2:-0}" != "1" ]]; then
  env_file="${TMPDIR:-/tmp}/formal-papers-cache-env.$$"
  args=(--root "$REPO_ROOT" --skip-mathlib --env-file "$env_file")
  rm -f "$env_file"
  [[ "${FORMAL_PAPERS_FETCH_PAPERLIB_CACHE:-0}" != "1" || "${FORMAL_PAPERS_SKIP_CACHE:-0}" == "1" ]] \
    && args+=(--skip-formal-papers)
  bash "$REPO_ROOT/scripts/fetch_lake_cache.sh" "${args[@]}" || true
  # shellcheck disable=SC1090
  [[ -f "$env_file" ]] && { source "$env_file"; rm -f "$env_file"; }
fi

if ! is_ready; then
  echo "Building PaperLib.Meta, PaperLib.Meta.Linters, runLinter, module-system, axioms, and kernel-check..."
  echo 500 > /proc/self/oom_score_adj 2>/dev/null || true
  ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)" 2>/dev/null || true
  env -C "$REPO_ROOT" lake build --no-ansi -q +PaperLib.Meta +PaperLib.Meta.Linters runLinter module-system axioms kernel-check
fi

ensure_decl_index

echo "Workspace ready: Mathlib cache, TauCeti, PaperLib.Meta, runLinter, and search index verified."
