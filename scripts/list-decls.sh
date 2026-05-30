#!/usr/bin/env bash
# list-decls.sh — list top-level declarations in a Lean file (or all project files).
#
# Matches common declaration keywords. This is a grep heuristic, not a parser;
# use it to locate declarations during migration, not as ground truth.
#
# Usage:
#   ./scripts/list-decls.sh RiemannHypothesis/Foundation/Engine.lean
#   ./scripts/list-decls.sh             # every project .lean file (Legacy excluded)
set -euo pipefail

cd "$(dirname "$0")/.."

decl_re='^[[:space:]]*(theorem|lemma|def|abbrev|structure|inductive|class|instance|noncomputable def|private def|private lemma|private theorem)\b'

print_for() {
  local f="$1"
  echo "== $f =="
  grep -nE "$decl_re" "$f" || echo "  (no declarations)"
}

if [[ $# -ge 1 ]]; then
  for f in "$@"; do print_for "$f"; done
else
  while IFS= read -r f; do print_for "$f"; done < <(
    find RiemannHypothesis -name '*.lean' \
      -not -path 'RiemannHypothesis/Deprecated/*' | sort
  )
fi
