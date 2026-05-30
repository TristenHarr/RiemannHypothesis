#!/usr/bin/env bash
# list-imports.sh — list the `import` lines of a Lean file (or all project files).
#
# Usage:
#   ./scripts/list-imports.sh RiemannHypothesis/Foundation/Engine.lean
#   ./scripts/list-imports.sh            # every project .lean file (Legacy excluded)
set -euo pipefail

cd "$(dirname "$0")/.."

print_for() {
  local f="$1"
  echo "== $f =="
  grep -nE '^[[:space:]]*import\b' "$f" || echo "  (no imports)"
}

if [[ $# -ge 1 ]]; then
  for f in "$@"; do print_for "$f"; done
else
  while IFS= read -r f; do print_for "$f"; done < <(
    find RiemannHypothesis -name '*.lean' \
      -not -path 'RiemannHypothesis/Deprecated/*' | sort
  )
fi
