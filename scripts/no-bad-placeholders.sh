#!/usr/bin/env bash
# no-bad-placeholders.sh — fail if any tracked Lean source contains a forbidden
# placeholder: an executable `sorry`, `admit`, or a new `axiom`.
#
# The Deprecated directory is excluded (reference-only, not part of normal builds).
#
# Usage:
#   ./scripts/no-bad-placeholders.sh
set -euo pipefail

cd "$(dirname "$0")/.."

# Collect Lean files, excluding Legacy and the .lake build dir.
mapfile -t files < <(
  find RiemannHypothesis -name '*.lean' \
    -not -path 'RiemannHypothesis/Deprecated/*' \
    | sort
)

status=0
for f in "${files[@]}"; do
  # Word-boundary matches; tolerate comments only loosely (this is a guardrail,
  # not a parser). `axiom` matches a leading declaration keyword.
  if grep -nE '\b(sorry|admit)\b' "$f" >/dev/null; then
    echo "FORBIDDEN sorry/admit in: $f" >&2
    grep -nE '\b(sorry|admit)\b' "$f" >&2 || true
    status=1
  fi
  if grep -nE '^[[:space:]]*axiom\b' "$f" >/dev/null; then
    echo "FORBIDDEN axiom in: $f" >&2
    grep -nE '^[[:space:]]*axiom\b' "$f" >&2 || true
    status=1
  fi
done

if [[ $status -eq 0 ]]; then
  echo "OK: no forbidden placeholders in ${#files[@]} files (Deprecated excluded)."
fi
exit $status
