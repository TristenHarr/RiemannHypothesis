#!/usr/bin/env bash
# changed-lean-files.sh — list project Lean files changed vs a base ref.
#
# Useful for checking only what an edit touched:
#   for f in $(./scripts/changed-lean-files.sh); do ./scripts/check-one.sh "$f"; done
#
# Usage:
#   ./scripts/changed-lean-files.sh [base-ref]   # base-ref defaults to HEAD
set -euo pipefail

cd "$(dirname "$0")/.."

base="${1:-HEAD}"

{
  git diff --name-only "$base" -- 'RiemannHypothesis/**/*.lean' 'RiemannHypothesis/*.lean'
  git diff --name-only --cached -- 'RiemannHypothesis/**/*.lean' 'RiemannHypothesis/*.lean'
  git ls-files --others --exclude-standard -- 'RiemannHypothesis/**/*.lean' 'RiemannHypothesis/*.lean'
} \
  | grep -v '^RiemannHypothesis/Deprecated/' \
  | sort -u
