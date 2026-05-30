#!/usr/bin/env bash
# check-one.sh — type-check a single Lean file without building the whole project.
#
# Usage:
#   ./scripts/check-one.sh RiemannHypothesis/Foundation/Engine.lean
#
# This is the default check for an agent edit. Prefer it over `lake build`.
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: $0 <path/to/File.lean>" >&2
  exit 2
fi

file="$1"
if [[ ! -f "$file" ]]; then
  echo "error: no such file: $file" >&2
  exit 1
fi

echo "Checking $file ..."
lake env lean "$file"
echo "OK: $file"
