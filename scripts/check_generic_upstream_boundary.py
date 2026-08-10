#!/usr/bin/env python3
"""Reject arithmetic-specific dependencies from the generic upstream bundle."""

from __future__ import annotations

import pathlib
import re
import sys


ROOT = pathlib.Path(__file__).resolve().parents[1]
ENTRY = ROOT / "RiemannHypothesis" / "GenericUpstream.lean"
PROJECT_PREFIX = "RiemannHypothesis."
FORBIDDEN_SEGMENTS = {
    "ArgumentPrinciple",
    "GammaCancellation",
    "Mellin",
    "RealZeros",
    "Reduction",
    "Theta",
    "Xi",
    "ZeroCounting",
}
IMPORT_RE = re.compile(r"^import\s+([^\s]+)\s*$")


def module_path(module: str) -> pathlib.Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def imports(path: pathlib.Path) -> list[str]:
    result: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = IMPORT_RE.match(line.strip())
        if match:
            result.append(match.group(1))
    return result


def main() -> int:
    pending = ["RiemannHypothesis.GenericUpstream"]
    visited: set[str] = set()
    violations: list[tuple[str, str]] = []
    missing: list[str] = []

    while pending:
        module = pending.pop()
        if module in visited or not module.startswith(PROJECT_PREFIX):
            continue
        visited.add(module)
        path = module_path(module)
        if not path.is_file():
            missing.append(module)
            continue
        for dependency in imports(path):
            if dependency.startswith(PROJECT_PREFIX):
                parts = dependency.split(".")[1:]
                if any(part in FORBIDDEN_SEGMENTS for part in parts):
                    violations.append((module, dependency))
                pending.append(dependency)

    if missing:
        for module in sorted(missing):
            print(f"missing project module: {module}", file=sys.stderr)
        return 1
    if violations:
        for source, dependency in sorted(violations):
            print(f"forbidden generic-boundary import: {source} -> {dependency}", file=sys.stderr)
        return 1

    print(
        f"generic upstream boundary passed for {len(visited)} project modules; "
        "no arithmetic-specific imports"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
