#!/usr/bin/env python3
"""Fail when a Lean `#print axioms` log contains a non-allowlisted axiom."""

from __future__ import annotations

import re
import sys
from pathlib import Path


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_BLOCK = re.compile(r"depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)


def parse_axioms(text: str) -> list[set[str]]:
    blocks: list[set[str]] = []
    for match in AXIOM_BLOCK.finditer(text):
        names = {
            name.strip()
            for name in re.split(r",", match.group(1).replace("\n", " "))
            if name.strip()
        }
        blocks.append(names)
    return blocks


def read_log(path: Path) -> str:
    data = path.read_bytes()
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")
    return data.decode("utf-8-sig")


def main(paths: list[str]) -> int:
    if not paths:
        print("usage: check_axiom_allowlist.py AXIOM_LOG...", file=sys.stderr)
        return 2

    checked = 0
    failed = False
    for raw_path in paths:
        path = Path(raw_path)
        blocks = parse_axioms(read_log(path))
        if not blocks:
            print(f"{path}: no '#print axioms' output found", file=sys.stderr)
            failed = True
            continue
        for index, axioms in enumerate(blocks, start=1):
            unexpected = axioms - ALLOWED
            if unexpected:
                print(
                    f"{path}: block {index} has unexpected axioms: "
                    f"{', '.join(sorted(unexpected))}",
                    file=sys.stderr,
                )
                failed = True
        checked += len(blocks)

    if failed:
        return 1
    print(
        f"Axiom allowlist passed for {checked} declarations; "
        f"allowed: {', '.join(sorted(ALLOWED))}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
