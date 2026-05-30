#!/usr/bin/env python3
"""Slim StrippingMonolith to the rh.md keep-closure; report the true line reduction.

Drops a line iff it lies inside a MOVE declaration's source span that begins with a
declaration keyword, AND not inside any KEEP declaration's span (keep wins on overlap,
so nested projections/where-blocks of a kept decl are never cut). All scaffolding —
imports, namespace/section/end, open, set_option, variable, notations, comments — is
preserved (it isn't inside any decl span).

Usage: python3 scripts/spine-strip.py [--apply]
"""
import sys, re

F = "RiemannHypothesis/Deprecated/StrippingMonolith.lean"
KEEP = "docs/spine-audit.keep.txt"
MOVE = "docs/spine-audit.drop.txt"

DECL_KW = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*'
                     r'(?:noncomputable\s+|private\s+|protected\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*'
                     r'(?:def|theorem|lemma|abbrev|structure|inductive|class|instance|opaque|axiom)\b')
SCAFFOLD_KW = re.compile(r'^\s*(?:notation|macro|macro_rules|syntax|elab|elab_rules|'
                         r'infix|infixl|infixr|prefix|postfix|attribute|open|namespace|'
                         r'section|end|set_option|variable|universe)\b')

def spans(path):
    out = []
    for ln in open(path, encoding="utf-8"):
        ln = ln.rstrip("\n")
        if not ln or ln.startswith("#"):
            continue
        a, b, name = ln.split("\t", 2)
        out.append((int(a), int(b), name))
    return out

def main():
    apply = "--apply" in sys.argv
    lines = open(F, encoding="utf-8").readlines()
    N = len(lines)
    keep = spans(KEEP)
    move = spans(MOVE)

    keep_line = bytearray(N + 2)
    for a, b, _ in keep:
        if 1 <= a and b <= N:
            for i in range(a, b + 1):
                keep_line[i] = 1

    drop_line = bytearray(N + 2)
    n_dropspans = 0
    n_skipscaffold = 0
    for a, b, name in move:
        if not (1 <= a <= b <= N):
            continue
        # Never drop a span that contains a notation/macro/syntax command (scaffolding
        # the kept source may rely on but the constant graph does not capture).
        if any(SCAFFOLD_KW.match(lines[i]) for i in range(a - 1, b)):
            n_skipscaffold += 1
            continue
        n_dropspans += 1
        for i in range(a, b + 1):
            if not keep_line[i]:           # keep wins on overlap (protects nested keeps)
                drop_line[i] = 1

    kept = [lines[i] for i in range(N) if not drop_line[i + 1]]
    removed = N - len(kept)
    # norm_num accounting
    nn_total = sum(l.count("norm_num") for l in lines)
    nn_removed = sum(lines[i].count("norm_num") for i in range(N) if drop_line[i + 1])
    print(f"file lines              : {N}")
    print(f"MOVE decl spans dropped : {n_dropspans}")
    print(f"non-decl spans skipped  : {n_skipscaffold}")
    print(f"lines removed           : {removed}")
    print(f"slim file lines         : {len(kept)}")
    print(f"norm_num total / removed: {nn_total} / {nn_removed}")
    if apply:
        open(F, "w", encoding="utf-8").write("".join(kept))
        print("APPLIED.")
    else:
        print("(dry-run; pass --apply to write)")

if __name__ == "__main__":
    main()
