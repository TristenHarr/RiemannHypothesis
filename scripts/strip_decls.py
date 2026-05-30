#!/usr/bin/env python3
"""Guard-railed by-name decl stripper for StrippingMonolith.lean.

Removes the named declarations (their leading doc-comment/attributes through the end of the
decl's block) from the monolith, with HARD GUARDRAILS so a runaway block boundary can never
delete the file:
  * each decl block is capped at MAX_BLOCK lines (a block longer than that is SKIPPED + reported,
    never deleted);
  * the total removed-line count must be < MAX_TOTAL_FRAC of the file or the script aborts
    WITHOUT writing;
  * comment-nesting `/-`/`-/` balance must be preserved or the script aborts without writing.

Usage: python3 scripts/strip_decls.py <names.json>
  names.json: a JSON list of decl names (the monolith's OLD names, e.g. "Foo.bar").
Writes the stripped file in place only if all guardrails pass; prints a summary.
"""
import json, re, sys

F = 'RiemannHypothesis/Deprecated/StrippingMonolith.lean'
MAX_BLOCK = 800          # no single decl block legitimately exceeds this in the spine
MAX_TOTAL_FRAC = 0.25    # never remove more than a quarter of the file in one pass

def main():
    names = set(json.load(open(sys.argv[1])))
    lines = open(F).read().split('\n')
    n0 = len(lines)
    # decl name may be on the SAME line as the keyword, OR on the next line when the keyword
    # stands alone (e.g. `noncomputable def\n    Foo.bar ...`). Handle both.
    dr = re.compile(r'^(noncomputable def|private def|def|structure|theorem|lemma|abbrev|instance) '
                    r'([A-Za-z0-9_.\']+)')
    kw_alone = re.compile(r'^(noncomputable def|private def|def|structure|theorem|lemma|abbrev'
                          r'|instance)\s*$')
    name_cont = re.compile(r'^\s+([A-Za-z0-9_.\']+)')
    cmd = re.compile(r'^(noncomputable |private |@\[|/--|/-!|def |structure |theorem |lemma |'
                     r'abbrev |instance |namespace |end |section |open |attribute |/-)')

    def lead_start(i):
        s = i
        while s - 1 >= 0:
            p = lines[s-1].rstrip()
            if p.endswith('-/'):
                j = s - 1
                while j >= 0 and not (lines[j].lstrip().startswith('/--')
                                      or lines[j].lstrip().startswith('/-!')):
                    j -= 1
                if j < 0:
                    break
                s = j; continue
            if lines[s-1].lstrip().startswith('@['):
                s = s - 1; continue
            break
        return s

    def block_end(i):
        j = i + 1
        while j < len(lines):
            if cmd.match(lines[j]):
                return j
            j += 1
        return len(lines)

    ivals, found, oversized = [], set(), []
    for i, l in enumerate(lines):
        nm = None
        m = dr.match(l)
        if m:
            nm = m.group(2)
        elif kw_alone.match(l) and i + 1 < len(lines):
            mc = name_cont.match(lines[i + 1])
            if mc:
                nm = mc.group(1)
        if nm and nm in names and nm not in found:
            s, e = lead_start(i), block_end(i)
            if e - s > MAX_BLOCK:
                oversized.append((nm, s + 1, e, e - s))
                continue
            ivals.append((s, e, nm))
            found.add(nm)

    ivals.sort()
    for a, b in zip(ivals, ivals[1:]):
        if a[1] > b[0]:
            print('ABORT: overlap', a, b); sys.exit(2)

    removed = sum(e - s for s, e, _ in ivals)
    if removed > n0 * MAX_TOTAL_FRAC:
        print(f'ABORT: would remove {removed}/{n0} lines (> {MAX_TOTAL_FRAC:.0%}) — refusing.')
        sys.exit(3)

    keep = set(range(n0))
    for s, e, _ in ivals:
        for k in range(s, e):
            keep.discard(k)
    out = [lines[k] for k in sorted(keep)]
    txt = '\n'.join(out)
    if txt.count('/-') != txt.count('-/'):
        print(f'ABORT: comment imbalance /- {txt.count("/-")} vs -/ {txt.count("-/")}')
        sys.exit(4)

    open(F, 'w').write(txt)
    missing = names - found - {o[0] for o in oversized}
    print(f'stripped {len(ivals)} blocks, {removed} lines; {n0} -> {len(out)}')
    print(f'comment balance OK (/- == -/ == {txt.count("/-")})')
    if oversized:
        print('SKIPPED oversized blocks (NOT stripped):')
        for nm, s, e, ln in oversized:
            print(f'  {nm}  lines {s}-{e} ({ln})')
    if missing:
        print('NOT FOUND as defs (skipped):', sorted(missing))

if __name__ == '__main__':
    main()
