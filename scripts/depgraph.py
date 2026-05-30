#!/usr/bin/env python3
"""Build the OverflowResidueRH declaration dependency graph + spine for the RiemannHypothesis
monolith migration, straight from Lean's own environment.

Pipeline:
  1. (optional) `lake build` StrippingMonolith so its .olean is current.
  2. `lake env lean depgraph_extract.lean` -> /tmp/depgraph.jsonl, one object per decl:
       n     decl name
       m     module it lives in   (clean module => already migrated; StrippingMonolith => remaining)
       d     OverflowResidueRH constants used in its type+value  (dependency edges, X depends on d)
       concl head constant of its conclusion type   (the PROVIDER relation: X provides `concl`)
       hyps  OverflowResidueRH head constants of its argument types (the hypothesis bundles X needs)
  3. Analyze:
       * migrated vs remaining (by module)
       * migration WAVES: topological layers of the remaining subgraph (wave 0 = ready now)
       * SPINE via an AND-OR minimal derivation of the headline capstone:
           - a decl is an AND over (its deps) + (one inhabitant per hypothesis type);
           - a hypothesis TYPE is an OR over its providers; we pick the most-concrete provider
             (largest dependency cone) -> "keep ONE representative per family";
           - OBLIGATION-LEAF types are not inhabited (the genuine open inputs P1/P2/P3); default
             leaves = the `BacklundTuring.*` finite-verification layer + any type with no provider.
         The spine is the closure from the capstone under deps + chosen-provider edges, stopping
         at the obligation leaves.  Everything else remaining is slop (drop, freeze in Monolith.lean).
  4. Write docs/depgraph.json (graph + analysis) and regenerate docs/spine.txt; print a summary.

Usage:
  python3 scripts/depgraph.py                 # full run (build + extract + analyze)
  python3 scripts/depgraph.py --skip-build    # reuse current .olean
  python3 scripts/depgraph.py --skip-lean     # reuse existing /tmp/depgraph.jsonl
  python3 scripts/depgraph.py --spine-wave 0  # also print the spine decls ready to migrate now
  python3 scripts/depgraph.py --root NAME     # use a different capstone as the spine root
  python3 scripts/depgraph.py --leaf-prefix BacklundTuring Phase1IBP   # extra obligation-leaf prefixes
"""
import argparse
import json
import os
import subprocess
import sys
from collections import defaultdict, deque

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXTRACTOR = os.path.join(REPO, "depgraph_extract.lean")
JSONL = "/tmp/depgraph.jsonl"
MONOLITH_MOD = "RiemannHypothesis.Deprecated.StrippingMonolith"
MONOLITH_MODULES = {MONOLITH_MOD, "current"}
OUT = os.path.join(REPO, "docs", "depgraph.json")
SPINE_TXT = os.path.join(REPO, "docs", "spine.txt")

OR = "OverflowResidueRH."
DEFAULT_ROOTS = [OR + "XiPullbackAntiHerglotzTarget_of_directNonTuringInputsAFZ_turingBundle"]
FINAL_TYPE = OR + "XiPullbackAntiHerglotzTarget"
# Obligation leaves: hypothesis-type families that are the genuine open inputs of the proof
# sketch (P1/P2/P3).  We stop the spine here rather than inlining their (exploratory) providers.
DEFAULT_LEAF_PREFIXES = [OR + "BacklundTuring"]


def run_lean(skip_build: bool) -> None:
    # NB: the extractor reads theorem proofs via `value? (allowOpaque := true)` — `value?`
    # hides theorem/opaque bodies by default, which would drop every proof-only dependency.
    if not skip_build:
        print(f"[depgraph] lake build {MONOLITH_MOD} ...", file=sys.stderr)
        subprocess.run(["lake", "build", MONOLITH_MOD], cwd=REPO, check=True)
    print(f"[depgraph] lake env lean {os.path.relpath(EXTRACTOR, REPO)} ...", file=sys.stderr)
    subprocess.run(["lake", "env", "lean", EXTRACTOR], cwd=REPO, check=True)


def load_jsonl(path: str) -> dict:
    nodes = {}
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            o = json.loads(line)
            nodes[o["n"]] = {
                "module": o["m"],
                "deps": list(dict.fromkeys(o["d"])),
                "concl": o.get("concl"),
                "hyps": list(dict.fromkeys(o.get("hyps", []))),
            }
    return nodes


def analyze(nodes: dict, roots, leaf_prefixes) -> dict:
    names = set(nodes)

    # Normalize deps: collapse a dep on an auto-generated/projection name (`Foo.mk`, `Foo.field`)
    # that is not itself a node to its nearest ancestor node.
    def norm(d):
        while d not in names and "." in d:
            d = d.rsplit(".", 1)[0]
        return d if d in names else None

    for n, o in nodes.items():
        o["deps"] = list(dict.fromkeys(
            m for m in (norm(d) for d in o["deps"]) if m is not None and m != n))

    # classification + reverse deps
    rdeps = defaultdict(set)
    for n, o in nodes.items():
        o["migrated"] = o["module"] not in MONOLITH_MODULES
        for d in o["deps"]:
            rdeps[d].add(n)
    for n, o in nodes.items():
        o["rdeps"] = sorted(rdeps[n])

    remaining = {n for n, o in nodes.items() if not o["migrated"]}

    # ---- migration WAVES over the remaining-only subgraph ----
    rem_deps = {n: [d for d in nodes[n]["deps"] if d in remaining] for n in remaining}
    for n in remaining:
        nodes[n]["blocking_deps"] = sorted(rem_deps[n])
    indeg = {n: len(rem_deps[n]) for n in remaining}
    radj = defaultdict(list)
    for n in remaining:
        for d in rem_deps[n]:
            radj[d].append(n)
    cur = sorted(n for n in remaining if indeg[n] == 0)
    waves, seen = [], set()
    while cur:
        waves.append(cur)
        seen.update(cur)
        nxt = []
        for x in cur:
            for y in radj[x]:
                indeg[y] -= 1
                if indeg[y] == 0:
                    nxt.append(y)
        cur = sorted(nxt)

    # ---- SPINE: AND-OR minimal derivation of the capstone ----
    providers = defaultdict(list)
    for n, o in nodes.items():
        if o["concl"]:
            providers[o["concl"]].append(n)

    sys.setrecursionlimit(1_000_000)
    conecache = {}

    def cone(x):
        if x in conecache:
            return conecache[x]
        conecache[x] = {x}
        s = {x}
        for d in nodes[x]["deps"]:
            if d in names:
                s |= cone(d)
        conecache[x] = s
        return s

    def is_leaf_type(t):
        return any(t.startswith(p) for p in leaf_prefixes)

    chosen = {}
    for t, ps in providers.items():
        if t == FINAL_TYPE or is_leaf_type(t):
            continue
        chosen[t] = max(ps, key=lambda p: (len(cone(p)), p))

    spine, leaves, work = set(), set(), [r for r in roots if r in names]
    while work:
        x = work.pop()
        if x in spine or x not in names:
            continue
        spine.add(x)
        for d in nodes[x]["deps"]:
            if d not in names:
                continue
            if is_leaf_type(d):
                leaves.add(d)
            else:
                work.append(d)
        for t in nodes[x]["hyps"]:
            if t == FINAL_TYPE:
                continue
            if is_leaf_type(t):
                leaves.add(t)
                continue
            p = chosen.get(t)
            if p is None:
                leaves.add(t)   # no provider => genuine open input
            else:
                work.append(p)

    for n, o in nodes.items():
        o["spine"] = n in spine
    spine_remaining = sorted(n for n in spine if not nodes[n]["migrated"])

    # spine migration waves (topological layers of spine ∩ remaining)
    sr = set(spine_remaining)
    sdeps = {n: [d for d in nodes[n]["deps"] if d in sr] for n in sr}
    sindeg = {n: len(sdeps[n]) for n in sr}
    sadj = defaultdict(list)
    for n in sr:
        for d in sdeps[n]:
            sadj[d].append(n)
    scur = sorted(n for n in sr if sindeg[n] == 0)
    spine_waves = []
    while scur:
        spine_waves.append(scur)
        nxt = []
        for x in scur:
            for y in sadj[x]:
                sindeg[y] -= 1
                if sindeg[y] == 0:
                    nxt.append(y)
        scur = sorted(nxt)

    mod_remaining = defaultdict(int)
    for n in remaining:
        mod_remaining[nodes[n]["module"]] += 1

    return {
        "summary": {
            "total_decls": len(nodes),
            "migrated": len(names) - len(remaining),
            "remaining": len(remaining),
            "ready_now": len(waves[0]) if waves else 0,
            "num_waves": len(waves),
            "spine": len(spine),
            "spine_remaining": len(spine_remaining),
            "spine_ready_now": len(spine_waves[0]) if spine_waves else 0,
            "spine_num_waves": len(spine_waves),
            "obligation_leaves": len(leaves),
            "remaining_by_module": dict(sorted(mod_remaining.items())),
        },
        "roots": roots,
        "leaf_prefixes": leaf_prefixes,
        "obligation_leaves": sorted(leaves),
        "waves": waves,
        "spine_waves": spine_waves,
        "nodes": nodes,
    }


def write_spine_txt(result: dict, path: str) -> None:
    nodes = result["nodes"]
    spine = sorted(n for n, o in nodes.items() if o["spine"])
    # group obligation leaves: collapse each leaf-prefix family, list the rest
    grouped = defaultdict(int)
    other = []
    for t in result["obligation_leaves"]:
        pre = next((p for p in result["leaf_prefixes"] if t.startswith(p)), None)
        if pre:
            grouped[pre] += 1
        else:
            other.append(t.replace(OR, ""))
    lines = [
        "# Spine of " + ", ".join(r.replace(OR, "") for r in result["roots"]),
        "# computed by scripts/depgraph.py (AND-OR max-cone derivation; obligation leaves: "
        + ", ".join(p.replace(OR, "") + "*" for p in result["leaf_prefixes"]) + ")",
        f"# {len(spine)} spine decls ({result['summary']['spine_remaining']} still in monolith).",
        "# OBLIGATION LEAVES (the open P1/P2/P3 inputs the spine bottoms out at):",
    ]
    for pre, c in sorted(grouped.items()):
        lines.append(f"#   [{pre.replace(OR, '').rstrip('.')} layer]  {c} decls  (P1, dropped)")
    for t in sorted(other):
        lines.append("#   LEAF  " + t)
    lines.append("# columns: status<TAB>module<TAB>name")
    for n in spine:
        o = nodes[n]
        status = "MIGRATED" if o["migrated"] else "remaining"
        lines.append(f"{status}\t{o['module']}\t{n.replace(OR, '')}")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--skip-build", action="store_true", help="reuse the current .olean")
    ap.add_argument("--skip-lean", action="store_true", help="reuse existing /tmp/depgraph.jsonl")
    ap.add_argument("--out", default=OUT)
    ap.add_argument("--spine-txt", default=SPINE_TXT)
    ap.add_argument("--root", action="append", default=None, help="capstone spine root(s)")
    ap.add_argument("--leaf-prefix", nargs="*", default=None,
                    help="obligation-leaf name prefixes (default: BacklundTuring)")
    ap.add_argument("--wave", nargs="*", type=int, default=[], help="print (all) wave indices")
    ap.add_argument("--spine-wave", nargs="*", type=int, default=[], help="print spine-wave indices")
    args = ap.parse_args()

    if not args.skip_lean:
        run_lean(args.skip_build)
    nodes = load_jsonl(JSONL)

    def fq(x):
        return x if x.startswith(OR) else OR + x
    roots = [fq(r) for r in (args.root or [])] or DEFAULT_ROOTS
    leaf_prefixes = ([fq(p) for p in args.leaf_prefix] if args.leaf_prefix is not None
                     else DEFAULT_LEAF_PREFIXES)

    result = analyze(nodes, roots, leaf_prefixes)
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as f:
        json.dump(result, f, indent=1)
    write_spine_txt(result, args.spine_txt)

    s = result["summary"]
    nodes = result["nodes"]
    print(f"decls={s['total_decls']}  migrated={s['migrated']}  remaining={s['remaining']}")
    print(f"ALL remaining:  ready_now={s['ready_now']}  waves={s['num_waves']}")
    print(f"SPINE:          total={s['spine']}  remaining={s['spine_remaining']}  "
          f"ready_now={s['spine_ready_now']}  waves={s['spine_num_waves']}")
    print(f"SLOP remaining (drop): {s['remaining'] - s['spine_remaining']}")

    # obligation leaves, grouped: each leaf_prefix family collapsed; the rest listed (the real
    # fine-grained P2/P3 inputs).
    print("\nOBLIGATION LEAVES (the open inputs the spine bottoms out at):")
    grouped = defaultdict(list)
    other = []
    for t in result["obligation_leaves"]:
        pre = next((p for p in leaf_prefixes if t.startswith(p)), None)
        (grouped[pre] if pre else other).append(t)
    for pre, ts in sorted(grouped.items()):
        print(f"  [{pre.replace(OR, '').rstrip('.')} layer]  {len(ts)} decls  (P1 finite-verification)")
    for t in sorted(other):
        mark = "" if nodes.get(t, {}).get("migrated", True) else "  <-- still in monolith"
        print(f"  {t.replace(OR, '')}{mark}")

    # the migration path = spine-remaining in dependency-wave order
    print(f"\nMIGRATION PATH (spine, in dependency order — {s['spine_remaining']} decls, "
          f"{s['spine_num_waves']} waves):")
    for i, w in enumerate(result["spine_waves"]):
        print(f"  wave {i:2d}: {len(w):3d} decls")
    print(f"\nwrote {args.out} and {args.spine_txt}")
    for wi in args.wave:
        if 0 <= wi < len(result["waves"]):
            print(f"\n--- (all) wave {wi} ({len(result['waves'][wi])}) ---")
            for n in result["waves"][wi]:
                print("  " + n.replace(OR, ""))
    for wi in args.spine_wave:
        if 0 <= wi < len(result["spine_waves"]):
            w = result["spine_waves"][wi]
            print(f"\n--- spine wave {wi} ({len(w)}) ---")
            for n in w:
                print("  " + n.replace(OR, ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
