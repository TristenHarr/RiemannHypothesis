# `scripts/`

Small helper scripts for local Lean development and migration bookkeeping.

## Files

- `no-bad-placeholders.sh` — fails if any tracked `.lean` file contains an executable
  `sorry`/`admit` or a newly introduced `axiom`. Run before every commit (see `CLAUDE.md`).
- `depgraph.py` — extracts the `OverflowResidueRH` declaration dependency graph from Lean's
  own environment, computes the migration spine (AND-OR minimal derivation of the capstone)
  and remaining-work waves, then writes `docs/depgraph.json` and regenerates `docs/spine.txt`.

```bash
./scripts/no-bad-placeholders.sh
python3 scripts/depgraph.py            # build + extract + analyze
python3 scripts/depgraph.py --skip-build --skip-lean   # re-analyze cached data
```

## Rules

Scripts should be simple, transparent, and safe. They should not compile the whole project unless their name clearly says so.

## Build discipline

The default check for an agent edit is:

```bash
lake env lean path/to/file.lean
```

not:

```bash
lake build
```
