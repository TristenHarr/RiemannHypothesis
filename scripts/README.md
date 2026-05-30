# `scripts/`

Small helper scripts for local Lean development and agent discipline.

## Expected scripts

```bash
./scripts/check-one.sh RiemannHypothesis/Foundation/Engine.lean
./scripts/no-bad-placeholders.sh
./scripts/list-imports.sh
./scripts/list-decls.sh
./scripts/changed-lean-files.sh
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
