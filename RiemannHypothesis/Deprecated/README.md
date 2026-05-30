# `Deprecated/`

Compatibility and migration-only material.

This directory exists so that the refactor can remain traceable without polluting the clean mathematical API.

## Owns

- old theorem-name wrappers;
- old `PathB` aliases;
- old `Phase1` aliases;
- references to the monolithic file;
- migration maps.

## Rules

- Nothing outside `Deprecated` should import this directory.
- New work should never add a dependency on deprecated names.
- A deprecated theorem should point to the new theorem it wraps.
- The monolith is reference-only and must not be imported by default.

## Files

- `LegacyNames.lean` — old-name wrapper theorems pointing at the new API.
- `Monolith.lean` — reference copy of the old `rh.lean`, NOT imported by root.
- `rh.md` — the original companion document (proof sketch / notes) shipped with the
  monolith, kept beside it for reference.
- `MigrationMap.md` — declaration-level migration ledger.

## Examples

Old exploratory names such as:

- `PathBNonTuringInputs`
- `PathBTuringEnvelopeInputs`
- `PathBDirectNonTuringInputsAFZ`
- `XiPullbackAntiHerglotzTarget_of_pathBInputBundles`

should be replaced by professionally named structures and theorems in `Reduction/`, with wrappers here only if needed.

## Dropping in the monolith

Place the old `rh.lean` here as `Monolith.lean` and its companion `rh.md` here as
`rh.md`. The monolith is ~99,559 lines with ~4,142 top-level declarations, opens with 26
Mathlib imports, and uses namespace `OverflowResidueRH`. Because nothing imports it,
`lake build` will not compile it casually (the default target builds only the root module
and its transitive imports). To check it deliberately (slow):

```bash
lake env lean RiemannHypothesis/Deprecated/Monolith.lean
```

The filename `Monolith.lean` is cosmetic — the file is never imported, so the module name
does not matter. If you prefer to keep it literally `rh.lean`, that works too; just update
the one reference above.
