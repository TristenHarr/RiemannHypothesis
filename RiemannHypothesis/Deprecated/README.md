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

- `LegacyNames.lean` — thin `alias`/`abbrev` wrappers mapping old exploratory names to the
  clean professional declarations in the structured tree. Each is annotated
  `DEPRECATED: use <clean name>`. Its sole consumer is `StrippingMonolith.lean`; aliases are
  deleted as later batches migrate the regions that still reference them.
- `StrippingMonolith.lean` — the not-yet-migrated remainder of the old `rh.lean`, shrinking
  batch by batch as the spine is extracted (`scripts/depgraph.py` reads it as the migration
  source module). NOT imported by root.
- `Monolith.lean` — frozen verbatim reference copy of the original `rh.lean`, NOT imported.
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

## The monolith

The old `rh.lean` (~99,559 lines, ~4,142 declarations, namespace `OverflowResidueRH`) is
preserved verbatim as `Monolith.lean`; `StrippingMonolith.lean` is the working copy that
shrinks as each batch lifts spine declarations into the clean tree. Because nothing imports
either, `lake build` does not compile them casually (the default target builds only the root
module and its transitive imports). To check the working copy deliberately (slow):

```bash
lake build RiemannHypothesis.Deprecated.StrippingMonolith
```
