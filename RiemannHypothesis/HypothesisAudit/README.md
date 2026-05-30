# `HypothesisAudit`

*Classification of the reduction's hypotheses by mathematical content.*

Records which assumptions are pure identity content and which carry sign, positivity,
zero-free, or RH-strength information. The reduction is meaningful only if the Hadamard and
Stieltjes hypotheses are identities rather than hidden RH assumptions; this leaf layer
documents and formalizes that boundary. No mathematical core may depend on it.

**Status:** scaffolding — every file is a 3-line migration stub; no declarations ported
yet. Target namespace: `OverflowResidueRH`.

## Planned scope

- identity-only classification for Hadamard inputs;
- identity-only classification for Stieltjes inputs;
- sign / envelope classification for Turing/Backlund inputs;
- AFZ / away-from-zeros discipline;
- compatibility checks that public hypotheses do not smuggle zero-free-region assumptions.

## Files (all stubs)

- `Taint.lean` — the taint convention and formal wrappers.
- `IdentityContent.lean` — `HadamardIdentityContent`, `StieltjesIdentityContent`.
- `SignContent.lean` — `SignEstimateContent`, `AwayFromZerosDiscipline`.

## Architecture & imports

- **May import (inspect only):** `HadamardProduct`, `ExplicitFormula`, `Reduction`.
- **Must not be imported by:** any mathematical core (leaf / documentation layer).

## Public names

Prefer `HadamardIdentityContent`, `StieltjesIdentityContent`, `SignEstimateContent`,
`AwayFromZerosDiscipline`, `ReductionHypothesisAudit`. Avoid `taint` in public theorem
names (unless documenting the convention) and `PathBSignOrEnvelopeInputs`. See
`docs/naming.md`.

## Build

```bash
lake env lean RiemannHypothesis/HypothesisAudit/<File>.lean
```
