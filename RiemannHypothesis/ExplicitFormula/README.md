# `ExplicitFormula`

*Stieltjes explicit-formula and integration-by-parts machinery for the Ξ log-derivative.*

Expresses the zero contribution to `Λ[Ξ]` as a finite cloud, a smooth main term, and a
fluctuation integral; the integration-by-parts form turns Stieltjes integrals against
zero-counting jumps into integrals controlled by fluctuation bounds — the analytic engine
that bounds the residual `XiDecomposition` exposes.

**Status:** scaffolding — every file is a 3-line migration stub; no declarations ported
yet. Target namespace: `OverflowResidueRH`.

## Planned scope

- Stieltjes integral interfaces;
- fluctuation primitives and true-kernel convergence;
- integration-by-parts identities;
- true-kernel tail limits;
- low-, mid-, and high-height residual identities (AFZ-guarded).

## Files (all stubs)

- `StieltjesIntegral.lean` — Stieltjes measure interface.
- `IntegrationByParts.lean` — IBP identities.
- `FluctuationKernel.lean` — fluctuation primitive and true-kernel convergence.
- `TailLimits.lean` — true-kernel tail limits.
- `LowHeightRegion.lean`, `MidHeightRegion.lean`, `HighHeightRegion.lean` — region-wise
  residual identities (AFZ-guarded).

## Architecture & imports

- **May import:** `CauchyKernel`, `ZeroCounting`, `Xi`, `XiDecomposition`.
- **Must not import:** final reduction theorems (`Reduction`).

## Public names

Prefer `StieltjesIntegral`, `FluctuationPrimitive`, `explicitFormula_integrationByParts`,
`midHeightResidualIdentity`, `highHeightResidualIdentity`,
`lowHeightZeroContributionSplit`. Avoid `Phase1`, `Hlow`/`Hmid`/`Hhigh`, `lowIBP`, and
`trueKernel` (unless the theorem is specifically about kernel convergence). See
`docs/naming.md`.

## Build

```bash
lake env lean RiemannHypothesis/ExplicitFormula/<File>.lean
```
