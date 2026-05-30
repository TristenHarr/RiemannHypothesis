# `ExplicitFormula`

*The Stieltjes / fluctuation-measure data behind the explicit-formula decomposition `Λ[Ξ] = model + error`.*

Splits the critical-line pullback log-derivative `Λ[Ξ] = logDerivativeResponse XiPullback`
into an anti-Herglotz `model` and an `error` governed by the zero-counting fluctuation
`S = N − N₀`. The per-window margin `|Im error| ≤ −Im model` is packaged as a
`ZeroCountingFluctuationBound` and assembled adaptively into a family that discharges the
`XiAdaptiveErrorMarginHypothesis` consumed by `XiDecomposition`. **Identity content only**:
the named decomposition and its margin are asserted, not convergence of the Stieltjes
integral itself. Namespace: `OverflowResidueRH`.

## Contents

**`Stieltjes.lean`** — the fluctuation data and its bridge to the reduction (imports `XiDecomposition.Model`, `ZeroCounting.SmoothMainTerm`, Mathlib interval integration).
- `discreteZeroCounting`, `discreteCountingPrimitive`, `concreteFluctuation`, `smoothCountingPrimitive` — the weighted count `∑ mult_j·[Z_j ≤ u]`, its `[T,X]`-clipped form, the fluctuation `S = N − N₀`, and the smooth primitive `∫_T^X ρ`.
- `FluctuationMeasureData` (+ `.ofXiSmooth`), `OrderedFluctuationMeasureData` — the `dS = dN − dN₀` input bundle, a proved instance against `smoothZeroCountingN0`, and its monotone-`Z` refinement.
- `StieltjesTailIdentity` — the abstract identity `error = tail` on a region.
- `ZeroCountingFluctuationBound`, `XiZeroCountingFluctuationFamily` (+ `.toXiAdaptiveErrorMarginHypothesis`) — the atomic per-window error/model margin, its adaptive family over regions `gammaCutoffRegion (γ_{M(n)}) 2`, and the proved bridge to `XiAdaptiveErrorMarginHypothesis`.
- `DzeroStartsAfter`, `LowFirstZeroGapNoAtoms`, `TuringStyleSBound` — zero-placement predicates (all ordinates above `γ`; none in `[11,14]`) and the Turing-style external bound `|S(u)| ≤ C·log u + D`.
- `closedFormSErrorBound`, `finiteFluctuationPrimitive` — the integration-by-parts S-error bound `(y/T²)·((17/2)·log T + 9/4)` and the finite primitive `N(X) − S_smooth(X)` over `[T,X]`.
- `firstTenRiemannZeroOrdinates`, `riemannZeroOrdinatesExt`, `unitMultiplicity`, `firstTenRiemannZerosFluctuationData`, `canonicalXiPullbackZeroContribution` — concrete numerical inputs, the first-ten-zeros fluctuation instance against `smoothZeroCountingN0`, and `Λ[Ξ]` as a named zero contribution.

`Definitions.lean` and `Stieltjes2.lean` are placeholder stubs.

## Architecture & imports

- **May import:** `Xi`, `XiDecomposition`, `ZeroCounting`; Mathlib integration.
- **Must not import:** final reduction theorems (`Reduction`).

## Public names

Identity content only — name the decomposition and its margin, not a discovery route
(avoid `Phase1`, `Phase1IBP`, `Hlow`/`Hmid`/`Hhigh`). See `docs/naming.md`.

## Build

```bash
lake env lean RiemannHypothesis/ExplicitFormula/<File>.lean
```
