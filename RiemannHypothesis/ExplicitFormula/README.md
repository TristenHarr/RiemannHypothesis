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
- `DzeroStartsAfter` (+ `DzeroStartsAfter_of_Z_ge_15`, `discreteCountingPrimitive_eq_zero_of_startsAfter`), `LowFirstZeroGapNoAtoms` (+ `.of_startsAfter`), `TuringStyleSBound` — zero-placement predicates (all ordinates above `γ`; none in `[11,14]`) and the Turing-style external bound `|S(u)| ≤ C·log u + D`.
- `FirstZeroDirectBandCertificate` (+ `firstZeroDirectErrorBoundCandidate`), `FirstZeroGapForDzero`, `FirstZeroGapIdentityOn`, `FirstZeroAdjustedSBound`, `XiFluctuationTailValue` — the pre-first-zero `[2π, γ₁)` band: a function-valued model-margin certificate, the gap identities `S = −N₀` / `S(T0,u) = N₀(T0) − N₀(u)` valid when no atoms intervene, the direct `|S| ≤ D` shape, and the named true-kernel tail limit.
- `lowFirstZeroIBPIntegrand`, `lowFirstZeroBoundaryTerm`, `lowFiniteKernelIntegral`, `discreteCountingTrueKernelTerm`, `discreteCountingKernelDerivTermAnyWindow` — the bounded low-band IBP integrand `S·k'`, boundary term `k(T)·S(T)`, and the true-kernel partials over the first-zero window.
- `closedFormSErrorBound`, `finiteFluctuationPrimitive` — the integration-by-parts S-error bound `(y/T²)·((17/2)·log T + 9/4)` and the finite primitive `N(X) − S_smooth(X)` over `[T,X]`.
- `firstTenRiemannZeroOrdinates`, `riemannZeroOrdinatesExt`, `unitMultiplicity`, `firstTenRiemannZerosFluctuationData`, `canonicalXiPullbackZeroContribution` — concrete numerical inputs, the first-ten-zeros fluctuation instance against `smoothZeroCountingN0`, and `Λ[Ξ]` as a named zero contribution.
- `stieltjes_limit_identity_of_finite_decompositions` — the abstract limit step: if the error contributions agree with finite decompositions on every truncation and both sides converge, the limits decompose `Z = M + L`.

**`IntegrationByParts.lean`** — algebraic/analytic scaffolding for the integration-by-parts S-error estimate (imports Mathlib interval integration, special functions).
- `tailGap_pos_of_abs_lt`, `tailGap_sq_le_sub_sq`, `tailGap_sq_le_add_sq`, `reciprocal_quadratic_sum_nonneg` — the tail gap `X − |x| > 0` and its squared comparisons, plus nonnegativity of the paired reciprocal Cauchy sum.
- `eventually_log_le_self`, `const_div_tendsto_zero_atTop` — `log X ≤ X` eventually and `A/X → 0`.
- `derivativeSidePartial`, `derivativeSideMajorant`, `derivativeSideMajorantPrimitive`, `intervalIntegral_abs_le_intervalIntegral_majorant`, `integral_eighteen_y_D_over_u3` — the IBP derivative-side partial integral `∫_T^X S·k'`, the named majorant `(C·log u + D)·18y/u³`, its explicit primitive, the `|∫ f| ≤ ∫ g` comparison, and the closed form of `∫_T^X 18·y·D/u³`.
- `closedFormSErrorBoundCD` (+ `closedFormFirstZeroErrorBound`, `closedFormSErrorBoundHalf4920`, `closedFormSErrorBoundHalfOne`, `closedFormSErrorBoundHalfPlusHalf`, the `_eq`/`_zero` evaluations) — the S-error bound in general `(C, D)` form and at the standard parameter specializations.
- `hasDerivAt_derivativeSideMajorantPrimitive`, `derivativeSideMajorant_continuousOn_Icc`, `{one_div_sq,log_div_sq}_tendsto_zero`, `neg_derivativeSideMajorantPrimitive_le_closedFormSErrorBoundCD` — the analytic facts (FTC, continuity, vanishing tails, primitive envelope) closing the derivative-side estimate.
- `logAffine_19_32`, `trueKernelLogMajorant(Primitive)`, the slab `log_T_le_*_of_le_*` ceilings, the box reciprocals `one_div_Tbox_le_one_div_*`/`x2_add_y2_le_T_half_sub_one_sq`, and `slabIBP_sum_le_closedFormFirstZeroErrorBound` — the per-slab numeric inputs and the assembled IBP slab sum bound.

**`LowHeightRegion.lean` / `MidHeightRegion.lean` / `HighHeightRegion.lean`** — the adaptive-`T` band selectors of the `[2π,10] / [10,140] / ≥140` split (import `IntegrationByParts`, Mathlib basics).
- `lowRegion`, `lowCompactRegion`, `lowTErrorControlled`, `lowResidualExplicitBoundAt` — the pre-first-zero band predicates and the parameterized low residual bound (a `closedFormFirstZeroErrorBound` specialization).
- `slabCD` — the deterministic `(C, D)` selector over the nine `[10,140]` slabs.
- `highComplementRegion`, `upperHalfPoint`, `highTClosedFormBound`, `exists_highT` — the high-band complement predicate, the `x + I·y` encoding, the `(1/2, 49/20)` closed-form bound, and the admissible-`T ≥ 140` witness.

**`StieltjesIntegral.lean`**, `FluctuationKernel.lean`, `TailLimits.lean` remain reserved placeholder stubs (no declarations); the limit identity `stieltjes_limit_identity_of_finite_decompositions` lives in `Stieltjes.lean`.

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
