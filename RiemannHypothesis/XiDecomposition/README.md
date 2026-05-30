# `XiDecomposition`

*The model + error-margin split of `Λ[Ξ]`, with adaptive windows and limit transfer.*

Packages the decomposition `Λ[Ξ] = model + error`, where `model` is anti-Herglotz on `ℍ`
(the known real-zero cloud plus the smooth positive-density tail) and the `error` (the
zero-counting fluctuation) is dominated in imaginary part by the model's own negative
margin. The margin absorbs the error, so the sum keeps `Im ≤ 0` — exactly
`XiPullback.AntiHerglotzSign`. A fixed window fails for large `|Re z|`, so the layer also
builds the adaptive covering family that lets the window track the probe, plus the
limit-transfer lemmas that make the density tail anti-Herglotz without formalizing
improper integration. Fully proved: no `sorry`/`admit`/`axiom`. Namespace:
`OverflowResidueRH`.

## Argument

1. **Margin ⟹ sign.** `AntiHerglotzWithErrorMargin model error` (`model` anti-Herglotz,
   `|Im error| ≤ −Im model`) gives `Im(model+error) ≤ 0`
   (`antiHerglotz_of_model_plus_error_margin`); `XiCloudDensityErrorPackage` instantiates
   it at `Λ[Ξ]` and discharges `XiPullback.AntiHerglotzSign`.
2. **Adaptive windows.** A `LocalXiCloudDensityErrorPackage` only needs the split on a
   `region`; `XiCloudDensityCoveringFamily` covers `ℍ` by such regions, and since the
   cutoff `gammaCutoffRegion (γ_{M(n)}) A` grows with `γ_{M(n)} → ∞`
   (`adaptiveWindow_covers_UHP`), the `A = 2` hypothesis
   `XiAdaptiveErrorMarginHypothesis` collapses the open content to one per-window margin
   inequality and still discharges the sign.
3. **Limit transfer.** Anti-Herglotz and margin domination both survive pointwise limits
   (`antiHerglotz_of_pointwise_limit`, `errorImDomination_of_pointwise_limit`), so the
   smooth density tail — a limit of positive paired-Cauchy Riemann sums — is
   anti-Herglotz (`PositivePairedTailLimit`), and the concrete `M = cloud + densityTail`
   model (`FiniteCloudPlusDensityLimitModel`, `XiKnownZerosDensityModel`) is
   unconditionally anti-Herglotz.

## Contents

**`Model.lean`** — the whole route (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative}`, `Xi.{Definitions, SignTargets}`, `CauchyKernel.Basic`, Mathlib `Filter.AtTopBot`).
- *Margin core:* `AntiHerglotzWithErrorMargin`, `antiHerglotz_of_model_plus_error_margin`, `XiCloudDensityErrorPackage` + `.implies_xiAntiHerglotzSign`.
- *Adaptive covering:* `LocalXiCloudDensityErrorPackage` + `.implies_regionAntiHerglotz`, `gammaCutoffRegion`/`canonicalGammaCutoffRegion`, `XiCloudDensityCoveringFamily`, `AdaptiveWindowData` + `adaptiveWindow_covers_UHP`, `AdaptiveXiMarginFamily`, `XiAdaptiveErrorMarginHypothesis` (+ projections, each `.implies_xiAntiHerglotzSign`).
- *Limit transfer:* `antiHerglotz_of_pointwise_limit`, `antiHerglotz_of_finitePositivePairedTail_limit`, `PositivePairedTailLimit` + `.antiHerglotz`, `marginDomination_of_pointwise_limit`, `errorImDomination_of_pointwise_limit`, `MarginDominationLimit`/`ErrorImDominationLimit` + their inequality projections.
- *Concrete model:* `FiniteCloudPlusDensityLimitModel` + `.antiHerglotz`, `XiKnownZerosDensityModel` + `.modelAnti`, `XiZeroCountingErrorMarginPackage` + `.implies_xiAntiHerglotzSign`.

**`Residual.lean`** — the smooth density-tail model data and finite building blocks of the `Λ[Ξ] = model + error` residual (imports `ComplexAnalysis.AntiHerglotz`, `ZeroCounting.SmoothMainTerm`, Mathlib interval integration).
- `cloudModel`, `pairedFiniteCloudFromZeros`, `pairedCauchyComplexKernelTrue`, `complexDensityTailPartial`, `smoothDensityTailModelPartial` — the finite cloud sums `∑ 1/(z−γ)+1/(z+γ)` (over a real zero list), the derivative kernel `1/(z−u)²−1/(z+u)²`, and the finite tail integrals.
- `SmoothDensityTailModelData`, `SmoothDensityTailFiniteAntiData` — the anti-Herglotz tail-model bundle and its finite-window form.
- `SmoothDensityTailModelConvergesUHP`, `SmoothDensityTailMajorantDataUHP` (+ `smoothDensityTailModel_converges_at_UHP`) — UHP-restricted convergence and majorant data (quantified over `0 < z.im` to avoid the real-axis pole), with convergence proved from the majorant bundle.
- `CloudDensityTailModelDecomposition` (+ `.model`) — the `cloud + densityTail` split whose `−Im` is bounded below by the rational lower bound `smoothTailRationalLowerBoundAbs` on the canonical adaptive `A = 2` region.
- `cloudModel_im_nonpos`, `pairedFiniteCloudFromZeros_antiHerglotz`, `smoothDensityTail_integrand_im_nonpos`, `smoothDensityTailModelPartial_im_nonpos` — the cloud sum and the finite cloud are anti-Herglotz on `ℍ` (list induction over the paired kernel), and for `ρ ≥ 0` the smooth-density integrand and its finite partial have `Im ≤ 0`; `linearDensityTail100` (+ `_neg_im`, giving `−Im = 100·z.im`) is a trivial massive-margin density tail.

**`ErrorBounds.lean`** — the residual-error side of `Λ[Ξ] = model + error` (imports `Residual`, `Model`). Identity content only.
- `xiResidualError` — the canonical residual `Λ[Ξ] − model` for a `CloudDensityTailModelDecomposition`.
- `errorMargin_at_XiPullback_zero_of_decomp` — the per-point margin inequality `|Im(error)| ≤ −Im(model)` at a UHP zero of `XiPullback`, where totalization forces `Λ[Ξ] = 0` (lets the analytic hypotheses skip the zero case).

## Architecture & imports

```text
Xi, CauchyKernel ─→ XiDecomposition.Model
```

- **May import:** `Xi`, `CauchyKernel`, `ZeroCounting.SmoothMainTerm`.
- **Must not import:** `HadamardProduct`, `GammaCancellation`, `Reduction`.

## Public names

Use `lowHeight`, `midHeight`, `highHeight` in public structures; `Hlow`/`Hmid`/`Hhigh`
are local variable names only (see `docs/naming.md`).

## Build

```bash
lake env lean RiemannHypothesis/XiDecomposition/<File>.lean
```

A stable middle layer; keep it definitional and model-side — no final reduction front
doors here.
