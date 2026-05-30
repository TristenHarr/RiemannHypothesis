# `HadamardProduct`

*Genus-one Hadamard products and their regularized log-derivative — identity content only.*

Builds the entire-function factorization data feeding the reduction: the genus-one
Weierstrass factor `E₁(s/ρ) = (1−s/ρ)·exp(s/ρ)`, the finite / indexed-finite / infinite
products over zero ordinates, and the identity that each product's logarithmic derivative
is the regularized zero-sum `Σ (1/(s−ρ) + 1/ρ)`. **Identity-only**: no anti-Herglotz sign
claims or zero-free-region assumptions beyond AFZ-local hypotheses — the `HypothesisAudit`
layer records that discipline. Fully proved: no `sorry`/`admit`/`axiom`. Namespace:
`OverflowResidueRH`.

## Argument

1. **The genus-one factor.** `E₁(s/ρ) = (1−s/ρ)·exp(s/ρ)` is entire, nonvanishing off `ρ`,
   normalized `E₁(0)=1`, with per-factor logarithmic derivative `1/(s−ρ) + 1/ρ`
   (`logDeriv_hadamardGenus1Factor`).
2. **Log-derivative algebra.** `logDerivativeResponse = logDeriv` definitionally
   (`logDerivativeResponse_eq_logDeriv`), giving the product rule and the fact that equal
   log-derivatives force a quotient's derivative to vanish — the AFZ uniqueness hook.
3. **Products ⟹ regularized sum.** `logDeriv (∏ E₁(ρ)) = Σ (1/(s−ρ) + 1/ρ)` for finite and
   indexed-finite products (`logDeriv_finiteHadamardProduct_regularized`,
   `logDeriv_indexedFiniteHadamardProduct`); the infinite product (`tprod`) and series
   (`tsum`) lift this to arbitrary index sets, each normalized to `1` at the origin.

## Contents

**`GenusOne.lean`** — the factor and the `logDeriv` bridge (imports `ComplexAnalysis.LogDerivative`, Mathlib `LogDeriv`).
- `hadamardGenus1Factor` + `_ne_zero`/`_differentiableAt`/`_zero`/`_self_eq_zero` — the factor, its basic analytic facts, and its vanishing at the own zero `s = ρ`.
- `logDerivativeResponse_eq_logDeriv`, `logDerivativeResponse_mul_eq_add`, `deriv_div_eq_zero_of_logDerivativeResponse_eq` — `logDerivativeResponse` ↔ Mathlib `logDeriv`.
- `logDeriv_hadamardGenus1Factor`, `logDerivativeResponse_hadamardGenus1Factor` — the per-factor `1/(s−ρ) + 1/ρ`.

**`InfiniteProducts.lean`** — finite/indexed/infinite products (imports `GenusOne`, Mathlib `InfiniteSum`).
- `finiteHadamardProduct`, `indexedFiniteHadamardProduct`, `infiniteHadamardProduct`, `hadamardRegularizedLogDerivSeries`, `finiteHadamardRegularizedSum` — the products and series.
- `logDeriv_finiteHadamardProduct(_regularized)`, `logDeriv_indexedFiniteHadamardProduct` (+ `logDerivativeResponse` variants) — log-derivative = regularized zero-sum.
- `indexedFiniteHadamardProduct_zero`, `infiniteHadamardProduct_zero`, `deriv_indexedFiniteHadamardProduct(_eq_response)` — normalization and the finite derivative identity.

**`ExponentialPrefactor.lean`** — z-plane zero contributions for an exponential-affine prefactor `C·exp(a + b·s)` (imports `InfiniteProducts`). Identity content only.
- `expAffineHadamardPullbackZeroContribution`, `expAffineHadamardPullbackZeroContributionExpanded` — the pullback of `Σ_ρ (1/(s−ρ) + 1/ρ) + b` to the critical-line variable `s = ½ + I·z`, in series and termwise-expanded form.

**`LogDerivative.lean`** — locally-uniform convergence and the log-derivative-of-limit identity (imports `InfiniteProducts`, `Xi.Definitions`, Mathlib `LocallyUniformLimit`/`Multipliable`). On the AFZ region where finite truncations converge locally uniformly, the infinite product is holomorphic and `Λ[∏] = Σ (1/(s−ρ) + 1/ρ)`. The hard analytic content (LUC on the AFZ region) is isolated in `…LimitData` hypotheses and transported via Mathlib's Weierstrass derivative theorem.
- `HadamardLocallyUniformProductData`, `HadamardLogDerivLimitData` — analytic-legitimacy bundles (AFZ / arbitrary region).
- `HadamardFiniteExhaustion`, `HadamardFiniteDerivativeLimitData`, `HadamardProductLocallyUniformLimitData` — finite-truncation convergence interfaces.
- `HadamardFiniteDerivativeLimitData.logDeriv_eq_tsum_at` — the LUC log-derivative interchange `Λ[P] = Σ`.

**`CompletedXi.lean`** — Ξ-facing Hadamard log-derivative *sources* and the full completed-ξ factorization (imports `ComplexAnalysis.LogDerivative`, `Xi.{Definitions, Pullback}`, `LogDerivative`/`EntireXi` above, `GammaCancellation.EntireXiBridge`). A source bundles a zero-contribution function with the identity `logDerivativeResponse = zeroContribution` away from zeros.
- `XiPullback.HadamardLogDerivSource`, `…AwayFromZeros` (+ `.of_unguarded`) — z-plane sources; `CompletedXi.LogDerivSourceAwayFromZeros` — ξ-side (s-plane) source.
- `pullbackZeroContribution`, `XiPullback.HadamardLogDerivSourceAwayFromZeros.of_completedXi` — pull the ξ-side contribution to the z-plane via the chain rule `Λ[Ξ] = I·Λ[ξ]`.
- `CompletedXi.HadamardProductData` + `.of_hadamardProductData`, `CompletedXi.LogDerivSourceAwayFromZeros.of_entireXi`, `canonicalCompletedXiLogDerivativeSourceAwayFromZeros` — the Hadamard-product identification and the canonical ξ-side source obtained from the entire-ξ source through the Γ-cancellation bridge.
- `CompletedXiHadamardProductWithZeros` + `.of_factorization_luc_invSq`, `CompletedXiHadamardFactorizationData`, `CompletedXiHadamardPrefactorData`, `ConcreteCompletedXiZeroSystem`, `CompletedXiZeroInvSqDistribution` (+ `.toHadamardZeroInvSqSummability`), `ConcreteCompletedXiHadamardFactorization` (+ `.toFactorizationData`), `ConcreteCompletedXiHadamardInputs` (+ `.toClassicalAnalyticInputs`) — the factorization `ξ = prefactor·∏ E₁(·/ρ)` assembled from inverse-square zero data, the LUC log-derivative interchange, away-from-zeros prefactor properties, the full concrete analytic-agent input package, and its extraction into the classical analytic-inputs bundle consumed downstream.
- `HadamardProductLUCOnXiNonzeroData.{toLUCLogDerivData, of_finiteDerivativeLimitData}` — completed-ξ-nonzero LUC data, built from finite-derivative convergence with the no-collision and product-nonvanishing guards discharged by the factorization.

**`EntireXi.lean`** — Hadamard data for the genuine entire ξ (imports `LogDerivative` above, `Xi.{Definitions, FunctionalEquation}`, `GammaCancellation.EntireXiBridge`).
- `EntireXiLogDerivativeSourceAwayFromZeros`, `ConcreteEntireXiZeroSystem`, `EntireXiNonzeroZeroIndex` — the away-from-zeros source, the concrete nonzero zero system, and the canonical nonzero-zero subtype.
- `EntireXiHadamardPrefactor` (+ `.exp_affine`), `HadamardProductLUCOnEntireXiNonzeroData` (+ `.toLUCLogDerivData`, `.of_LUCLogDerivData`, `.toLogDerivLimitData`) — exp-affine prefactor properties and locally-uniform-convergence log-derivative data on the entire-ξ nonzero locus, built from / transported to a region-based LUC bundle.
- `EntireXiHadamardFactorization` (+ `.of_quotientFactorization`), `EntireXiHadamardQuotientFactorization`, `EntireXiZeroInvSqDistribution` (+ `.toHadamardZeroInvSqSummability`, `.infiniteProduct_ne_zero`, `.of_invSqSummable_normProper`), `EntireXiClassicalHadamardTheorem` — the factorization identity (product and quotient forms, the quotient form discharging the removable-singularity bookkeeping), the RvM-style inverse-square zero distribution, and the publication-level Hadamard theorem bundle for entire ξ.
- `entireRiemannXi_not_eventuallyEq_zero`, `entireRiemannXi_zeroSet_locallyFinite`, `entireRiemannXi_zeroSet_finite_in_closedBall`, `EntireXiCanonicalZeroNormProper` (+ the proof `entireXiCanonicalZeroNormProper`), `entireXiCanonicalZeroNormCeilFiberFinite`, `entireXiCanonicalZeroNormCeilFiber_pred_lt_norm`, `EntireXiCanonicalZeroCeilFiberInvSqMajorant` — zero-discreteness for the genuine `entireRiemannXi`: not locally zero, locally finite and finite in closed balls, the canonical norm-properness now proved (not hypothesized), and the norm-ceiling shell facts feeding inverse-square mass bounds.
- `entireRiemannXi_zero` (`= 1/2`), `concreteEntireXiZeroSystem` — the nonzero value pinning ξ off the identically-zero case, and the canonical `ConcreteEntireXiZeroSystem` indexed by `EntireXiNonzeroZeroIndex`.

## Architecture & imports

```text
ComplexAnalysis ─→ GenusOne ─→ InfiniteProducts ─→ LogDerivative ←─ Xi.Definitions
GammaCancellation.EntireXiBridge ─→ EntireXi, CompletedXi
```

The generic product chain (`GenusOne → InfiniteProducts → LogDerivative`) is self-contained;
the Ξ-facing files `EntireXi`/`CompletedXi` sit above it and additionally consume the
Γ-cancellation bridge to transport the entire-ξ log-derivative source to the completed ξ.

- **May import:** `ComplexAnalysis`, `Xi`, `GammaCancellation.EntireXiBridge`; generic analytic Mathlib files.
- **Must not import:** `ZeroCounting.Backlund`, `ZeroCounting.Turing`, `Reduction`.

## Public names

Identity content only; keep generic genus-one product machinery apart from Xi-specific
publication bundles (see `docs/naming.md`).

## Build

```bash
lake env lean RiemannHypothesis/HadamardProduct/<File>.lean
```
