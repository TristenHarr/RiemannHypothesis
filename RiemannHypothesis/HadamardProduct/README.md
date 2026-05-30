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
- `hadamardGenus1Factor` + `_ne_zero`/`_differentiableAt`/`_zero` — the factor and its basic analytic facts.
- `logDerivativeResponse_eq_logDeriv`, `logDerivativeResponse_mul_eq_add`, `deriv_div_eq_zero_of_logDerivativeResponse_eq` — `logDerivativeResponse` ↔ Mathlib `logDeriv`.
- `logDeriv_hadamardGenus1Factor`, `logDerivativeResponse_hadamardGenus1Factor` — the per-factor `1/(s−ρ) + 1/ρ`.

**`InfiniteProducts.lean`** — finite/indexed/infinite products (imports `GenusOne`, Mathlib `InfiniteSum`).
- `finiteHadamardProduct`, `indexedFiniteHadamardProduct`, `infiniteHadamardProduct`, `hadamardRegularizedLogDerivSeries`, `finiteHadamardRegularizedSum` — the products and series.
- `logDeriv_finiteHadamardProduct(_regularized)`, `logDeriv_indexedFiniteHadamardProduct` (+ `logDerivativeResponse` variants) — log-derivative = regularized zero-sum.
- `indexedFiniteHadamardProduct_zero`, `infiniteHadamardProduct_zero`, `deriv_indexedFiniteHadamardProduct(_eq_response)` — normalization and the finite derivative identity.

**`LogDerivative.lean`** — locally-uniform convergence and the log-derivative-of-limit identity (imports `InfiniteProducts`, `Xi.Definitions`, Mathlib `LocallyUniformLimit`/`Multipliable`). On the AFZ region where finite truncations converge locally uniformly, the infinite product is holomorphic and `Λ[∏] = Σ (1/(s−ρ) + 1/ρ)`. The hard analytic content (LUC on the AFZ region) is isolated in `…LimitData` hypotheses and transported via Mathlib's Weierstrass derivative theorem.
- `HadamardLocallyUniformProductData`, `HadamardLogDerivLimitData` — analytic-legitimacy bundles (AFZ / arbitrary region).
- `HadamardFiniteExhaustion`, `HadamardFiniteDerivativeLimitData`, `HadamardProductLocallyUniformLimitData` — finite-truncation convergence interfaces.
- `HadamardFiniteDerivativeLimitData.logDeriv_eq_tsum_at` — the LUC log-derivative interchange `Λ[P] = Σ`.

**`CompletedXi.lean`** — Ξ-facing Hadamard log-derivative *sources* (imports `ComplexAnalysis.LogDerivative`, `Xi.{Definitions, Pullback}`). A source bundles a zero-contribution function with the identity `logDerivativeResponse = zeroContribution` away from zeros.
- `XiPullback.HadamardLogDerivSource`, `…AwayFromZeros` (+ `.of_unguarded`) — z-plane sources; `CompletedXi.LogDerivSourceAwayFromZeros` — ξ-side (s-plane) source.
- `pullbackZeroContribution`, `XiPullback.HadamardLogDerivSourceAwayFromZeros.of_completedXi` — pull the ξ-side contribution to the z-plane via the chain rule `Λ[Ξ] = I·Λ[ξ]`.
- `CompletedXi.HadamardProductData` + `.of_hadamardProductData` — the Hadamard-product identification supplying a ξ-side source.

**`EntireXi.lean`** — Hadamard data for the genuine entire ξ (imports `LogDerivative` above, `Xi.Definitions`).
- `EntireXiLogDerivativeSourceAwayFromZeros`, `ConcreteEntireXiZeroSystem`, `EntireXiNonzeroZeroIndex` — the away-from-zeros source, the concrete nonzero zero system, and the canonical nonzero-zero subtype.
- `EntireXiHadamardPrefactor`, `HadamardProductLUCOnEntireXiNonzeroData` — exp-affine prefactor properties and locally-uniform-convergence log-derivative data on the entire-ξ nonzero locus.

## Architecture & imports

```text
ComplexAnalysis ─→ GenusOne ─→ InfiniteProducts ─→ LogDerivative ←─ Xi.Definitions
```

- **May import:** `ComplexAnalysis`, `Xi`; generic analytic Mathlib files.
- **Must not import:** `ZeroCounting.Backlund`, `ZeroCounting.Turing`, `Reduction`.

## Public names

Identity content only; keep generic genus-one product machinery apart from Xi-specific
publication bundles (see `docs/naming.md`).

## Build

```bash
lake env lean RiemannHypothesis/HadamardProduct/<File>.lean
```
