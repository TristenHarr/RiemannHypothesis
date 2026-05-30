# `CauchyKernel`

*The paired Cauchy kernel: an anti-Herglotz building block and the cloud–tail route to
the Ξ sign.*

Builds the atomic positive-real-charge kernel `K_u(z) = 1/(z−u) + 1/(z+u) = 2z/(z²−u²)`,
whose imaginary part is automatically `≤ 0` on `ℍ`, and the cloud–tail machinery on top:
any positive-weighted sum of paired kernels is anti-Herglotz, and a `model = cloud + tail`
split with both pieces anti-Herglotz discharges `XiPullback.AntiHerglotzSign`. Also carries
the imaginary-kernel derivative bounds feeding the Stieltjes integration-by-parts route.
Fully proved: no `sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

For `z = x + i·y`, `y > 0`, real node `u`:

1. **The kernel is anti-Herglotz.** `Im K_u(z) = −y·(1/((x−u)²+y²) + 1/((x+u)²+y²)) ≤ 0`
   (`pairedCauchyKernel_im_eq`, `…_im_nonpos_at`).
2. **Positive sums inherit it.** Finite positive-weighted sums of paired kernels stay
   anti-Herglotz (`positive_paired_cloud_antiHerglotz`,
   `finitePositivePairedTail_antiHerglotz`), packaged as `PositivePairedCauchyTail`.
3. **Cloud + tail ⟹ sign.** `CloudTailDecomposition` (`R = cloud + tail`, both
   anti-Herglotz) gives `AntiHerglotzUHP R`; the Ξ-facing packages
   `XiRealCloudTailPackage` / `XiPositiveCloudTailPackage` discharge
   `XiPullback.AntiHerglotzSign`.
4. **Derivative envelopes.** The imaginary kernel `k_z(u) = Im K_u(z)`, its derivative
   `deriv_pairedCauchyImKernel`, and triangle / separation / split bounds set up the
   Stieltjes tail IBP estimate `ImaginaryStieltjesTailIBPBound`.

## Contents

**`Basic.lean`** — the entire package (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative}`, `Xi.{Definitions, SignTargets}`, Mathlib calculus).
- `pairedCauchyKernel`, `pairedCauchyKernel_eq_two_mul`; `paired_cauchy_kernel_im_eq`, `pairedCauchyKernel_im_eq`/`…_im_nonpos`/`…_im_nonpos_at` — kernel, closed form, imaginary-part sign.
- `positive_paired_cloud_antiHerglotz`, `finitePositivePairedTail` + `…_antiHerglotz`, `PositivePairedCauchyTail` + `.antiHerglotz` — positive clouds and tails.
- `CloudTailDecomposition` + `.antiHerglotz`; `XiRealCloudTailPackage`, `XiPositiveCloudTailPackage` + `.implies_xiAntiHerglotzSign` — the split and its Ξ discharge.
- `pairedCauchyImKernel` + `…_nonpos`, `pairedCauchyImKernelDeriv` + `deriv_pairedCauchyImKernel`, `ImaginaryStieltjesTailIBPBound`, `abs_pairedCauchyImKernelDeriv_le_{triangle,sep,split}` — the imaginary kernel and its derivative envelopes.

**`SmoothTail.lean`** — the smooth-tail lower bound feeding the Stieltjes-tail estimate (imports `ZeroCounting.SmoothMainTerm`, Mathlib log).
- `positiveSmoothKernel`, `smoothTailRationalLowerBoundAbsNorm` — the manifestly-nonneg `Im K_u` form and the `y`-normalized rational tail bound; `smoothTailRationalLowerBoundAbs_neg_x` records its evenness in `x`.
- `smoothTail_kernel_le_five_y_div_T` — crude per-window envelope `≤ 5y/T` on the admissible region.
- `smoothTailRationalLowerBoundAbs_ge_22_15` — the sharp lower bound `(22/15)·ρ(T)·y/T ≤ smoothTailRationalLowerBoundAbs x y T` on the `A = 2` region with `T ≥ 2π`.
- `tailK_*`/`tailK*_const`/`smoothLBConst` — the per-slab tail coefficients and their rational floors for the `[10,140]` slab certificates.

**`FiniteCloud.lean`** — finite paired-Cauchy clouds over explicit zero ordinates (imports `Basic`).
- `simpleCloudSum`, `simpleCloudSumNorm`, `cloudImNegSum`, `cloudK_T` — the diagonal-only cloud lower bound `Σ 2y/(x²+γ²+y²)`, its `y`-normalized form, the exact `−Im cloud` sum, and the per-window cloud constant.
- `cloudTerm_lb`, `simpleCloudSumNorm_term_lower` — the per-zero bounds `2y/(x²+γ²+y²) ≤ y/((x−γ)²+y²)+y/((x+γ)²+y²)` and `2/(γ²+16) ≤ 2/(x²+γ²+y²)`.
- `zeros25ceil`, `zeros100ceil`, `zeros75ceil_tail` — integer-ceiling ordinate lists, with the per-slab `cloudK*_const` rational floors.

**`LowerBounds.lean`** — migration stub (not yet ported).

## Architecture & imports

```text
ComplexAnalysis, Xi ─→ CauchyKernel.Basic
```

- **May import:** `ComplexAnalysis`; `Xi.{Definitions, SignTargets}` where a statement
  genuinely mentions Ξ; `ZeroCounting.SmoothMainTerm` for density definitions.
- **Must not import:** `ExplicitFormula`, `XiDecomposition`, `HadamardProduct`,
  `GammaCancellation`, `Reduction`.

## Build

```bash
lake env lean RiemannHypothesis/CauchyKernel/<File>.lean
```

Kernel facts are algebraically heavy; keep generic Cauchy-kernel facts apart from
Xi-specific model facts.
