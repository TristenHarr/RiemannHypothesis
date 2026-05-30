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
- `pairedCauchyImKernel` + `…_nonpos`/`neg_pairedCauchyImKernel_eq`, `pairedCauchyImKernelDeriv` + `deriv_pairedCauchyImKernel`/`pairedCauchyComplexKernelDeriv`, `ImaginaryStieltjesTailIBPBound`, `abs_pairedCauchyImKernelDeriv_le_{triangle,sep,split,adaptive_18}` — the imaginary kernel, its sign/positive-combination form, and the derivative envelopes (the last giving the `18y/u³` decay on `2(1+|x|+y) ≤ T ≤ u`).
- `pairedCauchyImKernelDeriv_continuous`, `continuous_pairedCauchyKernel_u_of_im_pos`, `norm_pairedCauchyKernel_le_const_div_sq_eventually` — `u`-continuity and the eventual `4(‖z‖+1)/u²` norm decay discharging the Stieltjes IBP integrability/convergence hypotheses.

**`SmoothTail.lean`** — the smooth-tail lower bound feeding the Stieltjes-tail estimate (imports `ZeroCounting.SmoothMainTerm`, Mathlib log).
- `positiveSmoothKernel` (+ `_nonneg`, `_eq_sum_one_sides`, `_continuous`), `smoothTailRationalLowerBoundAbsNorm` — the manifestly-nonneg `Im K_u` form (with its two-one-sided split and `u`-continuity) and the `y`-normalized rational tail bound; `smoothTailRationalLowerBoundAbs_neg_x` records evenness in `x` and `_eq_y_mul_norm` the `y`-factorization.
- `smoothTail_kernel_le_five_y_div_T`, `smoothTailRationalLowerBoundAbs_le_100y` — crude per-window envelopes (`≤ 5y/T` on the admissible region; `≤ 100y`).
- `smoothTailRationalLowerBoundAbs_ge_22_15` — the sharp lower bound `(22/15)·ρ(T)·y/T ≤ smoothTailRationalLowerBoundAbs x y T` on the `A = 2` region with `T ≥ 2π`; `smoothKernelNormFactor_ge_five_div_twentyNine` is the uniform kernel-factor floor `5/29` on the `x²+y² ≤ 16` box.
- `tailK_*`/`tailK*_const`/`tailK32_rat` (+ `tailK32_rat_antitone_T`)/`smoothLBConst` — the per-slab tail coefficients and their rational floors for the `[10,140]` slab certificates.

**`FiniteCloud.lean`** — finite paired-Cauchy clouds over explicit zero ordinates (imports `Basic`).
- `simpleCloudSum`, `simpleCloudSumNorm`, `cloudImNegSum`, `cloudK_T` — the diagonal-only cloud lower bound `Σ 2y/(x²+γ²+y²)`, its `y`-normalized form, the exact `−Im cloud` sum, and the per-window cloud constant.
- `cloudTerm_lb`, `simpleCloudSumNorm_term_lower`, `cloudImNegSum_ge_simpleCloudSum` — the per-zero bounds and the termwise `simpleCloudSum ≤ −Im cloud`.
- `simpleCloudSum_neg_x` (evenness in `x`), `simpleCloudSum_eq_y_mul_norm` (`y`-factorization), `simpleCloudSum_append_ge_left` (append monotonicity), `simpleCloudSum_ge_T_box_bound` (combined `x²+y² ≤ M²` cap giving `≥ 2y·Σ 1/(M²+γ²)`), `cloudK_T_antitone_T`.
- `zeros25ceil`, `zeros100ceil`, `zeros75ceil_tail` (+ `zeros100ceil_eq_zeros25ceil_append`) — integer-ceiling ordinate lists; `cloudLBConst` and the per-slab `cloudK*_const` rational floors, certified by the `cloudK*_const_le_zeros{25,100}ceil_sum` family.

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
