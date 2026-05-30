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

**`SmoothTail.lean`** — the elementary tail bump `smoothTail T = log(1+T)/(1+T)` (for `T > 0`, else `0`) used in the integration-by-parts estimate, with its defining identity `smoothTail_eq`, nonnegativity `smoothTail_nonneg`, and the bound `smoothTail_le : smoothTail T ≤ log(1+T)` for `T ≥ 1` (imports `ZeroCounting.SmoothMainTerm`, Mathlib log).

**`FiniteCloud.lean`, `LowerBounds.lean`** — migration stubs (not yet ported).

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
