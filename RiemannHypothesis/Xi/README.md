# `Xi`

*The completed ξ, its critical-line pullback, and the reduction of RH to a sign law.*

The first RH-specific layer. It defines the completed `ξ` and the critical-line pullback
`Ξ(z) = ξ(½ + i·z)` — under which RH becomes "all zeros of the pullback are real" —
supplies the three inputs the `RealZeros` engine needs, and drives the resulting sign
condition to its irreducible core. Two tracks run in parallel: a **textbook** `ξ`
(`½·s·(s−1)·π^(−s/2)·Γ(s/2)·ζ(s)`) behind the abstract `CompletedXiRegularity` interface,
and a **Mathlib-grounded** entire `ξ` (`½·s·(s−1)·completedRiemannZeta₀ s + ½`) whose
regularity and factorization are proved outright.

Fully proved: no `sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

The pullback feeds `realZeros_of_antiHerglotz_logDerivative`; its three inputs, bundled as
`AntiHerglotzReflectionData`:

1. **Schwarz reflection.** `Ξ(z̄) = conj Ξ(z)`, from ξ-Schwarz *and* the functional
   equation `ξ(s)=ξ(1−s)` — the `−i·z̄` in `star(½+i·z)=½−i·z̄` forces the FE in.
2. **Pole witness.** Via the `RealZeros.EntireFunctions` pipeline from a
   `EntireZeroFactorizationHypothesis`.
3. **Anti-Herglotz sign.** `Im Λ[Ξ] ≤ 0` on `ℍ` — the open analytic statement. The chain
   rule `Λ[Ξ](z) = i·Λ[ξ](½+i·z)`, via `Im(i·w) = Re w`, recasts it as `Re Λ[ξ] ≤ 0` on
   `Re s < ½`.

Two discharges narrow what stays open:

4. **Entire track.** `entireRiemannXi` is *proved* entire and FE-symmetric, and the
   factorization is *proved* from non-triviality (isolated-zeros uniqueness). So
   `EntireXiPullback.zeros_real_of_schwarz_and_sign` reduces RH to exactly two named
   inputs: `EntireXi.schwarzReflection` and `EntireXi.leftHalfPlaneLogDerivSign`.
5. **Energy route (textbook).** The identity `∂_y‖Ξ‖² = −2‖Ξ‖²·Im Λ[Ξ]` turns
   `∂_y‖Ξ‖² ≥ 0` off zeros into input 3, reducing it to integrated double-kernel
   positivity `0 ≤ ∫∫ Φ(u)Φ(v)K` from `Ξ(z)=∫₀^∞ Φ(u)cos(zu)du` — a total-positivity
   statement, not the pointwise positivity the numerics refute.

## Contents

**`Definitions.lean`** — the functions (imports Mathlib `RiemannZeta`, `Gamma`).
- `completedXiFunction`, `XiPullback`, `CompletedXiRegularity` (abstract interface), `critical_shift_re`, `critical_shift_star`.
- `entireRiemannXi`, `EntireXiPullback`, `EntireRiemannXiRegularity`, `EntireXi.schwarzReflection`, `EntireXiPullback_nontrivial`.

**`FunctionalEquation.lean`** — reflection + entire-ξ regularity (imports `Definitions`).
- `XiPullback_schwarz` — textbook `Ξ(z̄)=conj Ξ(z)` from `CompletedXiRegularity`.
- `entireRiemannXi_differentiable`, `entireRiemannXi_one_sub`, `EntireRiemannXiRegularity_of_schwarz` — regularity proved modulo Schwarz.
- `EntireXiPullback_differentiable`, `EntireXiPullback_analyticAt`, `EntireXiPullback_schwarz`.

**`Pullback.lean`** — chain rule between planes (imports `ComplexAnalysis.LogDerivative`, `Definitions`, `FunctionalEquation`).
- `hasDerivAt_critical_shift`; `XiPullback_logDeriv_chain_rule`, `EntireXiPullback_logDeriv_chain_rule` — `Λ[·](z) = i·Λ[ξ](½+i·z)`.
- `CompletedXiDifferentiableOnLeftHalfPlane`, `completedXiRegularity_gives_leftHalfDiff`, `XiPullback_differentiableAt_of_completedXiRegularity`.

**`SignTargets.lean`** — equivalent targets and RH capstones (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative}`, `RealZeros.{Engine, EntireFunctions}`, `Xi.{Definitions, Pullback, FunctionalEquation}`).
- `HerglotzUHP`, `negHerglotzUHP_iff_antiHerglotzUHP` — Pick/Nevanlinna dual.
- `XiPullback.{AntiHerglotzSign, HerglotzSign}`, `CompletedXi.leftHalfPlaneLogDerivSign`, `XiPullback.AntiHerglotzSign_of_leftHalfPlaneLogDerivSign`.
- `XiPullback.zeros_real_of_regularity_factorization_sign` — **capstone, textbook (sign assumed)**.
- `EntireZeroFactorizationHypothesis_EntireXiPullback` — factorization proved from non-triviality.
- `EntireXiPullback.zeros_real_of_schwarz_and_sign` — **capstone, entire**: RH from Schwarz + sign.

**`Energy.lean`** — the energy route for the textbook pullback (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative}`, `RealZeros.EntireFunctions`, `Xi.{Definitions, Pullback, SignTargets}`).
- `XiPullbackEnergyMonotoneAwayFromZeros`; kernel scaffold `XiDoubleKernel.{finiteCosTransform, DoubleKernelEnergyData, IntegratedDoubleKernelPositivity, XiKernelEnergyBridge}`, `XiKernelEnergyInequality` + `…implies_energyMonotone`.
- `energy_logDeriv_algebra` (algebra core), `hasDerivAt_norm_sq_complex` (calculus core), `XiPullback.AntiHerglotzSign_of_verticalEnergyIdentity`.
- `XiPullback.AntiHerglotzSign_of_energyMonotone_and_diff`, `XiPullback_zeros_real_of_regularity_factorization_and_energyMonotone` — **capstone, textbook (sign derived from energy)**.

## Architecture & imports

```text
Definitions ─→ FunctionalEquation ─→ Pullback ─→ SignTargets ─→ Energy
                                       (SignTargets, Energy ← RealZeros.{Engine, EntireFunctions})
```

`Energy` is the leaf; `SignTargets` and `Energy` carry the textbook capstones,
`SignTargets` the entire-ξ capstone.

- **May import:** `ComplexAnalysis`, `RealZeros`; Mathlib analytic / special-function /
  integration APIs.
- **Must not import:** `ZeroCounting`, `ExplicitFormula`, `HadamardProduct`, `Reduction`
  (except in a clearly named bridge file).

## Build

```bash
lake env lean RiemannHypothesis/Xi/<File>.lean
```

Defines objects and target statements; keep certificate-heavy proofs out of this layer.
