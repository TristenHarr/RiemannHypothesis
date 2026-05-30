/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.InfiniteProducts

/-!
# HadamardProduct.ExponentialPrefactor

The z-plane zero-contribution functions attached to an exponential-affine Hadamard
prefactor `C·exp(a + b·s)`. These pull the regularized ξ-side zero sum
`Σ_ρ (1/(s−ρ) + 1/ρ) + b` to the critical-line variable via `s = ½ + I·z`, both in the
series form and in the explicitly expanded form. Identity content only.

## Main declarations

* `expAffineHadamardPullbackZeroContribution` — the z-plane zero contribution as the
  pullback of the regularized log-derivative series plus the affine slope `b`.
* `expAffineHadamardPullbackZeroContributionExpanded` — the same contribution written
  with the zero sum expanded termwise.
-/

namespace OverflowResidueRH

/-- The z-plane zero-contribution from an exp-affine prefactor: the
pullback of `Σ_ρ (1/(s−ρ)+1/ρ) + b`. -/
noncomputable def expAffineHadamardPullbackZeroContribution
    {ι : Type*} (zeroLoc : ι → ℂ) (b : ℂ) : ℂ → ℂ :=
  fun z =>
    Complex.I *
      (hadamardRegularizedLogDerivSeries zeroLoc ((1 / 2 : ℂ) + Complex.I * z)
        + b)

/-- The expanded z-plane zero-contribution from an exp-affine prefactor, with the
regularized zero sum written out termwise. -/
noncomputable def expAffineHadamardPullbackZeroContributionExpanded
    {ι : Type*} (zeroLoc : ι → ℂ) (b : ℂ) : ℂ → ℂ :=
  fun z =>
    Complex.I *
      (∑' i : ι,
          (1 / (((1 / 2 : ℂ) + Complex.I * z) - zeroLoc i)
            + 1 / zeroLoc i)
        + b)

end OverflowResidueRH
