/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.CompletedLFunctionProducts
import RiemannHypothesis.Xi.CompletedLFunctionInstance
import RiemannHypothesis.Xi.RiemannHypothesisBridge

/-!
# A second self-dual completed L-function instance: the completed zeta square

The square of the entire completed zeta function is the completion of the
degree-two product L-function `ζ(s)^2` after the same pole-killing factors used
for Riemann xi.  In centered critical-line coordinates it is simply
`EntireXiPullback z ^ 2`.

This file fully instantiates `CompletedLFunctionHadamardData` for that product:
the divisor is the disjoint union of two xi occurrence divisors, so every
analytic multiplicity is doubled.  The construction is unconditional, while
its real-zero/sign criterion remains equivalent to RH, as it must: squaring
does not change the zero set.
-/

namespace OverflowResidueRH

/-- The centered entire completion of the product L-function `ζ(s)^2`. -/
noncomputable def EntireCompletedZetaSquarePullback (z : ℂ) : ℂ :=
  EntireXiPullback z ^ 2

/-- The completed zeta-square pullback fully inhabits the generic completed-L
Hadamard interface, with two tagged copies of every xi zero occurrence. -/
noncomputable def entireCompletedZetaSquarePullbackHadamardData :
    CompletedLFunctionHadamardData
      EntireCompletedZetaSquarePullback
      (EntireXiPullbackZeroOccurrence ⊕ EntireXiPullbackZeroOccurrence) := by
  change CompletedLFunctionHadamardData
    (fun z ↦ EntireXiPullback z ^ 2)
    (EntireXiPullbackZeroOccurrence ⊕ EntireXiPullbackZeroOccurrence)
  exact entireXiPullbackCompletedLFunctionHadamardData.sq

/-- Generic real-zero/anti-Herglotz criterion for the completed zeta square. -/
theorem entireCompletedZetaSquarePullback_onlyRealZeros_iff_strictAntiHerglotz :
    HasOnlyRealZeros EntireCompletedZetaSquarePullback ↔
      StrictAntiHerglotzUHP
        (logDerivativeResponse EntireCompletedZetaSquarePullback) :=
  entireCompletedZetaSquarePullbackHadamardData
    |>.onlyRealZeros_iff_strictAntiHerglotz

/-- Squaring the completed zeta function introduces no new zero-location
content: its real-zero assertion is exactly RH. -/
theorem riemannHypothesis_iff_entireCompletedZetaSquarePullback_onlyRealZeros :
    RiemannHypothesis ↔ HasOnlyRealZeros EntireCompletedZetaSquarePullback := by
  rw [riemannHypothesis_iff_entireXiPullback_zeros_real]
  change HasOnlyRealZeros EntireXiPullback ↔
    HasOnlyRealZeros (fun z ↦ EntireXiPullback z ^ 2)
  exact (hasOnlyRealZeros_sq_iff EntireXiPullback).symm

/-- The zeta-square sign criterion is another unconditional, fully inhabited
completed-L reformulation of RH, not an independent proof of it. -/
theorem riemannHypothesis_iff_entireCompletedZetaSquarePullback_strictAntiHerglotz :
    RiemannHypothesis ↔
      StrictAntiHerglotzUHP
        (logDerivativeResponse EntireCompletedZetaSquarePullback) := by
  rw [riemannHypothesis_iff_entireCompletedZetaSquarePullback_onlyRealZeros,
    entireCompletedZetaSquarePullback_onlyRealZeros_iff_strictAntiHerglotz]

end OverflowResidueRH
