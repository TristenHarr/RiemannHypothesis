/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Reduction.ArgumentPrincipleBacklund
import RiemannHypothesis.Xi.CanonicalQuotientCriterion

/-!
# RH--Lagarias criteria from the actual zeta Backlund--Turing count

This short terminal bridge replaces the xi-specific height-count argument of
the earlier capstone by `ZetaBacklundTuringRemainderBound`, whose count is the
actual Mathlib `riemannZeta` zero count with analytic multiplicity.  The exact
xi--zeta occurrence equivalence and all shell geometry are proved upstream in
`Reduction.BacklundCanonicalDivisor`.
-/

namespace OverflowResidueRH

/-- RH is equivalent to strict Lagarias positivity from a classical
Backlund--Turing bound for the actual zeta count and subquadratic growth of
the automatically constructed canonical quotient logarithm. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_and_quotientLogGrowth
    (Hcount : ZetaBacklundTuringRemainderBound)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity := by
  apply
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_and_quotientLogGrowth
      Hcount.toCanonicalHeightCountData
  simpa [ZetaBacklundTuringRemainderBound.toCanonicalZeroDistribution,
    ZetaBacklundTuringRemainderBound.toShellBound] using hgrowth

/-- Witness-oriented version using an explicitly supplied entire logarithm
of the canonical quotient. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_explicitLogGrowth
    (Hcount : ZetaBacklundTuringRemainderBound)
    (h : Complex → Complex) (hdiff : Differentiable Complex h)
    (hexp : ∀ z : Complex,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_explicitLogGrowth
    Hcount.toCanonicalHeightCountData h hdiff hexp hgrowth

/-! ## The fixed standard-rectangle route -/

/-- RH is equivalent to strict Lagarias positivity when the direct route is
supplied in its strongest explicit form: residue identities for the concrete
standard rectangles, a Backlund estimate for those same four-edge integrals,
and subquadratic growth of the resulting canonical quotient logarithm. -/
theorem
    riemannHypothesis_iff_lagarias_of_standardRectangleBacklund_and_quotientLogGrowth
    {A : Real}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        (F.toCanonicalZeroDistribution B))) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity := by
  let Hcount : ZetaBacklundTuringRemainderBound :=
    F.toBacklundTuringRemainderBound B
  apply
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_and_quotientLogGrowth
      Hcount
  simpa [Hcount,
    ZetaRectangle.ZetaStandardRectangleResidueFormula.toCanonicalZeroDistribution]
    using hgrowth

end OverflowResidueRH
