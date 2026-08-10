/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.ZetaBacklundTuringCriterion

/-!
# Signature checks for the actual-zeta Backlund--Turing bridge

These examples pin the reviewer-facing theorem boundary without unfolding
implementation details.
-/

namespace OverflowResidueRH

noncomputable section

example (T : Real) : (zetaNontrivialZerosUpToHeightSet T).Finite :=
  zetaNontrivialZerosUpToHeightSet_finite T

example (T : Real) :
    zetaWeightedZeroCountUpToHeight T =
      ∑ s : ZetaNontrivialZeroUpToHeight T,
        analyticOrderNatAt riemannZeta s.1 :=
  zetaWeightedZeroCountUpToHeight_eq_sum T

example {A B : Real} (hAB : A ≤ B) :
    zetaWeightedZeroCountUpToHeight A ≤
      zetaWeightedZeroCountUpToHeight B :=
  zetaWeightedZeroCountUpToHeight_mono hAB

example (T : Real) :
    canonicalPositiveHeightOccurrenceCount T =
      zetaWeightedZeroCountUpToHeight T :=
  canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount T

example (H : ZetaBacklundTuringRemainderBound) :
    EntireXiPullbackCanonicalBacklundTuringHeightCountData :=
  H.toCanonicalHeightCountData

example (H : ZetaBacklundTuringRemainderBound) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example
    (Hcount : ZetaBacklundTuringRemainderBound)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_and_quotientLogGrowth
    Hcount hgrowth

example
    (Hcount : ZetaBacklundTuringRemainderBound)
    (h : Complex → Complex) (hdiff : Differentiable Complex h)
    (hexp : ∀ z : Complex,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_explicitLogGrowth
    Hcount h hdiff hexp hgrowth

example {A : Real}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        (F.toCanonicalZeroDistribution B))) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_lagarias_of_standardRectangleBacklund_and_quotientLogGrowth
    F B hgrowth

end

end OverflowResidueRH
