/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Reduction.ArgumentPrincipleBacklund

/-!
# Stable signatures for the direct argument-principle/Backlund route
-/

namespace OverflowResidueRH

open Set
open scoped Interval

example {g : Complex → Complex} {left right bottom top : Real}
    (hg : DifferentiableOn Complex g
      ([[left, right]] ×ℂ [[bottom, top]])) :
    rectangleBoundaryIntegral g left right bottom top = 0 :=
  rectangleBoundaryIntegral_eq_zero_of_differentiableOn hg

example (R : ZetaRectangle) :
    R.rectangleLogDerivIntegral = R.mathlibBoundaryLogDerivIntegral :=
  R.rectangleLogDerivIntegral_eq_mathlibBoundary

example {A B : Real} (hAB : A <= B) :
    canonicalPositiveHeightOccurrenceSlabCard A B =
      ZetaRectangle.zetaWeightedZeroCountInHeightSlab A B :=
  canonicalPositiveHeightOccurrenceSlabCard_eq_zetaWeightedZeroCountInHeightSlab hAB

example {A B : Real} (hAB : A <= B) :
    Nat.card (ZetaRectangle.ZetaZeroOccurrenceInHeightSlab A B) =
      ZetaRectangle.zetaWeightedZeroCountInHeightSlab A B :=
  ZetaRectangle.natCard_zetaZeroOccurrenceInHeightSlab hAB

example {R : ZetaRectangle} (F : R.ArgumentPrincipleFormula) :
    F.argumentIndex =
      (canonicalPositiveHeightOccurrenceSlabCard R.bottom R.top : Int) :=
  F.argumentIndex_eq_canonicalSlabCard

example {R : ZetaRectangle} (F : R.ArgumentPrincipleFormula) :
    R.rectangleLogDerivIntegral =
      twoPiI * (canonicalPositiveHeightOccurrenceSlabCard
        R.bottom R.top : Complex) :=
  F.rectangleLogDerivIntegral_eq_canonicalSlabCard

example {R : ZetaRectangle} (H : R.ResidueIdentity) :
    R.rectangleLogDerivIntegral =
      twoPiI * (canonicalPositiveHeightOccurrenceSlabCard
        R.bottom R.top : Complex) :=
  H.rectangleLogDerivIntegral_eq_canonicalSlabCard

noncomputable example {R : ZetaRectangle} (H : R.ResidueIdentity) :
    R.ArgumentPrincipleFormula :=
  .ofResidueIdentity H

noncomputable example (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    ZetaBacklundTuringRemainderBound :=
  F.toBacklundTuringRemainderBound B

noncomputable example {A : Real}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    ZetaBacklundTuringRemainderBound :=
  F.toBacklundTuringRemainderBound B

example {A : Real}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    EntireXiPullbackCanonicalZeroDistribution :=
  F.toCanonicalZeroDistribution B

example {A : Real}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    F.toCanonicalZeroDistribution B =
      entireXiPullbackCanonicalZeroDistributionFromTheta :=
  standardRectangleBacklund_zeroDistribution_eq_thetaJensen F B

example (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    EntireXiPullbackCanonicalZeroDistribution :=
  F.toCanonicalZeroDistribution B

example (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    F.toCanonicalZeroDistribution B =
      entireXiPullbackCanonicalZeroDistributionFromTheta :=
  argumentPrincipleBacklund_zeroDistribution_eq_thetaJensen F B

end OverflowResidueRH
