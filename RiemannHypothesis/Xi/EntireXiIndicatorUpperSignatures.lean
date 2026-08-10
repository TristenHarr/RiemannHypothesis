/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiIndicatorUpper

namespace OverflowResidueRH

noncomputable section

example : RLogRUpperIndicatorData EntireXiPullback :=
  entireXiPullback_rLogRUpperIndicatorData

example (θ : ℝ) :
    entireXiPullback_rLogRUpperIndicatorData.upper θ =
      entireXiPullbackThetaDyadicBoundaryGrowthData.A / Real.log 2 :=
  rfl

example (θ : ℝ) :
    rLogRRayIndicator EntireXiPullback θ ≤
      (entireXiPullbackThetaDyadicBoundaryGrowthData.rLogRRate : ℝ) :=
  entireXiPullback_rLogRRayIndicator_le_rLogRRate θ

example : Prop := EntireXiPullbackExactRLogRIndicator

end

end OverflowResidueRH
