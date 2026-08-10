/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiLogNormGrowth

/-!
# Signature checks for unconditional logarithmic growth of xi
-/

namespace OverflowResidueRH

example (H : EntireXiPullbackDyadicBoundaryGrowthData) :
    HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback :=
  H.hasSubquadraticLogNormGrowthAtInfinity

example : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback :=
  entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity

end OverflowResidueRH
