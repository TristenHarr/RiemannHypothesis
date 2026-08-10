/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiLogNormGrowth

/-!
# Axiom audit for unconditional logarithmic growth of xi

These commands expose the trusted assumptions of both the reusable
dyadic-to-logarithmic-growth bridge and its unconditional theta--Mellin
specialization.
-/

namespace OverflowResidueRH

#print axioms
  EntireXiPullbackDyadicBoundaryGrowthData.hasSubquadraticLogNormGrowthAtInfinity
#print axioms entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity

end OverflowResidueRH
