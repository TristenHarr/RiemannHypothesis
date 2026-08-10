/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.CompletedLFunction

/-!
# Axiom audit for the generic completed-L-function criterion
-/

namespace OverflowResidueRH

#print axioms HadamardZeroDyadicCumulativeCountData.toHadamardZeroInvSqSummability
#print axioms canonicalProductWithOrigin_analyticOrderAt
#print axioms
  canonicalProductWithOrigin_hasSubquadraticLogNormGrowthAtInfinity
#print axioms
  canonicalProductWithOrigin_hasSubquadraticCharacteristicGrowthAtInfinity
#print axioms CompletedLFunctionHadamardData.canonicalProduct_analyticOrderAt
#print axioms CompletedLFunctionHadamardData.canonicalProduct_characteristicGrowth
#print axioms
  CompletedLFunctionHadamardData.onlyRealZeros_iff_strictAntiHerglotz

end OverflowResidueRH
