/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.JensenDyadicCountBridge

/-!
# Axiom audit for the Jensen/dyadic xi count bridge

These commands expose the trusted assumptions of the multiplicity-preserving
divisor comparison, the `O(R log R)` Jensen route, the broader fixed-rate
strictly subquadratic route, and their RH--Lagarias capstones.
-/

namespace OverflowResidueRH

#print axioms entireXiPullback_jensenCenter_value
#print axioms
  entireXiPullbackZeroOccurrence_dyadicBallCard_le_divisor
#print axioms
  entireXiPullbackZeroOccurrence_dyadicBallCard_le_divisor_real
#print axioms
  HadamardZeroDyadicGeometricCumulativeCountData.shellInvSqMass_summable
#print axioms
  HadamardZeroDyadicGeometricCumulativeCountData.invSq_summable
#print axioms
  HadamardZeroDyadicGeometricCumulativeCountData.toHadamardZeroInvSqSummability
#print axioms
  EntireXiPullbackDyadicBoundaryGrowthData.toDyadicCumulativeCountData
#print axioms
  EntireXiPullbackDyadicBoundaryGrowthData.toCanonicalZeroDistribution
#print axioms
  EntireXiPullbackDyadicSubquadraticLogGrowthData.toGeometricCumulativeCountData
#print axioms
  EntireXiPullbackDyadicSubquadraticLogGrowthData.toCanonicalZeroDistribution
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_jensenBoundaryGrowth_and_quotientLogGrowth
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_jensenBoundaryGrowth_explicitLogGrowth
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_subquadraticBoundaryLog
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_subquadraticBoundaryLog_explicit

end OverflowResidueRH
