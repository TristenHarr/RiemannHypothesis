/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.ZetaBacklundTuringCriterion

/-!
# Axiom audit for the actual-zeta Backlund--Turing bridge

These commands expose the trusted assumptions of the exact zeta count, its
multiplicity-preserving identification with the canonical xi divisor, and the
two terminal RH--Lagarias criteria.
-/

namespace OverflowResidueRH

#print axioms zetaNontrivialZerosUpToHeightSet_finite
#print axioms zetaWeightedZeroCountUpToHeight_eq_sum
#print axioms zetaWeightedZeroCountUpToHeight_mono
#print axioms canonicalPositiveHeightOccurrenceEquivZetaOccurrence
#print axioms canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount
#print axioms ZetaBacklundTuringRemainderBound.toCanonicalHeightCountData
#print axioms ZetaBacklundTuringRemainderBound.toCanonicalZeroDistribution
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_and_quotientLogGrowth
#print axioms
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_zetaBacklundTuring_explicitLogGrowth
#print axioms
  riemannHypothesis_iff_lagarias_of_standardRectangleBacklund_and_quotientLogGrowth

end OverflowResidueRH
