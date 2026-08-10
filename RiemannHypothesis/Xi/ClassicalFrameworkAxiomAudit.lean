/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.ClassicalFrameworkSignatures

/-!
# Axiom audit for the classical entire-function framework

The conditional theorems below take theorem packages as ordinary arguments;
they do not add project axioms.  `#print axioms` makes that distinction
machine-visible.
-/

namespace OverflowResidueRH

#print axioms JensenConvergenceData.toLaguerrePolyaApproximationData
#print axioms roots_real_of_jensen_hyperbolicity
#print axioms hermiteBiehlerUHP_derivativeCompanion_iff
#print axioms hermiteBiehlerUHP_derivativeCompanion_iff_strictAntiHerglotz
#print axioms normalizedPolynomialHermiteBiehler_iff_interlacing
#print axioms entireHermiteBiehler_iff_orientedStrictInterlacing
#print axioms HermiteBiehlerUHP.ne_zero
#print axioms riemannHypothesis_iff_entireXiPullback_jensenHyperbolicity
#print axioms riemannHypothesis_iff_entireXiPullback_fullHermiteBiehler
#print axioms riemannHypothesis_and_companionNoRealZeros_iff_entireXiPullback_derivativeInterlacing

end OverflowResidueRH
