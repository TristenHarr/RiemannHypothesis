/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiMellinGrowth

/-!
# Axiom audit for unconditional theta/Jensen growth of xi

These commands expose the trusted assumptions of the concrete factorial
envelope, its dyadic Jensen boundary estimate, and the resulting canonical
xi-zero distribution.
-/

namespace OverflowResidueRH

#print axioms norm_entireRiemannXi_le_factorial
#print axioms norm_entireXiPullback_le_factorial_of_norm_le_nat
#print axioms entireXiPullbackThetaDyadicBoundaryGrowthData
#print axioms entireXiPullbackCanonicalZeroDistributionFromTheta

end OverflowResidueRH
