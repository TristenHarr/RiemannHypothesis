/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowth
import RiemannHypothesis.Xi.CompletedLFunctionInstance

/-!
# Explicit order-one-scale growth for the nonzero xi canonical product

The unconditional xi dyadic divisor count instantiates the generic
`O(r (log r + 1)^2)` genus-one product bound.  The product in this file is the
occurrence product over nonzero xi zeros; the separate finite origin monomial
is not included in this data structure.  No finite-exponential-type claim is
made.
-/

namespace OverflowResidueRH

/-- Unconditional explicit dyadic logarithmic-square growth data for the
genus-one product over the nonzero multiplicity-bearing xi divisor. -/
noncomputable def
    entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData :
    HadamardCanonicalProductDyadicLogSqGrowthData
      entireXiPullbackZeroOccurrenceLoc :=
  entireXiPullbackCompletedLFunctionHadamardData.dyadicZeros
    |>.toCanonicalProductDyadicLogSqGrowthData

/-- The concrete xi data gives the dyadic norm bound with its packaged
coefficient and threshold. -/
theorem entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_logSq
    (K : Nat)
    (hK : entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData.lower ≤ K)
    (z : ℂ) (hz : ‖z‖ ≤ (2 : Real) ^ K) :
    ‖infiniteHadamardProduct entireXiPullbackZeroOccurrenceLoc z‖ ≤
      Real.exp
        (entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData.coefficient *
          ‖z‖ * (((K + 1 : Nat) : Real) ^ 2)) :=
  entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData.norm_le
    K hK z hz

end OverflowResidueRH
