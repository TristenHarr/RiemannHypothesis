/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.CanonicalProductPairedGrowth

namespace OverflowResidueRH

noncomputable section

example : HadamardPairedCanonicalProductDyadicRLogRGrowthData
    entireXiPullbackZeroOccurrenceNegationPairingData.repLoc :=
  entireXiPullbackPairedCanonicalProductDyadicRLogRGrowthData

example : entireXiPullbackPairedRepDyadicCumulativeCountData.C =
    entireXiPullbackCompletedLFunctionHadamardData.dyadicZeros.C / 2 := rfl

example : entireXiPullbackPairedRepDyadicCumulativeCountData.C₀ =
    entireXiPullbackCompletedLFunctionHadamardData.dyadicZeros.C₀ / 2 := rfl

example (z : ℂ) :
    infiniteHadamardProduct entireXiPullbackZeroOccurrenceLoc z =
      pairedQuadraticProduct
        entireXiPullbackZeroOccurrenceNegationPairingData.repLoc z :=
  entireXiPullbackInfiniteHadamardProduct_eq_pairedQuadraticProduct z

end

end OverflowResidueRH
