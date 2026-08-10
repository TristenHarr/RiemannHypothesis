/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.CanonicalQuotientCharacteristicGrowth
import RiemannHypothesis.Xi.CanonicalQuotientThetaCharacteristicGrowth

/-!
# Signature checks for the Nevanlinna canonical-quotient bridge
-/

namespace OverflowResidueRH

example (H : EntireXiPullbackCanonicalCharacteristicGrowthData) :
    HasSubquadraticLogNormGrowthAtInfinity
      entireXiPullbackCanonicalQuotient :=
  H.quotient_logNorm_subquadraticAtInfinity

example (H : EntireXiPullbackCanonicalCharacteristicGrowthData) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      EntireXiPullback z = c * entireXiPullbackCanonicalProduct z :=
  H.exists_constant_factorization

example
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hxi : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_lagarias_of_backlundTuring_xiLogNorm_productCharacteristic
    Hcount hxi hproduct

example
    (hxi : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_lagarias_of_theta_xiLogNorm_productCharacteristic
    hxi hproduct

end OverflowResidueRH
