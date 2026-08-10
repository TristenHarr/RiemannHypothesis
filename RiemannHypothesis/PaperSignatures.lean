/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.PaperXiBridge

/-!
# Signature and edge-case regression checks

These examples deliberately restate the public theorem types. They make
hypothesis drift visible in CI and record the constant-polynomial edge case
for strictness.
-/

namespace OverflowResidueRH

noncomputable section

example {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrowth : HasSublinearNormGrowth f) :
    ∃ b : ℂ, ∀ z : ℂ, f z = b :=
  differentiable_eq_const_of_sublinearNormGrowth hf hgrowth

example {f : ℂ → ℂ} (hf : HasSublinearNormGrowth f) (c : ℂ) :
    HasSublinearNormGrowth (fun z => f z + c) :=
  hf.add_const c

example {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrowth : HasSubquadraticNormGrowth f) :
    ∃ a b : ℂ, ∀ z : ℂ, f z = a + b * z :=
  differentiable_eq_affine_of_subquadraticNormGrowth hf hgrowth

example {f : ℂ → ℂ} (hf : HasSubquadraticNormGrowth f) (c : ℂ) :
    HasSubquadraticNormGrowth (fun z => f z + c) :=
  hf.add_const c

example {q : ℂ → ℂ} (hq : Differentiable ℂ q)
    (hq_ne : ∀ z : ℂ, q z ≠ 0) :
    ∃ h : ℂ → ℂ,
      Differentiable ℂ h ∧ ∀ z : ℂ, Complex.exp (h z) = q z :=
  exists_differentiable_log_of_differentiable_ne_zero hq hq_ne

example {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (horder : ∀ z : ℂ, analyticOrderAt f z = analyticOrderAt g z)
    (hfinite : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤) :
    Differentiable ℂ (entireQuotientCompletion f g) :=
  entireQuotientCompletion_differentiable hf hg horder hfinite

example (p : Polynomial ℂ) (hp : p ≠ 0) :
    StrictAntiHerglotzUHP (polynomialLogDerivResponse p) ↔
      0 < p.natDegree ∧
        ∀ rho : ℂ, p.eval rho = 0 → rho.im ≤ 0 :=
  polynomial_strictAntiHerglotz_iff_roots_closedLower p hp

example (p : Polynomial ℂ) (hp : p ≠ 0)
    (h_schwarz : ∀ z : ℂ, p.eval (star z) = star (p.eval z)) :
    StrictAntiHerglotzUHP (polynomialLogDerivResponse p) ↔
      0 < p.natDegree ∧
        ∀ rho : ℂ, p.eval rho = 0 → rho.im = 0 :=
  polynomial_strictAntiHerglotz_iff_roots_real p hp h_schwarz

example (c : ℂ) :
    ¬ StrictAntiHerglotzUHP
      (polynomialLogDerivResponse (Polynomial.C c)) := by
  intro hstrict
  have hI := hstrict Complex.I (by simp)
  simp [polynomialLogDerivResponse] at hI

example {zeroLoc : ℕ → ℂ} (H : NatHadamardZeroInvSqData zeroLoc) :
    HadamardZeroInvSqSummability zeroLoc :=
  H.toHadamardZeroInvSqSummability

example {ι : Type*} (zeroLoc : ι → ℂ)
    (H : HadamardZeroInvSqSummability zeroLoc)
    (hreal : ∀ i : ι, (zeroLoc i).im = 0)
    {z : ℂ} (hz : 0 < z.im) :
    (hadamardRegularizedLogDerivSeries zeroLoc z).im ≤ 0 :=
  hadamardRegularizedLogDerivSeries_im_nonpos_of_real_indexed
    zeroLoc H hreal hz

example {ι : Type*} [Nonempty ι] (zeroLoc : ι → ℂ)
    (H : HadamardZeroInvSqSummability zeroLoc)
    (hreal : ∀ i : ι, (zeroLoc i).im = 0)
    {z : ℂ} (hz : 0 < z.im) :
    (hadamardRegularizedLogDerivSeries zeroLoc z).im < 0 :=
  hadamardRegularizedLogDerivSeries_im_neg_of_real_indexed
    zeroLoc H hreal hz

example (zeroLoc : ℕ → ℂ)
    (H : NatHadamardZeroInvSqData zeroLoc)
    (hreal : ∀ i : ℕ, (zeroLoc i).im = 0) :
    StrictAntiHerglotzUHP
      (logDerivativeResponse (infiniteHadamardProduct zeroLoc)) :=
  infiniteHadamardProduct_strictAntiHerglotz_of_nat_invSqData
    zeroLoc H hreal

example {C a b : ℂ} (hC : C ≠ 0)
    (zeroLoc : ℕ → ℂ)
    (H : NatHadamardZeroInvSqData zeroLoc)
    (h_schwarz : ∀ z : ℂ,
      expAffineGenusOneProduct C a b zeroLoc (star z) =
        star (expAffineGenusOneProduct C a b zeroLoc z)) :
    StrictAntiHerglotzUHP
        (logDerivativeResponse
          (expAffineGenusOneProduct C a b zeroLoc)) ↔
      ∀ rho : ℂ,
        expAffineGenusOneProduct C a b zeroLoc rho = 0 → rho.im = 0 :=
  expAffineGenusOneProduct_strictAntiHerglotz_iff_zeros_real_of_schwarz
    hC zeroLoc H h_schwarz

example (m : ℕ) {C a b : ℂ} (hC : C ≠ 0)
    (zeroLoc : ℕ → ℂ)
    (H : NatHadamardZeroInvSqData zeroLoc)
    (h_schwarz : ∀ z : ℂ,
      expAffineGenusOneProductWithOriginMultiplicity
          m C a b zeroLoc (star z) =
        star (expAffineGenusOneProductWithOriginMultiplicity
          m C a b zeroLoc z)) :
    StrictAntiHerglotzUHP
        (logDerivativeResponse
          (expAffineGenusOneProductWithOriginMultiplicity
            m C a b zeroLoc)) ↔
      ∀ rho : ℂ,
        expAffineGenusOneProductWithOriginMultiplicity
            m C a b zeroLoc rho = 0 →
          rho.im = 0 :=
  expAffineGenusOneProductWithOriginMultiplicity_strictAntiHerglotz_iff_zeros_real_of_schwarz
    m hC zeroLoc H h_schwarz

example (m : ℕ) {C a b : ℂ} (hC : C ≠ 0)
    (zeroLoc : ℕ → ℂ) (H : NatHadamardZeroInvSqData zeroLoc) :
    analyticOrderAt
      (expAffineGenusOneProductWithOriginMultiplicity m C a b zeroLoc) 0 =
        (m : ℕ∞) :=
  expAffineGenusOneProductWithOriginMultiplicity_analyticOrderAt_zero
    m hC zeroLoc H

example :
    EntireXi.rightHalfPlaneStrictLogDerivSign ↔
      EntireXiPullback.StrictAntiHerglotzSign :=
  entireXi_rightHalfPlaneStrictLogDerivSign_iff_pullback

example :
    EntireXi.LagariasPositivity ↔
      EntireXi.rightHalfPlaneStrictLogDerivSign :=
  entireXi_lagariasPositivity_iff_rightHalfPlaneStrictLogDerivSign

example (h : EntireXi.LagariasPositivity) : RiemannHypothesis :=
  riemannHypothesis_of_entireXi_lagariasPositivity h

example (H : EntireXiPullbackExpAffineHadamardData) :
    H.C ≠ 0 :=
  H.constant_ne_zero

example (H : EntireXiPullbackExpAffineHadamardData) :
    H.b.im = 0 :=
  H.slope_real

example (H : EntireXiPullbackExpAffineHadamardData) :
    EntireXiPullback 0 = 0 ↔ H.originMultiplicity ≠ 0 :=
  H.center_zero_iff

example (H : EntireXiPullbackExpAffineHadamardData) :
    analyticOrderAt EntireXiPullback 0 =
      (H.originMultiplicity : ℕ∞) :=
  H.analyticOrderAt_zero

example (H : EntireXiPullbackExpAffineHadamardData) (z : ℂ) :
    EntireXiPullback z = 0 ↔
      (z = 0 ∧ H.originMultiplicity ≠ 0) ∨
        ∃ i : ℕ, z = H.zeroLoc i :=
  H.zero_iff_origin_or_exists_zeroLoc z

example (z : ℂ) :
    analyticOrderAt EntireXiPullback z ≠ ⊤ :=
  entireXiPullback_analyticOrderAt_ne_top z

example (z : ℂ) :
    analyticOrderAt EntireXiPullback z =
      analyticOrderAt entireRiemannXi
        ((1 / 2 : ℂ) + Complex.I * z) :=
  entireXiPullback_analyticOrderAt_eq_entireRiemannXi z

example {s : ℂ} (hs : entireRiemannXi s = 0) :
    analyticOrderAt entireRiemannXi s =
      analyticOrderAt riemannZeta s :=
  entireRiemannXi_analyticOrderAt_eq_riemannZeta_of_zero hs

example {s : ℂ} (hs : IsMathlibNontrivialZetaZero s) :
    analyticOrderNatAt entireRiemannXi s =
      analyticOrderNatAt riemannZeta s :=
  entireRiemannXi_analyticOrderNatAt_eq_riemannZeta_of_mathlib_nontrivial_zero hs

example {z : ℂ} (hz : EntireXiPullback z = 0) :
    analyticOrderAt EntireXiPullback z =
      analyticOrderAt riemannZeta
        ((1 / 2 : ℂ) + Complex.I * z) :=
  entireXiPullback_analyticOrderAt_eq_riemannZeta_of_zero hz

example {z : ℂ} (hz : EntireXiPullback z = 0) :
    analyticOrderNatAt EntireXiPullback z =
      analyticOrderNatAt riemannZeta
        ((1 / 2 : ℂ) + Complex.I * z) :=
  entireXiPullback_analyticOrderNatAt_eq_riemannZeta_of_zero hz

example (z : EntireXiPullbackNonzeroZero) :
    Nat.card {i : EntireXiPullbackZeroOccurrence // i.1 = z} =
      analyticOrderNatAt riemannZeta
        ((1 / 2 : ℂ) + Complex.I * z.1) :=
  entireXiPullbackZeroOccurrence_fiber_natCard_eq_riemannZeta_order z

example (z : ℂ) : EntireXiPullback (-z) = EntireXiPullback z :=
  EntireXiPullback_neg z

example {s : ℂ} (hs : entireRiemannXi s = 0) :
    s.re ∈ Set.Ioo (0 : ℝ) 1 :=
  entireRiemannXi_zero_re_mem_Ioo hs

example {z : ℂ} (hz : EntireXiPullback z = 0) :
    |z.im| < (1 / 2 : ℝ) :=
  entireXiPullback_zero_im_abs_lt_half hz

example : ¬ ∀ z w : ℂ, EntireXiPullback z = EntireXiPullback w :=
  EntireXiPullback_not_constant

example :
    analyticOrderAt EntireXiPullback 0 =
      (entireXiPullbackOriginMultiplicity : ℕ∞) :=
  entireXiPullback_analyticOrderAt_zero

example :
    entireXiPullbackOriginMultiplicity ≠ 0 ↔
      EntireXiPullback 0 = 0 :=
  entireXiPullbackOriginMultiplicity_ne_zero_iff

example (i : EntireXiPullbackZeroOccurrence) :
    EntireXiPullback (entireXiPullbackZeroOccurrenceLoc i) = 0 :=
  entireXiPullbackZeroOccurrenceLoc_is_zero i

example (z : EntireXiPullbackNonzeroZero) :
    Nat.card {i : EntireXiPullbackZeroOccurrence // i.1 = z} =
      analyticOrderNatAt EntireXiPullback z.1 :=
  entireXiPullbackZeroOccurrence_fiber_natCard z

example {z : ℂ} (hz : EntireXiPullback z = 0) (hz0 : z ≠ 0) :
    ∃ i : EntireXiPullbackZeroOccurrence,
      entireXiPullbackZeroOccurrenceLoc i = z :=
  entireXiPullbackZeroOccurrenceLoc_exhaustive hz hz0

example (z : ℂ) :
    (∃ i : EntireXiPullbackZeroOccurrence,
      entireXiPullbackZeroOccurrenceLoc i = z) ↔
      EntireXiPullback z = 0 ∧ z ≠ 0 :=
  exists_entireXiPullbackZeroOccurrenceLoc_iff z

example :
    HadamardZeroNormProper entireXiPullbackZeroOccurrenceLoc :=
  entireXiPullbackZeroOccurrenceNormProper

example : Countable EntireXiPullbackZeroOccurrence :=
  entireXiPullbackZeroOccurrence_countable_holds

example (H : EntireXiPullbackCanonicalZeroDistribution) :
    HadamardZeroInvSqSummability entireXiPullbackZeroOccurrenceLoc :=
  H.toHadamardZeroInvSqSummability

example (H : EntireXiPullbackCanonicalZeroDistribution) :
    Differentiable ℂ entireXiPullbackCanonicalProduct :=
  entireXiPullbackCanonicalProduct_differentiable H

example (H : EntireXiPullbackCanonicalZeroDistribution) (z : ℂ) :
    analyticOrderAt entireXiPullbackCanonicalProduct z =
      analyticOrderAt EntireXiPullback z :=
  entireXiPullbackCanonicalProduct_analyticOrderAt H z

example (H : EntireXiPullbackCanonicalZeroDistribution) :
    Differentiable ℂ entireXiPullbackCanonicalQuotient :=
  entireXiPullbackCanonicalQuotient_differentiable H

example (H : EntireXiPullbackCanonicalZeroDistribution) (z : ℂ) :
    entireXiPullbackCanonicalQuotient z ≠ 0 :=
  entireXiPullbackCanonicalQuotient_ne_zero H z

example (H : EntireXiPullbackCanonicalZeroDistribution) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ z : ℂ, Complex.exp (h z) = entireXiPullbackCanonicalQuotient z :=
  exists_differentiable_log_entireXiPullbackCanonicalQuotient H

example (H : EntireXiPullbackCanonicalZeroDistribution) (z : ℂ) :
    EntireXiPullback z =
      Complex.exp (entireXiPullbackCanonicalQuotientLog H z) *
        entireXiPullbackCanonicalProduct z :=
  EntireXiPullback_eq_exp_canonicalQuotientLog_mul_canonicalProduct H z

example (H : EntireXiPullbackCanonicalZeroDistribution)
    {z : ℂ}
    (hz : ∀ i : EntireXiPullbackZeroOccurrence,
      z ≠ entireXiPullbackZeroOccurrenceLoc i) :
    logDerivativeResponse
        (infiniteHadamardProduct entireXiPullbackZeroOccurrenceLoc) z =
      hadamardRegularizedLogDerivSeries
        entireXiPullbackZeroOccurrenceLoc z :=
  logDerivativeResponse_infiniteHadamardProduct_eq_tsum_indexed
    H.toHadamardZeroInvSqSummability
    entireXiPullbackZeroOccurrenceNormProper hz

example (H : EntireXiPullbackBacklundTuringShellBound) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example (H : EntireXiPullbackBacklundTuringHeightCountData) :
    EntireXiPullbackBacklundTuringShellBound :=
  H.toShellBound

example (H : EntireXiPullbackBacklundTuringHeightCountData) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example (H : EntireXiPullbackCanonicalBacklundTuringHeightCountData) :
    EntireXiPullbackBacklundTuringShellBound :=
  H.toShellBound

example (H : EntireXiPullbackCanonicalBacklundTuringHeightCountData) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example (H : EntireXiPullbackDyadicCumulativeCountData) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example (T : ℝ) :
    canonicalPositiveHeightOccurrenceCount T =
      zetaWeightedZeroCountUpToHeight T :=
  canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount T

example (H : ZetaBacklundTuringRemainderBound) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

noncomputable example {A : ℝ}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    ZetaBacklundTuringRemainderBound :=
  F.toBacklundTuringRemainderBound B

example {A : ℝ}
    (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    F.toCanonicalZeroDistribution B =
      entireXiPullbackCanonicalZeroDistributionFromTheta :=
  standardRectangleBacklund_zeroDistribution_eq_thetaJensen F B

example (H : EntireXiPullbackDyadicBoundaryGrowthData) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example (H : EntireXiPullbackDyadicSubquadraticLogGrowthData) :
    EntireXiPullbackCanonicalZeroDistribution :=
  H.toCanonicalZeroDistribution

example : EntireXiPullbackCanonicalZeroDistribution :=
  entireXiPullbackCanonicalZeroDistributionFromTheta

example : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback :=
  entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity

example
    (hxi : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_lagarias_of_theta_xiLogNorm_productCharacteristic
    hxi hproduct

example
    (hxi : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      EntireXiPullback z = c * entireXiPullbackCanonicalProduct z :=
  entireXiPullback_exists_constant_factorization_of_theta_growth hxi hproduct

example
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_lagarias_of_theta_productCharacteristic hproduct

example
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      EntireXiPullback z = c * entireXiPullbackCanonicalProduct z :=
  entireXiPullback_exists_constant_factorization_of_theta_productCharacteristic
    hproduct

example : HasSubquadraticCharacteristicGrowthAtInfinity
    entireXiPullbackCanonicalProduct :=
  entireXiPullbackCanonicalProduct_characteristic_subquadraticAtInfinity
    entireXiPullbackCanonicalZeroDistributionFromTheta

example :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      EntireXiPullback z = c * entireXiPullbackCanonicalProduct z :=
  entireXiPullback_exists_constant_factorization_unconditional

example : RiemannHypothesis ↔ EntireXiPullback.StrictAntiHerglotzSign :=
  riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional

example :
    RiemannHypothesis ↔ EntireXi.rightHalfPlaneStrictLogDerivSign :=
  riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_unconditional

example : RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional

example {f : ℝ → ℂ} (H : MellinTwoSidedExponentialDecay f)
    (s : ℂ) (n : ℕ)
    (hupper : s.re - 1 ≤ n)
    (hlower : -(n : ℝ) - 2 ≤ s.re - 1 - H.k)
    (hconv : MellinConvergent f s) :
    ‖mellin f s‖ ≤
      2 * H.A * ((1 / H.p) ^ (n + 1 : ℝ) * n.factorial) :=
  H.norm_mellin_le_factorial s n hupper hlower hconv

example :
    MellinTwoSidedExponentialDecay hurwitzThetaMellinKernel :=
  hurwitzThetaMellinTwoSidedExponentialDecay

example (s : ℂ) :
    completedRiemannZeta₀ s =
      mellin hurwitzThetaMellinKernel (s / 2) / 2 :=
  completedRiemannZeta₀_eq_thetaMellin s

example {ι : Type*} (H : EntireXiPullbackHadamardLogDerivativeData ι) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_logDerivativeData H

example {ι : Type*} (H : EntireXiPullbackHadamardLogDerivativeData ι) :
    RiemannHypothesis ↔ EntireXi.rightHalfPlaneStrictLogDerivSign :=
  riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_of_logDerivativeData H

example (H : EntireXiPullbackExpAffineHadamardData) :
    EntireXiPullbackHadamardLogDerivativeData ℕ :=
  H.toHadamardLogDerivativeData

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    EntireXiPullbackHadamardLogDerivativeData
      EntireXiPullbackZeroOccurrence :=
  H.toHadamardLogDerivativeData

example
    (Hcount : EntireXiPullbackBacklundTuringShellBound)
    (b : ℂ)
    (hexpansion :
      ∀ z : ℂ, z ≠ 0 →
        (∀ i : EntireXiPullbackZeroOccurrence,
          z ≠ entireXiPullbackZeroOccurrenceLoc i) →
        logDerivativeResponse EntireXiPullback z =
          (entireXiPullbackOriginMultiplicity : ℂ) / z + b +
            hadamardRegularizedLogDerivSeries
              entireXiPullbackZeroOccurrenceLoc z) :
    EntireXiPullbackCanonicalHadamardLogDerivativeData :=
  EntireXiPullbackCanonicalHadamardLogDerivativeData.of_backlundTuringShellBound
    Hcount b hexpansion

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    entireXiPullbackOriginMultiplicity ≠ 0 ∨
      Nonempty EntireXiPullbackZeroOccurrence :=
  H.support_nonempty

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    H.b = 0 :=
  H.b_eq_zero

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalLogDerivativeData H

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    RiemannHypothesis ↔ EntireXiPullback.StrictAntiHerglotzSign :=
  riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_of_canonicalLogDerivativeData H

example (H : EntireXiPullbackCanonicalHadamardLogDerivativeData) :
    RiemannHypothesis ↔ EntireXi.rightHalfPlaneStrictLogDerivSign :=
  riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_of_canonicalLogDerivativeData H

example (H : EntireXiPullbackCanonicalRemainderData) :
    EntireXiPullbackCanonicalHadamardLogDerivativeData :=
  H.toCanonicalHadamardLogDerivativeData

example (H : EntireXiPullbackCanonicalRemainderData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalRemainderData H

example (H : EntireXiPullbackCanonicalQuotientGrowthData) :
    EntireXiPullbackCanonicalHadamardLogDerivativeData :=
  H.toCanonicalHadamardLogDerivativeData

example (H : EntireXiPullbackCanonicalQuotientGrowthData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientGrowthData H

example (H : EntireXiPullbackCanonicalQuotientLogNormGrowthData) :
    EntireXiPullbackCanonicalQuotientGrowthData :=
  H.toQuotientGrowthData

example (H : EntireXiPullbackCanonicalQuotientLogNormGrowthData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientLogNormGrowthData H

example (H : EntireXiPullbackCanonicalExplicitQuotientLogGrowthData) :
    EntireXiPullbackCanonicalQuotientGrowthData :=
  H.toQuotientGrowthData

example (H : EntireXiPullbackCanonicalExplicitQuotientLogGrowthData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_explicitCanonicalQuotientLogGrowthData H

example
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_and_quotientLogGrowth
    Hcount hgrowth

example
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (h : ℂ → ℂ) (hdiff : Differentiable ℂ h)
    (hexp : ∀ z : ℂ,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_explicitLogGrowth
    Hcount h hdiff hexp hgrowth

example
    (Hcount : EntireXiPullbackDyadicCumulativeCountData)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_dyadicCount_and_quotientLogGrowth
    Hcount hgrowth

example
    (Hcount : EntireXiPullbackDyadicCumulativeCountData)
    (h : ℂ → ℂ) (hdiff : Differentiable ℂ h)
    (hexp : ∀ z : ℂ,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_dyadicCount_explicitLogGrowth
    Hcount h hdiff hexp hgrowth

example (H : EntireXiPullbackExpAffineHadamardData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity H

example : OrderOneLogNormUpperGrowthData EntireXiPullback :=
  entireXiPullback_orderOneLogNormUpperGrowthData

example : HadamardCanonicalProductDyadicLogSqGrowthData
    entireXiPullbackZeroOccurrenceLoc :=
  entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData

example : HadamardPairedCanonicalProductDyadicRLogRGrowthData
    entireXiPullbackZeroOccurrenceNegationPairingData.repLoc :=
  entireXiPullbackPairedCanonicalProductDyadicRLogRGrowthData

example : RLogRUpperIndicatorData EntireXiPullback :=
  entireXiPullback_rLogRUpperIndicatorData

example : CompletedLFunctionHadamardData
    EntireXiPullback EntireXiPullbackZeroOccurrence :=
  entireXiPullbackCompletedLFunctionHadamardData

example : CompletedLFunctionHadamardData
    EntireCompletedZetaSquarePullback
      (EntireXiPullbackZeroOccurrence ⊕ EntireXiPullbackZeroOccurrence) :=
  entireCompletedZetaSquarePullbackHadamardData

example : RiemannHypothesis ↔
    StrictAntiHerglotzUHP
      (logDerivativeResponse EntireCompletedZetaSquarePullback) :=
  riemannHypothesis_iff_entireCompletedZetaSquarePullback_strictAntiHerglotz

example : HasOnlyRealZeros EntireXiPullback ↔
    StrictAntiHerglotzUHP (logDerivativeResponse EntireXiPullback) :=
  entireXiPullback_onlyRealZeros_iff_strictAntiHerglotz_generic

example {F : ℂ → ℂ} (A : LaguerrePolyaApproximationData F)
    (hF : ∃ z : ℂ, F z ≠ 0) :
    ∀ ρ : ℂ, F ρ = 0 → ρ.im = 0 :=
  A.roots_real hF

example {ρ : ℂ} (hρ : 0 < ρ.im) :
    ¬ AntiHerglotzUHP
      (polynomialLogDerivResponse (symmetricZeroQuartetPolynomial ρ)) :=
  symmetricZeroQuartet_not_antiHerglotz hρ

example : ¬ AntiHerglotzUHP
    (logDerivativeResponse quadraticExponential) :=
  quadraticExponential_not_antiHerglotz

example : RiemannHypothesis ↔
    EntireXiPullback.DerivativeCompanionHermiteBiehlerSign :=
  riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional

example : RiemannHypothesis ↔
    HermiteBiehlerUHP
      (derivativeCompanionEntireFunction EntireXiPullback) :=
  riemannHypothesis_iff_entireXiPullback_fullHermiteBiehler

example (J : EntireXiJensenCriterionData) :
    RiemannHypothesis ↔ EntireXiPullback.JensenHyperbolicity :=
  riemannHypothesis_iff_entireXiPullback_jensenHyperbolicity J

example (I : EntireXiInterlacingCriterionData) :
    (RiemannHypothesis ∧
      EntireXiPullback.DerivativeCompanionNoRealZeros) ↔
      EntireXiPullback.DerivativeOrientedStrictInterlacing :=
  riemannHypothesis_and_companionNoRealZeros_iff_entireXiPullback_derivativeInterlacing I

end

end OverflowResidueRH
