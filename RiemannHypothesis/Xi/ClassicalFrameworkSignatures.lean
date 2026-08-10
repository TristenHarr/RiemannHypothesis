/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.JensenHermiteBiehlerCriterion

/-!
# Public signatures for the Jensen / Hermite--Biehler / de Branges layer

These examples pin the intended API and, importantly, display which results
are unconditional and which consume explicit classical-theorem data.
-/

namespace OverflowResidueRH

open Complex

noncomputable example (γ : ℕ → ℝ) (n d : ℕ) : Polynomial ℂ :=
  jensenPolynomial γ n d

example (γ : ℕ → ℝ) : Prop :=
  JensenPolynomialHyperbolicity γ

example (γ : ℕ → ℝ) : Prop :=
  JensenPolynomialHyperbolicityAtOrigin γ

example {F : ℂ → ℂ} {γ : ℕ → ℝ}
    (C : JensenConvergenceData F γ)
    (H : JensenPolynomialHyperbolicityAtOrigin γ)
    (hF : ∃ z : ℂ, F z ≠ 0) :
    ∀ ρ : ℂ, F ρ = 0 → ρ.im = 0 :=
  roots_real_of_jensen_hyperbolicity C H hF

example {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (h : StrictlyInterlaces a b) (i : Fin n) :
    a i.castSucc < b i ∧ b i < a i.succ :=
  h.2.2 i

example
    (T : NormalizedPolynomialHermiteBiehlerTheoremData)
    (A B : Polynomial ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : A.natDegree = B.natDegree + 1) :
    HermiteBiehlerNoRealZeros (polynomialHermiteBiehlerFunction A B) ↔
      Nonempty (OrientedStrictInterlacingPolynomialData A B) :=
  normalizedPolynomialHermiteBiehler_iff_interlacing T A B hA hB hdeg

example {A B : ℂ → ℂ}
    (T : EntireHermiteBiehlerInterlacingTheoremData A B) :
    HermiteBiehlerNoRealZeros (entireHermiteBiehlerFunction A B) ↔
      Nonempty (OrientedEntireBiInfiniteStrictInterlacingData A B) :=
  entireHermiteBiehler_iff_orientedStrictInterlacing T

example {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, F (star z) = star (F z)) :
    HermiteBiehlerUHP (derivativeCompanionEntireFunction F) ↔
      StrictAntiHerglotzUHP (logDerivativeResponse F) :=
  hermiteBiehlerUHP_derivativeCompanion_iff_strictAntiHerglotz hF

example (E F : ℂ → ℂ) : Prop :=
  DeBrangesSpaceMember E F

example :
    RiemannHypothesis ↔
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

example (F : ℂ → ℂ) : Prop :=
  EntireXiPullback.DeBrangesSpaceMember F

end OverflowResidueRH
