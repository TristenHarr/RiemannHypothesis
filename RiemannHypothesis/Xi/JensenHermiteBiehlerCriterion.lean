/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Analytic.Order
import RiemannHypothesis.ComplexAnalysis.DeBrangesSpace
import RiemannHypothesis.RealZeros.JensenPolynomial
import RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterion
import RiemannHypothesis.Xi.RiemannHypothesisBridge

/-!
# Jensen and full Hermite--Biehler criteria for the xi pullback

The full Hermite--Biehler norm predicate for `Ξ + iΞ'` is proved
unconditionally equivalent to RH.  This is a reformulation of the already
proved strict logarithmic-derivative criterion, now expressed using the
classical sharp reflection `E#` rather than merely naming the two companion
norms.

For Jensen polynomials, this file fixes the exponential-generating Taylor
normalization

`Ξ(z) = ∑ γ(n) z^n / n!`.

Thus `γ(n)=Ξ⁽ⁿ⁾(0)`; the odd coefficients vanish because `Ξ` is even, but
the unshifted Jensen polynomials remain nontrivial.  The two missing classical ingredients
needed for the Jensen criterion are exposed by
`EntireXiJensenCriterionData`: Jensen convergence and the implication from
RH to hyperbolicity.  Given those inputs, the reverse implication is proved
through the formal Laguerre--Pólya closure theorem.  No inhabitant of that
data structure is asserted.
-/

namespace OverflowResidueRH

open Complex

/-- The real Jensen coefficient sequence attached to the xi pullback,
normalized so that formally `Ξ(z) = ∑ γ(n) z^n/n!`.  Schwarz symmetry makes
the derivatives at the real base point real; taking `.re` fixes the
coefficient type without building that auxiliary lemma into the definition. -/
noncomputable def entireXiPullbackJensenCoefficient (n : ℕ) : ℝ :=
  (iteratedDeriv n EntireXiPullback 0).re

/-- Hyperbolicity of every unshifted Jensen polynomial for the xi
coefficient sequence. -/
def EntireXiPullback.JensenHyperbolicity : Prop :=
  JensenPolynomialHyperbolicityAtOrigin entireXiPullbackJensenCoefficient

/-- Exact classical inputs still required for the Jensen-polynomial
characterization of RH in the pinned library. -/
structure EntireXiJensenCriterionData : Prop where
  convergence :
    JensenConvergenceData EntireXiPullback
      entireXiPullbackJensenCoefficient
  rh_implies_hyperbolicity :
    RiemannHypothesis → EntireXiPullback.JensenHyperbolicity

/-- Given the explicit Jensen theorem inputs, hyperbolicity of every unshifted
Jensen polynomial is equivalent to RH.  The difficult classical content is
localized entirely in `EntireXiJensenCriterionData`. -/
theorem riemannHypothesis_iff_entireXiPullback_jensenHyperbolicity
    (J : EntireXiJensenCriterionData) :
    RiemannHypothesis ↔ EntireXiPullback.JensenHyperbolicity := by
  constructor
  · exact J.rh_implies_hyperbolicity
  · intro hhyper
    apply riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
    exact roots_real_of_jensen_hyperbolicity
      J.convergence hhyper EntireXiPullback_nontrivial_holds

/-- Unconditional Schwarz symmetry of the xi pullback, packaged in the form
consumed by the full Hermite--Biehler bridge. -/
theorem entireXiPullback_schwarz_unconditional (z : ℂ) :
    EntireXiPullback (star z) = star (EntireXiPullback z) :=
  EntireXiPullback_schwarz
    (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds) z

/-- **Unconditional full Hermite--Biehler formulation of RH.**  The function
`Ξ + iΞ'` satisfies `|E#| < |E|` throughout the open upper half-plane exactly
when RH holds.  This theorem does not assert the separate classical
interlacing or de Branges Hilbert-space theorems. -/
theorem riemannHypothesis_iff_entireXiPullback_fullHermiteBiehler :
    RiemannHypothesis ↔
      HermiteBiehlerUHP
        (derivativeCompanionEntireFunction EntireXiPullback) :=
  riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional.trans
    (hermiteBiehlerUHP_derivativeCompanion_iff
      entireXiPullback_schwarz_unconditional).symm

/-- Under RH, the xi derivative companion is a strict Hermite--Biehler
function in the exact upper-half-plane norm sense. -/
theorem entireXiPullback_fullHermiteBiehler_of_rh
    (hRH : RiemannHypothesis) :
    HermiteBiehlerUHP
      (derivativeCompanionEntireFunction EntireXiPullback) :=
  riemannHypothesis_iff_entireXiPullback_fullHermiteBiehler.mp hRH

/-- Exhaustive bi-infinite oriented strict interlacing of the real zeros of
`Ξ` and `Ξ'`, including entirety, Schwarz symmetry, simplicity, zero-set
exhaustion, alternating order, escape at both ends, and Wronskian
orientation. -/
def EntireXiPullback.DerivativeOrientedStrictInterlacing : Prop :=
  Nonempty
    (OrientedEntireBiInfiniteStrictInterlacingData
      EntireXiPullback (deriv EntireXiPullback))

/-- The precise classical entire Hermite--Biehler interlacing input for the
pair `(Ξ,Ξ')`.  This is not inhabited here: proving it requires the missing
bounded-type/interlacing theorem in the ambient library. -/
structure EntireXiInterlacingCriterionData : Prop where
  theoremData :
    EntireHermiteBiehlerInterlacingTheoremData
      EntireXiPullback (deriv EntireXiPullback)

/-- The xi derivative companion has no real zero.  At a real point this is
equivalent to `Ξ` and `Ξ'` not vanishing simultaneously, i.e. simplicity of
the real zeros of `Ξ`; we keep the companion form because it is exactly the
side condition in the strict Hermite--Biehler theorem. -/
def EntireXiPullback.DerivativeCompanionNoRealZeros : Prop :=
  ∀ x : ℝ,
    derivativeCompanionEntireFunction EntireXiPullback (x : ℂ) ≠ 0

/-- Once the full no-real-zero classical interlacing theorem for `(Ξ,Ξ')` is
supplied, RH **together with the visible simplicity/no-common-zero condition**
is exactly oriented strict interlacing.  RH alone does not assert simplicity,
so the extra conjunct cannot honestly be removed. -/
theorem
    riemannHypothesis_and_companionNoRealZeros_iff_entireXiPullback_derivativeInterlacing
    (I : EntireXiInterlacingCriterionData) :
    (RiemannHypothesis ∧
      EntireXiPullback.DerivativeCompanionNoRealZeros) ↔
      EntireXiPullback.DerivativeOrientedStrictInterlacing := by
  constructor
  · rintro ⟨hRH, hno⟩
    apply I.theoremData.forward
    constructor
    · change HermiteBiehlerUHP
        (derivativeCompanionEntireFunction EntireXiPullback)
      exact entireXiPullback_fullHermiteBiehler_of_rh hRH
    · change ∀ x : ℝ,
        derivativeCompanionEntireFunction EntireXiPullback (x : ℂ) ≠ 0
      exact hno
  · intro hinterlaces
    have hfull := I.theoremData.reverse hinterlaces
    constructor
    · apply riemannHypothesis_iff_entireXiPullback_fullHermiteBiehler.mpr
      exact hfull.1
    · exact hfull.2

/-- Function-level de Branges-space membership for the generator
`E_Ξ = Ξ+iΞ'`.  The generator is Hermite--Biehler exactly under RH by the
unconditional theorem above; the Hilbert completion remains represented by
`DeBrangesHilbertRealization`. -/
def EntireXiPullback.DeBrangesSpaceMember (F : ℂ → ℂ) : Prop :=
  OverflowResidueRH.DeBrangesSpaceMember
    (derivativeCompanionEntireFunction EntireXiPullback) F

end OverflowResidueRH
