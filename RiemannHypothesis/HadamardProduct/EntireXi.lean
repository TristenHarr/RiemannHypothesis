/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.Xi.Definitions
import RiemannHypothesis.Xi.FunctionalEquation
import RiemannHypothesis.HadamardProduct.LogDerivative

/-!
# HadamardProduct.EntireXi

Hadamard data tailored to the genuine entire Riemann ξ. These are the interface bundles
that feed the classical genus-one Hadamard factorization: the concrete nonzero zero system,
its canonical index type, the away-from-zeros log-derivative source, the exponential-affine
prefactor properties, and the locally-uniform-convergence log-derivative data restricted to
the entire-ξ nonzero locus. Identity content only.

## Main declarations

* `ConcreteEntireXiZeroSystem` — nonzero zero system for the genuine entire ξ.
* `EntireXiNonzeroZeroIndex` — the subtype of nonzero zeros of `entireRiemannXi`.
* `EntireXiLogDerivativeSourceAwayFromZeros` — away-from-zeros log-derivative source
  (was `EntireXiLogDerivativeSourceAFZ`).
* `EntireXiHadamardPrefactor` — prefactor away-from-zeros properties.
* `HadamardProductLUCOnEntireXiNonzeroData` — locally-uniform-convergence log-derivative
  data on the entire-ξ nonzero locus.
-/

namespace OverflowResidueRH

/-- 📦 **`EntireXiLogDerivativeSourceAwayFromZeros`** — away-from-zeros log-derivative
source for the genuine entire ξ. -/
structure EntireXiLogDerivativeSourceAwayFromZeros : Type where
  xiZeroContribution : ℂ → ℂ
  differentiable_at :
    ∀ s : ℂ, entireRiemannXi s ≠ 0 → DifferentiableAt ℂ entireRiemannXi s
  xi_logDeriv_eq :
    ∀ s : ℂ, entireRiemannXi s ≠ 0 →
      logDerivativeResponse entireRiemannXi s = xiZeroContribution s

/-- 📦 **`ConcreteEntireXiZeroSystem`** — nonzero zero system for
the genuine entire ξ. -/
structure ConcreteEntireXiZeroSystem (ι : Type) : Type where
  zeroLoc : ι → ℂ
  zeroLoc_ne_zero : ∀ i : ι, zeroLoc i ≠ 0
  zeroLoc_is_zero : ∀ i : ι, entireRiemannXi (zeroLoc i) = 0
  all_nonzero_entireXi_zeros :
    ∀ s : ℂ, entireRiemannXi s = 0 → s ≠ 0 →
      ∃ i : ι, zeroLoc i = s

/-- **Subtype of nonzero zeros of `entireRiemannXi`.** This is the
canonical zero-index type for the genuine entire ξ Hadamard theorem. -/
def EntireXiNonzeroZeroIndex : Type :=
  { s : ℂ // entireRiemannXi s = 0 ∧ s ≠ 0 }

/-- 📦 **`EntireXiHadamardPrefactor`** — prefactor away-from-zeros properties. -/
structure EntireXiHadamardPrefactor (prefactor : ℂ → ℂ) : Prop where
  differentiable_at_nonzero :
    ∀ s : ℂ, entireRiemannXi s ≠ 0 → DifferentiableAt ℂ prefactor s
  nonzero_at_nonzero :
    ∀ s : ℂ, entireRiemannXi s ≠ 0 → prefactor s ≠ 0

/-- 📦 **`HadamardProductLUCOnEntireXiNonzeroData`** — locally-uniform-convergence
log-derivative data on the entire-ξ nonzero locus. -/
structure HadamardProductLUCOnEntireXiNonzeroData
    {ι : Type*} (zeroLoc : ι → ℂ) where
  locally_uniform_product :
    TendstoLocallyUniformlyOn
      (fun F : Finset ι => fun s : ℂ =>
        indexedFiniteHadamardProduct zeroLoc F s)
      (infiniteHadamardProduct zeroLoc)
      Filter.atTop
      {s : ℂ | entireRiemannXi s ≠ 0}
  infinite_differentiable_at :
    ∀ s : ℂ,
      entireRiemannXi s ≠ 0 →
      DifferentiableAt ℂ (infiniteHadamardProduct zeroLoc) s
  logDeriv_eq_tsum :
    ∀ s : ℂ,
      entireRiemannXi s ≠ 0 →
      logDerivativeResponse (infiniteHadamardProduct zeroLoc) s
        = hadamardRegularizedLogDerivSeries zeroLoc s

/-- 🌟🌟 **PROVED — convert nonzero-locus LUC data to the general
`HadamardProductLUCLogDerivData` interface.** -/
noncomputable def HadamardProductLUCOnEntireXiNonzeroData.toLUCLogDerivData
    {ι : Type*} {zeroLoc : ι → ℂ}
    (H : HadamardProductLUCOnEntireXiNonzeroData zeroLoc) :
    HadamardProductLUCLogDerivData zeroLoc :=
  { region := {s : ℂ | entireRiemannXi s ≠ 0}
    locally_uniform_product := H.locally_uniform_product
    infinite_differentiable_at := by
      intro s hs
      exact H.infinite_differentiable_at s hs
    logDeriv_eq_tsum := by
      intro s hs
      exact H.logDeriv_eq_tsum s hs }

/-- 📦 **`HadamardProductLUCOnXiNonzeroData`** — locally-uniform-convergence
log-derivative data on the completed-ξ nonzero locus. -/
structure HadamardProductLUCOnXiNonzeroData
    {ι : Type*} (zeroLoc : ι → ℂ) where
  locally_uniform_product :
    TendstoLocallyUniformlyOn
      (fun F : Finset ι => fun s : ℂ =>
        indexedFiniteHadamardProduct zeroLoc F s)
      (infiniteHadamardProduct zeroLoc)
      Filter.atTop
      {s : ℂ | completedXiFunction s ≠ 0}
  infinite_differentiable_at :
    ∀ s : ℂ,
      completedXiFunction s ≠ 0 →
      DifferentiableAt ℂ (infiniteHadamardProduct zeroLoc) s
  logDeriv_eq_tsum :
    ∀ s : ℂ,
      completedXiFunction s ≠ 0 →
      logDerivativeResponse (infiniteHadamardProduct zeroLoc) s
        = hadamardRegularizedLogDerivSeries zeroLoc s

/-- ⭐ **PROVED — `s ≠ zeroLoc i` when `entireRiemannXi s ≠ 0`.** -/
theorem ConcreteEntireXiZeroSystem.nonzero_no_collision
    {ι : Type} (H : ConcreteEntireXiZeroSystem ι)
    {s : ℂ} (hs : entireRiemannXi s ≠ 0) :
    ∀ i : ι, s ≠ H.zeroLoc i := by
  intro i hsi
  apply hs
  rw [hsi]
  exact H.zeroLoc_is_zero i

/-- The canonical entire-ξ nonzero-zero location map. -/
def entireXiNonzeroZeroLoc (i : EntireXiNonzeroZeroIndex) : ℂ := i.1

/-- ⭐ **PROVED — `C·exp(a + b·s)` is a valid entire-ξ prefactor.** -/
theorem EntireXiHadamardPrefactor.exp_affine
    {C a b : ℂ} (hC : C ≠ 0) :
    EntireXiHadamardPrefactor
      (fun s : ℂ => C * Complex.exp (a + b * s)) := by
  refine
    { differentiable_at_nonzero := ?_
      nonzero_at_nonzero := ?_ }
  · intro s _hs
    have h_aff : DifferentiableAt ℂ (fun s : ℂ => a + b * s) s :=
      (differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_fun_id)
    exact (differentiableAt_const _).mul h_aff.cexp
  · intro s _hs
    exact mul_ne_zero hC (Complex.exp_ne_zero _)

/-- 📦 **`EntireXiHadamardFactorization`** — the classical
factorization identity `ξ = prefactor · ∏ E₁(·/ρᵢ)` for entire ξ. -/
structure EntireXiHadamardFactorization
    {ι : Type}
    (HZ : ConcreteEntireXiZeroSystem ι) (prefactor : ℂ → ℂ) : Prop where
  factorization :
    ∀ s : ℂ,
      entireRiemannXi s
        = prefactor s * infiniteHadamardProduct HZ.zeroLoc s

/-- 📦 **`EntireXiZeroInvSqDistribution`** — RvM-style zero
distribution for entire ξ. -/
structure EntireXiZeroInvSqDistribution
    {ι : Type} (HZ : ConcreteEntireXiZeroSystem ι) : Prop where
  inv_sq_summable :
    Summable fun i : ι => (‖HZ.zeroLoc i‖ ^ 2)⁻¹
  eventually_large :
    ∀ s : ℂ,
      ∀ᶠ i in Filter.cofinite, 2 * ‖s‖ ≤ ‖HZ.zeroLoc i‖

/-- **Canonical entire-ξ away-from-zeros log-derivative source** — the
log-derivative of `entireRiemannXi` itself, valid everywhere since
`entireRiemannXi` is entire. -/
noncomputable def canonicalEntireXiLogDerivativeSourceAwayFromZeros :
    EntireXiLogDerivativeSourceAwayFromZeros :=
  { xiZeroContribution := logDerivativeResponse entireRiemannXi
    differentiable_at := fun s _hs => entireRiemannXi_differentiableAt s
    xi_logDeriv_eq := fun _s _hs => rfl }

/-- ⭐ **PROVED — convert to `HadamardZeroInvSqSummability`.** -/
theorem EntireXiZeroInvSqDistribution.toHadamardZeroInvSqSummability
    {ι : Type} {HZ : ConcreteEntireXiZeroSystem ι}
    (H : EntireXiZeroInvSqDistribution HZ) :
    HadamardZeroInvSqSummability HZ.zeroLoc :=
  { zero_ne := HZ.zeroLoc_ne_zero
    inv_sq_summable := H.inv_sq_summable
    eventually_large := H.eventually_large }

/-- 🌟🌟🌟 **PROVED — entire-ξ inverse-square zero distribution gives
nonvanishing of the genus-one product off the indexed zero set.** -/
theorem EntireXiZeroInvSqDistribution.infiniteProduct_ne_zero
    {ι : Type} {HZ : ConcreteEntireXiZeroSystem ι}
    (H : EntireXiZeroInvSqDistribution HZ)
    {s : ℂ} (hs_ne : ∀ i : ι, s ≠ HZ.zeroLoc i) :
    infiniteHadamardProduct HZ.zeroLoc s ≠ 0 :=
  H.toHadamardZeroInvSqSummability.infiniteProduct_ne_zero hs_ne

/-- 📦 **`EntireXiClassicalHadamardTheorem`** — publication-level
Hadamard theorem for entire ξ. -/
structure EntireXiClassicalHadamardTheorem (ι : Type) : Type where
  zeroSystem : ConcreteEntireXiZeroSystem ι
  prefactor : ℂ → ℂ
  zeroDistribution : EntireXiZeroInvSqDistribution zeroSystem
  luc : HadamardProductLUCLogDerivData zeroSystem.zeroLoc
  region :
    ∀ s : ℂ, entireRiemannXi s ≠ 0 → s ∈ luc.region
  factorization :
    EntireXiHadamardFactorization zeroSystem prefactor
  prefactorData :
    EntireXiHadamardPrefactor prefactor

/-- ⭐ **PROVED — `entireRiemannXi 0 = 1/2`.**
This gives a concrete nonzero value, so the entire-ξ zero set is not
locally identically zero anywhere. -/
theorem entireRiemannXi_zero :
    entireRiemannXi 0 = (1 / 2 : ℂ) := by
  simp [entireRiemannXi]

/-- 🌟🌟🌟 **PROVED — canonical concrete entire-ξ zero system.**

This discharges the `ConcreteEntireXiZeroSystem` Hadamard input by
choosing the index type to be the subtype of nonzero zeros itself.
Unlike the raw `completedXiFunction` subtype, there is no zero-at-origin
hazard here because the `ConcreteEntireXiZeroSystem` surjectivity field
is already restricted to nonzero zeros. -/
def concreteEntireXiZeroSystem :
    ConcreteEntireXiZeroSystem EntireXiNonzeroZeroIndex :=
  { zeroLoc := entireXiNonzeroZeroLoc
    zeroLoc_ne_zero := by
      intro i
      exact i.2.2
    zeroLoc_is_zero := by
      intro i
      exact i.2.1
    all_nonzero_entireXi_zeros := by
      intro s hs hs0
      exact ⟨⟨s, ⟨hs, hs0⟩⟩, rfl⟩ }

/-- 🌟🌟 **PROVED — entire-ξ zero distribution from inverse-square
summability plus norm-properness of the concrete zero system.** -/
theorem EntireXiZeroInvSqDistribution.of_invSqSummable_normProper
    {ι : Type} {HZ : ConcreteEntireXiZeroSystem ι}
    (hinv : Summable fun i : ι => (‖HZ.zeroLoc i‖ ^ 2)⁻¹)
    (Hproper : HadamardZeroNormProper HZ.zeroLoc) :
    EntireXiZeroInvSqDistribution HZ :=
  { inv_sq_summable := hinv
    eventually_large := Hproper.eventually_large }

/-- 📦 **`EntireXiHadamardQuotientFactorization`** — quotient-form
Hadamard factorization data.

This is closer to the classical proof: the product is known to vanish at
the indexed zeros, be nonzero off them, and the quotient
`entireRiemannXi / product` is identified with the prefactor away from
the zero set. The theorem below turns that punctured quotient statement
into the global product factorization. -/
structure EntireXiHadamardQuotientFactorization
    {ι : Type}
    (HZ : ConcreteEntireXiZeroSystem ι) (prefactor : ℂ → ℂ) : Prop where
  product_vanishes_at_zeroLoc :
    ∀ i : ι,
      infiniteHadamardProduct HZ.zeroLoc (HZ.zeroLoc i) = 0
  product_nonzero_off_zeroLoc :
    ∀ s : ℂ,
      (∀ i : ι, s ≠ HZ.zeroLoc i) →
        infiniteHadamardProduct HZ.zeroLoc s ≠ 0
  quotient_eq_prefactor :
    ∀ s : ℂ,
      (∀ i : ι, s ≠ HZ.zeroLoc i) →
        entireRiemannXi s / infiniteHadamardProduct HZ.zeroLoc s
          = prefactor s

end OverflowResidueRH
