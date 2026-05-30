/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.Xi.Definitions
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

end OverflowResidueRH
