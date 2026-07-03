/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.CompletedXi
import RiemannHypothesis.HadamardProduct.EntireXi
import RiemannHypothesis.ExplicitFormula.Stieltjes

/-!
# Reduction.StieltjesIdentities

Canonical Stieltjes/shell-mass helpers and the source-to-direct pullback bridge at the
reduction (leaf) layer.

## Main declarations

* `canonicalAdaptiveT` — deterministic adaptive cutoff `z ↦ T` in the band `10 ≤ T ≤ 140`.
* `canonicalShellCard` — the count of canonical nonzero entire-ξ zeros in a norm-ceiling shell.
* `canonicalShellInvSqMass` — the inverse-square mass carried by a norm-ceiling shell.
* `pullbackZeroContribution_eq_canonicalXiPullbackZeroContribution` — any completed-ξ source
  pulls back to the direct pullback log derivative away from zeros.
-/

namespace OverflowResidueRH

/-- **Canonical adaptive cutoff at `z`.** A deterministic choice of `T`
satisfying the adaptive band condition `10 ≤ T ≤ 140` and
`2(1 + |z.re| + z.im) ≤ T`, via `Classical.choose` inside a `dite`.
Outside the adaptive region (i.e. when no such `T` exists), returns
the sentinel `10`. -/
noncomputable def canonicalAdaptiveT (z : ℂ) : ℝ :=
  letI : Decidable
      (∃ T : ℝ, 10 ≤ T ∧ T ≤ 140 ∧ 2 * (1 + |z.re| + z.im) ≤ T) :=
    Classical.propDecidable _
  if h : ∃ T : ℝ, 10 ≤ T ∧ T ≤ 140 ∧ 2 * (1 + |z.re| + z.im) ≤ T then
    Classical.choose h
  else
    10

/-- The number of canonical nonzero entire-ξ zeros in the norm-ceiling shell
`Nat.ceil ‖ρ‖ = n`. -/
noncomputable def canonicalShellCard (n : ℕ) : ℕ :=
  Nat.card {i : EntireXiNonzeroZeroIndex //
    Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n}

/-- The inverse-square mass carried by the norm-ceiling shell
`Nat.ceil ‖ρ‖ = n`.  This is exactly the per-shell term of the canonical
inverse-square ξ-zero series. -/
noncomputable def canonicalShellInvSqMass (n : ℕ) : ℝ :=
  ∑' i : {i : EntireXiNonzeroZeroIndex //
      Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n},
    (‖concreteEntireXiZeroSystem.zeroLoc i‖ ^ 2)⁻¹

/-- 🌟🌟🌟 **PROVED — any completed-ξ source pulls back to the direct
pullback log derivative away from zeros.**

This is the generic form of the source-to-direct bridge: once a
`CompletedXi.LogDerivSourceAwayFromZeros` identifies the completed-ξ log
derivative off zeros, the pullback chain rule identifies its pulled-back
zero contribution with `logDerivativeResponse XiPullback`. -/
theorem pullbackZeroContribution_eq_canonicalXiPullbackZeroContribution
    (Hsrc : CompletedXi.LogDerivSourceAwayFromZeros)
    {z : ℂ} (hne : XiPullback z ≠ 0) :
    pullbackZeroContribution Hsrc z = canonicalXiPullbackZeroContribution z := by
  let s : ℂ := (1 / 2 : ℂ) + Complex.I * z
  have hs_ne : completedXiFunction s ≠ 0 := by
    change completedXiFunction ((1 / 2 : ℂ) + Complex.I * z) ≠ 0
    simpa [XiPullback] using hne
  have hdiff : DifferentiableAt ℂ completedXiFunction s :=
    Hsrc.xi_diff_at s hs_ne
  have hchain :
      logDerivativeResponse XiPullback z =
        Complex.I *
          (deriv completedXiFunction s / completedXiFunction s) := by
    simpa [s] using XiPullback_logDeriv_chain_rule (z := z) hdiff
  have hlog :
      deriv completedXiFunction s / completedXiFunction s =
        Hsrc.xiZeroContribution s := by
    simpa [logDerivativeResponse] using Hsrc.xi_logDeriv_eq s hs_ne
  unfold pullbackZeroContribution
  change Complex.I * Hsrc.xiZeroContribution s =
    canonicalXiPullbackZeroContribution z
  unfold canonicalXiPullbackZeroContribution
  rw [hchain]
  rw [hlog]

/-- ⭐ **PROVED — canonical T is in the adaptive band when the band
exists for `z`.** -/
lemma canonicalAdaptiveT_spec
    {z : ℂ}
    (h : ∃ T : ℝ, 10 ≤ T ∧ T ≤ 140 ∧ 2 * (1 + |z.re| + z.im) ≤ T) :
    10 ≤ canonicalAdaptiveT z ∧
    canonicalAdaptiveT z ≤ 140 ∧
    2 * (1 + |z.re| + z.im) ≤ canonicalAdaptiveT z := by
  have h_choose := Classical.choose_spec h
  unfold canonicalAdaptiveT
  simp [h, h_choose]

/-- The canonical shell inverse-square mass is nonnegative. -/
theorem canonicalShellInvSqMass_nonneg (n : ℕ) :
    0 ≤ canonicalShellInvSqMass n :=
  tsum_nonneg fun _ => by positivity

/-- 🌟🌟 **PROVED — shell inverse-square mass is dominated by the shell zero
count times the inner-radius inverse square.**

For `n ≥ 2`, summing the pointwise bound `(‖ρ‖^2)⁻¹ ≤ (n-1)^{-2}` over the
finite shell gives `canonicalShellInvSqMass n ≤ canonicalShellCard n · (n-1)^{-2}`. -/
theorem canonicalShellInvSqMass_le_card_mul (n : ℕ) (hn : 2 ≤ n) :
    canonicalShellInvSqMass n
      ≤ (canonicalShellCard n : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  classical
  unfold canonicalShellInvSqMass canonicalShellCard
  haveI : Fintype {i : EntireXiNonzeroZeroIndex //
      Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n} :=
    (entireXiCanonicalZeroNormCeilFiberFinite n).fintype
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  calc
    ∑ i : {i : EntireXiNonzeroZeroIndex //
        Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n},
        (‖concreteEntireXiZeroSystem.zeroLoc i‖ ^ 2)⁻¹
      ≤ ∑ _i : {i : EntireXiNonzeroZeroIndex //
          Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n},
          (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        exact entireXiCanonicalZeroNormCeilFiber_invSq_le_pred hn i.2
    _ = (Fintype.card {i : EntireXiNonzeroZeroIndex //
          Nat.ceil ‖concreteEntireXiZeroSystem.zeroLoc i‖ = n} : ℝ)
            * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- 🌟🌟🌟 **PROVED — a logarithmic shell-count bound yields canonical
inverse-square shell-mass summability.**

If each annular shell `Nat.ceil ‖ρ‖ = n` (for `n ≥ 2`) contains at most
`C·log n + C₀` canonical nonzero ξ zeros, then the total inverse-square shell
mass `canonicalShellInvSqMass` is summable.  This is precisely the
Riemann–von Mangoldt `N(T+1) - N(T) = O(log T)` annular count, recast as the
A1 Hadamard summability input.  The finitely many low shells `n < 2` are
absorbed by the `summable_nat_add_iff` shift. -/
theorem canonicalShellInvSqMass_summable_of_shellCard_log_bound
    (C C₀ : ℝ)
    (hcount : ∀ n : ℕ, 2 ≤ n →
      (canonicalShellCard n : ℝ) ≤ C * Real.log n + C₀) :
    Summable canonicalShellInvSqMass := by
  refine (summable_nat_add_iff 2).mp ?_
  have hb : Summable (fun n : ℕ => (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    refine (summable_nat_add_iff 1).mp (hp.congr ?_)
    intro n
    norm_num
  have hbig :
      Summable (fun n : ℕ =>
        C * (Real.log n * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          C₀ * ((((n - 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    (summable_log_natCast_mul_pred_sq_inv.mul_left C).add (hb.mul_left C₀)
  have hbig2 := (summable_nat_add_iff 2).mpr hbig
  refine Summable.of_nonneg_of_le (fun n => canonicalShellInvSqMass_nonneg _) ?_ hbig2
  intro n
  have hn2 : 2 ≤ n + 2 := by omega
  have hmassle := canonicalShellInvSqMass_le_card_mul (n + 2) hn2
  have hcard := hcount (n + 2) hn2
  have hinv_nonneg : (0 : ℝ) ≤ (((n + 2 - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  calc
    canonicalShellInvSqMass (n + 2)
        ≤ (canonicalShellCard (n + 2) : ℝ) * (((n + 2 - 1 : ℕ) : ℝ) ^ 2)⁻¹ := hmassle
    _ ≤ (C * Real.log (↑(n + 2)) + C₀) * (((n + 2 - 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard hinv_nonneg
    _ = C * (Real.log (↑(n + 2)) * (((n + 2 - 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          C₀ * ((((n + 2 - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring


end OverflowResidueRH
