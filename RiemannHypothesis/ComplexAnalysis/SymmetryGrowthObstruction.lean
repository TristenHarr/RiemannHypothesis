/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.RealPartGrowth
import RiemannHypothesis.ComplexAnalysis.LogDerivative

/-!
# Symmetry alone does not imply subquadratic growth

The nowhere-zero entire function `exp (z²)` is even and Schwarz symmetric,
but its logarithmic norm grows quadratically on the real axis.  Consequently,
the symmetries inherited by the centered xi quotient cannot by themselves
close the Hadamard growth step.
-/

namespace OverflowResidueRH

/-- A concrete zero-free symmetric entire function with quadratic growth. -/
noncomputable def quadraticExponential (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2)

theorem quadraticExponential_differentiable :
    Differentiable ℂ quadraticExponential := by
  unfold quadraticExponential
  fun_prop

theorem quadraticExponential_neg (z : ℂ) :
    quadraticExponential (-z) = quadraticExponential z := by
  simp [quadraticExponential]

theorem quadraticExponential_conj (z : ℂ) :
    quadraticExponential (star z) = star (quadraticExponential z) := by
  unfold quadraticExponential
  calc
    Complex.exp (star z ^ 2) = Complex.exp (star (z ^ 2)) := by
      congr 1
      exact (map_pow (starRingEnd ℂ) z 2).symm
    _ = star (Complex.exp (z ^ 2)) := Complex.exp_conj _

theorem quadraticExponential_ne_zero (z : ℂ) :
    quadraticExponential z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Exact derivative of the quadratic exponential. -/
theorem quadraticExponential_hasDerivAt (z : ℂ) :
    HasDerivAt quadraticExponential
      (2 * z * quadraticExponential z) z := by
  unfold quadraticExponential
  convert (hasDerivAt_pow 2 z).cexp using 1
  all_goals
    first | rfl | (norm_num; ring)

/-- Its logarithmic derivative is the linear drift `2z`. -/
theorem logDerivativeResponse_quadraticExponential (z : ℂ) :
    logDerivativeResponse quadraticExponential z = 2 * z := by
  unfold logDerivativeResponse
  rw [(quadraticExponential_hasDerivAt z).deriv]
  simp [quadraticExponential_ne_zero]

/-- In particular, the zero-free even Schwarz-symmetric function `exp(z²)`
has a concrete positive upper-half-plane logarithmic-derivative escape. -/
theorem quadraticExponential_positiveUpperImaginaryEscape :
    PositiveUpperImaginaryEscape
      (logDerivativeResponse quadraticExponential) := by
  refine ⟨Complex.I, by norm_num, ?_⟩
  rw [logDerivativeResponse_quadraticExponential]
  norm_num

/-- Hence symmetry and zero-freeness alone do not force the anti-Herglotz
sign law. -/
theorem quadraticExponential_not_antiHerglotz :
    ¬ AntiHerglotzUHP (logDerivativeResponse quadraticExponential) :=
  positive_escape_kills_antiHerglotz
    quadraticExponential_positiveUpperImaginaryEscape

/-- Multiplication by the quadratic exponential preserves the zero set. -/
theorem quadraticExponential_mul_eq_zero_iff
    (F : ℂ → ℂ) (z : ℂ) :
    quadraticExponential z * F z = 0 ↔ F z = 0 := by
  simp [quadraticExponential_ne_zero]

/-- Multiplication by the quadratic exponential preserves evenness. -/
theorem quadraticExponential_mul_neg
    {F : ℂ → ℂ} (hF : ∀ z : ℂ, F (-z) = F z) (z : ℂ) :
    quadraticExponential (-z) * F (-z) =
      quadraticExponential z * F z := by
  rw [quadraticExponential_neg, hF]

/-- Multiplication by the quadratic exponential preserves Schwarz symmetry. -/
theorem quadraticExponential_mul_conj
    {F : ℂ → ℂ} (hF : ∀ z : ℂ, F (star z) = star (F z)) (z : ℂ) :
    quadraticExponential (star z) * F (star z) =
      star (quadraticExponential z * F z) := by
  rw [quadraticExponential_conj, hF, star_mul]
  ring

/-- But away from zeros, multiplication by `exp(z²)` shifts the logarithmic
derivative by `2z`.  This is the precise analytic freedom left invisible by
the zero set, evenness, and Schwarz symmetry. -/
theorem logDerivativeResponse_quadraticExponential_mul
    {F : ℂ → ℂ} {z : ℂ}
    (hFz : F z ≠ 0) (hFdiff : DifferentiableAt ℂ F z) :
    logDerivativeResponse (fun w => quadraticExponential w * F w) z =
      2 * z + logDerivativeResponse F z := by
  change logDeriv (fun w => quadraticExponential w * F w) z =
    2 * z + logDeriv F z
  rw [logDeriv_mul z (quadraticExponential_ne_zero z) hFz
    (quadraticExponential_differentiable.differentiableAt) hFdiff]
  rw [show logDeriv quadraticExponential z = 2 * z by
    exact logDerivativeResponse_quadraticExponential z]

/-- Evenness, Schwarz symmetry, entire analyticity, and zero-freeness do not
force an `o(‖z‖²)` upper logarithmic norm estimate. -/
theorem quadraticExponential_not_subquadraticLogNormGrowthAtInfinity :
    ¬ HasSubquadraticLogNormGrowthAtInfinity quadraticExponential := by
  intro hgrowth
  obtain ⟨R, _hR, hbound⟩ := hgrowth (1 / 2) (by norm_num)
  let t : ℝ := max R 1
  let z : ℂ := (t : ℂ)
  have htR : R ≤ t := le_max_left _ _
  have ht1 : 1 ≤ t := le_max_right _ _
  have hzR : R ≤ ‖z‖ := by
    simpa [z, Complex.norm_real, abs_of_nonneg (le_trans zero_le_one ht1)]
      using htR
  have h := hbound z hzR
  have hznorm : ‖z‖ = t := by
    simp [z, Complex.norm_real, abs_of_nonneg (le_trans zero_le_one ht1)]
  have hlog : Real.log ‖quadraticExponential z‖ = t ^ 2 := by
    rw [quadraticExponential, Complex.norm_exp, Real.log_exp]
    norm_num [z, pow_two]
  rw [hlog, hznorm] at h
  have htpos : 0 < t ^ 2 :=
    sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht1)
  nlinarith

end OverflowResidueRH
