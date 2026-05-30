/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ExplicitFormula.IntegrationByParts

Algebraic and analytic scaffolding for the integration-by-parts estimate of the
zero-counting fluctuation error. Provides the tail-gap inequalities, the log/linear
envelope facts, the named derivative-side majorant and its explicit primitive, the
interval-integral majorant comparison, the closed-form `∫ 18·y·D/u³` evaluation, and the
closed-form S-error bound specializations. Identity / estimate content only.

## Main declarations

* `tailGap_pos_of_abs_lt`, `tailGap_sq_le_sub_sq`, `tailGap_sq_le_add_sq` — the positive
  tail gap `X − |x|` and its square comparisons.
* `reciprocal_quadratic_sum_nonneg` — non-negativity of the paired reciprocal Cauchy sum.
* `eventually_log_le_self`, `const_div_tendsto_zero_atTop` — `log X ≤ X` eventually and
  `A / X → 0`.
* `derivativeSideMajorant`, `derivativeSideMajorantPrimitive` — the named majorant
  `(C·log u + D)·18y/u³` and its explicit primitive.
* `intervalIntegral_abs_le_intervalIntegral_majorant` — `|∫ f| ≤ ∫ g` under `|f| ≤ g`.
* `integral_eighteen_y_D_over_u3` — closed form for `∫_T^X 18·y·D/u³`.
* `closedFormSErrorBoundCD` and its specializations — the integration-by-parts S-error
  bound in general `(C, D)` form and at the standard parameter choices.
-/

namespace OverflowResidueRH

open Filter Topology

/-- ⭐ **PROVED — positive tail gap** `X − |x| > 0` when `|x| < X`. -/
lemma tailGap_pos_of_abs_lt (x X : ℝ) (hX : |x| < X) :
    0 < X - |x| := by linarith

/-- ⭐ **PROVED — `(X − |x|)² ≤ (X − x)²`.** Case split on sign of `x`. -/
lemma tailGap_sq_le_sub_sq (x X : ℝ) (hX : |x| < X) :
    (X - |x|)^2 ≤ (X - x)^2 := by
  have hX_pos : 0 < X := lt_of_le_of_lt (abs_nonneg x) hX
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · have hxle : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hxle]
    -- goal: (X - -x)^2 ≤ (X - x)^2, i.e., (X + x)^2 ≤ (X - x)^2 when x ≤ 0
    have hXx_nonpos : X * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_pos.le hxle
    nlinarith [hXx_nonpos]

/-- ⭐ **PROVED — `(X − |x|)² ≤ (X + x)²`.** Same by_cases pattern. -/
lemma tailGap_sq_le_add_sq (x X : ℝ) (hX : |x| < X) :
    (X - |x|)^2 ≤ (X + x)^2 := by
  have hX_pos : 0 < X := lt_of_le_of_lt (abs_nonneg x) hX
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    -- goal: (X - x)^2 ≤ (X + x)^2 when x ≥ 0
    have hXx_nonneg : 0 ≤ X * x := mul_nonneg hX_pos.le hx
    nlinarith [hXx_nonneg]
  · have hxle : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hxle, sub_neg_eq_add]

/-- ⭐ **PROVED — sum of reciprocal Cauchy terms is non-negative.** -/
lemma reciprocal_quadratic_sum_nonneg (x X y : ℝ) :
    0 ≤ 1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2) := by positivity

/-- ⭐ **PROVED — `log X ≤ X`** eventually as `X → ∞`. -/
lemma eventually_log_le_self :
    ∀ᶠ X : ℝ in Filter.atTop, Real.log X ≤ X := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  have h := Real.log_le_sub_one_of_pos hX
  linarith

/-- ⭐ **PROVED — `A / X → 0` as `X → ∞`** for any constant `A`. -/
lemma const_div_tendsto_zero_atTop (A : ℝ) :
    Tendsto (fun X : ℝ => A / X) Filter.atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := A)).mul tendsto_inv_atTop_zero

/-- **Named majorant** for the derivative-side integrand. -/
noncomputable def derivativeSideMajorant
    (y C D : ℝ) (u : ℝ) : ℝ :=
  (C * Real.log u + D) * (18 * y / u^3)

/-- **Explicit primitive** of the majorant on `u > 0`:
  `P(u) = −9y · (C · log u + D + C/2) / u²`. -/
noncomputable def derivativeSideMajorantPrimitive
    (y C D : ℝ) (u : ℝ) : ℝ :=
  -9 * y * (C * Real.log u + D + C / 2) / u^2

/-- 🌟 **Majorant comparison for the boundary→0 step (interval form).**
For `a ≤ b`, if `|f| ≤ g` pointwise on `[a,b]` (as interval-integrable
functions), then `|∫_a^b f| ≤ ∫_a^b g`. Standard interval-integral
monotonicity. -/
lemma intervalIntegral_abs_le_intervalIntegral_majorant
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hle : ∀ u ∈ Set.Icc a b, |f u| ≤ g u) :
    |∫ u in a..b, f u| ≤ ∫ u in a..b, g u := by
  have habs : |∫ u in a..b, f u| ≤ ∫ u in a..b, |f u| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have hmono : ∫ u in a..b, |f u| ≤ ∫ u in a..b, g u := by
    apply intervalIntegral.integral_mono_on hab
    · exact hf.abs
    · exact hg
    · exact hle
  linarith

/-- 🌟 **PROVED — `∫_T^X 18·y·D / u³ du` closed form.**
The constant-numerator part of the majorant primitive. -/
lemma integral_eighteen_y_D_over_u3
    (y D T X : ℝ) (hT : 0 < T) (hTX : T ≤ X) :
    ∫ u in T..X, 18 * y * D / u^3
      = 18 * y * D * (1 / (2 * T^2) - 1 / (2 * X^2)) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hX_pos : 0 < X := lt_of_lt_of_le hT hTX
  have hX_ne : X ≠ 0 := ne_of_gt hX_pos
  -- Factor the constant `18·y·D` out of the integral.
  have hconst :
      (fun u => 18 * y * D / u^3)
        = (fun u => (18 * y * D) * (u^(-3 : ℤ) : ℝ)) := by
    funext u
    rw [zpow_neg, zpow_three]
    field_simp
  rw [hconst, intervalIntegral.integral_const_mul]
  -- ∫ u^(-3) = (X^(-2) - T^(-2)) / (-2) over [T,X]
  have hpow :
      ∫ u in T..X, (u^(-3 : ℤ) : ℝ)
        = ((X:ℝ)^(-2 : ℤ) - (T:ℝ)^(-2 : ℤ)) / (-2 : ℝ) := by
    have hcont :
        ∀ u ∈ Set.uIcc T X, (u : ℝ) ≠ 0 := by
      intro u hu
      have huicc : u ∈ Set.Icc T X := by
        rwa [Set.uIcc_of_le hTX] at hu
      have : 0 < u := lt_of_lt_of_le hT huicc.1
      exact ne_of_gt this
    rw [integral_zpow (Or.inr ⟨by norm_num, hcont⟩)]
    norm_num
  rw [hpow]
  have hXsq : ((X:ℝ)^(-2 : ℤ) : ℝ) = 1 / X^2 := by
    rw [zpow_neg, zpow_two]; field_simp
  have hTsq : ((T:ℝ)^(-2 : ℤ) : ℝ) = 1 / T^2 := by
    rw [zpow_neg, zpow_two]; field_simp
  rw [hXsq, hTsq]
  ring

/-- **Closed-form S-error bound, general `(C, D)` form** at `(y, T)`:

  `closedFormSErrorBoundCD C D y T :=`
    `8·C·y·log T / T² + D·C·y·(log T/(2T²) + 1/(4T²))`. -/
noncomputable def closedFormSErrorBoundCD (C D y T : ℝ) : ℝ :=
  8 * C * y * Real.log T / T^2
    + D * C * y * (Real.log T / (2 * T^2) + 1 / (4 * T^2))

/-- **Closed-form first-zero error bound.** -/
noncomputable def closedFormFirstZeroErrorBound (y T : ℝ) : ℝ :=
  closedFormSErrorBoundCD (1 / 2) 18 y (T - 14)

/-- **Closed-form S-error bound, `(C = 1/2, D = 49.20)` specialization.** -/
noncomputable def closedFormSErrorBoundHalf4920 (y T : ℝ) : ℝ :=
  closedFormSErrorBoundCD (1 / 2) 49.20 y T

/-- **Closed-form S-error bound, `(C = 1/2, D = 1)` specialization.** -/
noncomputable def closedFormSErrorBoundHalfOne (y T : ℝ) : ℝ :=
  closedFormSErrorBoundCD (1 / 2) 1 y T

/-- **Closed-form S-error bound, `(C = 1/2, D = 1/2 + 1/2)` form.** -/
noncomputable def closedFormSErrorBoundHalfPlusHalf (y T : ℝ) : ℝ :=
  closedFormSErrorBoundCD (1 / 2) (1 / 2 + 1 / 2) y T

end OverflowResidueRH
