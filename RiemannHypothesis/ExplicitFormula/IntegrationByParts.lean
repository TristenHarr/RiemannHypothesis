/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import RiemannHypothesis.CauchyKernel.Basic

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
* `intervalIntegral_abs_le_intervalIntegral_majorant` — `|∫ f| ≤ ∫ M` under `|f| ≤ M`.
* `integral_eighteen_y_D_over_u3` — closed form for `∫_T^γ 18·y·D/u³`.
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

/-- **Derivative-side partial integral**:
  `∫_T^X S(u) · k'(u) du`   where `k' = pairedCauchyImKernelDeriv x y`.
The variable side of the IBP whose limit as `X → ∞` is the open
analytic content of the improper IBP. -/
noncomputable def derivativeSidePartial
    (S : ℝ → ℝ) (x y T X : ℝ) : ℝ :=
  ∫ u in T..X, S u * pairedCauchyImKernelDeriv x y u

/-- **Named majorant** for the derivative-side integrand. -/
noncomputable def derivativeSideMajorant
    (y C D : ℝ) (u : ℝ) : ℝ :=
  (C * Real.log u + D) * (18 * y / u^3)

/-- **Explicit primitive** of the majorant on `u > 0`:
  `P(u) = −9y · (C · log u + D + C/2) / u²`. -/
noncomputable def derivativeSideMajorantPrimitive
    (y C D : ℝ) (u : ℝ) : ℝ :=
  -9 * y * (C * Real.log u + D + C / 2) / u^2

/-- 🌟 **PROVED — finite-window absolute comparison**:
  `|∫_A^B f| ≤ ∫_A^B M`  when `|f u| ≤ M u` on `[A, B]`, both integrable. -/
lemma intervalIntegral_abs_le_intervalIntegral_majorant
    {f M : ℝ → ℝ} {A B : ℝ}
    (hAB : A ≤ B)
    (hf_int : IntervalIntegrable f MeasureTheory.volume A B)
    (hM_int : IntervalIntegrable M MeasureTheory.volume A B)
    (hbound : ∀ u ∈ Set.Icc A B, |f u| ≤ M u) :
    |∫ u in A..B, f u| ≤ ∫ u in A..B, M u := by
  -- Step 1: |∫ f| ≤ ∫ |f|
  have h_abs_int : IntervalIntegrable (fun u => |f u|) MeasureTheory.volume A B :=
    hf_int.abs
  have h1 : |∫ u in A..B, f u| ≤ ∫ u in A..B, |f u| :=
    intervalIntegral.abs_integral_le_integral_abs hAB
  -- Step 2: ∫ |f| ≤ ∫ M via monotone
  have h2 : ∫ u in A..B, |f u| ≤ ∫ u in A..B, M u := by
    apply intervalIntegral.integral_mono_on hAB h_abs_int hM_int
    intro u hu
    exact hbound u hu
  linarith

/-- ⭐ **PROVED — FTC evaluation of the majorant integral**:
`∫_T^γ 18·y·D/u³ du = 9·y·D/T² − 9·y·D/γ²`.

Antiderivative `F(u) := −9·y·D/u²`, with `F'(u) = 18·y·D/u³` for `u ≠ 0`.
Applies `intervalIntegral.integral_eq_sub_of_hasDerivAt`. -/
lemma integral_eighteen_y_D_over_u3
    {y D T γ : ℝ} (hT_pos : 0 < T) (hTγ : T ≤ γ) :
    ∫ u in T..γ, 18 * y * D / u ^ 3
      = 9 * y * D / T ^ 2 - 9 * y * D / γ ^ 2 := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le hT_pos hTγ
  have h_deriv : ∀ u ∈ Set.uIcc T γ,
      HasDerivAt (fun v : ℝ => -9 * y * D / v ^ 2)
        (18 * y * D / u ^ 3) u := by
    intro u hu
    rw [Set.uIcc_of_le hTγ] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hT_pos hu.1
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hu_sq_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have h_num : HasDerivAt (fun _ : ℝ => -9 * y * D) 0 u :=
      hasDerivAt_const u _
    have h_den : HasDerivAt (fun v : ℝ => v ^ 2)
                  ((2 : ℕ) * u ^ (2 - 1)) u :=
      hasDerivAt_pow 2 u
    have h_div_raw : HasDerivAt
        (fun v : ℝ => -9 * y * D / v ^ 2)
        ((0 * u ^ 2 - (-9 * y * D) * ((2 : ℕ) * u ^ (2 - 1))) / (u ^ 2) ^ 2) u :=
      h_num.div h_den hu_sq_ne
    convert h_div_raw using 1
    have hu_cube_ne : u ^ 3 ≠ 0 := pow_ne_zero 3 hu_ne
    field_simp
    ring
  have h_cont : ContinuousOn (fun u : ℝ => 18 * y * D / u ^ 3)
                  (Set.uIcc T γ) := by
    rw [Set.uIcc_of_le hTγ]
    apply ContinuousOn.div continuousOn_const
      ((continuous_id.pow 3).continuousOn)
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hT_pos hu.1
    exact pow_ne_zero 3 (ne_of_gt hu_pos)
  have h_int : IntervalIntegrable (fun u : ℝ => 18 * y * D / u ^ 3)
                MeasureTheory.volume T γ :=
    h_cont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
  ring

/-- **General closed-form S-error bound** at constants `(C, D)`:
  `closedFormSErrorBoundCD C D y T :=
       8y·(C·log T + D)/T²
         + 18y · (C·(log T/(2T²) + 1/(4T²)) + D/(2T²))`.

This is the IBP-derived sufficient bound assuming
  `|S(u)| ≤ C·log u + D`  and  `|k_z'(u)| ≤ 18y/u³`.
The Python sweep validates this for `(C, D) ∈ {(1/2, 0), (1/2, 1/2)}`
on the canonical `A = 2` region. -/
noncomputable def closedFormSErrorBoundCD (C D y T : ℝ) : ℝ :=
  8 * y * (C * Real.log T + D) / T^2
    + 18 * y *
        (C * (Real.log T / (2 * T^2) + 1 / (4 * T^2))
          + D / (2 * T^2))

/-- **Closed-form first-zero error bound.**
The `closedFormSErrorBoundCD 0 D y T` valid on `[T, γ₁]`, obtained by
replacing the `∫_T^∞ du/u³` integral with `∫_T^{γ₁} du/u³`.

Concretely:
  `closedFormFirstZeroErrorBound y T γ₁ D := 17·y·D/T² − 9·y·D/γ₁²`. -/
noncomputable def closedFormFirstZeroErrorBound
    (y T gamma1 D : ℝ) : ℝ :=
  17 * y * D / T^2 - 9 * y * D / gamma1^2

/-- **Closed-form S-error bound at the pinned constants `(C, D) = (1/2, 49/20)`.**
The Python validation candidate; constants chosen to match the Trudgian
envelope `|S(u)| ≤ (1/2)·log u + 49/20` plus the `Kd = 18` derivative
kernel. -/
noncomputable def closedFormSErrorBoundHalf4920 (y T : ℝ) : ℝ :=
  (y / T^2) * ((17 / 2) * Real.log T + 439 / 10)

/-- Closed-form specialization at `(C, D) = (1/2, 1)`. -/
noncomputable def closedFormSErrorBoundHalfOne (y T : ℝ) : ℝ :=
  (y / T^2) * ((17 / 2 : ℝ) * Real.log T + 77 / 4)

/-- **Half-plus-half closed-form bound** at `(y, T)`:
  `closedFormSErrorBoundHalfPlusHalf y T := (y/T²) · ((17/2)·log T + 43/4)`.

The `(C = 1/2, D = 1/2)` collapse; constants computed as
  `boundary = (8·1/2)·y·log T/T² + (8·1/2)·y/T² = 4y·log T/T² + 4y/T²`,
  `integral = 18·1/2·y·(log T/(2T²) + 1/(4T²)) + 18·1/2·y/(2T²)`
            `= (9/2)y·log T/T² + (9/4)y/T² + (9/2)y/T²`,
collected as
  `(4 + 9/2)y·log T/T² + (4 + 9/4 + 9/2)y/T² = (17/2)y·log T/T² + (43/4)y/T²`. -/
noncomputable def closedFormSErrorBoundHalfPlusHalf (y T : ℝ) : ℝ :=
  (y / T^2) * ((17 / 2) * Real.log T + 43 / 4)

end OverflowResidueRH
