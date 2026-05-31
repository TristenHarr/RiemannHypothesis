/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import RiemannHypothesis.CauchyKernel.Basic
import RiemannHypothesis.CauchyKernel.FiniteCloud
import RiemannHypothesis.CauchyKernel.SmoothTail
import RiemannHypothesis.ZeroCounting.SmoothMainTerm
import RiemannHypothesis.XiDecomposition.Residual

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

/-- **Helper def**: affine log lower bound on `[19, 32]`. -/
noncomputable def logAffine_19_32 (T : ℝ) : ℝ :=
  (11 / 10 : ℝ) + (T - 19) / 26

/-- **True-kernel log majorant**: `(8/u²) · (C log u + D)`. Real
upper bound for `‖trueKernel u z · S u‖` when `|S u| ≤ C log u + D`
and `u` is large enough that `‖trueKernel u z‖ ≤ 8/u²`. -/
noncomputable def trueKernelLogMajorant
    (C D : ℝ) (u : ℝ) : ℝ :=
  8 * (C * Real.log u + D) / u^2

/-- **Explicit primitive** of `trueKernelLogMajorant` on `u > 0`:
  `P(u) = -8(C(log u + 1) + D) / u`. -/
noncomputable def trueKernelLogMajorantPrimitive
    (C D : ℝ) (u : ℝ) : ℝ :=
  -8 * (C * (Real.log u + 1) + D) / u

/-- **Low-band arithmetic constant**:
`closedFormFirstZeroErrorBound y 11 14 (1/2) = y · lowArithConst_11_14_half`.
Equals `17/242 − 9/392 ≈ 0.0473`. -/
noncomputable def lowArithConst_11_14_half : ℝ := 17 / 242 - 9 / 392

/-- ⭐ **PROVED — half-half simplification.** -/
theorem closedFormSErrorBoundCD_half_half_eq
    {T : ℝ} (hT : T ≠ 0) (y : ℝ) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (1 / 2 : ℝ) y T
      = closedFormSErrorBoundHalfPlusHalf y T := by
  unfold closedFormSErrorBoundCD closedFormSErrorBoundHalfPlusHalf
  have hT2 : T^2 ≠ 0 := pow_ne_zero 2 hT
  field_simp
  ring

/-- ⭐ **PROVED — `(C, D) = (1/2, 49/20)` collapse.** -/
theorem closedFormSErrorBoundCD_half_4920_eq
    {T : ℝ} (hT : T ≠ 0) (y : ℝ) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (49 / 20 : ℝ) y T
      = closedFormSErrorBoundHalf4920 y T := by
  unfold closedFormSErrorBoundCD closedFormSErrorBoundHalf4920
  have hT2 : T^2 ≠ 0 := pow_ne_zero 2 hT
  field_simp
  ring

/-- ⭐ **PROVED — `(C, D) = (1/2, 1)` collapse.** -/
theorem closedFormSErrorBoundCD_half_one_eq
    {T : ℝ} (hT : T ≠ 0) (y : ℝ) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) 1 y T
      = closedFormSErrorBoundHalfOne y T := by
  unfold closedFormSErrorBoundCD closedFormSErrorBoundHalfOne
  have hT2 : T^2 ≠ 0 := pow_ne_zero 2 hT
  field_simp
  ring

/-- ⭐ **PROVED — Helper 6a: `closedFormSErrorBoundCD` at `C = 0`.**
With `C = 0`, all `log T` terms vanish and the bound collapses to a
pure rational expression: `closedFormSErrorBoundCD 0 D y T = y · 17·D / T²`. -/
lemma closedFormSErrorBoundCD_zero
    {D y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 D y T = y * (17 * D / T^2) := by
  unfold closedFormSErrorBoundCD
  have hT2 : T^2 ≠ 0 := pow_ne_zero 2 hT
  field_simp
  ring

/-- ⭐ **PROVED — closed-form first-zero bound dominates a slab-IBP sum.**
Given closed-form upper bounds on the boundary term (`8 y D / T²`) and on
the slab-restricted integral (`9 y D / T² − 9 y D / γ₁²`), their sum is
≤ `closedFormFirstZeroErrorBound y T γ₁ D`. This is the algebraic core
of the analytic claim "first-zero IBP envelope ≤ closed-form bound";
the actual IBP integral inequalities are produced by CXLIV-CL applied
on `[T, γ₁]` instead of `[T, ∞)`. -/
theorem slabIBP_sum_le_closedFormFirstZeroErrorBound
    {y T gamma1 D boundaryTerm slabIntegralBound : ℝ}
    (hbdy : boundaryTerm ≤ 8 * y * D / T ^ 2)
    (hslabInt :
      slabIntegralBound ≤ 9 * y * D / T ^ 2 - 9 * y * D / gamma1 ^ 2) :
    boundaryTerm + slabIntegralBound
      ≤ closedFormFirstZeroErrorBound y T gamma1 D := by
  unfold closedFormFirstZeroErrorBound
  have h_split :
      17 * y * D / T^2 = 8 * y * D / T^2 + 9 * y * D / T^2 := by ring
  linarith

/-- ⭐ **PROVED — Helper 1: box bound from adaptive region.**
On the adaptive region, `x² + y² ≤ (T/2 - 1)²`. Removes repeated
geometry from every cert. -/
lemma x2_add_y2_le_T_half_sub_one_sq
    {x y T : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hreg : 2 * (1 + x + y) ≤ T) :
    x^2 + y^2 ≤ (T / 2 - 1)^2 := by
  have hxy : x + y ≤ T / 2 - 1 := by linarith
  have hsum_nn : 0 ≤ x + y := by linarith
  have h_T_half_nn : 0 ≤ T / 2 - 1 := by linarith
  have hxyle : x^2 + y^2 ≤ (x + y)^2 := by
    nlinarith [mul_nonneg hx hy]
  have hsq_le : (x + y)^2 ≤ (T / 2 - 1)^2 := by
    have h1 : -(T/2 - 1) ≤ x + y := by linarith
    exact sq_le_sq' h1 hxy
  linarith

/-- ⭐ **PROVED — termwise comparison T→11/2 for the cloud denominator.**
For `12 ≤ T ≤ 13` and any `γ`,
  `1/((11/2)² + γ²) ≤ 1/((T/2 - 1)² + γ²)`.
(The denominator on the right is positive since `T/2 - 1 ≥ 5 > 0`.) -/
lemma one_div_Tbox_le_one_div_12_13
    {T γ : ℝ}
    (hT12 : 12 ≤ T) (hT13 : T ≤ 13) :
    1 / (((11 / 2 : ℝ)^2) + γ^2)
      ≤ 1 / (((T / 2 - 1)^2) + γ^2) := by
  have hlow : 0 ≤ T / 2 - 1 := by linarith
  have hhi : T / 2 - 1 ≤ (11 / 2 : ℝ) := by linarith
  have hsq : (T / 2 - 1)^2 ≤ ((11 / 2 : ℝ)^2) := sq_le_sq' (by linarith) hhi
  have hden : (T / 2 - 1)^2 + γ^2 ≤ ((11 / 2 : ℝ)^2) + γ^2 := by linarith
  have hT_half_pos : 0 < T / 2 - 1 := by linarith
  have hTsq_pos : 0 < (T / 2 - 1)^2 := pow_pos hT_half_pos 2
  have hdenpos : 0 < (T / 2 - 1)^2 + γ^2 := by
    have hγ2 : 0 ≤ γ^2 := sq_nonneg _
    linarith
  exact one_div_le_one_div_of_le hdenpos hden

/-- ⭐ **PROVED — termwise comparison T→5 for the cloud denominator** on `[10, 12]`. -/
lemma one_div_Tbox_le_one_div_10_12
    {T γ : ℝ}
    (hT10 : 10 ≤ T) (hT12 : T ≤ 12) :
    1 / (((5 : ℝ)^2) + γ^2)
      ≤ 1 / (((T / 2 - 1)^2) + γ^2) := by
  have hlow : 0 ≤ T / 2 - 1 := by linarith
  have hhi : T / 2 - 1 ≤ (5 : ℝ) := by linarith
  have hsq : (T / 2 - 1)^2 ≤ ((5 : ℝ)^2) := sq_le_sq' (by linarith) hhi
  have hden : (T / 2 - 1)^2 + γ^2 ≤ ((5 : ℝ)^2) + γ^2 := by linarith
  have hT_half_pos : 0 < T / 2 - 1 := by linarith
  have hTsq_pos : 0 < (T / 2 - 1)^2 := pow_pos hT_half_pos 2
  have hdenpos : 0 < (T / 2 - 1)^2 + γ^2 := by
    have hγ2 : 0 ≤ γ^2 := sq_nonneg _
    linarith
  exact one_div_le_one_div_of_le hdenpos hden

/-- ⭐ **PROVED — Generic termwise T-box monotonicity.**
For any `T, γ, B` with `T/2 - 1` between `0` and `B` strictly positive,
`1/(B² + γ²) ≤ 1/((T/2-1)² + γ²)`. -/
lemma one_div_Tbox_le_one_div_of_box
    {T γ B : ℝ}
    (hlo : 0 ≤ T / 2 - 1)
    (hhi : T / 2 - 1 ≤ B)
    (hposbox : 0 < T / 2 - 1) :
    1 / (B^2 + γ^2) ≤ 1 / (((T / 2 - 1)^2) + γ^2) := by
  have hsq : (T / 2 - 1)^2 ≤ B^2 := by
    have hB : 0 ≤ B := le_trans hlo hhi
    exact sq_le_sq' (by linarith) hhi
  have hden : (T / 2 - 1)^2 + γ^2 ≤ B^2 + γ^2 := by linarith
  have hdenpos : 0 < (T / 2 - 1)^2 + γ^2 := by
    have hsqpos : 0 < (T / 2 - 1)^2 := pow_pos hposbox 2
    nlinarith [sq_nonneg γ]
  exact one_div_le_one_div_of_le hdenpos hden

/-- ⭐ **PROVED — `log T ≤ 4` for `T ≤ 54`.**
Chain: `2.718 < exp 1` (from `exp_one_gt_d9`), `2.718^4 ≥ 54` (norm_num),
so `54 ≤ (exp 1)^4 = exp 4`, hence `log T ≤ log 54 ≤ 4` by monotonicity. -/
theorem log_T_le_4_of_le_54 {T : ℝ} (hT_pos : 0 < T) (hT : T ≤ 54) :
    Real.log T ≤ 4 := by
  have h_2718_lt_exp_1 : (2.718 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (2.718 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have h_2718_nn : (0 : ℝ) ≤ 2.718 := by norm_num
  have h_pow_le : (2.718 : ℝ)^4 ≤ (Real.exp 1)^4 :=
    pow_le_pow_left₀ h_2718_nn (le_of_lt h_2718_lt_exp_1) 4
  have h_exp_4_eq : Real.exp 4 = (Real.exp 1)^4 := by
    have := Real.exp_one_pow 4
    have h_cast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [← h_cast]; exact this.symm
  have h_54_le_pow : (54 : ℝ) ≤ (2.718 : ℝ)^4 := by norm_num
  have h_54_le_exp_4 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [h_exp_4_eq]; linarith
  have h_T_le : T ≤ Real.exp 4 := le_trans hT h_54_le_exp_4
  have h := Real.log_le_log hT_pos h_T_le
  rwa [Real.log_exp] at h

/-- ⭐ **PROVED — `log T ≤ 5` for `T ≤ 140`** via `2.71⁵ ≥ 140`. -/
theorem log_T_le_5_of_le_140 {T : ℝ} (hT_pos : 0 < T) (hT : T ≤ 140) :
    Real.log T ≤ 5 := by
  have h_e_gt : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h_e_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h_e_nn : 0 ≤ Real.exp 1 := le_of_lt h_e_pos
  have h_exp5_eq :
      Real.exp 5 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 from by norm_num,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  have h_271_nn : (0 : ℝ) ≤ 2.71 := by norm_num
  have h_e_ge : (2.71 : ℝ) ≤ Real.exp 1 := le_of_lt h_e_gt
  have h_e_sq_ge : (2.71 : ℝ) * 2.71 ≤ Real.exp 1 * Real.exp 1 :=
    mul_le_mul h_e_ge h_e_ge h_271_nn h_e_nn
  have h_e_cube_ge :
      (2.71 : ℝ) * 2.71 * 2.71 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul h_e_sq_ge h_e_ge h_271_nn (by positivity)
  have h_e_q_ge :
      (2.71 : ℝ) * 2.71 * 2.71 * 2.71
        ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul h_e_cube_ge h_e_ge h_271_nn (by positivity)
  have h_e_5_ge :
      (2.71 : ℝ) * 2.71 * 2.71 * 2.71 * 2.71
        ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul h_e_q_ge h_e_ge h_271_nn (by positivity)
  have h_140_le_271_5 :
      (140 : ℝ) ≤ 2.71 * 2.71 * 2.71 * 2.71 * 2.71 := by norm_num
  have h_T_le_exp5 : T ≤ Real.exp 5 := by
    rw [h_exp5_eq]; linarith
  have h := Real.log_le_log hT_pos h_T_le_exp5
  rwa [Real.log_exp] at h

/-- `log T ≤ 11/3` for `T ≤ 38`. Endpoint: `38^3 ≤ (2.71)^11`. -/
theorem log_T_le_11_3_of_le_38
    {T : ℝ} (hT_pos : 0 < T) (hT : T ≤ 38) :
    Real.log T ≤ 11 / 3 := by
  have h38_pos : (0 : ℝ) < 38 := by norm_num
  have hlog_mono : Real.log T ≤ Real.log 38 := Real.log_le_log hT_pos hT
  have h_271_lt : (2.71 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (2.71 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have h_271_pos : (0 : ℝ) < 2.71 := by norm_num
  have h_pow_lt : (2.71 : ℝ)^11 < (Real.exp 1)^11 :=
    pow_lt_pow_left₀ h_271_lt (le_of_lt h_271_pos) (by norm_num)
  have h_38_3_le : (38 : ℝ)^3 ≤ (2.71 : ℝ)^11 := by norm_num
  have h_38_3_le_e11 : (38 : ℝ)^3 ≤ (Real.exp 1)^11 := by linarith
  have h_exp_11_eq : Real.exp 11 = (Real.exp 1)^11 := by
    have h := Real.exp_one_pow 11
    have h_cast : ((11 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
    rw [← h_cast]; exact h.symm
  have h_exp_11_3_pow : (Real.exp (11 / 3 : ℝ))^3 = Real.exp 11 := by
    have h := Real.exp_nat_mul (11 / 3 : ℝ) 3
    have h_eq : ((3 : ℕ) : ℝ) * (11 / 3 : ℝ) = 11 := by norm_num
    rw [h_eq] at h; exact h.symm
  have h_38_3_le_exp_pow : (38 : ℝ)^3 ≤ (Real.exp (11 / 3 : ℝ))^3 := by
    have h1 : (Real.exp 1)^11 = Real.exp 11 := h_exp_11_eq.symm
    have h2 : Real.exp 11 = (Real.exp (11 / 3 : ℝ))^3 := h_exp_11_3_pow.symm
    linarith
  have h_exp_nn : (0 : ℝ) ≤ Real.exp (11 / 3 : ℝ) := le_of_lt (Real.exp_pos _)
  have h_38_le_exp : (38 : ℝ) ≤ Real.exp (11 / 3 : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ (38 : ℝ))
                          h_exp_nn (by norm_num : (3 : ℕ) ≠ 0)).mp
      h_38_3_le_exp_pow
  have h_log_38_le : Real.log 38 ≤ 11 / 3 := by
    have h := Real.log_le_log h38_pos h_38_le_exp
    rwa [Real.log_exp] at h
  linarith [hlog_mono, h_log_38_le]

/-- ⭐ **PROVED — `log T ≤ 18/5` on `[32, 36]`.**
Via monotonicity + `log 36 ≤ 18/5`. The endpoint check uses
`2.7182818283 < exp 1` → `(2.7182818283)^18 < exp(18)` and
`36^5 ≤ (2.7182818283)^18` (norm_num). Taking 5th roots yields
`36 ≤ exp(18/5)`, hence `log 36 ≤ 18/5`. -/
lemma log_T_le_18_5_on_32_36
    {T : ℝ} (hT32 : 32 ≤ T) (hT36 : T ≤ 36) :
    Real.log T ≤ 18 / 5 := by
  have hTpos : 0 < T := by linarith
  have h36_pos : (0 : ℝ) < 36 := by norm_num
  have hlog_mono : Real.log T ≤ Real.log 36 := Real.log_le_log hTpos hT36
  have h_exp_1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have h_2718_pos : (0 : ℝ) < 2.7182818283 := by norm_num
  have h_exp_1_18 : (2.7182818283 : ℝ)^18 < (Real.exp 1)^18 :=
    pow_lt_pow_left₀ h_exp_1_gt (le_of_lt h_2718_pos) (by norm_num)
  have h_36_5_le_27 : (36 : ℝ)^5 ≤ (2.7182818283 : ℝ)^18 := by norm_num
  have h_36_5_le_exp_1_18 : (36 : ℝ)^5 ≤ (Real.exp 1)^18 := by linarith
  have h_exp_18_eq : Real.exp 18 = (Real.exp 1)^18 := by
    have h := Real.exp_one_pow 18
    have h_cast : ((18 : ℕ) : ℝ) = (18 : ℝ) := by norm_num
    rw [← h_cast]; exact h.symm
  have h_exp_18_5_pow : (Real.exp (18/5 : ℝ))^5 = Real.exp 18 := by
    have h := Real.exp_nat_mul (18/5 : ℝ) 5
    have h_eq : ((5 : ℕ) : ℝ) * (18/5 : ℝ) = 18 := by norm_num
    rw [h_eq] at h
    exact h.symm
  have h_36_5_le_exp_18_5_pow : (36 : ℝ)^5 ≤ (Real.exp (18/5 : ℝ))^5 := by
    have h1 : (Real.exp 1)^18 = Real.exp 18 := h_exp_18_eq.symm
    have h2 : Real.exp 18 = (Real.exp (18/5 : ℝ))^5 := h_exp_18_5_pow.symm
    linarith
  have h_exp_18_5_nn : (0 : ℝ) ≤ Real.exp (18/5 : ℝ) := le_of_lt (Real.exp_pos _)
  have h_36_le_exp : (36 : ℝ) ≤ Real.exp (18/5 : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 36) h_exp_18_5_nn
              (by norm_num : (5 : ℕ) ≠ 0)).mp h_36_5_le_exp_18_5_pow
  have h_log_36_le : Real.log 36 ≤ 18/5 := by
    have h := Real.log_le_log h36_pos h_36_le_exp
    rwa [Real.log_exp] at h
  linarith [hlog_mono, h_log_36_le]

/-- `log T ≤ 18/5` for `T ≤ 73/2`. Endpoint: `(73/2)^5 ≤ (2.7182818283)^18`. -/
theorem log_T_le_18_5_of_le_365
    {T : ℝ} (hT_pos : 0 < T) (hT : T ≤ 73 / 2) :
    Real.log T ≤ 18 / 5 := by
  have h365_pos : (0 : ℝ) < 73 / 2 := by norm_num
  have hlog_mono : Real.log T ≤ Real.log (73 / 2) :=
    Real.log_le_log hT_pos hT
  have h_2718_lt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h_2718_pos : (0 : ℝ) < 2.7182818283 := by norm_num
  have h_pow_lt : (2.7182818283 : ℝ)^18 < (Real.exp 1)^18 :=
    pow_lt_pow_left₀ h_2718_lt (le_of_lt h_2718_pos) (by norm_num)
  have h_365_5_le : (73 / 2 : ℝ)^5 ≤ (2.7182818283 : ℝ)^18 := by norm_num
  have h_365_5_le_e18 : (73 / 2 : ℝ)^5 ≤ (Real.exp 1)^18 := by linarith
  have h_exp_18_eq : Real.exp 18 = (Real.exp 1)^18 := by
    have h := Real.exp_one_pow 18
    have h_cast : ((18 : ℕ) : ℝ) = (18 : ℝ) := by norm_num
    rw [← h_cast]; exact h.symm
  have h_exp_18_5_pow : (Real.exp (18 / 5 : ℝ))^5 = Real.exp 18 := by
    have h := Real.exp_nat_mul (18 / 5 : ℝ) 5
    have h_eq : ((5 : ℕ) : ℝ) * (18 / 5 : ℝ) = 18 := by norm_num
    rw [h_eq] at h; exact h.symm
  have h_365_5_le_exp_pow : (73 / 2 : ℝ)^5 ≤ (Real.exp (18 / 5 : ℝ))^5 := by
    have h1 : (Real.exp 1)^18 = Real.exp 18 := h_exp_18_eq.symm
    have h2 : Real.exp 18 = (Real.exp (18 / 5 : ℝ))^5 := h_exp_18_5_pow.symm
    linarith
  have h_exp_nn : (0 : ℝ) ≤ Real.exp (18 / 5 : ℝ) := le_of_lt (Real.exp_pos _)
  have h_365_le_exp : (73 / 2 : ℝ) ≤ Real.exp (18 / 5 : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ (73 / 2 : ℝ))
                          h_exp_nn (by norm_num : (5 : ℕ) ≠ 0)).mp
      h_365_5_le_exp_pow
  have h_log_365_le : Real.log (73 / 2 : ℝ) ≤ 18 / 5 := by
    have h := Real.log_le_log h365_pos h_365_le_exp
    rwa [Real.log_exp] at h
  linarith [hlog_mono, h_log_365_le]

/-- `log T ≤ 23/6` for `T ≤ 40`. Endpoint: `40^6 ≤ (2.71)^23`. -/
theorem log_T_le_23_6_of_le_40
    {T : ℝ} (hT_pos : 0 < T) (hT : T ≤ 40) :
    Real.log T ≤ 23 / 6 := by
  have h40_pos : (0 : ℝ) < 40 := by norm_num
  have hlog_mono : Real.log T ≤ Real.log 40 := Real.log_le_log hT_pos hT
  have h_271_lt : (2.71 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (2.71 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have h_271_pos : (0 : ℝ) < 2.71 := by norm_num
  have h_pow_lt : (2.71 : ℝ)^23 < (Real.exp 1)^23 :=
    pow_lt_pow_left₀ h_271_lt (le_of_lt h_271_pos) (by norm_num)
  have h_40_6_le : (40 : ℝ)^6 ≤ (2.71 : ℝ)^23 := by norm_num
  have h_40_6_le_e23 : (40 : ℝ)^6 ≤ (Real.exp 1)^23 := by linarith
  have h_exp_23_eq : Real.exp 23 = (Real.exp 1)^23 := by
    have h := Real.exp_one_pow 23
    have h_cast : ((23 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
    rw [← h_cast]; exact h.symm
  have h_exp_23_6_pow : (Real.exp (23 / 6 : ℝ))^6 = Real.exp 23 := by
    have h := Real.exp_nat_mul (23 / 6 : ℝ) 6
    have h_eq : ((6 : ℕ) : ℝ) * (23 / 6 : ℝ) = 23 := by norm_num
    rw [h_eq] at h; exact h.symm
  have h_40_6_le_exp_pow : (40 : ℝ)^6 ≤ (Real.exp (23 / 6 : ℝ))^6 := by
    have h1 : (Real.exp 1)^23 = Real.exp 23 := h_exp_23_eq.symm
    have h2 : Real.exp 23 = (Real.exp (23 / 6 : ℝ))^6 := h_exp_23_6_pow.symm
    linarith
  have h_exp_nn : (0 : ℝ) ≤ Real.exp (23 / 6 : ℝ) := le_of_lt (Real.exp_pos _)
  have h_40_le_exp : (40 : ℝ) ≤ Real.exp (23 / 6 : ℝ) :=
    (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ (40 : ℝ))
                          h_exp_nn (by norm_num : (6 : ℕ) ≠ 0)).mp
      h_40_6_le_exp_pow
  have h_log_40_le : Real.log 40 ≤ 23 / 6 := by
    have h := Real.log_le_log h40_pos h_40_le_exp
    rwa [Real.log_exp] at h
  linarith [hlog_mono, h_log_40_le]

/-- ⭐ **PROVED — positive tail-gap square**. -/
lemma tailGap_sq_pos_of_abs_lt (x X : ℝ) (hX : |x| < X) :
    0 < (X - |x|)^2 := by
  have h : 0 < X - |x| := tailGap_pos_of_abs_lt x X hX
  positivity

/-- ⭐ **PROVED — denominator lower bound** with the `+ y²` term:
  `(X − |x|)² ≤ (X − x)² + y²`. -/
lemma tailGap_sq_le_sub_den (x y X : ℝ) (hX : |x| < X) :
    (X - |x|)^2 ≤ (X - x)^2 + y^2 := by
  have h1 := tailGap_sq_le_sub_sq x X hX
  have h2 : 0 ≤ y^2 := sq_nonneg y
  linarith

/-- ⭐ **PROVED — denominator lower bound** with the `+ y²` term, plus form. -/
lemma tailGap_sq_le_add_den (x y X : ℝ) (hX : |x| < X) :
    (X - |x|)^2 ≤ (X + x)^2 + y^2 := by
  have h1 := tailGap_sq_le_add_sq x X hX
  have h2 : 0 ≤ y^2 := sq_nonneg y
  linarith

/-- 🌟 **PROVED — `P'(u) = M(u)`** on `u > 0`. Calculus on
  `log`, `t^2`, and `HasDerivAt.div`, then `field_simp + ring` to
  reconcile the derivative shape. -/
lemma hasDerivAt_derivativeSideMajorantPrimitive
    (y C D u : ℝ) (hu : 0 < u) :
    HasDerivAt
      (fun t => derivativeSideMajorantPrimitive y C D t)
      (derivativeSideMajorant y C D u)
      u := by
  unfold derivativeSideMajorantPrimitive derivativeSideMajorant
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hu_sq_pos : 0 < u^2 := by positivity
  have hu_sq_ne : u^2 ≠ 0 := ne_of_gt hu_sq_pos
  have h_log : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_ne
  have h_g : HasDerivAt (fun t => C * Real.log t + D + C / 2) (C * u⁻¹) u := by
    have h1 := h_log.const_mul C
    have h2 := h1.add_const D
    exact h2.add_const (C / 2)
  have h_sq : HasDerivAt (fun t : ℝ => t^2) (2 * u) u := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2)
        ((2 : ℕ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
    convert h using 1
    push_cast
    ring
  have h_div : HasDerivAt
      (fun t : ℝ => (C * Real.log t + D + C / 2) / t^2)
      ((C * u⁻¹ * u^2 - (C * Real.log u + D + C / 2) * (2 * u)) / (u^2)^2) u :=
    h_g.div h_sq hu_sq_ne
  have h_neg9y : HasDerivAt
      (fun t : ℝ => -9 * y * ((C * Real.log t + D + C / 2) / t^2))
      (-9 * y * ((C * u⁻¹ * u^2 - (C * Real.log u + D + C / 2) * (2 * u))
                  / (u^2)^2)) u :=
    h_div.const_mul (-9 * y)
  have h_fun_eq : (fun t : ℝ => -9 * y * ((C * Real.log t + D + C / 2) / t^2))
                = (fun t : ℝ => -9 * y * (C * Real.log t + D + C / 2) / t^2) := by
    funext t; ring
  rw [h_fun_eq] at h_neg9y
  have h_val :
      -9 * y * ((C * u⁻¹ * u^2 - (C * Real.log u + D + C / 2) * (2 * u))
                  / (u^2)^2)
        = (C * Real.log u + D) * (18 * y / u^3) := by
    field_simp
    ring
  rw [h_val] at h_neg9y
  exact h_neg9y

/-- ⭐ **PROVED — majorant is continuous on `[T, X]`** for `0 < T ≤ X`. -/
lemma derivativeSideMajorant_continuousOn_Icc
    (y C D T X : ℝ) (hT : 0 < T) (_hTX : T ≤ X) :
    ContinuousOn (fun u => derivativeSideMajorant y C D u) (Set.Icc T X) := by
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hT hu.1
  unfold derivativeSideMajorant
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.mul ?_ ?_
  · refine (continuousAt_const.mul ?_).add continuousAt_const
    exact Real.continuousAt_log (ne_of_gt hu_pos)
  · refine continuousAt_const.div ?_ ?_
    · exact continuousAt_id.pow 3
    · exact pow_ne_zero 3 (ne_of_gt hu_pos)

/-- ⭐ **PROVED — `1/X² → 0`** as `X → ∞`. Via `Tendsto.mul` on `1/X · 1/X`. -/
lemma one_div_sq_tendsto_zero :
    Tendsto (fun X : ℝ => 1 / X^2) Filter.atTop (𝓝 0) := by
  have h_inv := const_div_tendsto_zero_atTop (1 : ℝ)
  have h_prod : Tendsto (fun X : ℝ => 1 / X * (1 / X)) Filter.atTop (𝓝 (0 * 0)) :=
    h_inv.mul h_inv
  rw [show (0 * 0 : ℝ) = 0 from by ring] at h_prod
  have h_eq : (fun X : ℝ => 1 / X * (1 / X)) = (fun X : ℝ => 1 / X^2) := by
    funext X; rw [pow_two]; ring
  rw [h_eq] at h_prod
  exact h_prod

/-- ⭐ **PROVED — `log X / X² → 0`** as `X → ∞`. Squeeze between `0`
(eventually, for `X ≥ 1`) and `1/X`. -/
lemma log_div_sq_tendsto_zero :
    Tendsto (fun X : ℝ => Real.log X / X^2) Filter.atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ)))
    (const_div_tendsto_zero_atTop (1 : ℝ))
  · -- 0 ≤ log X / X² eventually
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hX
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    positivity
  · -- log X / X² ≤ 1/X eventually
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
                    eventually_log_le_self] with X hX hlog
    have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hX
    have hX_sq_pos : 0 < X^2 := by positivity
    rw [div_le_div_iff₀ hX_sq_pos hX_pos]
    -- log X * X ≤ X^2 * 1, i.e., X · log X ≤ X²
    have h_mul : X * Real.log X ≤ X * X :=
      mul_le_mul_of_nonneg_left hlog hX_pos.le
    nlinarith [h_mul]

/-- 🌟 **PROVED — KEY ALGEBRAIC BOUND**:
  `-derivativeSideMajorantPrimitive y C D T  ≤  closedFormSErrorBoundCD C D y T`
when `0 ≤ C, D, y` and `T ≥ 1`. The difference is `8y(C·log T + D)/T²`. -/
lemma neg_derivativeSideMajorantPrimitive_le_closedFormSErrorBoundCD
    (C D y T : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hT_ge_1 : 1 ≤ T) (hy : 0 ≤ y) :
    -derivativeSideMajorantPrimitive y C D T
      ≤ closedFormSErrorBoundCD C D y T := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_1
  have hT2_pos : 0 < T^2 := by positivity
  have hT2_ne : T^2 ≠ 0 := ne_of_gt hT2_pos
  have hlog_T : 0 ≤ Real.log T := Real.log_nonneg hT_ge_1
  have h_diff :
      closedFormSErrorBoundCD C D y T
        - (-derivativeSideMajorantPrimitive y C D T)
        = 8 * y * (C * Real.log T + D) / T^2 := by
    unfold derivativeSideMajorantPrimitive closedFormSErrorBoundCD
    field_simp
    ring
  have h_diff_nn : 0 ≤ 8 * y * (C * Real.log T + D) / T^2 := by
    apply div_nonneg _ hT2_pos.le
    have h1 : 0 ≤ C * Real.log T := mul_nonneg hC hlog_T
    have h2 : 0 ≤ C * Real.log T + D := by linarith
    have h3 : 0 ≤ 8 * y := by linarith
    exact mul_nonneg h3 h2
  linarith

/-- **Per-slab `simpleCloudSum`-form input shape.** Same as
`SlabPolyIneq` but with `simpleCloudSum` in place of `cloudImNegSum`. -/
abbrev SlabSimplePolyIneq (zeros : List ℝ) (Tmin Tmax C D : ℝ) : Prop :=
  ∀ x y T : ℝ,
    Tmin ≤ T → T ≤ Tmax → 0 < y →
    2 * (1 + |x| + y) ≤ T →
      closedFormSErrorBoundCD C D y T
        ≤ simpleCloudSum zeros x y + smoothTailRationalLowerBoundAbs x y T

/-- **Nine per-slab `simpleCloudSum`-form proofs as a single bundle.** -/
structure NineSlabSimplePolyInequalities (zeros : List ℝ) where
  poly_10_12  : SlabSimplePolyIneq zeros 10  12  0       (21/100)
  poly_12_13  : SlabSimplePolyIneq zeros 12  13  0       (31/100)
  poly_13_14  : SlabSimplePolyIneq zeros 13  14  0       (44/100)
  poly_14_19  : SlabSimplePolyIneq zeros 14  19  0       (1/2)
  poly_19_32  : SlabSimplePolyIneq zeros 19  32  0       1
  poly_32_36  : SlabSimplePolyIneq zeros 32  36  (1/2)   (1/2)
  poly_36_48  : SlabSimplePolyIneq zeros 36  48  (1/2)   1
  poly_48_80  : SlabSimplePolyIneq zeros 48  80  (1/2)   (49/20)
  poly_80_140 : SlabSimplePolyIneq zeros 80  140 (1/2)   (49/20)

/-- 🌟 **PROVED — `P'(u) = M(u)`** for `u > 0`. -/
lemma hasDerivAt_trueKernelLogMajorantPrimitive
    (C D u : ℝ) (hu : 0 < u) :
    HasDerivAt
      (fun t => trueKernelLogMajorantPrimitive C D t)
      (trueKernelLogMajorant C D u)
      u := by
  unfold trueKernelLogMajorantPrimitive trueKernelLogMajorant
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hu_sq_pos : 0 < u^2 := by positivity
  have h_log : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_ne
  have h_g : HasDerivAt (fun t => C * (Real.log t + 1) + D) (C * u⁻¹) u := by
    have h1 := h_log.add_const (1 : ℝ)
    have h2 := h1.const_mul C
    exact h2.add_const D
  have h_id : HasDerivAt (fun t : ℝ => t) (1 : ℝ) u := hasDerivAt_id u
  have h_div : HasDerivAt
      (fun t : ℝ => (C * (Real.log t + 1) + D) / t)
      ((C * u⁻¹ * u - (C * (Real.log u + 1) + D) * 1) / u^2) u :=
    h_g.div h_id hu_ne
  have h_neg8 : HasDerivAt
      (fun t : ℝ => -8 * ((C * (Real.log t + 1) + D) / t))
      (-8 * ((C * u⁻¹ * u - (C * (Real.log u + 1) + D) * 1) / u^2)) u :=
    h_div.const_mul (-8)
  have h_fun_eq :
      (fun t : ℝ => -8 * ((C * (Real.log t + 1) + D) / t))
      = (fun t : ℝ => -8 * (C * (Real.log t + 1) + D) / t) := by
    funext t; ring
  rw [h_fun_eq] at h_neg8
  have h_val :
      -8 * ((C * u⁻¹ * u - (C * (Real.log u + 1) + D) * 1) / u^2)
        = 8 * (C * Real.log u + D) / u^2 := by
    field_simp
    ring
  rw [h_val] at h_neg8
  exact h_neg8

/-- ⭐ **PROVED — majorant is continuous on `[T, X]`** for `0 < T ≤ X`. -/
lemma trueKernelLogMajorant_continuousOn_Icc
    (C D T X : ℝ) (hT : 0 < T) (_hTX : T ≤ X) :
    ContinuousOn (fun u => trueKernelLogMajorant C D u) (Set.Icc T X) := by
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hT hu.1
  unfold trueKernelLogMajorant
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.div ?_ ?_ ?_
  · refine continuousAt_const.mul ?_
    refine (continuousAt_const.mul ?_).add continuousAt_const
    exact Real.continuousAt_log (ne_of_gt hu_pos)
  · exact continuousAt_id.pow 2
  · exact pow_ne_zero 2 (ne_of_gt hu_pos)

/-- ⭐ **PROVED — Helper 4: affine LB for `log(T/(2π))` on `[12, 13]`.**
Combines endpoint bounds with `Real.secant_le_log` applied to `log`.
The expression `(2/5) + (T-12)/10` equals `(T-8)/10` algebraically and
is exactly the secant connecting the endpoint LB values. -/
lemma log_T_over_2pi_ge_affine_12_13
    {T : ℝ} (hT12 : 12 ≤ T) (hT13 : T ≤ 13) :
    (2 / 5 : ℝ) + (T - 12) / 10
      ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h_2pi_pos
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  -- secant_le_log on [12, 13] applied to log T
  have h12pos : (0 : ℝ) < 12 := by norm_num
  have h_12_lt_13 : (12 : ℝ) < 13 := by norm_num
  have h_secant := Real.secant_le_log h12pos h_12_lt_13 hT12 hT13
  -- Simplify coefficients: 13 - 12 = 1
  have h_secant' :
      (13 - T) * Real.log 12 + (T - 12) * Real.log 13 ≤ Real.log T := by
    have h_div_1a : (13 - T) / (13 - 12) = 13 - T := by norm_num
    have h_div_1b : (T - 12) / (13 - 12) = T - 12 := by norm_num
    rw [h_div_1a, h_div_1b] at h_secant
    exact h_secant
  -- log(12/(2π)) = log 12 - log(2π), log(13/(2π)) = log 13 - log(2π)
  have h_log_T_div : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT_ne h_2pi_ne
  have h_log_12_div : Real.log (12 / (2 * Real.pi)) = Real.log 12 - Real.log (2 * Real.pi) :=
    Real.log_div (by norm_num : (12 : ℝ) ≠ 0) h_2pi_ne
  have h_log_13_div : Real.log (13 / (2 * Real.pi)) = Real.log 13 - Real.log (2 * Real.pi) :=
    Real.log_div (by norm_num : (13 : ℝ) ≠ 0) h_2pi_ne
  -- Use endpoint LBs
  have h12 := log_12_div_2pi_ge_2_5
  have h13 := log_13_div_2pi_ge_1_2
  rw [h_log_12_div] at h12
  rw [h_log_13_div] at h13
  have h13mT_nn : 0 ≤ 13 - T := by linarith
  have hTm12_nn : 0 ≤ T - 12 := by linarith
  rw [h_log_T_div]
  -- (13-T)·(log 12 - log(2π)) + (T-12)·(log 13 - log(2π))
  -- = (13-T)·log 12 + (T-12)·log 13 - log(2π)·(13-T + T-12)
  -- = (13-T)·log 12 + (T-12)·log 13 - log(2π) ≤ log T - log(2π)
  -- And LHS ≥ (13-T)·(2/5) + (T-12)·(1/2) (using endpoint bounds applied via h12, h13)
  -- (13-T)·(2/5) + (T-12)·(1/2) = 2(13-T)/5 + (T-12)/2 = (T - 8)/10 (algebra)
  -- which equals (2/5) + (T-12)/10.
  nlinarith [h_secant', h12, h13, h13mT_nn, hTm12_nn]

/-- ⭐ **PROVED — Constant LB for `log(T/(2π))` on `[10, 12]`.**
Via monotonicity of `log` plus the endpoint bound. -/
lemma log_T_over_2pi_ge_const_10_12
    {T : ℝ} (hT10 : 10 ≤ T) (_hT12 : T ≤ 12) :
    (9 / 25 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h10_pos : (0 : ℝ) < 10 / (2 * Real.pi) := by positivity
  have hratio : 10 / (2 * Real.pi) ≤ T / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right hT10 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (10 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h10_pos hratio
  exact le_trans log_10_div_2pi_ge_9_25 hlogmono

/-- ⭐ **PROVED — Constant LB for `log(T/(2π))` on `[13, 14]`.** -/
lemma log_T_over_2pi_ge_const_13_14
    {T : ℝ} (hT13 : 13 ≤ T) (_hT14 : T ≤ 14) :
    (1 / 2 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h13_pos : (0 : ℝ) < 13 / (2 * Real.pi) := by positivity
  have hratio : 13 / (2 * Real.pi) ≤ T / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right hT13 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (13 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h13_pos hratio
  exact le_trans log_13_div_2pi_ge_1_2 hlogmono

/-- ⭐ **PROVED — Constant LB for `log(T/(2π))` on `[14, 19]`.** -/
lemma log_T_over_2pi_ge_const_14_19
    {T : ℝ} (hT14 : 14 ≤ T) (_hT19 : T ≤ 19) :
    (3 / 4 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h14_pos : (0 : ℝ) < 14 / (2 * Real.pi) := by positivity
  have hratio : 14 / (2 * Real.pi) ≤ T / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right hT14 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (14 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h14_pos hratio
  exact le_trans log_14_div_2pi_ge_3_4 hlogmono

/-- ⭐ **PROVED — Affine LB for `log(T/(2π))` on `[19, 32]`.**
At T=19 gives 11/10; at T=32 gives 11/10 + 13/26 = 8/5. Via `Real.secant_le_log`. -/
lemma log_T_over_2pi_ge_affine_19_32
    {T : ℝ} (hT19 : 19 ≤ T) (hT32 : T ≤ 32) :
    logAffine_19_32 T ≤ Real.log (T / (2 * Real.pi)) := by
  unfold logAffine_19_32
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h_2pi_pos
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have h19pos : (0 : ℝ) < 19 := by norm_num
  have h_19_lt_32 : (19 : ℝ) < 32 := by norm_num
  have h_secant := Real.secant_le_log h19pos h_19_lt_32 hT19 hT32
  have h_div_19 : ((32 - T) / (32 - 19) : ℝ) = (32 - T) / 13 := by norm_num
  have h_div_T19 : ((T - 19) / (32 - 19) : ℝ) = (T - 19) / 13 := by norm_num
  rw [h_div_19, h_div_T19] at h_secant
  have h_log_T_div : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT_ne h_2pi_ne
  have h_log_19_div : Real.log (19 / (2 * Real.pi)) = Real.log 19 - Real.log (2 * Real.pi) :=
    Real.log_div (by norm_num : (19 : ℝ) ≠ 0) h_2pi_ne
  have h_log_32_div : Real.log (32 / (2 * Real.pi)) = Real.log 32 - Real.log (2 * Real.pi) :=
    Real.log_div (by norm_num : (32 : ℝ) ≠ 0) h_2pi_ne
  have h19 := log_19_div_2pi_ge_11_10
  have h32 := log_32_div_2pi_ge_8_5
  rw [h_log_19_div] at h19
  rw [h_log_32_div] at h32
  have h32mT_nn : 0 ≤ 32 - T := by linarith
  have hTm19_nn : 0 ≤ T - 19 := by linarith
  rw [h_log_T_div]
  nlinarith [h_secant, h19, h32, h32mT_nn, hTm19_nn]

/-- ⭐ **PROVED — `log(T/(2π)) ≥ 2` for `T ≥ 48`** via monotonicity. -/
lemma log_T_over_2pi_ge_2_of_ge_48
    {T : ℝ} (hT48 : 48 ≤ T) :
    (2 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h48_pos : (0 : ℝ) < 48 / (2 * Real.pi) := by positivity
  have hratio : 48 / (2 * Real.pi) ≤ T / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right hT48 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (48 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h48_pos hratio
  exact le_trans log_48_div_2pi_ge_2 hlogmono

/-- ⭐ **PROVED — Constant LB for `log(T/(2π))` on `[32, 36]`** via monotonicity. -/
lemma log_T_over_2pi_ge_const_32_36
    {T : ℝ} (hT32 : 32 ≤ T) (_hT36 : T ≤ 36) :
    (8 / 5 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h32_pos : (0 : ℝ) < 32 / (2 * Real.pi) := by positivity
  have hratio : 32 / (2 * Real.pi) ≤ T / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hT32 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (32 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h32_pos hratio
  exact le_trans log_32_div_2pi_ge_8_5 hlogmono

lemma log_T_over_2pi_ge_5_3_of_ge_36
    {T : ℝ} (hT36 : 36 ≤ T) :
    (5 / 3 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_2pi_pos : 0 < 2 * Real.pi := by positivity
  have h36_pos : 0 < 36 / (2 * Real.pi) := by positivity
  have hratio : 36 / (2 * Real.pi) ≤ T / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hT36 (le_of_lt h_2pi_pos)
  have hmono :
      Real.log (36 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h36_pos hratio
  exact le_trans log_36_div_2pi_ge_5_3 hmono

/-- ⭐ **PROVED — Constant LB for `log(T/(2π))` on `[80, 140]`.** -/
lemma log_T_over_2pi_ge_const_80_140
    {T : ℝ} (hT80 : 80 ≤ T) (_hT140 : T ≤ 140) :
    (2 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h80_pos : (0 : ℝ) < 80 / (2 * Real.pi) := by positivity
  have hratio : 80 / (2 * Real.pi) ≤ T / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right hT80 (le_of_lt h_2pi_pos)
  have hlogmono :
      Real.log (80 / (2 * Real.pi)) ≤ Real.log (T / (2 * Real.pi)) :=
    Real.log_le_log h80_pos hratio
  exact le_trans log_80_div_2pi_ge_2 hlogmono

/-- ⭐ **PROVED — closed-form specialized to `[10, 12]` constants.**
`17 · (21/100) = 357/100`. -/
lemma closedFormSErrorBoundCD_10_12
    {y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 (21 / 100 : ℝ) y T = y * (357 / 100 / T^2) := by
  rw [closedFormSErrorBoundCD_zero hT]
  ring

/-- ⭐ **PROVED — Helper 6b: closed-form specialized to `[12, 13]` constants.**
`17 · (31/100) = 527/100`. -/
lemma closedFormSErrorBoundCD_12_13
    {y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 (31 / 100 : ℝ) y T = y * (527 / 100 / T^2) := by
  rw [closedFormSErrorBoundCD_zero hT]
  ring

/-- ⭐ **PROVED — closed-form specialized to `[13, 14]` constants.**
`17 · (44/100) = 748/100 = 187/25`. -/
lemma closedFormSErrorBoundCD_13_14
    {y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 (44 / 100 : ℝ) y T = y * (187 / 25 / T^2) := by
  rw [closedFormSErrorBoundCD_zero hT]
  ring

/-- ⭐ **PROVED — closed-form specialized to `[14, 19]` constants.**
`17 · (1/2) = 17/2`. -/
lemma closedFormSErrorBoundCD_14_19
    {y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 (1 / 2 : ℝ) y T = y * (17 / 2 / T^2) := by
  rw [closedFormSErrorBoundCD_zero hT]
  ring

/-- ⭐ **PROVED — closed-form specialized to `[19, 32]` constants.**
`17 · 1 = 17`. -/
lemma closedFormSErrorBoundCD_19_32
    {y T : ℝ} (hT : T ≠ 0) :
    closedFormSErrorBoundCD 0 (1 : ℝ) y T = y * (17 / T^2) := by
  rw [closedFormSErrorBoundCD_zero hT]
  ring

/-- ⭐ **PROVED — closed-form upper bound on `[32, 36]`** at `(C, D) = (1/2, 1/2)`.
Collapses to `closedFormSErrorBoundHalfPlusHalf = (y/T²)·((17/2)·log T + 43/4)`,
then bounds `log T ≤ 18/5` to get `(17/2)·(18/5) + 43/4 = 827/20`. -/
lemma closedFormSErrorBoundCD_32_36_le_const
    {y T : ℝ}
    (hy : 0 ≤ y) (hT32 : 32 ≤ T) (hT36 : T ≤ 36) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (1 / 2 : ℝ) y T
      ≤ y * ((827 / 20 : ℝ) / T^2) := by
  have hTpos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hTpos
  have hT2pos : 0 < T^2 := by positivity
  have hT_ge_one : (1 : ℝ) ≤ T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge_one
  have hlog_le : Real.log T ≤ 18/5 := log_T_le_18_5_on_32_36 hT32 hT36
  have hcoeff_le : (17/2 : ℝ) * Real.log T + 43/4 ≤ 827/20 := by nlinarith
  rw [closedFormSErrorBoundCD_half_half_eq hT_ne]
  unfold closedFormSErrorBoundHalfPlusHalf
  have hz_nn : 0 ≤ y / T^2 := div_nonneg hy (le_of_lt hT2pos)
  calc (y / T^2) * ((17/2 : ℝ) * Real.log T + 43/4)
        ≤ (y / T^2) * (827/20 : ℝ) :=
          mul_le_mul_of_nonneg_left hcoeff_le hz_nn
      _ = y * ((827/20 : ℝ) / T^2) := by ring

/-- Requires `1 ≤ A` so we get `1 ≤ T` and thus `Real.log T ≥ 0`. -/
lemma closedFormSErrorBoundCD_36_48_subband_le_const
    {A L y T : ℝ}
    (hy : 0 ≤ y)
    (hA_ge_one : 1 ≤ A)
    (hTA : A ≤ T)
    (hlog : Real.log T ≤ L) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) 1 y T
      ≤ y * (((17 / 2 : ℝ) * L + 77 / 4) / A^2) := by
  have hApos : 0 < A := by linarith
  have hTpos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hTpos
  have hT2pos : 0 < T^2 := by positivity
  have hA2pos : 0 < A^2 := by positivity
  have hA2_le_T2 : A^2 ≤ T^2 := by nlinarith
  have hT_ge_one : (1 : ℝ) ≤ T := by linarith
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge_one
  have hL_nn : 0 ≤ L := le_trans hlog_nn hlog
  rw [closedFormSErrorBoundCD_half_one_eq hT_ne]
  unfold closedFormSErrorBoundHalfOne
  have hcoeff_le :
      (17 / 2 : ℝ) * Real.log T + 77 / 4 ≤ (17 / 2 : ℝ) * L + 77 / 4 := by
    nlinarith
  have hnum_nn : 0 ≤ (17 / 2 : ℝ) * L + 77 / 4 := by nlinarith
  have hz_nn : 0 ≤ y / T^2 := div_nonneg hy (le_of_lt hT2pos)
  calc
    (y / T^2) * ((17 / 2 : ℝ) * Real.log T + 77 / 4)
        ≤ (y / T^2) * ((17 / 2 : ℝ) * L + 77 / 4) :=
          mul_le_mul_of_nonneg_left hcoeff_le hz_nn
    _ = y * (((17 / 2 : ℝ) * L + 77 / 4) / T^2) := by ring
    _ ≤ y * (((17 / 2 : ℝ) * L + 77 / 4) / A^2) := by
      apply mul_le_mul_of_nonneg_left _ hy
      exact div_le_div_of_nonneg_left hnum_nn hA2pos hA2_le_T2

/-- ⭐ **PROVED — closed-form bound on `[80, 140]`** at `(C, D) = (1/2, 49/20)`.
Chain: collapse to `closedFormSErrorBoundHalf4920 = (y/T²)·((17/2)·log T + 439/10)`.
Bound `log T ≤ 5` (via `log_T_le_5_of_le_140`) and `T² ≥ 6400`. Then
`(17/2)·5 + 439/10 = 432/5`, and `(432/5)/6400 = 27/2000`. -/
lemma closedFormSErrorBoundCD_80_140_le_const
    {y T : ℝ}
    (hy : 0 ≤ y) (hT80 : 80 ≤ T) (hT140 : T ≤ 140) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (49 / 20 : ℝ) y T
      ≤ y * (27 / 2000 : ℝ) := by
  have hTpos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hTpos
  have hT2pos : 0 < T^2 := by positivity
  have hT2_ge : (6400 : ℝ) ≤ T^2 := by nlinarith
  have hT_ge_one : (1 : ℝ) ≤ T := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge_one
  have hlog_le : Real.log T ≤ 5 := log_T_le_5_of_le_140 hTpos hT140
  have hcoeff_le : (17/2 : ℝ) * Real.log T + 439/10 ≤ 432/5 := by nlinarith
  have hcoeff_nn : 0 ≤ (17/2 : ℝ) * Real.log T + 439/10 := by
    have h1 : 0 ≤ (17/2 : ℝ) * Real.log T :=
      mul_nonneg (by norm_num) hlogT_nn
    linarith
  rw [closedFormSErrorBoundCD_half_4920_eq hT_ne]
  unfold closedFormSErrorBoundHalf4920
  -- Goal: (y / T^2) * ((17/2)·log T + 439/10) ≤ y * (27/2000)
  have hz_nn : 0 ≤ y / T^2 := div_nonneg hy (le_of_lt hT2pos)
  calc (y / T^2) * ((17/2 : ℝ) * Real.log T + 439/10)
        ≤ (y / T^2) * (432/5 : ℝ) :=
          mul_le_mul_of_nonneg_left hcoeff_le hz_nn
      _ = y * ((432/5 : ℝ) / T^2) := by ring
      _ ≤ y * ((432/5 : ℝ) / 6400) := by
          apply mul_le_mul_of_nonneg_left _ hy
          exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 432/5)
            (by norm_num : (0:ℝ) < 6400) hT2_ge
      _ = y * (27 / 2000 : ℝ) := by norm_num

/-- ⭐ **PROVED — Generic closed-form upper bound for the
`(C, D) = (1/2, 49/20)` slab.**
Given `T ∈ [A, +∞)` with `Real.log T ≤ L`, bounds
`closedFormSErrorBoundCD (1/2) (49/20) y T` by `y · ((17/2·L + 439/10)/A²)`.
Each subband instantiates this with its `A` (lower endpoint) and `L`. -/
lemma closedFormSErrorBoundCD_subband_le_const
    {y T A L : ℝ}
    (hy : 0 ≤ y) (hT_pos : 0 < T) (hT_ge_one : 1 ≤ T)
    (hA_sq_pos : 0 < A^2) (hT2_ge : A^2 ≤ T^2)
    (hL_nn : 0 ≤ L) (hlog_le : Real.log T ≤ L) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (49 / 20 : ℝ) y T
      ≤ y * (((17/2 : ℝ) * L + 439/10) / A^2) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have hT2pos : 0 < T^2 := by positivity
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge_one
  have hcoeff_le :
      (17/2 : ℝ) * Real.log T + 439/10 ≤ (17/2 : ℝ) * L + 439/10 := by
    nlinarith
  have h_L_coeff_nn : 0 ≤ (17/2 : ℝ) * L + 439/10 := by
    have h1 : 0 ≤ (17/2 : ℝ) * L := mul_nonneg (by norm_num) hL_nn
    linarith
  rw [closedFormSErrorBoundCD_half_4920_eq hT_ne]
  unfold closedFormSErrorBoundHalf4920
  have hz_nn : 0 ≤ y / T^2 := div_nonneg hy (le_of_lt hT2pos)
  calc (y / T^2) * ((17/2 : ℝ) * Real.log T + 439/10)
        ≤ (y / T^2) * ((17/2 : ℝ) * L + 439/10) :=
          mul_le_mul_of_nonneg_left hcoeff_le hz_nn
      _ = y * (((17/2 : ℝ) * L + 439/10) / T^2) := by ring
      _ ≤ y * (((17/2 : ℝ) * L + 439/10) / A^2) := by
          apply mul_le_mul_of_nonneg_left _ hy
          exact div_le_div_of_nonneg_left h_L_coeff_nn hA_sq_pos hT2_ge

/-- ⭐ **PROVED — `SlabSimplePolyIneq` reduces to its `x ≥ 0` form.**
Mirror of `slabPolyIneq_of_nonneg_x` for the `simpleCloudSum` variant.
Halves SDP certificate complexity: the external solver only needs to
discharge the inequality on the `x ≥ 0` branch. -/
theorem slabSimplePolyIneq_of_nonneg_x
    {zeros : List ℝ} {Tmin Tmax C D : ℝ}
    (H : ∀ x y T : ℝ,
        0 ≤ x →
        Tmin ≤ T → T ≤ Tmax → 0 < y →
        2 * (1 + x + y) ≤ T →
          closedFormSErrorBoundCD C D y T
            ≤ simpleCloudSum zeros x y
              + smoothTailRationalLowerBoundAbs x y T) :
    SlabSimplePolyIneq zeros Tmin Tmax C D := by
  intro x y T hTmin hTmax hy hreg
  by_cases hx : 0 ≤ x
  · have habs : |x| = x := abs_of_nonneg hx
    rw [habs] at hreg
    exact H x y T hx hTmin hTmax hy hreg
  · push Not at hx
    have hxneg : 0 ≤ -x := by linarith
    have habs : |x| = -x := abs_of_neg hx
    rw [habs] at hreg
    have Hneg := H (-x) y T hxneg hTmin hTmax hy hreg
    rw [← simpleCloudSum_neg_x zeros x y,
        ← smoothTailRationalLowerBoundAbs_neg_x x y T]
    exact Hneg

/-- ⭐ **PROVED — generic zero-list extension for `SlabSimplePolyIneq`.**
If a cert holds over a list `zs`, it holds over any extension `zs ++ extra`
since `simpleCloudSum` is monotone under list append. -/
lemma SlabSimplePolyIneq.extend_zeros
    {zs extra : List ℝ} {Tmin Tmax C D : ℝ}
    (h : SlabSimplePolyIneq zs Tmin Tmax C D) :
    SlabSimplePolyIneq (zs ++ extra) Tmin Tmax C D := by
  intro x y T hTmin hTmax hy hreg
  have hbase := h x y T hTmin hTmax hy hreg
  have hmono : simpleCloudSum zs x y ≤ simpleCloudSum (zs ++ extra) x y :=
    simpleCloudSum_append_ge_left zs extra hy
  linarith

/-- 🌟 **PROVED — `P(X) → 0`** as `X → ∞`. The primitive splits as
constant multiples of `log X / X` and `1/X`, both vanishing. -/
lemma trueKernelLogMajorantPrimitive_tendsto_zero
    (C D : ℝ) :
    Tendsto (fun X : ℝ => trueKernelLogMajorantPrimitive C D X)
      Filter.atTop (𝓝 0) := by
  unfold trueKernelLogMajorantPrimitive
  have h_logterm : Tendsto (fun X : ℝ => (-8 * C) * (Real.log X / X))
      Filter.atTop (𝓝 ((-8 * C) * 0)) :=
    log_div_id_atTop_tendsto_zero.const_mul (-8 * C)
  have h_constterm : Tendsto (fun X : ℝ => (-8 * (C + D)) * (1 / X))
      Filter.atTop (𝓝 ((-8 * (C + D)) * 0)) :=
    (const_div_tendsto_zero_atTop (1 : ℝ)).const_mul (-8 * (C + D))
  have h_sum : Tendsto (fun X : ℝ =>
      (-8 * C) * (Real.log X / X) + (-8 * (C + D)) * (1 / X))
      Filter.atTop (𝓝 ((-8 * C) * 0 + (-8 * (C + D)) * 0)) :=
    h_logterm.add h_constterm
  have h_zero_eq : (-8 * C) * 0 + (-8 * (C + D)) * 0 = 0 := by ring
  rw [h_zero_eq] at h_sum
  refine Filter.Tendsto.congr' ?_ h_sum
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  have hX_ne : X ≠ 0 := ne_of_gt hX
  field_simp
  ring

/-- ⭐ **PROVED — `closedFormFirstZeroErrorBound y 11 14 (1/2) = y · C₀`**. -/
lemma closedFormFirstZeroErrorBound_11_14_half_eq_y_mul_const (y : ℝ) :
    closedFormFirstZeroErrorBound y 11 14 (1 / 2)
      = y * lowArithConst_11_14_half := by
  unfold closedFormFirstZeroErrorBound lowArithConst_11_14_half
  ring

/-- ⭐ **PROVED — bound on the `-` Cauchy term** (kernel uses `(x-X)`,
which squares to `(X-x)`, hence equivalent). -/
lemma cauchy_sub_term_le_tail
    (x y X : ℝ) (hy : 0 ≤ y) (hX : |x| < X) :
    y / ((x - X)^2 + y^2) ≤ y / (X - |x|)^2 := by
  have hsq_eq : (x - X)^2 = (X - x)^2 := by ring
  rw [hsq_eq]
  exact div_le_div_of_nonneg_left hy
    (tailGap_sq_pos_of_abs_lt x X hX) (tailGap_sq_le_sub_den x y X hX)

/-- ⭐ **PROVED — bound on the `+` Cauchy term**. -/
lemma cauchy_add_term_le_tail
    (x y X : ℝ) (hy : 0 ≤ y) (hX : |x| < X) :
    y / ((x + X)^2 + y^2) ≤ y / (X - |x|)^2 := by
  have hsq_eq : (x + X)^2 = (X + x)^2 := by ring
  rw [hsq_eq]
  exact div_le_div_of_nonneg_left hy
    (tailGap_sq_pos_of_abs_lt x X hX) (tailGap_sq_le_add_den x y X hX)

/-- ⭐ **PROVED — `pairedCauchyImKernelDeriv` is `IntervalIntegrable`** on
any window. Direct from continuity. -/
lemma pairedCauchyImKernelDeriv_intervalIntegrable
    {y : ℝ} (hy : 0 < y) (x T X : ℝ) :
    IntervalIntegrable (fun u : ℝ => pairedCauchyImKernelDeriv x y u)
      MeasureTheory.volume T X :=
  (pairedCauchyImKernelDeriv_continuous hy x).intervalIntegrable T X

/-- ⭐ **PROVED — majorant is `IntervalIntegrable`** on `[T, X]`. -/
lemma derivativeSideMajorant_intervalIntegrable
    (y C D T X : ℝ) (hT : 0 < T) (hTX : T ≤ X) :
    IntervalIntegrable (fun u => derivativeSideMajorant y C D u)
      MeasureTheory.volume T X :=
  ContinuousOn.intervalIntegrable_of_Icc hTX
    (derivativeSideMajorant_continuousOn_Icc y C D T X hT hTX)

/-- 🌟 **PROVED — `P(X) → 0`** as `X → ∞`. The primitive splits as
two terms, each a constant times a vanishing piece (`log X / X²` and
`1/X²`). -/
lemma derivativeSideMajorantPrimitive_tendsto_zero
    (y C D : ℝ) :
    Tendsto (fun X : ℝ => derivativeSideMajorantPrimitive y C D X)
      Filter.atTop (𝓝 0) := by
  unfold derivativeSideMajorantPrimitive
  -- -9y · (C log X + D + C/2) / X² = (-9yC) · log X/X² + (-9y(D+C/2)) · 1/X²
  have h_logterm : Tendsto (fun X : ℝ => (-9 * y * C) * (Real.log X / X^2))
      Filter.atTop (𝓝 ((-9 * y * C) * 0)) :=
    log_div_sq_tendsto_zero.const_mul (-9 * y * C)
  have h_constterm : Tendsto (fun X : ℝ => (-9 * y * (D + C/2)) * (1 / X^2))
      Filter.atTop (𝓝 ((-9 * y * (D + C/2)) * 0)) :=
    one_div_sq_tendsto_zero.const_mul (-9 * y * (D + C/2))
  have h_sum : Tendsto (fun X : ℝ =>
      (-9 * y * C) * (Real.log X / X^2) + (-9 * y * (D + C/2)) * (1 / X^2))
      Filter.atTop (𝓝 ((-9 * y * C) * 0 + (-9 * y * (D + C/2)) * 0)) :=
    h_logterm.add h_constterm
  have h_zero_eq : (-9 * y * C) * 0 + (-9 * y * (D + C/2)) * 0 = 0 := by ring
  rw [h_zero_eq] at h_sum
  -- Rewrite our primitive to match the sum's form
  refine Filter.Tendsto.congr' ?_ h_sum
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  have hX_sq_ne : X^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hX)
  field_simp
  ring

/-- ⭐ **PROVED — `zeroDensityRho` is continuous on `Set.Ioi 0`.** -/
lemma zeroDensityRho_continuousOn_Ioi :
    ContinuousOn zeroDensityRho (Set.Ioi 0) :=
  fun _ hu => (zeroDensityRho_continuousAt hu).continuousWithinAt

/-- ⭐ **PROVED — `zeroDensityRho` is `IntervalIntegrable` on `[T, X]`
when `0 < T ≤ X`.** Continuity on the compact `[T, X] ⊂ (0, ∞)` gives
integrability. -/
lemma zeroDensityRho_intervalIntegrable
    {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X) :
    IntervalIntegrable zeroDensityRho MeasureTheory.volume T X := by
  refine ContinuousOn.intervalIntegrable_of_Icc hTX ?_
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hT hu.1
  exact (zeroDensityRho_continuousAt hu_pos).continuousWithinAt

/-- 🌟 **PROVED — BASE KERNEL DECAY**:
  `|pairedCauchyImKernel x y X| ≤ 2y / (X − |x|)²`   when `0 ≤ y, |x| < X`.

The boundary-term inequality needed for the improper IBP limit. Pure
algebra: distribute `-y`, take abs, bound each Cauchy term by
`y/(X−|x|)²`, sum, factor `2`. -/
theorem abs_pairedCauchyImKernel_le_quadratic_tail
    (x y X : ℝ) (hy : 0 ≤ y) (hX : |x| < X) :
    |pairedCauchyImKernel x y X|
      ≤ 2 * y / (X - |x|)^2 := by
  unfold pairedCauchyImKernel
  -- Rewrite `-y * sum` as `-(y · sum)`, then `|−·| = |·|`.
  have h_neg_form :
      -y * (1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2))
      = -(y * (1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2))) := by ring
  rw [h_neg_form, abs_neg]
  -- The non-negated product is non-negative.
  have h_sum_nn : 0 ≤ 1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2) :=
    reciprocal_quadratic_sum_nonneg x X y
  have h_prod_nn : 0 ≤ y * (1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2)) :=
    mul_nonneg hy h_sum_nn
  rw [abs_of_nonneg h_prod_nn]
  -- Distribute `y · sum = y/A + y/B`.
  have h_distrib :
      y * (1 / ((x - X)^2 + y^2) + 1 / ((x + X)^2 + y^2))
      = y / ((x - X)^2 + y^2) + y / ((x + X)^2 + y^2) := by
    rw [mul_add, mul_one_div, mul_one_div]
  rw [h_distrib]
  have h_sub := cauchy_sub_term_le_tail x y X hy hX
  have h_add := cauchy_add_term_le_tail x y X hy hX
  have h_double : y / (X - |x|)^2 + y / (X - |x|)^2
                = 2 * y / (X - |x|)^2 := by ring
  linarith

/-- ⭐ **PROVED — majorant is `IntervalIntegrable`** on `[T, X]`. -/
lemma trueKernelLogMajorant_intervalIntegrable
    (C D T X : ℝ) (hT : 0 < T) (hTX : T ≤ X) :
    IntervalIntegrable (fun u => trueKernelLogMajorant C D u)
      MeasureTheory.volume T X :=
  ContinuousOn.intervalIntegrable_of_Icc hTX
    (trueKernelLogMajorant_continuousOn_Icc C D T X hT hTX)

/-- 🌟 **PROVED — FTC for the majorant**:
  `∫_T^X M(u) du = P(X) − P(T)`. -/
lemma derivativeSideMajorant_integral_eq_sub
    (y C D T X : ℝ) (hT : 0 < T) (hTX : T ≤ X) :
    (∫ u in T..X, derivativeSideMajorant y C D u)
      = derivativeSideMajorantPrimitive y C D X
        - derivativeSideMajorantPrimitive y C D T := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hTX] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hT hu.1
    exact hasDerivAt_derivativeSideMajorantPrimitive y C D u hu_pos
  · exact derivativeSideMajorant_intervalIntegrable y C D T X hT hTX

/-- 🌟 **PROVED — finite-window absolute bound** for the derivative-side
partial integral. Requires:
* `T` already inside the adaptive regime (`2(1+|x|+y) ≤ T`);
* log envelope on `S` on `[T, ∞)`. -/
lemma derivativeSidePartial_abs_le_majorant_partial
    {S : ℝ → ℝ} (C D x y T X : ℝ)
    (hy : 0 < y) (hT : 0 < T) (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hreg : 2 * (1 + |x| + y) ≤ T)
    (hS_T : ∀ u, T ≤ u → |S u| ≤ C * Real.log u + D)
    (hInt : IntervalIntegrable
      (fun u => S u * pairedCauchyImKernelDeriv x y u)
      MeasureTheory.volume T X)
    (hTX : T ≤ X) :
    |derivativeSidePartial S x y T X|
      ≤ ∫ u in T..X, derivativeSideMajorant y C D u := by
  unfold derivativeSidePartial
  apply intervalIntegral_abs_le_intervalIntegral_majorant hTX hInt
    (derivativeSideMajorant_intervalIntegrable y C D T X hT hTX)
  intro u hu
  unfold derivativeSideMajorant
  rw [abs_mul]
  have hSu : |S u| ≤ C * Real.log u + D := hS_T u hu.1
  have hreg_u : 2 * (1 + |x| + y) ≤ u := le_trans hreg hu.1
  have hk : |pairedCauchyImKernelDeriv x y u| ≤ 18 * y / u^3 :=
    abs_pairedCauchyImKernelDeriv_le_adaptive_18 hy.le hreg_u le_rfl
  have henv_nn : 0 ≤ C * Real.log u + D := le_trans (abs_nonneg _) hSu
  exact mul_le_mul hSu hk (abs_nonneg _) henv_nn

/-- **Helper def**: `tailK_19_32 T = (22/15) · (logAffine/(2π)) / T`. -/
noncomputable def tailK_19_32 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * (logAffine_19_32 T / (2 * Real.pi)) / T

/-- **Helper def**: rational tail using `1/(2π) ≥ 7/44`. -/
noncomputable def tailK19_rat (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * logAffine_19_32 T * (7 / 44) / T

end OverflowResidueRH
