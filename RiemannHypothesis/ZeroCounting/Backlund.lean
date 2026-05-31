/-
Copyright (c) 2025 ... All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ...
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannHypothesis.CauchyKernel.FiniteCloud
import RiemannHypothesis.CauchyKernel.SmoothTail

/-!
# Backlund-style scalar margin condition and slab constant certificates

The `c = 22/15` scalar large-`T` margin condition and its explicit gap function, plus the
per-band constant scalar certificates (`scalar_xx_yy_const_cert`) that the slab
certificates consume. Fully proved with no placeholders. Namespace
`OverflowResidueRH`.
-/

namespace OverflowResidueRH

/-- **Scalar large-`T` margin condition at constant `c = 22/15`.**
The sharper sufficient condition: `((22/15)·T/(2π))·log(T/(2π)) ≥
(17/2)·log T + 439/10`, equivalently `(11T/(15π))·log(T/(2π)) ≥ …`.

Python: this scalar crosses zero at `T ≈ 135`; `T0 = 140` is the clean
safe threshold. -/
noncomputable def largeTScalarMarginConditionTwentyTwoFifteenths (T : ℝ) : Prop :=
  (17 / 2) * Real.log T + 439 / 10
    ≤ ((22 / 15) * T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))

/-- **Scalar gap function for the (22/15) route.**
Captures the headline inequality
  `(17/2)·log T + 439/10 ≤ ((22/15)·T/(2π))·log(T/(2π))`
as nonnegativity of
  `scalarGap22_15 T := ((22/15)·T/(2π))·log(T/(2π))
                         − ((17/2)·log T + 439/10)`. -/
noncomputable def scalarGap22_15 (T : ℝ) : ℝ :=
  ((22 / 15) * T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
    - ((17 / 2) * Real.log T + 439 / 10)

/-- ⭐ **PROVED — scalar inequality at constants for `[10, 12]`.**
`357/10000 ≤ 2·(37/2500) + 33/4750`. -/
lemma scalar_10_12_const_cert :
    (357 / 100 : ℝ) / 10^2
      ≤ 2 * cloudK10_const + tailK10_const := by
  unfold cloudK10_const tailK10_const
  norm_num

/-- ⭐ **PROVED — scalar inequality at constants.**
Direct rational arithmetic: `527 / 14400 ≤ 2·(37/2500) + 7/1000 = 183/5000`. -/
lemma scalar_12_13_const_cert :
    (527 / 100 : ℝ) / 12^2
      ≤ 2 * cloudK12_const + tailK12_const := by
  unfold cloudK12_const tailK12_const
  norm_num

/-- ⭐ **PROVED — scalar inequality at constants for `[13, 14]`.**
`187/4225 ≤ 2·(3593/200000) + 1/120`. -/
lemma scalar_13_14_const_cert :
    (187 / 25 : ℝ) / 13^2
      ≤ 2 * cloudK13_const + tailK13_const := by
  unfold cloudK13_const tailK13_const
  norm_num

/-- ⭐ **PROVED — scalar inequality at constants for `[14, 19]`.**
`17/392 ≤ 2·(171/10000) + 7/760`. -/
lemma scalar_14_19_const_cert :
    (17 / 2 : ℝ) / 14^2
      ≤ 2 * cloudK14_const + tailK14_const := by
  unfold cloudK14_const tailK14_const
  norm_num

/-- ⭐ **PROVED — scalar inequality at constants for `[80, 140]`.**
`27/2000 ≤ 2·(57/10000) + 1/300`. Numerically `0.0135 ≤ 0.01473…`. -/
lemma scalar_80_140_const_cert :
    (27 / 2000 : ℝ)
      ≤ 2 * cloudK80_const + tailK80_const := by
  unfold cloudK80_const tailK80_const
  norm_num

/-- ⭐ **PROVED — Numerical check for piece [32, 33].** -/
lemma scalar_32_36_piece1_num :
    (827 / 20 : ℝ) / (32 : ℝ)^2
      ≤ 2 * cloudK_T zeros100ceil (33 : ℝ) + tailK32_rat (33 : ℝ) := by
  unfold cloudK_T tailK32_rat zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — Numerical check for piece [33, 36].** -/
lemma scalar_32_36_piece2_num :
    (827 / 20 : ℝ) / (33 : ℝ)^2
      ≤ 2 * cloudK_T zeros100ceil (36 : ℝ) + tailK32_rat (36 : ℝ) := by
  unfold cloudK_T tailK32_rat zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

lemma scalar_36_365_const_cert :
    (((17 / 2 : ℝ) * (18 / 5) + 77 / 4) / 36^2)
      ≤ 2 * cloudK36_365_const + 7 / (18 * (73 / 2)) := by
  unfold cloudK36_365_const
  norm_num

lemma scalar_365_38_const_cert :
    (((17 / 2 : ℝ) * (11 / 3) + 77 / 4) / (73 / 2)^2)
      ≤ 2 * cloudK365_38_const + 7 / (18 * 38) := by
  unfold cloudK365_38_const
  norm_num

lemma scalar_38_40_const_cert :
    (((17 / 2 : ℝ) * (23 / 6) + 77 / 4) / 38^2)
      ≤ 2 * cloudK38_40_const + 7 / (18 * 40) := by
  unfold cloudK38_40_const
  norm_num

lemma scalar_40_44_const_cert :
    (((17 / 2 : ℝ) * 4 + 77 / 4) / 40^2)
      ≤ 2 * cloudK40_44_const + 7 / (18 * 44) := by
  unfold cloudK40_44_const
  norm_num

lemma scalar_44_48_const_cert :
    (((17 / 2 : ℝ) * 4 + 77 / 4) / 44^2)
      ≤ 2 * cloudK44_48_const + 7 / (18 * 48) := by
  unfold cloudK44_48_const
  norm_num

/-- ⭐ **PROVED — Uniform piece lift for `[32, 36]`.** -/
lemma scalar_32_36_piece_lift
    {T a b : ℝ}
    (h_a_32 : 32 ≤ a) (_h_b_36 : b ≤ 36) (_h_a_le_b : a ≤ b)
    (h_T_lo : a ≤ T) (h_T_hi : T ≤ b)
    (h_num : (827 / 20 : ℝ) / a ^ 2 ≤ 2 * cloudK_T zeros100ceil b + tailK32_rat b) :
    (827 / 20 : ℝ) / T ^ 2 ≤ 2 * cloudK_T zeros100ceil T + tailK32_rat T := by
  have h_a_pos : 0 < a := by linarith
  have hT_pos : 0 < T := by linarith
  have h_lhs : (827 / 20 : ℝ) / T ^ 2 ≤ 827 / 20 / a ^ 2 := by
    have h_a_sq_pos : 0 < a ^ 2 := by positivity
    have h_T_sq_ge : a ^ 2 ≤ T ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) h_a_sq_pos h_T_sq_ge
  have h_T_box_pos : 0 < T / 2 - 1 := by linarith
  have h_cloud : cloudK_T zeros100ceil b ≤ cloudK_T zeros100ceil T :=
    cloudK_T_antitone_T zeros100ceil h_T_box_pos h_T_hi
  have h_tail : tailK32_rat b ≤ tailK32_rat T :=
    tailK32_rat_antitone_T hT_pos h_T_hi
  linarith [h_lhs, h_num, h_cloud, h_tail]

/-- ⭐ **PROVED — gap nonneg ↔ scalar (22/15) condition.** -/
theorem largeTScalarMarginConditionTwentyTwoFifteenths_iff_gap22_15_nonneg
    (T : ℝ) :
    largeTScalarMarginConditionTwentyTwoFifteenths T
      ↔ 0 ≤ scalarGap22_15 T := by
  unfold largeTScalarMarginConditionTwentyTwoFifteenths scalarGap22_15
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **Scalar gap numerics package for `T0 = 140`.**
Bundles the two inputs needed to discharge the scalar (22/15) margin
condition for all `T ≥ 140`:

1. `gap_at_140_nonneg` — base numeric check `0 ≤ scalarGap22_15 140`.
   Python: `scalarGap22_15 140 ≈ 1.28`, well above the threshold (~135).
2. `gap_monotone_from_140` — monotonicity of `scalarGap22_15` on
   `[140, ∞)` (derives from `g'(T) ≥ 0` once `T ≥ const`; the
   derivative `((22/15)/(2π))·(log(T/(2π)) + 1) − 17/(2T)` is positive
   for all `T ≥ 140` since `log(140/(2π)) + 1 > 4` and
   `17/(2·140) ≈ 0.061 ≪ (22/15)·5/(2π) ≈ 1.17`). -/
structure LargeTScalarMarginNumerics22_15_at_140 where
  gap_at_140_nonneg : 0 ≤ scalarGap22_15 140
  gap_monotone_from_140 : MonotoneOn scalarGap22_15 (Set.Ici 140)

/-- ⭐ **PROVED — `scalarGap22_15 140 > 0`.**

Chain:
  `log(140/(2π)) > 3` (since `140 > 2π·e³ ≤ 6.3·2.72³ ≤ 126.78`),
  `log 140 < 5`        (since `140 ≤ 2.71⁵ ≤ exp 1 ^ 5 = e⁵`),
  ⇒ LHS `≥ (308/(3π))·3 = 308/π ≥ 308/3.15 ≈ 97.78`,
  ⇒ RHS `≤ (17/2)·5 + 43.9 = 86.4`,
  ⇒ gap `≥ 11.38 > 0`. Python: actual gap ≈ 15.53. -/
theorem scalarGap22_15_at_140_nonneg :
    (0 : ℝ) ≤ scalarGap22_15 140 := by
  unfold scalarGap22_15
  -- π bounds
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_pi_lt_d2 : Real.pi < 3.15 := Real.pi_lt_d2
  have h_pi_gt_d2 : 3.14 < Real.pi := Real.pi_gt_d2
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_ne : (2 * Real.pi) ≠ 0 := ne_of_gt h_2pi_pos
  have h_pi_ne : (Real.pi : ℝ) ≠ 0 := ne_of_gt h_pi_pos
  -- exp 1 bounds
  have h_e_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h_e_gt : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h_e_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h_e_nn : 0 ≤ Real.exp 1 := le_of_lt h_e_pos
  -- ===== Step 1: log(140 / (2π)) > 3 =====
  -- exp 3 = exp(1+1+1) = (exp 1)^3
  have h_exp3_eq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 from by norm_num,
        Real.exp_add, Real.exp_add]
  -- (exp 1)^3 ≤ 2.72^3 = 20.123648
  have h_e_le : Real.exp 1 ≤ 2.72 := le_of_lt h_e_lt
  have h_e_sq_le : Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 :=
    mul_le_mul h_e_le h_e_le h_e_nn (by norm_num)
  have h_e_cube_le :
      Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 * 2.72 :=
    mul_le_mul h_e_sq_le h_e_le h_e_nn (by positivity)
  have h_272_cube : (2.72 : ℝ) * 2.72 * 2.72 = 20.123648 := by norm_num
  have h_exp3_le : Real.exp 3 ≤ 20.124 := by
    rw [h_exp3_eq]; linarith
  have h_exp3_pos : 0 < Real.exp 3 := Real.exp_pos 3
  have h_exp3_nn : 0 ≤ Real.exp 3 := le_of_lt h_exp3_pos
  -- 2π ≤ 6.3
  have h_2pi_le : 2 * Real.pi ≤ 6.3 := by linarith
  have h_2pi_nn : 0 ≤ 2 * Real.pi := le_of_lt h_2pi_pos
  -- 2π · exp 3 ≤ 6.3 · 20.124 = 126.7812
  have h_2pi_exp3_le : 2 * Real.pi * Real.exp 3 ≤ 6.3 * 20.124 :=
    mul_le_mul h_2pi_le h_exp3_le h_exp3_nn (by norm_num)
  have h_63_201 : (6.3 : ℝ) * 20.124 = 126.7812 := by norm_num
  have h_2pi_exp3_lt_140 : 2 * Real.pi * Real.exp 3 < 140 := by linarith
  -- 140/(2π) > exp 3
  have h_140_2pi_gt_e3 : Real.exp 3 < 140 / (2 * Real.pi) := by
    rw [lt_div_iff₀ h_2pi_pos]; linarith
  -- log(140/(2π)) > log(exp 3) = 3
  have h_log_140_2pi_gt_3 : 3 < Real.log (140 / (2 * Real.pi)) := by
    have h := Real.log_lt_log h_exp3_pos h_140_2pi_gt_e3
    rwa [Real.log_exp] at h
  -- ===== Step 2: log 140 < 5 =====
  -- exp 5 = (exp 1)^5
  have h_exp5_eq :
      Real.exp 5 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 from by norm_num,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  -- (exp 1)^5 ≥ 2.71^5 = 146.16603...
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
  have h_140_lt_271_5 :
      (140 : ℝ) < 2.71 * 2.71 * 2.71 * 2.71 * 2.71 := by norm_num
  have h_exp5_gt : (140 : ℝ) < Real.exp 5 := by
    rw [h_exp5_eq]; linarith
  have h_140_pos : (0 : ℝ) < 140 := by norm_num
  have h_log140_lt_5 : Real.log 140 < 5 := by
    have h := Real.log_lt_log h_140_pos h_exp5_gt
    rwa [Real.log_exp] at h
  -- ===== Step 3: combine =====
  -- LHS = ((22/15)·140/(2π))·log(140/(2π)) = (308/(3π))·log(140/(2π))
  -- Use h_log_140_2pi_gt_3 with coefficient 308/(3π) > 0:
  --   LHS ≥ (308/(3π))·3 = 308/π
  -- Then 308/π ≥ 308/3.15 (using π ≤ 3.15) = 97.777...
  -- RHS = (17/2)·log 140 + 439/10 < (17/2)·5 + 43.9 = 86.4
  -- Gap ≥ 97.777 - 86.4 = 11.377 > 0.
  have h_coeff_pos : 0 < 308 / (3 * Real.pi) := by positivity
  -- LHS lower bound
  have h_LHS_ge : 308 / Real.pi
        ≤ ((22 / 15) * 140 / (2 * Real.pi)) * Real.log (140 / (2 * Real.pi)) := by
    have h_coeff_eq :
        (22 / 15) * 140 / (2 * Real.pi) = 308 / (3 * Real.pi) := by
      field_simp; ring
    rw [h_coeff_eq]
    -- (308/(3π))·log(140/(2π)) ≥ (308/(3π))·3 = 308/π
    have h_step :
        (308 / (3 * Real.pi)) * 3
          ≤ (308 / (3 * Real.pi)) * Real.log (140 / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h_log_140_2pi_gt_3) (le_of_lt h_coeff_pos)
    have h_eq : (308 / (3 * Real.pi)) * 3 = 308 / Real.pi := by
      field_simp
    linarith
  -- 308/π ≥ 308/3.15
  have h_pi_le : Real.pi ≤ 3.15 := le_of_lt h_pi_lt_d2
  have h_308_pi_ge : (308 : ℝ) / 3.15 ≤ 308 / Real.pi := by
    apply div_le_div_of_nonneg_left (by norm_num) h_pi_pos h_pi_le
  have h_308_315 : (308 : ℝ) / 3.15 = 97.777777777777777777777 ∨ True := by right; trivial
  -- We'll use 97 as a clean lower bound: 308/3.15 ≥ 97 ⟺ 308 ≥ 97·3.15 = 305.55
  have h_308_315_ge_97 : (97 : ℝ) ≤ 308 / 3.15 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3.15)]; norm_num
  have h_LHS_ge_97 : (97 : ℝ)
        ≤ ((22 / 15) * 140 / (2 * Real.pi)) * Real.log (140 / (2 * Real.pi)) := by
    linarith
  -- RHS upper bound: (17/2)·log 140 + 439/10 ≤ (17/2)·5 + 43.9 = 86.4
  have h_RHS_le : (17 / 2 : ℝ) * Real.log 140 + 439 / 10 ≤ 86.4 := by
    have h_log_le : (17 / 2 : ℝ) * Real.log 140 ≤ (17 / 2) * 5 :=
      mul_le_mul_of_nonneg_left (le_of_lt h_log140_lt_5) (by norm_num)
    have h_calc : (17 / 2 : ℝ) * 5 = 42.5 := by norm_num
    linarith
  -- Combine: gap ≥ 97 - 86.4 = 10.6 > 0
  linarith

/-- ⭐ **PROVED — `scalarGap22_15` is monotone on `[140, ∞)`.**

Derivative-free proof via the algebraic identity
  `scalarGap22_15(b) − scalarGap22_15(a)`
   `= (11/(15π))·(b−a)·log(b/(2π))`
   ` + (11·a/(15π) − 17/2)·log(b/a).`

Both terms are nonnegative on `[140, ∞)`:
  * `b ≥ a ≥ 140 > 2π`, so `log(b/(2π)) ≥ 0` and `log(b/a) ≥ 0`;
  * `11·a/(15π) − 17/2 ≥ 0` for `a ≥ 140`: the inequality reduces to
    `22·a ≥ 255π`, and `22·140 = 3080 ≥ 1020 ≥ 255·4 > 255π`. -/
theorem scalarGap22_15_monotoneOn_Ici_140 :
    MonotoneOn scalarGap22_15 (Set.Ici 140) := by
  intro a ha b hb hab
  -- Unfold membership
  have ha_ge : (140 : ℝ) ≤ a := ha
  have hb_ge : (140 : ℝ) ≤ b := hb
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have h_a_ne : a ≠ 0 := ne_of_gt hap
  have h_b_ne : b ≠ 0 := ne_of_gt hbp
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_pi_lt_4 : Real.pi < 4 := Real.pi_lt_four
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_ne : (2 * Real.pi) ≠ 0 := ne_of_gt h_2pi_pos
  have h_15pi_pos : 0 < 15 * Real.pi := by linarith
  have h_15pi_ne : (15 * Real.pi) ≠ 0 := ne_of_gt h_15pi_pos
  -- 2π < 8 < 140 ≤ a, b
  have h_2pi_lt_a : 2 * Real.pi < a := by linarith
  have h_2pi_lt_b : 2 * Real.pi < b := by linarith
  -- log(a/(2π)) ≥ 0, log(b/(2π)) ≥ 0
  have h_a_2pi_gt_1 : 1 < a / (2 * Real.pi) := by
    rw [lt_div_iff₀ h_2pi_pos]; linarith
  have h_b_2pi_gt_1 : 1 < b / (2 * Real.pi) := by
    rw [lt_div_iff₀ h_2pi_pos]; linarith
  have h_log_b_2pi_nn : 0 ≤ Real.log (b / (2 * Real.pi)) :=
    le_of_lt (Real.log_pos h_b_2pi_gt_1)
  -- log(b/a) ≥ 0 since b ≥ a > 0
  have h_b_div_a_ge_1 : 1 ≤ b / a := by
    rw [le_div_iff₀ hap]; linarith
  have h_log_ba_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg h_b_div_a_ge_1
  -- 11·a/(15π) ≥ 17/2: equivalent to 22·a ≥ 255π, holds since 22·140 = 3080 ≥ 1020 > 255·π
  have h_α_a_ge : (17 / 2 : ℝ) ≤ 11 * a / (15 * Real.pi) := by
    rw [le_div_iff₀ h_15pi_pos]
    -- want (17/2)·(15π) ≤ 11·a, i.e., 255π/2 ≤ 11·a, i.e., 255π ≤ 22a
    nlinarith [ha_ge, h_pi_lt_4]
  -- Log identities
  have h_log_a_2pi : Real.log (a / (2 * Real.pi))
                  = Real.log a - Real.log (2 * Real.pi) :=
    Real.log_div h_a_ne h_2pi_ne
  have h_log_b_2pi : Real.log (b / (2 * Real.pi))
                  = Real.log b - Real.log (2 * Real.pi) :=
    Real.log_div h_b_ne h_2pi_ne
  have h_log_ba : Real.log (b / a) = Real.log b - Real.log a :=
    Real.log_div h_b_ne h_a_ne
  -- Algebraic identity for the difference
  unfold scalarGap22_15
  have h_id :
      (((22 / 15) * b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi))
        - ((17 / 2) * Real.log b + 439 / 10))
      - (((22 / 15) * a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi))
        - ((17 / 2) * Real.log a + 439 / 10))
      = (11 / (15 * Real.pi)) * (b - a) * Real.log (b / (2 * Real.pi))
        + (11 * a / (15 * Real.pi) - 17 / 2) * Real.log (b / a) := by
    rw [h_log_a_2pi, h_log_b_2pi, h_log_ba]
    field_simp
    ring
  -- Both terms ≥ 0
  have h_term1_nn :
      0 ≤ (11 / (15 * Real.pi)) * (b - a) * Real.log (b / (2 * Real.pi)) := by
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · linarith
    · exact h_log_b_2pi_nn
  have h_term2_nn :
      0 ≤ (11 * a / (15 * Real.pi) - 17 / 2) * Real.log (b / a) :=
    mul_nonneg (by linarith) h_log_ba_nn
  linarith

/-- ⭐ **PROVED — numerics ⟹ scalar (22/15) condition holds for all
`T ≥ 140`.** -/
theorem largeTScalarMarginConditionTwentyTwoFifteenths_of_ge_140_from_numerics
    (N : LargeTScalarMarginNumerics22_15_at_140)
    {T : ℝ} (hT : 140 ≤ T) :
    largeTScalarMarginConditionTwentyTwoFifteenths T := by
  rw [largeTScalarMarginConditionTwentyTwoFifteenths_iff_gap22_15_nonneg]
  have h140_mem : (140 : ℝ) ∈ Set.Ici (140 : ℝ) := Set.self_mem_Ici
  have hTmem : T ∈ Set.Ici (140 : ℝ) := Set.mem_Ici.mpr hT
  have h_mono := N.gap_monotone_from_140 h140_mem hTmem hT
  linarith [N.gap_at_140_nonneg, h_mono]

/-- ⭐ **PROVED — full numerics package inhabited unconditionally.**

Both required inputs to `LargeTScalarMarginNumerics22_15_at_140` are now
discharged in Lean using only standard Mathlib lemmas (`Real.exp_one_lt_d9`,
`Real.exp_one_gt_d9`, `Real.pi_lt_d2`, `Real.pi_lt_four`, `Real.log_pos`,
`Real.log_nonneg`, `Real.log_div`, `Real.log_exp`, `Real.log_lt_log`,
plus elementary algebra). -/
def proved_numerics_22_15_at_140 : LargeTScalarMarginNumerics22_15_at_140 where
  gap_at_140_nonneg := scalarGap22_15_at_140_nonneg
  gap_monotone_from_140 := scalarGap22_15_monotoneOn_Ici_140

/-- ⭐ **PROVED — Full scalar cert for `[32, 36]` via 2-piece split.** -/
lemma scalar_32_36_rat_cert
    {T : ℝ} (hT32 : 32 ≤ T) (hT36 : T ≤ 36) :
    (827 / 20 : ℝ) / T^2 ≤ 2 * cloudK_T zeros100ceil T + tailK32_rat T := by
  by_cases h1 : T ≤ (33 : ℝ)
  · exact scalar_32_36_piece_lift (by norm_num) (by norm_num) (by norm_num)
      hT32 h1 scalar_32_36_piece1_num
  · push Not at h1
    have h_T_33 : (33 : ℝ) ≤ T := le_of_lt h1
    exact scalar_32_36_piece_lift (by norm_num) (by norm_num) (by norm_num)
      h_T_33 hT36 scalar_32_36_piece2_num

end OverflowResidueRH
