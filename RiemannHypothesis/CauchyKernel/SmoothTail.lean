/-
Copyright (c) 2025 ...
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.ZeroCounting.SmoothMainTerm

namespace OverflowResidueRH

open Filter Topology

/-- **Positive smooth kernel** — the absolute-value form of the paired
Cauchy kernel's imaginary part. Manifestly nonneg for `y > 0`. -/
noncomputable def positiveSmoothKernel (x y u : ℝ) : ℝ :=
  y * (1 / ((x - u)^2 + y^2) + 1 / ((x + u)^2 + y^2))

/-- **Normalized `smoothTailRationalLowerBoundAbs`** — divide out the
leading `y` factor:
`ρ(T) · ((T − |x|)/((T − |x|)² + y²) + (T + |x|)/((T + |x|)² + y²))`. -/
noncomputable def smoothTailRationalLowerBoundAbsNorm (x y T : ℝ) : ℝ :=
  zeroDensityRho T *
    ((T - |x|) / ((T - |x|) ^ 2 + y ^ 2)
      + (T + |x|) / ((T + |x|) ^ 2 + y ^ 2))

/-- **Helper def**: `tailK_10_12 T` = the slab-local tail-LB coefficient. -/
noncomputable def tailK_10_12 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((9 / 25 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: `tailK10_const := 33 / 4750`.
Equals `(22/15)·(9/25)·(3/19)·(1/12)`. -/
noncomputable def tailK10_const : ℝ := 33 / 4750

/-- **Helper 7 def**: `tailK_12_13 T` = the slab-local tail-LB coefficient. -/
noncomputable def tailK_12_13 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) *
    (((2 / 5 : ℝ) + (T - 12) / 10) / (2 * Real.pi)) / T

/-- **Helper 8b def**: a safe rational lower bound for `tailK_12_13`. -/
noncomputable def tailK12_const : ℝ := 7 / 1000

/-- **Helper def**: `tailK_13_14 T`. -/
noncomputable def tailK_13_14 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((1 / 2 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: `tailK13_const := 1/120`. -/
noncomputable def tailK13_const : ℝ := 1 / 120

/-- **Helper def**: `tailK_14_19 T`. -/
noncomputable def tailK_14_19 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((3 / 4 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: `tailK14_const := 7/760`. -/
noncomputable def tailK14_const : ℝ := 7 / 760

/-- **Helper def**: `tailK_32_36 T = (22/15)·((8/5)/(2π))/T`. -/
noncomputable def tailK_32_36 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((8 / 5 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: rational tail using `1/(2π) ≥ 7/44`.
Equals `(22/15)·(8/5)·(7/44)/T = 28/(75·T)`. -/
noncomputable def tailK32_rat (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * (8 / 5 : ℝ) * (7 / 44) / T

/-- **Helper def**: `tailK_36_48 T = (22/15)·((5/3)/(2π))/T`. -/
noncomputable def tailK_36_48 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((5 / 3 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: `tailK_80_140 T`. -/
noncomputable def tailK_80_140 (T : ℝ) : ℝ :=
  (22 / 15 : ℝ) * ((2 : ℝ) / (2 * Real.pi)) / T

/-- **Helper def**: `tailK80_const := 1/300`. -/
noncomputable def tailK80_const : ℝ := 1 / 300

/-- **Smooth uniform LB constant**: `(259/3586)·(5/29) ≈ 0.01246`. -/
noncomputable def smoothLBConst : ℝ := (259 / 3586) * (5 / 29)

/-- ⭐ **PROVED — Crude smooth-tail kernel bound.**
On the admissible region, each kernel term `y·U/(U²+y²) ≤ y/U`, and
`T-|x|, T+|x| ≥ T/2` gives `y/U ≤ 2y/T`. So the sum is `≤ 4y/T`,
which we round up to `5y/T` for safety margin (any bound suffices). -/
lemma smoothTail_kernel_le_five_y_div_T
    {x y T : ℝ}
    (hy : 0 < y)
    (hreg : 2 * (1 + |x| + y) ≤ T) :
    (y * (T - |x|) / ((T - |x|)^2 + y^2)
      + y * (T + |x|) / ((T + |x|)^2 + y^2))
      ≤ 5 * y / T := by
  have h_absx_nn : 0 ≤ |x| := abs_nonneg _
  have hy_nn : 0 ≤ y := le_of_lt hy
  have hT_ge : T ≥ 2 := by linarith
  have hT_pos : 0 < T := by linarith
  have hTpos2 : 0 < T / 2 := by linarith
  -- |x| ≤ T/2 - 1, y ≤ T/2 - 1, so T - |x| ≥ T/2 + 1 > T/2
  have h_T_minus_x_lo : T / 2 ≤ T - |x| := by linarith
  have h_T_plus_x_lo : T ≤ T + |x| := by linarith
  have h_T_minus_x_pos : 0 < T - |x| := by linarith
  have h_T_plus_x_pos : 0 < T + |x| := by linarith
  -- First term: y·(T-|x|)/((T-|x|)²+y²) ≤ y/(T-|x|)
  have h_term1_bound : y * (T - |x|) / ((T - |x|)^2 + y^2) ≤ y / (T - |x|) := by
    rw [div_le_div_iff₀ (by positivity : 0 < (T - |x|)^2 + y^2) h_T_minus_x_pos]
    nlinarith [sq_nonneg (T - |x|), sq_nonneg y]
  have h_term2_bound : y * (T + |x|) / ((T + |x|)^2 + y^2) ≤ y / (T + |x|) := by
    rw [div_le_div_iff₀ (by positivity : 0 < (T + |x|)^2 + y^2) h_T_plus_x_pos]
    nlinarith [sq_nonneg (T + |x|), sq_nonneg y]
  -- y/(T-|x|) ≤ y/(T/2) = 2y/T
  have h_term1_le_2yT : y / (T - |x|) ≤ 2 * y / T := by
    rw [div_le_div_iff₀ h_T_minus_x_pos hT_pos]
    nlinarith [h_T_minus_x_lo, hy_nn]
  have h_term2_le_yT : y / (T + |x|) ≤ y / T :=
    div_le_div_of_nonneg_left hy_nn hT_pos h_T_plus_x_lo
  -- Combine: total ≤ 2y/T + y/T = 3y/T ≤ 5y/T
  have h_total : y / (T - |x|) + y / (T + |x|) ≤ 3 * y / T := by
    have : 2 * y / T + y / T = 3 * y / T := by ring
    linarith [h_term1_le_2yT, h_term2_le_yT]
  have h3le5 : 3 * y / T ≤ 5 * y / T := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hT_pos)
    nlinarith
  linarith [h_term1_bound, h_term2_bound, h_total, h3le5]

/-- ⭐ **PROVED — `smoothTailRationalLowerBoundAbs` is even in `x`** (via `|−x| = |x|`). -/
theorem smoothTailRationalLowerBoundAbs_neg_x (x y T : ℝ) :
    smoothTailRationalLowerBoundAbs (-x) y T
      = smoothTailRationalLowerBoundAbs x y T := by
  unfold smoothTailRationalLowerBoundAbs
  rw [abs_neg]

/-- ⭐ **PROVED — tighter rational tail lower bound, constant 22/15.**

On the canonical adaptive `A = 2` region with `T ≥ 2π`:
  `smoothTailRationalLowerBoundAbs x y T ≥ (22/15) · ρ(T) · y / T`.

Drops the scalar threshold from ~236 to ~135. -/
theorem smoothTailRationalLowerBoundAbs_ge_22_15
    {x y T : ℝ}
    (hT : 2 * Real.pi ≤ T)
    (hy : 0 < y)
    (hadapt : 2 * (1 + |x| + y) ≤ T) :
    (22 / 15) * zeroDensityRho T * y / T
      ≤ smoothTailRationalLowerBoundAbs x y T := by
  unfold smoothTailRationalLowerBoundAbs
  have hρ_nn : 0 ≤ zeroDensityRho T := zeroDensityRho_nonneg_of_ge_two_pi hT
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have hT_nn : 0 ≤ T := le_of_lt hT_pos
  have hy_nn : 0 ≤ y := le_of_lt hy
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  -- Adaptive ⇒ |x| ≤ T/2 − 1, y ≤ T/2 − 1 − |x|, hence 2y ≤ T − 2|x|
  have hx_le : |x| ≤ T / 2 - 1 := by linarith
  have hy_le_x : y ≤ T / 2 - 1 - |x| := by linarith
  have h_2y_le : 2 * y ≤ T - 2 * |x| := by linarith
  have h_Tm2x_pos : 0 < T - 2 * |x| := by linarith
  have h_Tm2x_nn : 0 ≤ T - 2 * |x| := le_of_lt h_Tm2x_pos
  -- Standard positivity
  have h_tmx_pos : 0 < T - |x| := by linarith
  have h_tmx_nn : 0 ≤ T - |x| := le_of_lt h_tmx_pos
  have h_tpx_pos : 0 < T + |x| := by linarith
  have h_tpx_nn : 0 ≤ T + |x| := le_of_lt h_tpx_pos
  -- 7T ≥ 8|x| (from |x| ≤ T/2, so 8|x| ≤ 4T ≤ 7T)
  have h_7T_ge_8x : 8 * |x| ≤ 7 * T := by linarith
  have h_T_p_4x_nn : 0 ≤ T + 4 * |x| := by linarith
  have h_denom1_pos : 0 < (T - |x|)^2 + y^2 := by positivity
  have h_denom2_pos : 0 < (T + |x|)^2 + y^2 := by positivity
  -- (2y)² ≤ (T − 2|x|)² from 2y ≤ T − 2|x|, both nonneg
  have h_2y_nn : 0 ≤ 2 * y := by linarith
  have h_4y_sq_le : 4 * y^2 ≤ (T - 2 * |x|)^2 := by
    have h := pow_le_pow_left₀ h_2y_nn h_2y_le 2
    have h_2y_eq : (2 * y)^2 = 4 * y^2 := by ring
    linarith [h, h_2y_eq]
  -- ----- Lemma 1: Y₁ ≥ 4y/(5T) -----
  -- (T−|x|)(T+4|x|) − (T−2|x|)² = |x|·(7T − 8|x|) ≥ 0
  have h_alg1 :
      (T - |x|) * (T + 4 * |x|) - (T - 2 * |x|)^2
        = |x| * (7 * T - 8 * |x|) := by ring
  have h_alg1_diff_nn :
      0 ≤ |x| * (7 * T - 8 * |x|) :=
    mul_nonneg hx_nn (by linarith)
  have h_step1a : (T - 2 * |x|)^2 ≤ (T - |x|) * (T + 4 * |x|) := by
    linarith [h_alg1, h_alg1_diff_nn]
  have h_step1b : 4 * y^2 ≤ (T - |x|) * (T + 4 * |x|) := by
    linarith [h_4y_sq_le, h_step1a]
  -- 5T(T − |x|) − 4((T−|x|)² + y²) = (T−|x|)(T+4|x|) − 4y²
  have h_alg1_full :
      5 * T * (T - |x|) - 4 * ((T - |x|)^2 + y^2)
        = (T - |x|) * (T + 4 * |x|) - 4 * y^2 := by ring
  have h_alg1_full_nn :
      0 ≤ 5 * T * (T - |x|) - 4 * ((T - |x|)^2 + y^2) := by
    linarith [h_alg1_full, h_step1b]
  have h_5T_pos : 0 < 5 * T := by linarith
  have h_Y1_ge :
      4 * y / (5 * T) ≤ y * (T - |x|) / ((T - |x|)^2 + y^2) := by
    rw [div_le_div_iff₀ h_5T_pos h_denom1_pos]
    have h_calc :
        y * (T - |x|) * (5 * T) - 4 * y * ((T - |x|)^2 + y^2)
          = y * (5 * T * (T - |x|) - 4 * ((T - |x|)^2 + y^2)) := by ring
    have h_nn :
        0 ≤ y * (5 * T * (T - |x|) - 4 * ((T - |x|)^2 + y^2)) :=
      mul_nonneg hy_nn h_alg1_full_nn
    linarith
  -- ----- Lemma 2: Y₂ ≥ 2y/(3T) -----
  -- 2(T+|x|)(T−2|x|) − (T−2|x|)² = (T−2|x|)·(T + 4|x|) ≥ 0
  have h_alg2 :
      2 * ((T + |x|) * (T - 2 * |x|)) - (T - 2 * |x|)^2
        = (T - 2 * |x|) * (T + 4 * |x|) := by ring
  have h_alg2_diff_nn :
      0 ≤ (T - 2 * |x|) * (T + 4 * |x|) :=
    mul_nonneg h_Tm2x_nn h_T_p_4x_nn
  have h_step2a :
      (T - 2 * |x|)^2 ≤ 2 * ((T + |x|) * (T - 2 * |x|)) := by
    linarith [h_alg2, h_alg2_diff_nn]
  have h_step2b : 2 * y^2 ≤ (T + |x|) * (T - 2 * |x|) := by
    linarith [h_4y_sq_le, h_step2a]
  -- 3T(T+|x|) − 2((T+|x|)² + y²) = (T+|x|)(T−2|x|) − 2y²
  have h_alg2_full :
      3 * T * (T + |x|) - 2 * ((T + |x|)^2 + y^2)
        = (T + |x|) * (T - 2 * |x|) - 2 * y^2 := by ring
  have h_alg2_full_nn :
      0 ≤ 3 * T * (T + |x|) - 2 * ((T + |x|)^2 + y^2) := by
    linarith [h_alg2_full, h_step2b]
  have h_3T_pos : 0 < 3 * T := by linarith
  have h_Y2_ge :
      2 * y / (3 * T) ≤ y * (T + |x|) / ((T + |x|)^2 + y^2) := by
    rw [div_le_div_iff₀ h_3T_pos h_denom2_pos]
    have h_calc :
        y * (T + |x|) * (3 * T) - 2 * y * ((T + |x|)^2 + y^2)
          = y * (3 * T * (T + |x|) - 2 * ((T + |x|)^2 + y^2)) := by ring
    have h_nn :
        0 ≤ y * (3 * T * (T + |x|) - 2 * ((T + |x|)^2 + y^2)) :=
      mul_nonneg hy_nn h_alg2_full_nn
    linarith
  -- Combine: 4y/(5T) + 2y/(3T) = (12y + 10y)/(15T) = 22y/(15T)
  have h_sum_eq :
      4 * y / (5 * T) + 2 * y / (3 * T) = 22 * y / (15 * T) := by
    field_simp; ring
  have h_sum_ge :
      22 * y / (15 * T)
        ≤ y * (T - |x|) / ((T - |x|)^2 + y^2)
            + y * (T + |x|) / ((T + |x|)^2 + y^2) := by
    have h := add_le_add h_Y1_ge h_Y2_ge
    rw [h_sum_eq] at h
    exact h
  -- Multiply by ρ(T) ≥ 0
  have h_mul :
      zeroDensityRho T * (22 * y / (15 * T))
        ≤ zeroDensityRho T *
            (y * (T - |x|) / ((T - |x|)^2 + y^2)
              + y * (T + |x|) / ((T + |x|)^2 + y^2)) :=
    mul_le_mul_of_nonneg_left h_sum_ge hρ_nn
  -- Reshuffle: (22/15) · ρ(T) · y / T = ρ(T) · (22y/(15T))
  have h_eq :
      (22 / 15) * zeroDensityRho T * y / T
        = zeroDensityRho T * (22 * y / (15 * T)) := by
    field_simp
  rw [h_eq]
  exact h_mul

/-- ⭐ **PROVED — `positiveSmoothKernel` is nonneg for `y > 0`.** -/
lemma positiveSmoothKernel_nonneg
    {x y u : ℝ} (hy : 0 < y) :
    0 ≤ positiveSmoothKernel x y u := by
  unfold positiveSmoothKernel
  have h1 : (0 : ℝ) < (x - u)^2 + y^2 := by positivity
  have h2 : (0 : ℝ) < (x + u)^2 + y^2 := by positivity
  have hy' : (0 : ℝ) ≤ y := le_of_lt hy
  positivity

/-- ⭐ **PROVED — paired positive kernel as sum of two one-sided pieces.**
Aligns with the one-sided lemma by taking `a := x` and `a := -x`. -/
lemma positiveSmoothKernel_eq_sum_one_sides
    (x y u : ℝ) :
    positiveSmoothKernel x y u
      = y / ((u - x) ^ 2 + y ^ 2)
        + y / ((u - (-x)) ^ 2 + y ^ 2) := by
  unfold positiveSmoothKernel
  have h1 : (x - u) ^ 2 = (u - x) ^ 2 := by ring
  have h2 : (x + u) ^ 2 = (u - (-x)) ^ 2 := by ring
  rw [h1, h2]
  ring

/-- ⭐ **PROVED — `positiveSmoothKernel` is continuous in `u` for `y ≠ 0`.**
Denominators `(x ± u)² + y² ≥ y² > 0` are nonvanishing. -/
lemma positiveSmoothKernel_continuous {x y : ℝ} (hy : y ≠ 0) :
    Continuous (fun u : ℝ => positiveSmoothKernel x y u) := by
  have hy2 : (0 : ℝ) < y ^ 2 := by positivity
  unfold positiveSmoothKernel
  refine continuous_const.mul ?_
  refine Continuous.add ?_ ?_
  · refine continuous_const.div ?_ ?_
    · exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
    · intro u
      have h : (0 : ℝ) ≤ (x - u) ^ 2 := sq_nonneg _
      linarith
  · refine continuous_const.div ?_ ?_
    · exact ((continuous_const.add continuous_id).pow 2).add continuous_const
    · intro u
      have h : (0 : ℝ) ≤ (x + u) ^ 2 := sq_nonneg _
      linarith

/-- ⭐ **PROVED — `smoothTailRationalLowerBoundAbs` y-factorization.** -/
lemma smoothTailRationalLowerBoundAbs_eq_y_mul_norm (x y T : ℝ) :
    smoothTailRationalLowerBoundAbs x y T
      = y * smoothTailRationalLowerBoundAbsNorm x y T := by
  unfold smoothTailRationalLowerBoundAbs smoothTailRationalLowerBoundAbsNorm
  ring

/-- 🌟 **PROVED — kernel factor uniform LB `5/29`** on the box. -/
theorem smoothKernelNormFactor_ge_five_div_twentyNine
    {x y : ℝ} (hy : 0 < y) (hbox : x ^ 2 + y ^ 2 ≤ 16) :
    (5 / 29 : ℝ)
      ≤ (10 - |x|) / ((10 - |x|) ^ 2 + y ^ 2)
        + (10 + |x|) / ((10 + |x|) ^ 2 + y ^ 2) := by
  set a := |x| with ha_def
  have ha_nn : (0 : ℝ) ≤ a := abs_nonneg x
  have ha_sq : a ^ 2 = x ^ 2 := sq_abs x
  have ha_box : a ^ 2 + y ^ 2 ≤ 16 := by rw [ha_sq]; exact hbox
  have ha_sq_le_16 : a ^ 2 ≤ 16 := by
    have := sq_nonneg y; linarith
  have ha_le_4 : a ≤ 4 := by
    nlinarith [sq_nonneg (a - 4), ha_sq_le_16, ha_nn]
  have h_10_sub_a_pos : (0 : ℝ) < 10 - a := by linarith
  have h_10_add_a_pos : (0 : ℝ) < 10 + a := by linarith
  have h_A_pos : (0 : ℝ) < (10 - a) ^ 2 + y ^ 2 := by positivity
  have h_B_pos : (0 : ℝ) < (10 + a) ^ 2 + y ^ 2 := by positivity
  have h_D_pos : (0 : ℝ) <
      ((10 - a) ^ 2 + y ^ 2) * ((10 + a) ^ 2 + y ^ 2) :=
    mul_pos h_A_pos h_B_pos
  have h_N_pos : (0 : ℝ) < 100 - a ^ 2 + y ^ 2 := by
    have := sq_nonneg y; linarith
  have h_identity :
      (10 - a) / ((10 - a) ^ 2 + y ^ 2)
        + (10 + a) / ((10 + a) ^ 2 + y ^ 2)
        = 20 * (100 - a ^ 2 + y ^ 2)
          / (((10 - a) ^ 2 + y ^ 2) * ((10 + a) ^ 2 + y ^ 2)) := by
    field_simp
    ring
  rw [h_identity]
  have h_den_le :
      ((10 - a) ^ 2 + y ^ 2) * ((10 + a) ^ 2 + y ^ 2)
        ≤ 116 * (100 - a ^ 2 + y ^ 2) :=
    kernel_factor_den_le_aux ha_nn ha_box
  rw [le_div_iff₀ h_D_pos]
  nlinarith [h_den_le, h_N_pos]

/-- ⭐ **PROVED — Crude smooth-tail upper bound on the adaptive region.**
`smoothTail ≤ ρ(T)·5y/T ≤ T·5y/T = 5y ≤ 100·y`. -/
lemma smoothTailRationalLowerBoundAbs_le_100y
    {x y T : ℝ}
    (hT2pi : 2 * Real.pi ≤ T)
    (hy : 0 < y)
    (hreg : 2 * (1 + |x| + y) ≤ T) :
    smoothTailRationalLowerBoundAbs x y T ≤ 100 * y := by
  unfold smoothTailRationalLowerBoundAbs
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have hT_pos : 0 < T := by linarith
  have hy_nn : 0 ≤ y := le_of_lt hy
  have h_rho_le : zeroDensityRho T ≤ T := zeroDensityRho_le_T hT2pi
  have h_rho_nn : 0 ≤ zeroDensityRho T := by
    unfold zeroDensityRho
    have h_2pi_pos : 0 < 2 * Real.pi := by linarith
    have hT_2pi_ge_one : (1 : ℝ) ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ h_2pi_pos]; linarith
    have h_log_nn : 0 ≤ Real.log (T / (2 * Real.pi)) := Real.log_nonneg hT_2pi_ge_one
    positivity
  have h_kernel : (y * (T - |x|) / ((T - |x|)^2 + y^2)
                    + y * (T + |x|) / ((T + |x|)^2 + y^2))
                    ≤ 5 * y / T :=
    smoothTail_kernel_le_five_y_div_T hy hreg
  have h_kernel_nn :
      0 ≤ y * (T - |x|) / ((T - |x|)^2 + y^2)
            + y * (T + |x|) / ((T + |x|)^2 + y^2) := by
    have h_absx_nn : 0 ≤ |x| := abs_nonneg _
    have hT_ge : T ≥ 2 := by linarith
    have h_T_minus_x_pos : 0 < T - |x| := by linarith
    have h_T_plus_x_pos : 0 < T + |x| := by linarith
    have h1 : 0 ≤ y * (T - |x|) / ((T - |x|)^2 + y^2) := by
      apply div_nonneg
      · exact mul_nonneg hy_nn (le_of_lt h_T_minus_x_pos)
      · positivity
    have h2 : 0 ≤ y * (T + |x|) / ((T + |x|)^2 + y^2) := by
      apply div_nonneg
      · exact mul_nonneg hy_nn (le_of_lt h_T_plus_x_pos)
      · positivity
    linarith
  have h_combine :
      zeroDensityRho T * (y * (T - |x|) / ((T - |x|)^2 + y^2)
        + y * (T + |x|) / ((T + |x|)^2 + y^2))
        ≤ T * (5 * y / T) := by
    apply mul_le_mul h_rho_le h_kernel h_kernel_nn (by linarith)
  have h_T5y : T * (5 * y / T) = 5 * y := by
    field_simp
  have h_5y_le : 5 * y ≤ 100 * y := by linarith
  linarith

/-- ⭐ **PROVED — `tailK32_rat` is anti-monotone in `T`.** -/
lemma tailK32_rat_antitone_T {T₁ T₂ : ℝ}
    (hT₁_pos : 0 < T₁) (h_T_le : T₁ ≤ T₂) :
    tailK32_rat T₂ ≤ tailK32_rat T₁ := by
  unfold tailK32_rat
  have hT₂_pos : 0 < T₂ := by linarith
  have hinv : 1 / T₂ ≤ 1 / T₁ := one_div_le_one_div_of_le hT₁_pos h_T_le
  have h_pos_factor : (0 : ℝ) ≤ (22 / 15) * (8 / 5) * (7 / 44) := by norm_num
  have h_form₁ : (22 / 15 : ℝ) * (8/5) * (7/44) / T₁
                  = (22 / 15) * (8/5) * (7/44) * (1/T₁) := by ring
  have h_form₂ : (22 / 15 : ℝ) * (8/5) * (7/44) / T₂
                  = (22 / 15) * (8/5) * (7/44) * (1/T₂) := by ring
  rw [h_form₁, h_form₂]
  exact mul_le_mul_of_nonneg_left hinv h_pos_factor

/-- ⭐ **PROVED — `tailK32_rat T ≤ tailK_32_36 T` on `[32, 36]`.** -/
lemma tailK32_rat_le_tailK_32_36
    {T : ℝ} (hT32 : 32 ≤ T) (_hT36 : T ≤ 36) :
    tailK32_rat T ≤ tailK_32_36 T := by
  unfold tailK32_rat tailK_32_36
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have hT_pos : 0 < T := by linarith
  have h_pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_factor_nn : (0 : ℝ) ≤ (22 / 15 : ℝ) * (8 / 5) := by norm_num
  have h_step1 :
      (22 / 15 : ℝ) * (8 / 5) * (7 / 44)
        ≤ (22 / 15 : ℝ) * (8 / 5) * (1 / (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left h_pi_inv h_factor_nn
  have h_form_eq :
      (22 / 15 : ℝ) * ((8 / 5 : ℝ) / (2 * Real.pi)) / T
        = (22 / 15 : ℝ) * (8 / 5) * (1 / (2 * Real.pi)) / T := by ring
  rw [h_form_eq]
  apply div_le_div_of_nonneg_right h_step1 (le_of_lt hT_pos)

/-- ⭐ **PROVED — `tailK_10_12 T ≥ 33/4750`** on `[10, 12]`.
Chain: `tailK = (22/15)·(9/25)·(1/(2π))·(1/T)` with `1/(2π) ≥ 3/19`
and `1/T ≥ 1/12`. -/
lemma tailK_10_12_ge_const
    {T : ℝ} (hT10 : 10 ≤ T) (hT12 : T ≤ 12) :
    tailK10_const ≤ tailK_10_12 T := by
  unfold tailK10_const tailK_10_12
  have hT_pos : 0 < T := by linarith
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_inv : (3 / 19 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_three_nineteenths
  have h_inv_T : (1 / 12 : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT12
  have h_form_eq : (22 / 15 : ℝ) *
      ((9 / 25 : ℝ) / (2 * Real.pi)) / T
      = (22 / 15) * (9 / 25) * (1 / (2 * Real.pi)) * (1/T) := by ring
  rw [h_form_eq]
  have h_22_15_9_25_nn : (0:ℝ) ≤ (22 / 15) * (9 / 25 : ℝ) := by positivity
  have h_22_15_9_25_2pi_nn : (0:ℝ) ≤ (22 / 15) * (9 / 25 : ℝ) * (1 / (2 * Real.pi)) := by
    positivity
  have h2 : (22 / 15 : ℝ) * (9 / 25) * (3/19)
          ≤ (22 / 15) * (9 / 25) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_22_15_9_25_nn
  have h3 : (22 / 15 : ℝ) * (9 / 25) * (1/(2*Real.pi)) * (1/12)
          ≤ (22 / 15) * (9 / 25) * (1/(2*Real.pi)) * (1/T) := by
    apply mul_le_mul_of_nonneg_left h_inv_T h_22_15_9_25_2pi_nn
  have h_C_le_A :
      (22 / 15 : ℝ) * (9 / 25) * (3/19) * (1/12)
        ≤ (22 / 15) * (9 / 25) * (1/(2*Real.pi)) * (1/12) := by
    apply mul_le_mul_of_nonneg_right h2 (by norm_num)
  have h_const_eq : (22 / 15 : ℝ) * (9 / 25) * (3/19) * (1/12) = 33/4750 := by norm_num
  linarith [h3, h_C_le_A, h_const_eq]

/-- ⭐ **PROVED — Helper 8b: `tailK_12_13 T ≥ 7/1000` on `[12, 13]`.**
Chain: `tailK = (22/15)·((affine LB)/(2π))/T`. With affine LB ≥ 2/5,
`1/(2π) ≥ 3/19`, and `1/T ≥ 1/13`:
  tailK ≥ (22/15)·(2/5)·(3/19)·(1/13) = 132/18525 > 7/1000. -/
lemma tailK_12_13_ge_const
    {T : ℝ} (hT12 : 12 ≤ T) (hT13 : T ≤ 13) :
    tailK12_const ≤ tailK_12_13 T := by
  unfold tailK12_const tailK_12_13
  have hT_pos : 0 < T := by linarith
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_aff_ge : (2 / 5 : ℝ) ≤ (2 / 5 : ℝ) + (T - 12) / 10 := by linarith
  have h_aff_nn : (0 : ℝ) ≤ (2 / 5 : ℝ) + (T - 12) / 10 := by linarith
  have h_2pi_inv : (3 / 19 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_three_nineteenths
  have h_T_le_13 : T ≤ 13 := hT13
  have h_inv_T : (1 / 13 : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos h_T_le_13
  -- chain:  (22/15) · ((2/5)·(3/19))/13 ≤ (22/15)·(affine LB)·(1/(2π))/T  ≤  tailK_12_13 T
  -- = 132/(18525). Want ≥ 7/1000.
  have h_2pi_inv_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have h_T_inv_nn : (0 : ℝ) ≤ 1 / T := by positivity
  -- Show: (22/15) · (affine LB / (2π)) / T = (22/15) · (affine LB) · (1/(2π)) · (1/T)
  have h_form_eq : (22 / 15 : ℝ) *
      (((2 / 5 : ℝ) + (T - 12) / 10) / (2 * Real.pi)) / T
      = (22 / 15) * ((2/5 : ℝ) + (T - 12)/10) * (1 / (2 * Real.pi)) * (1/T) := by
    ring
  rw [h_form_eq]
  -- Bound by the four nonneg multiplicands
  have h_22_15_nn : (0:ℝ) ≤ 22 / 15 := by norm_num
  have h_aff_part_nn : (0:ℝ) ≤ (22 / 15) * ((2/5 : ℝ) + (T - 12)/10) := by
    apply mul_nonneg h_22_15_nn h_aff_nn
  have h1 : (22 / 15 : ℝ) * (2/5) ≤ (22 / 15) * ((2/5 : ℝ) + (T - 12)/10) := by
    apply mul_le_mul_of_nonneg_left h_aff_ge h_22_15_nn
  have h2 : (22 / 15 : ℝ) * ((2/5 : ℝ) + (T - 12)/10) * (3/19)
          ≤ (22 / 15) * ((2/5 : ℝ) + (T - 12)/10) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_aff_part_nn
  -- Combine into nlinarith-style
  nlinarith [h1, h2, h_inv_T, h_2pi_inv, h_22_15_nn, h_aff_ge, h_aff_nn,
             mul_pos hT_pos hT_pos]

/-- ⭐ **PROVED — `tailK_13_14 T ≥ 1/120`.**
Chain: `(22/15)·(1/2)·(7/44)·(1/14) = 1/120`. -/
lemma tailK_13_14_ge_const
    {T : ℝ} (hT13 : 13 ≤ T) (hT14 : T ≤ 14) :
    tailK13_const ≤ tailK_13_14 T := by
  unfold tailK13_const tailK_13_14
  have hT_pos : 0 < T := by linarith
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_inv_T : (1 / 14 : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT14
  have h_form_eq : (22 / 15 : ℝ) *
      ((1 / 2 : ℝ) / (2 * Real.pi)) / T
      = (22 / 15) * (1 / 2) * (1 / (2 * Real.pi)) * (1/T) := by ring
  rw [h_form_eq]
  have h_22_15_12_nn : (0:ℝ) ≤ (22 / 15) * (1 / 2 : ℝ) := by positivity
  have h_22_15_12_2pi_nn : (0:ℝ) ≤ (22 / 15) * (1 / 2 : ℝ) * (1 / (2 * Real.pi)) := by
    positivity
  have h2 : (22 / 15 : ℝ) * (1 / 2) * (7/44)
          ≤ (22 / 15) * (1 / 2) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_22_15_12_nn
  have h3 : (22 / 15 : ℝ) * (1 / 2) * (1/(2*Real.pi)) * (1/14)
          ≤ (22 / 15) * (1 / 2) * (1/(2*Real.pi)) * (1/T) := by
    apply mul_le_mul_of_nonneg_left h_inv_T h_22_15_12_2pi_nn
  have h_C_le_A :
      (22 / 15 : ℝ) * (1 / 2) * (7/44) * (1/14)
        ≤ (22 / 15) * (1 / 2) * (1/(2*Real.pi)) * (1/14) := by
    apply mul_le_mul_of_nonneg_right h2 (by norm_num)
  have h_const_eq : (22 / 15 : ℝ) * (1 / 2) * (7/44) * (1/14) = 1/120 := by norm_num
  linarith [h3, h_C_le_A, h_const_eq]

/-- ⭐ **PROVED — `tailK_14_19 T ≥ 7/760`.**
Chain: `(22/15)·(3/4)·(7/44)·(1/19) = 7/760`. -/
lemma tailK_14_19_ge_const
    {T : ℝ} (hT14 : 14 ≤ T) (hT19 : T ≤ 19) :
    tailK14_const ≤ tailK_14_19 T := by
  unfold tailK14_const tailK_14_19
  have hT_pos : 0 < T := by linarith
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_inv_T : (1 / 19 : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT19
  have h_form_eq : (22 / 15 : ℝ) *
      ((3 / 4 : ℝ) / (2 * Real.pi)) / T
      = (22 / 15) * (3 / 4) * (1 / (2 * Real.pi)) * (1/T) := by ring
  rw [h_form_eq]
  have h_22_15_34_nn : (0:ℝ) ≤ (22 / 15) * (3 / 4 : ℝ) := by positivity
  have h_22_15_34_2pi_nn : (0:ℝ) ≤ (22 / 15) * (3 / 4 : ℝ) * (1 / (2 * Real.pi)) := by
    positivity
  have h2 : (22 / 15 : ℝ) * (3 / 4) * (7/44)
          ≤ (22 / 15) * (3 / 4) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_22_15_34_nn
  have h3 : (22 / 15 : ℝ) * (3 / 4) * (1/(2*Real.pi)) * (1/19)
          ≤ (22 / 15) * (3 / 4) * (1/(2*Real.pi)) * (1/T) := by
    apply mul_le_mul_of_nonneg_left h_inv_T h_22_15_34_2pi_nn
  have h_C_le_A :
      (22 / 15 : ℝ) * (3 / 4) * (7/44) * (1/19)
        ≤ (22 / 15) * (3 / 4) * (1/(2*Real.pi)) * (1/19) := by
    apply mul_le_mul_of_nonneg_right h2 (by norm_num)
  have h_const_eq : (22 / 15 : ℝ) * (3 / 4) * (7/44) * (1/19) = 7/760 := by norm_num
  linarith [h3, h_C_le_A, h_const_eq]

/-- `7/(18·B) ≤ tailK_36_48 T` for `T ≤ B`. Chain: `(22/15)·(5/3)·(7/44) = 7/18`. -/
lemma tailK_36_48_ge_const
    {T B : ℝ} (hTpos : 0 < T) (hTB : T ≤ B) :
    (7 / (18 * B) : ℝ) ≤ tailK_36_48 T := by
  unfold tailK_36_48
  have hBpos : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have h_2pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_inv_T : (1 / B : ℝ) ≤ 1 / T :=
    one_div_le_one_div_of_le hTpos hTB
  have h_form :
      (22 / 15 : ℝ) * ((5 / 3 : ℝ) / (2 * Real.pi)) / T
        = (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) * (1 / T) := by ring
  rw [h_form]
  have hA_nn : (0 : ℝ) ≤ (22 / 15) * (5 / 3) := by positivity
  have hA_2pi_nn :
      (0 : ℝ) ≤ (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) := by positivity
  have h_inv_B_nn : (0 : ℝ) ≤ 1 / B := by positivity
  have h2 :
      (22 / 15 : ℝ) * (5 / 3) * (7 / 44)
        ≤ (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left h_2pi_inv hA_nn
  have h3 :
      (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) * (1 / B)
        ≤ (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) * (1 / T) :=
    mul_le_mul_of_nonneg_left h_inv_T hA_2pi_nn
  have h4 :
      (22 / 15 : ℝ) * (5 / 3) * (7 / 44) * (1 / B)
        ≤ (22 / 15 : ℝ) * (5 / 3) * (1 / (2 * Real.pi)) * (1 / B) :=
    mul_le_mul_of_nonneg_right h2 h_inv_B_nn
  have h_const :
      (22 / 15 : ℝ) * (5 / 3) * (7 / 44) * (1 / B) = 7 / (18 * B) := by
    field_simp
    ring
  linarith

/-- ⭐ **PROVED — `tailK_80_140 T ≥ 1/300`.**
Chain: `(22/15)·2·(7/44)·(1/140) = 1/300`. -/
lemma tailK_80_140_ge_const
    {T : ℝ} (_hT80 : 80 ≤ T) (hT140 : T ≤ 140) :
    tailK80_const ≤ tailK_80_140 T := by
  unfold tailK80_const tailK_80_140
  have hT_pos : 0 < T := by linarith
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_inv_T : (1 / 140 : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT140
  have h_form_eq : (22 / 15 : ℝ) *
      ((2 : ℝ) / (2 * Real.pi)) / T
      = (22 / 15) * (2 : ℝ) * (1 / (2 * Real.pi)) * (1/T) := by ring
  rw [h_form_eq]
  have h_22_15_2_nn : (0:ℝ) ≤ (22 / 15) * (2 : ℝ) := by positivity
  have h_22_15_2_2pi_nn : (0:ℝ) ≤ (22 / 15) * (2 : ℝ) * (1 / (2 * Real.pi)) := by
    positivity
  have h2 : (22 / 15 : ℝ) * (2 : ℝ) * (7/44)
          ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_22_15_2_nn
  have h3 : (22 / 15 : ℝ) * (2 : ℝ) * (1/(2*Real.pi)) * (1/140)
          ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) * (1/T) := by
    apply mul_le_mul_of_nonneg_left h_inv_T h_22_15_2_2pi_nn
  have h_C_le_A :
      (22 / 15 : ℝ) * (2 : ℝ) * (7/44) * (1/140)
        ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) * (1/140) := by
    apply mul_le_mul_of_nonneg_right h2 (by norm_num)
  have h_const_eq : (22 / 15 : ℝ) * (2 : ℝ) * (7/44) * (1/140) = 1/300 := by norm_num
  linarith [h3, h_C_le_A, h_const_eq]

/-- ⭐ **PROVED — Generic tail bound `tailK_80_140 T ≥ 7/(15·B)`** for
`T ≤ B`. Reused for each `[48, 80]` subband by setting `B` to the
subband upper endpoint. -/
lemma tailK_80_140_ge_seven_fifteen_div
    {T B : ℝ} (hT_pos : 0 < T) (hB_pos : 0 < B) (hT_le : T ≤ B) :
    (7 / (15 * B) : ℝ) ≤ tailK_80_140 T := by
  unfold tailK_80_140
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_2pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_inv_T : (1 / B : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT_le
  have h_form_eq : (22 / 15 : ℝ) *
      ((2 : ℝ) / (2 * Real.pi)) / T
      = (22 / 15) * (2 : ℝ) * (1 / (2 * Real.pi)) * (1/T) := by ring
  rw [h_form_eq]
  have h_22_15_2_nn : (0:ℝ) ≤ (22 / 15) * (2 : ℝ) := by positivity
  have h_22_15_2_2pi_nn : (0:ℝ) ≤ (22 / 15) * (2 : ℝ) * (1 / (2 * Real.pi)) := by
    positivity
  have h2 : (22 / 15 : ℝ) * (2 : ℝ) * (7/44)
          ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) := by
    apply mul_le_mul_of_nonneg_left h_2pi_inv h_22_15_2_nn
  have h3 : (22 / 15 : ℝ) * (2 : ℝ) * (1/(2*Real.pi)) * (1/B)
          ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) * (1/T) := by
    apply mul_le_mul_of_nonneg_left h_inv_T h_22_15_2_2pi_nn
  have h_inv_B_nn : (0 : ℝ) ≤ 1/B := le_of_lt (one_div_pos.mpr hB_pos)
  have h_C_le_A :
      (22 / 15 : ℝ) * (2 : ℝ) * (7/44) * (1/B)
        ≤ (22 / 15) * (2 : ℝ) * (1/(2*Real.pi)) * (1/B) := by
    apply mul_le_mul_of_nonneg_right h2 h_inv_B_nn
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  have h_const_eq : (22 / 15 : ℝ) * (2 : ℝ) * (7/44) * (1/B) = 7/(15*B) := by
    field_simp
    ring
  linarith [h3, h_C_le_A, h_const_eq]

/-- 🌟 **PROVED — pointwise weighted-kernel lower bound on the tail.**
For `u ≥ T ≥ 2π`, `ρ(T) · K(u) ≤ ρ(u) · K(u)`. -/
lemma zeroDensity_kernel_lower_bound
    {x y T u : ℝ}
    (hT : 2 * Real.pi ≤ T) (hTu : T ≤ u) (hy : 0 < y) :
    zeroDensityRho T * positiveSmoothKernel x y u
      ≤ zeroDensityRho u * positiveSmoothKernel x y u :=
  mul_le_mul_of_nonneg_right
    (zeroDensityRho_le_of_tail hT hTu)
    (positiveSmoothKernel_nonneg hy)

/-- ⭐ **PROVED — `ρ(u) · K(u) ≥ 0` on the tail.** -/
lemma zeroDensity_mul_positiveSmoothKernel_nonneg
    {u x y : ℝ} (hu : 2 * Real.pi ≤ u) (hy : 0 < y) :
    0 ≤ zeroDensityRho u * positiveSmoothKernel x y u :=
  mul_nonneg
    (zeroDensityRho_nonneg_of_ge_two_pi hu)
    (positiveSmoothKernel_nonneg hy)

/-- 🌟🌟🌟 **PROVED — one-sided Cauchy tail integral converges to
`π/2 − arctan((T - a)/y)` as `X → ∞`.** Composes the FTC formula
with the arctan-shift limit. -/
lemma cauchy_one_side_tail_integral_tendsto
    (a T : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun X : ℝ => ∫ u in T..X, y / ((u - a) ^ 2 + y ^ 2))
      Filter.atTop
      (𝓝 (Real.pi / 2 - Real.arctan ((T - a) / y))) := by
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have h_eq : ∀ X : ℝ,
      (∫ u in T..X, y / ((u - a) ^ 2 + y ^ 2))
        = Real.arctan ((X - a) / y) - Real.arctan ((T - a) / y) := by
    intro X
    exact integral_cauchy_one_side_eq_arctan_sub a T X hy_ne
  have h_arctan_T : Tendsto (fun _ : ℝ => Real.arctan ((T - a) / y))
      Filter.atTop (𝓝 (Real.arctan ((T - a) / y))) :=
    tendsto_const_nhds
  have h_sub :
      Tendsto
        (fun X : ℝ =>
          Real.arctan ((X - a) / y) - Real.arctan ((T - a) / y))
        Filter.atTop
        (𝓝 (Real.pi / 2 - Real.arctan ((T - a) / y))) :=
    (tendsto_arctan_shift_atTop a hy).sub h_arctan_T
  exact (h_sub.congr' (Filter.Eventually.of_forall fun X => (h_eq X).symm))

/-- 🌟🌟 **PROVED — one-sided tail rational lower bound.**
For `A, y > 0`:

  `y · A / (A² + y²) ≤ π/2 − arctan(A/y)`.

Combines §CCLXXII-F1's complement identity with §CCLXXII-E's
`arctan_div_lower_rational`. -/
lemma one_side_tail_lower_rational
    {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    y * A / (A ^ 2 + y ^ 2) ≤ Real.pi / 2 - Real.arctan (A / y) := by
  rw [pi_div_two_sub_arctan_shift_eq_arctan_div hA hy]
  exact arctan_div_lower_rational hA (le_of_lt hy)

/-- ⭐ **PROVED — `positiveSmoothKernel` is interval-integrable.** -/
lemma positiveSmoothKernel_intervalIntegrable
    {x y : ℝ} (hy : y ≠ 0) (a b : ℝ) :
    IntervalIntegrable
      (fun u => positiveSmoothKernel x y u)
      MeasureTheory.volume a b :=
  (positiveSmoothKernel_continuous hy).intervalIntegrable a b

end OverflowResidueRH
