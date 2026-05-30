/-
Copyright (c) 2025 ...
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannHypothesis.ZeroCounting.SmoothMainTerm

namespace OverflowResidueRH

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

end OverflowResidueRH
