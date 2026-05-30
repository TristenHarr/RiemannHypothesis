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

end OverflowResidueRH
