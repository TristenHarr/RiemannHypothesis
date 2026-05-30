/-
Copyright (c) 2025 ...
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OverflowResidueRH

/-- Smooth tail bump used in the integration-by-parts argument:
`smoothTail T = if T ≤ 0 then 0 else (Real.log (1 + T)) / (1 + T)`. -/
def smoothTail (T : ℝ) : ℝ :=
  if T ≤ 0 then 0 else (Real.log (1 + T)) / (1 + T)

/-- `smoothTail` agrees with its defining expression. -/
theorem smoothTail_eq (T : ℝ) :
    smoothTail T = if T ≤ 0 then 0 else (Real.log (1 + T)) / (1 + T) := by
  rfl

/-- `smoothTail` is nonnegative. -/
theorem smoothTail_nonneg (T : ℝ) :
    0 ≤ smoothTail T := by
  unfold smoothTail
  split_ifs with h
  · exact le_refl _
  · push_neg at h
    apply div_nonneg
    · apply Real.log_nonneg; linarith
    · linarith

/-- For `T ≥ 1`, `smoothTail T ≤ Real.log (1 + T)`. -/
theorem smoothTail_le (T : ℝ) (hT : 1 ≤ T) :
    smoothTail T ≤ Real.log (1 + T) := by
  unfold smoothTail
  have hT0 : ¬ (T ≤ 0) := by linarith
  rw [if_neg hT0]
  have hpos : (0:ℝ) < 1 + T := by linarith
  have hlog : 0 ≤ Real.log (1 + T) := by
    apply Real.log_nonneg; linarith
  rw [div_le_iff hpos]
  nlinarith [hlog]

end OverflowResidueRH
