/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.CauchyKernel.Basic

/-!
# Finite paired-Cauchy clouds over explicit zero ordinates

Concrete finite clouds built from explicit lists of low-lying zero ordinates
(`zeros25ceil`, `zeros100ceil`, `zeros75ceil_tail`) together with the
per-window cloud constants (`cloudK*_const`, `cloudK_T`) used by the cloud-tail
route. Provides the `simpleCloudSum` / `simpleCloudSumNorm` lower bounds, the
single-term lower bounds `cloudTerm_lb` / `simpleCloudSumNorm_term_lower`, and
the explicit `cloudImNegSum` expression for `-(cloudModel _).im`.
-/

namespace OverflowResidueRH

/-- **Simple per-zero polynomial lower bound** at probe `(x, y)`:
`Σ 2 y / (x² + γ² + y²)`. Each term has a single quadratic denominator
(no `(x ± γ)²` interaction term), making SDP / interval arithmetic /
algebraic manipulation drastically cheaper than on the full cloud. -/
noncomputable def simpleCloudSum (zeros : List ℝ) (x y : ℝ) : ℝ :=
  (zeros.map fun g => 2 * y / (x^2 + g^2 + y^2)).sum

/-- **Cloud `-Im` sum** at probe `(x, y)`: the explicit polynomial-rational
expression for `-(cloudModel zeros (x + i·y)).im`. -/
noncomputable def cloudImNegSum (zeros : List ℝ) (x y : ℝ) : ℝ :=
  (zeros.map fun g =>
    y / ((x - g)^2 + y^2) + y / ((x + g)^2 + y^2)).sum

/-- **Helper 2 def**: `cloudK_T zeros T = Σ 1/((T/2-1)² + γ²)`. -/
noncomputable def cloudK_T (zeros : List ℝ) (T : ℝ) : ℝ :=
  (zeros.map fun g => 1 / ((T / 2 - 1)^2 + g^2)).sum

/-- **Helper def**: `cloudK10_const := 37 / 2500`. -/
noncomputable def cloudK10_const : ℝ := 37 / 2500

/-- **8a-const**: the cloud lower-bound rational `37/2500`. -/
noncomputable def cloudK12_const : ℝ := 37 / 2500

/-- **Helper def**: `cloudK13_const := 3593 / 200000`. -/
noncomputable def cloudK13_const : ℝ := 3593 / 200000

/-- **Helper def**: `cloudK14_const := 171 / 10000`. -/
noncomputable def cloudK14_const : ℝ := 171 / 10000

/-- **Helper def**: `cloudK80_const := 57 / 10000`. -/
noncomputable def cloudK80_const : ℝ := 57 / 10000

noncomputable def cloudK48_49_const : ℝ := 61 / 5000

noncomputable def cloudK49_50_const : ℝ := 3 / 250

noncomputable def cloudK50_54_const : ℝ := 29 / 2500

noncomputable def cloudK54_56_const : ℝ := 57 / 5000

noncomputable def cloudK56_64_const : ℝ := 21 / 2000

noncomputable def cloudK64_80_const : ℝ := 9 / 1000

noncomputable def cloudK36_365_const : ℝ := 7 / 500

noncomputable def cloudK365_38_const : ℝ := 277 / 20000

noncomputable def cloudK38_40_const : ℝ := 67 / 5000

noncomputable def cloudK40_44_const : ℝ := 123 / 10000

noncomputable def cloudK44_48_const : ℝ := 3 / 250

/-- **25-zero ceiling list** for `[12, 13]` cert. Each is an integer
upper bound on the corresponding actual Riemann zero ordinate. Using
ceilings (rather than the exact values) makes `1 / (M² + γ²)` a
provable rational lower bound on `1 / (M² + γ_actual²)`. -/
noncomputable def zeros25ceil : List ℝ :=
  [15, 22, 26, 31, 33,
   38, 41, 44, 49, 50,
   53, 57, 60, 61, 66,
   68, 70, 73, 76, 78,
   80, 83, 85, 88, 89]

/-- **100-zero ceiling list** for sharper cloud bounds in tighter slabs.
Each entry is the integer ceiling of the corresponding actual Riemann
zero ordinate (γ_k). Used by `[13,14]` and onward where 25 zeros are
insufficient. -/
noncomputable def zeros100ceil : List ℝ :=
  [15, 22, 26, 31, 33, 38, 41, 44, 49, 50,
   53, 57, 60, 61, 66, 68, 70, 73, 76, 78,
   80, 83, 85, 88, 89, 93, 95, 96, 99, 102,
   104, 106, 108, 112, 112, 115, 117, 119, 122, 123,
   125, 128, 130, 132, 134, 135, 139, 140, 142, 144,
   147, 148, 151, 151, 154, 157, 158, 159, 162, 164,
   166, 168, 170, 170, 174, 175, 177, 179, 180, 183,
   185, 186, 188, 190, 193, 194, 196, 197, 199, 202,
   203, 205, 206, 208, 210, 212, 214, 215, 217, 220,
   221, 222, 225, 225, 228, 230, 232, 232, 234, 237]

/-- **75 ceiling zeros**: positions 26 through 100 of the Riemann zero
ordinates' integer ceilings. Concatenated with `zeros25ceil` this equals
`zeros100ceil`. -/
noncomputable def zeros75ceil_tail : List ℝ :=
  [93, 95, 96, 99, 102,
   104, 106, 108, 112, 112, 115, 117, 119, 122, 123,
   125, 128, 130, 132, 134, 135, 139, 140, 142, 144,
   147, 148, 151, 151, 154, 157, 158, 159, 162, 164,
   166, 168, 170, 170, 174, 175, 177, 179, 180, 183,
   185, 186, 188, 190, 193, 194, 196, 197, 199, 202,
   203, 205, 206, 208, 210, 212, 214, 215, 217, 220,
   221, 222, 225, 225, 228, 230, 232, 232, 234, 237]

/-- **Normalized `simpleCloudSum`** — divide out the leading `y` factor:
`Σ 2/(x²+γ²+y²)`. -/
noncomputable def simpleCloudSumNorm (zeros : List ℝ) (x y : ℝ) : ℝ :=
  (zeros.map fun g => 2 / (x ^ 2 + g ^ 2 + y ^ 2)).sum

/-- ⭐ **PROVED — per-zero polynomial lower bound for a single cloud term.**

  `y / ((x - γ)² + y²)  +  y / ((x + γ)² + y²)  ≥  2 y / (x² + γ² + y²)`.

Tight at `x = 0` (equality). The off-diagonal term `4·x²·γ²` in
`((x-γ)²+y²)·((x+γ)²+y²) = (x²+γ²+y²)² - 4x²γ²` is what gets dropped;
the slack `8 y x² γ²` is non-negative.

**Why this matters**: each cloud term is reduced from a pair of
rational denominators of degree-2 in `(x, y)` with cross-term in `γ`
to a single denominator of degree-2 in `(x, y, γ)`. Empirically (50
zeros, 30-digit precision, 36 800 samples per slab) the `simpleCloudSum`
bound preserves **every** worst-case feasibility margin on all nine
`[10,140]` slabs — so any per-slab proof of `error_ub ≤ simpleCloudSum
+ smoothTail` automatically discharges `SlabPolyIneq` via this lemma. -/
theorem cloudTerm_lb (x y g : ℝ) (hy : 0 < y) :
    2 * y / (x^2 + g^2 + y^2)
      ≤ y / ((x - g)^2 + y^2) + y / ((x + g)^2 + y^2) := by
  have hs_pos : 0 < x^2 + g^2 + y^2 := by positivity
  have hA_pos : 0 < (x - g)^2 + y^2 := by positivity
  have hB_pos : 0 < (x + g)^2 + y^2 := by positivity
  rw [div_add_div _ _ (ne_of_gt hA_pos) (ne_of_gt hB_pos),
      div_le_div_iff₀ hs_pos (mul_pos hA_pos hB_pos)]
  -- Goal: 2y · ((x-g)²+y²) · ((x+g)²+y²)
  --     ≤ (y·((x+g)²+y²) + y·((x-g)²+y²)) · (x²+g²+y²)
  -- Both sides expand and the difference is 8·y·x²·g² ≥ 0.
  nlinarith [hy.le, sq_nonneg x, sq_nonneg g, sq_nonneg y, sq_nonneg (x * g),
             mul_nonneg hy.le (mul_nonneg (sq_nonneg x) (sq_nonneg g))]

/-- ⭐ **PROVED — per-zero cloud lower bound.** -/
lemma simpleCloudSumNorm_term_lower
    {x y γ : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 16) (hy : 0 < y) :
    (2 : ℝ) / (γ ^ 2 + 16) ≤ 2 / (x ^ 2 + γ ^ 2 + y ^ 2) := by
  have h_xsq_nn : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have h_ysq_pos : (0 : ℝ) < y ^ 2 := by positivity
  have h_gamma_sq_nn : (0 : ℝ) ≤ γ ^ 2 := sq_nonneg γ
  have h_denom_pos : (0 : ℝ) < x ^ 2 + γ ^ 2 + y ^ 2 := by linarith
  have h_denom_target_pos : (0 : ℝ) < γ ^ 2 + 16 := by positivity
  have h_denom_le : x ^ 2 + γ ^ 2 + y ^ 2 ≤ γ ^ 2 + 16 := by linarith
  rw [div_le_div_iff₀ h_denom_target_pos h_denom_pos]
  nlinarith [h_denom_le, h_denom_pos, h_denom_target_pos]

end OverflowResidueRH
