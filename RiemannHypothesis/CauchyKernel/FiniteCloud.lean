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

/-- ⭐ **PROVED — `-(cloudModel _).im ≥ simpleCloudSum`.** Termwise via
`cloudTerm_lb` and summing over the zero list. -/
theorem cloudImNegSum_ge_simpleCloudSum
    (zeros : List ℝ) (x y : ℝ) (hy : 0 < y) :
    simpleCloudSum zeros x y ≤ cloudImNegSum zeros x y := by
  unfold simpleCloudSum cloudImNegSum
  induction zeros with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h_head := cloudTerm_lb x y g hy
    linarith

/-- ⭐ **PROVED — `simpleCloudSum` is even in `x`.** -/
theorem simpleCloudSum_neg_x (zeros : List ℝ) (x y : ℝ) :
    simpleCloudSum zeros (-x) y = simpleCloudSum zeros x y := by
  unfold simpleCloudSum
  congr 1
  apply List.map_congr_left
  intro g _
  have : (-x)^2 = x^2 := by ring
  rw [this]

/-- ⭐ **PROVED — sharper cloud lower bound using combined `x² + y²` cap.**
For any `M ≥ 0` with `x² + y² ≤ M²` and `y > 0`:
  `simpleCloudSum zeros x y ≥ 2y · Σ 1/(M² + γ²)`.
Tighter than the per-axis `simpleCloudSum_ge_const_bound` (which uses
`x_max² + y_max²`, loose when worst-case `(x_max, y_max)` is impossible). -/
theorem simpleCloudSum_ge_T_box_bound
    (zeros : List ℝ) (x y M : ℝ)
    (h_sq : x ^ 2 + y ^ 2 ≤ M ^ 2) (hy : 0 < y) :
    2 * y * (zeros.map fun g => 1 / (M^2 + g^2)).sum
      ≤ simpleCloudSum zeros x y := by
  unfold simpleCloudSum
  induction zeros with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h_den_pos : 0 < x^2 + g^2 + y^2 := by positivity
    have h_den_le : x^2 + g^2 + y^2 ≤ M^2 + g^2 := by linarith [sq_nonneg g]
    have h_term : 1 / (M^2 + g^2) ≤ 1 / (x^2 + g^2 + y^2) :=
      one_div_le_one_div_of_le h_den_pos h_den_le
    have hy_nn : (0 : ℝ) ≤ 2 * y := by linarith
    have h_term_mul : 2 * y * (1 / (M^2 + g^2))
                    ≤ 2 * y * (1 / (x^2 + g^2 + y^2)) :=
      mul_le_mul_of_nonneg_left h_term hy_nn
    have h_two_y_div :
        2 * y * (1 / (x^2 + g^2 + y^2)) = 2 * y / (x^2 + g^2 + y^2) := by
      field_simp
    have h_two_y_div_max :
        2 * y * (1 / (M^2 + g^2)) = 2 * y / (M^2 + g^2) := by field_simp
    have h_distrib :
        2 * y * (1 / (M^2 + g^2)
            + (List.map (fun g => 1 / (M^2 + g^2)) rest).sum)
          = 2 * y * (1 / (M^2 + g^2))
            + 2 * y * (List.map (fun g => 1 / (M^2 + g^2)) rest).sum := by
      ring
    rw [h_distrib]
    linarith [h_term_mul, h_two_y_div, h_two_y_div_max, ih]

/-- ⭐ **PROVED — Helper: `simpleCloudSum` monotone under list append.** -/
lemma simpleCloudSum_append_ge_left
    (zs extra : List ℝ) {x y : ℝ} (hy : 0 < y) :
    simpleCloudSum zs x y ≤ simpleCloudSum (zs ++ extra) x y := by
  unfold simpleCloudSum
  rw [List.map_append, List.sum_append]
  have hnonneg :
      0 ≤ (extra.map (fun γ => 2 * y / (x^2 + γ^2 + y^2))).sum := by
    apply List.sum_nonneg
    intro a ha
    simp only [List.mem_map] at ha
    rcases ha with ⟨γ, _, rfl⟩
    have hnum : (0 : ℝ) ≤ 2 * y := by linarith
    have hdenpos : 0 < x^2 + γ^2 + y^2 := by positivity
    exact div_nonneg hnum (le_of_lt hdenpos)
  linarith

/-- ⭐ **PROVED — `cloudK_T` antitone in `T`**. -/
lemma cloudK_T_antitone_T (zeros : List ℝ) {T₁ T₂ : ℝ}
    (h_T₁_pos : 0 < T₁ / 2 - 1) (h_T_le : T₁ ≤ T₂) :
    cloudK_T zeros T₂ ≤ cloudK_T zeros T₁ := by
  unfold cloudK_T
  apply List.sum_le_sum
  intro γ _hγ
  have h_T₂_pos : 0 < T₂ / 2 - 1 := by linarith
  have h_sq_le : (T₁ / 2 - 1)^2 ≤ (T₂ / 2 - 1)^2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h_den_le : (T₁ / 2 - 1)^2 + γ^2 ≤ (T₂ / 2 - 1)^2 + γ^2 := by linarith
  have h_T₁_box_pos : 0 < (T₁ / 2 - 1)^2 + γ^2 := by
    have hsq : 0 < (T₁ / 2 - 1)^2 := pow_pos h_T₁_pos 2
    nlinarith [sq_nonneg γ]
  exact one_div_le_one_div_of_le h_T₁_box_pos h_den_le

/-- ⭐ **PROVED — `simpleCloudSum` y-factorization.** -/
lemma simpleCloudSum_eq_y_mul_norm (zeros : List ℝ) (x y : ℝ) :
    simpleCloudSum zeros x y = y * simpleCloudSumNorm zeros x y := by
  unfold simpleCloudSum simpleCloudSumNorm
  induction zeros with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- ⭐ **PROVED — `zeros100ceil = zeros25ceil ++ zeros75ceil_tail`.** -/
lemma zeros100ceil_eq_zeros25ceil_append :
    zeros100ceil = zeros25ceil ++ zeros75ceil_tail := by
  unfold zeros100ceil zeros25ceil zeros75ceil_tail
  rfl

/-- **Cloud lower-bound constant**: `Σ_{γ ∈ zeros100ceil} 2/(γ² + 16) ≈ 0.0370`. -/
noncomputable def cloudLBConst : ℝ :=
  (zeros100ceil.map (fun γ : ℝ => 2 / (γ ^ 2 + 16))).sum

/-- ⭐ **PROVED — sum of `1/(5²+γ²)` over `zeros25ceil` ≥ `37/2500`.** -/
lemma cloudK10_const_le_zeros25ceil_sum :
    cloudK10_const ≤
      (zeros25ceil.map (fun γ : ℝ => 1 / (((5 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK10_const zeros25ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/((11/2)²+γ²)` over `zeros25ceil` ≥ `37/2500`.**
Pure rational arithmetic: 25 explicit reciprocals summed via `norm_num`. -/
lemma cloudK12_const_le_zeros25ceil_sum :
    cloudK12_const ≤
      (zeros25ceil.map (fun γ : ℝ => 1 / (((11 / 2 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK12_const zeros25ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(6²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK13_const_le_zeros100ceil_sum :
    cloudK13_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((6 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK13_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/((17/2)²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK14_const_le_zeros100ceil_sum :
    cloudK14_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((17 / 2 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK14_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/((69/4)²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK36_365_const_le_zeros100ceil_sum :
    cloudK36_365_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((69 / 4 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK36_365_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(18²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK365_38_const_le_zeros100ceil_sum :
    cloudK365_38_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((18 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK365_38_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(19²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK38_40_const_le_zeros100ceil_sum :
    cloudK38_40_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((19 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK38_40_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(21²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK40_44_const_le_zeros100ceil_sum :
    cloudK40_44_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((21 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK40_44_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(23²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK44_48_const_le_zeros100ceil_sum :
    cloudK44_48_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((23 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK44_48_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/((47/2)²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK48_49_const_le_zeros100ceil_sum :
    cloudK48_49_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((47 / 2 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK48_49_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(24²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK49_50_const_le_zeros100ceil_sum :
    cloudK49_50_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((24 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK49_50_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(26²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK50_54_const_le_zeros100ceil_sum :
    cloudK50_54_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((26 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK50_54_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(27²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK54_56_const_le_zeros100ceil_sum :
    cloudK54_56_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((27 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK54_56_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(31²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK56_64_const_le_zeros100ceil_sum :
    cloudK56_64_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((31 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK56_64_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(39²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK64_80_const_le_zeros100ceil_sum :
    cloudK64_80_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((39 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK64_80_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — sum of `1/(69²+γ²)` over `zeros100ceil` ≥ const.** -/
lemma cloudK80_const_le_zeros100ceil_sum :
    cloudK80_const ≤
      (zeros100ceil.map (fun γ : ℝ => 1 / (((69 : ℝ)^2) + γ^2))).sum := by
  unfold cloudK80_const zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

end OverflowResidueRH
