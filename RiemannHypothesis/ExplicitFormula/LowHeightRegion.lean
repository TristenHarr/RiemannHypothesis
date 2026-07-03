/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RiemannHypothesis.ExplicitFormula.IntegrationByParts
import RiemannHypothesis.ExplicitFormula.Stieltjes
import RiemannHypothesis.CauchyKernel.FiniteCloud
import RiemannHypothesis.CauchyKernel.SmoothTail
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.Xi.Definitions
import RiemannHypothesis.XiDecomposition.Model
import RiemannHypothesis.XiDecomposition.ErrorBounds

/-!
# Low-height region of the explicit-formula error band

The low band `T ∈ [2π, 10]` (the pre-first-zero region) of the adaptive split for
the explicit-formula S-error estimate. Packages the two low-region predicates, the
low-`T` error-control predicate, and the parameterized low residual explicit bound.

## Main definitions

* `lowRegion z` — UHP points admissible by some adaptive `T ∈ [2π, 10]`.
* `lowCompactRegion z` — the compact form `0 < z.im ∧ 2(1 + |z.re| + z.im) ≤ 10`.
* `lowTErrorControlled error errorBound` — the low-`T` error-control predicate.
* `lowResidualExplicitBoundAt T γ₁ D z` — the parameterized low residual bound.
-/

namespace OverflowResidueRH

/-- **Low-region predicate.** UHP points admissible by some adaptive
`T ∈ [2π, 10]` (the pre-first-zero band). Concretely equivalent to
`2 * (1 + |z.re| + z.im) ≤ 10`, but kept as the existential form to
match `FirstZeroDirectBandCertificate.cert`. -/
def lowRegion (z : ℂ) : Prop :=
  ∃ T : ℝ, 2 * Real.pi ≤ T ∧ T ≤ 10 ∧ 2 * (1 + |z.re| + z.im) ≤ T

/-- **Low-band compact region predicate.** Equivalent to the
adaptive-band condition for any `T ∈ [2π, 10]`: `0 < z.im ∧
2(1 + |z.re| + z.im) ≤ 10`. -/
def lowCompactRegion (z : ℂ) : Prop :=
  0 < z.im ∧ 2 * (1 + |z.re| + z.im) ≤ 10

/-- **Low-`T` error control predicate.** Says `|Im(error z)|` is bounded
by a function-valued `errorBound : ℂ → ℝ` on the `[2π, 10]` adaptive region. -/
def lowTErrorControlled
    (error : ℂ → ℂ)
    (errorBound : ℂ → ℝ) : Prop :=
  ∀ {z : ℂ} {T : ℝ},
    2 * Real.pi ≤ T →
    T ≤ 10 →
    0 < z.im →
    2 * (1 + |z.re| + z.im) ≤ T →
      |(error z).im| ≤ errorBound z

/-- **Parameterized low residual explicit bound** —
`closedFormFirstZeroErrorBound` at user-supplied first-zero parameters
`(T, γ₁, D)`. The §CCLXXVII constant-parameter `lowResidualExplicitBound`
is the `(2π, 14, 1/2)` specialization (definitionally). -/
noncomputable def lowResidualExplicitBoundAt
    (T gamma1 D : ℝ) (z : ℂ) : ℝ :=
  closedFormFirstZeroErrorBound z.im T gamma1 D

/-- ⭐ **PROVED — low `T`-parametric region ⟹ low compact region.** -/
lemma lowCompactRegion_of_lowT
    {z : ℂ} {T : ℝ}
    (_hTlo : 2 * Real.pi ≤ T)
    (hThi : T ≤ 10)
    (hy : 0 < z.im)
    (hregime : 2 * (1 + |z.re| + z.im) ≤ T) :
    lowCompactRegion z :=
  ⟨hy, le_trans hregime hThi⟩

/-- 📦 **`LowMarginDominatesExplicitBoundAt T γ₁ D M`** —
parameterized analogue of §CCLXXVII `LowMarginDominatesExplicitBound`. -/
def LowMarginDominatesExplicitBoundAt
    (T gamma1 D : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop :=
  ∀ z : ℂ,
    lowCompactRegion z →
    lowResidualExplicitBoundAt T gamma1 D z ≤ -(M.model z).im

/-- 📦 **`LowExplicitArithmeticBoundAt T γ₁ D`** — parameterized
analogue of §CCLXXVIII `LowExplicitArithmeticBound`. Pure arithmetic
inequality between the parameterized closed-form residual bound and
the model-side `simpleCloudSum + smoothTailRationalLowerBoundAbs(...,10)`
lower bound. The smooth inner cutoff is fixed at `10`, the forced
choice on the low compact region. -/
def LowExplicitArithmeticBoundAt (T gamma1 D : ℝ) : Prop :=
  ∀ z : ℂ,
    lowCompactRegion z →
    lowResidualExplicitBoundAt T gamma1 D z
      ≤ simpleCloudSum zeros100ceil z.re z.im
        + smoothTailRationalLowerBoundAbs z.re z.im 10

/-- 📦 **`LowExplicitArithmeticBoundNorm_11_14_half`** — y-normalized
arithmetic obligation. Removes the y-scaling and reduces the problem
to a single constant inequality on the compact box. -/
def LowExplicitArithmeticBoundNorm_11_14_half : Prop :=
  ∀ z : ℂ,
    lowCompactRegion z →
    lowArithConst_11_14_half
      ≤ simpleCloudSumNorm zeros100ceil z.re z.im
        + smoothTailRationalLowerBoundAbsNorm z.re z.im 10

/-- ⭐ **PROVED — `x² + y² ≤ 16` on the low compact region.** Follows
from `(|x| + y)² ≤ 16` and dropping the non-negative cross term `2|x|y`. -/
lemma lowCompactRegion_sq_re_add_sq_im_le_16
    {z : ℂ} (hz : lowCompactRegion z) :
    z.re ^ 2 + z.im ^ 2 ≤ 16 := by
  have hy : 0 < z.im := hz.1
  have h_sum : 2 * (1 + |z.re| + z.im) ≤ 10 := hz.2
  have h_xy : |z.re| + z.im ≤ 4 := by linarith
  have h_abs_nn : (0 : ℝ) ≤ |z.re| := abs_nonneg _
  have h_y_nn : (0 : ℝ) ≤ z.im := le_of_lt hy
  have h_sq_re : z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
  rw [h_sq_re]
  nlinarith [sq_nonneg (|z.re| + z.im), h_abs_nn, h_y_nn, h_xy,
             mul_nonneg h_abs_nn h_y_nn]

/-- 🌟 **PROVED — rational inequality** `lowArithConst ≤ cloud + smooth`. -/
theorem lowArithConst_11_14_half_le_cloudLBConst_add_smoothLBConst :
    lowArithConst_11_14_half ≤ cloudLBConst + smoothLBConst := by
  unfold lowArithConst_11_14_half cloudLBConst smoothLBConst
  simp only [zeros100ceil, List.map_cons, List.map_nil,
             List.sum_cons, List.sum_nil]
  norm_num

/-- 🌟 **PROVED — pass-through `FirstZeroDirectBandCertificate`** from
`M` and `(A, B, γ₁)` constraints. No analytic input required: `cert` is
`le_refl` because `errorBound = -Im(model)` by definition. -/
noncomputable def firstZeroDirectBandCertificate_pass_through
    (M : CloudDensityTailModelDecomposition)
    (A B gamma1 : ℝ)
    (hA_ge_two_pi : 2 * Real.pi ≤ A)
    (hA_le_B : A ≤ B)
    (hB_lt_gamma1 : B < gamma1) :
    FirstZeroDirectBandCertificate where
  A := A
  B := B
  gamma1 := gamma1
  A_ge_two_pi := hA_ge_two_pi
  A_le_B := hA_le_B
  B_lt_gamma1 := hB_lt_gamma1
  model := M.model
  errorBound := firstZeroDirectErrorBoundCandidate M
  cert := by
    intro z T _ _ _ _
    exact le_refl _

/-- 🌟 **PROVED — Generic low-T error margin** via `FirstZeroDirectBandCertificate`.
Chains the IBP-side error control (`herr`) with the certificate's
model-margin domination (`F.cert`), BOTH using `F.errorBound z`. -/
theorem lowT_errorMargin_of_firstZeroDirect
    {M : CloudDensityTailModelDecomposition}
    {error : ℂ → ℂ}
    (F : FirstZeroDirectBandCertificate)
    (hF_A : F.A = 2 * Real.pi)
    (hF_B : F.B = 10)
    (hF_model : F.model = M.model)
    (herr : lowTErrorControlled error F.errorBound)
    {z : ℂ} {T : ℝ}
    (hT2pi : 2 * Real.pi ≤ T)
    (hT10 : T ≤ 10)
    (hy : 0 < z.im)
    (hreg : 2 * (1 + |z.re| + z.im) ≤ T) :
    |(error z).im| ≤ -(M.model z).im := by
  have herr_bound : |(error z).im| ≤ F.errorBound z :=
    herr hT2pi hT10 hy hreg
  have hA : F.A ≤ T := by rw [hF_A]; exact hT2pi
  have hB : T ≤ F.B := by rw [hF_B]; exact hT10
  have hcert : F.errorBound z ≤ -(F.model z).im :=
    F.cert z T hA hB hy hreg
  rw [hF_model] at hcert
  exact le_trans herr_bound hcert

/-- 🌟🌟 **PROVED — low-band `LocalXiCloudDensityErrorPackage`** from a
`FirstZeroDirectBandCertificate` matched to `M.model` on `[2π, 10]`
and a user-supplied `error` with global decomposition + IBP-side
`lowTErrorControlled`. Does not inhabit the underlying first-zero
certificate — that's the genuine analytic obligation. -/
noncomputable def lowLocalPackage_of_firstZeroDirect
    (M : CloudDensityTailModelDecomposition)
    (hmodelAnti : AntiHerglotzUHP M.model)
    (error : ℂ → ℂ)
    (hdecomp : ∀ z : ℂ,
        logDerivativeResponse XiPullback z = M.model z + error z)
    (F : FirstZeroDirectBandCertificate)
    (hF_A : F.A = 2 * Real.pi) (hF_B : F.B = 10)
    (hF_model : F.model = M.model)
    (hlow : lowTErrorControlled error F.errorBound) :
    LocalXiCloudDensityErrorPackage where
  model := M.model
  error := error
  region := lowRegion
  decomp := fun z _ => hdecomp z
  modelAnti := hmodelAnti
  errorMargin := by
    intro z hreg hz
    obtain ⟨T, hT2pi, hT10, hregime⟩ := hreg
    exact lowT_errorMargin_of_firstZeroDirect
      (M := M) (error := error)
      F hF_A hF_B hF_model hlow hT2pi hT10 hz hregime

/-- 📦 **Guarded parameterized low explicit data.** Same as
`XiLowResidualExplicitDataAt` but only at `XiPullback z ≠ 0`. -/
structure XiLowResidualExplicitDataAtAwayFromZeros
    (T gamma1 D : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop where
  residual_bound :
    ∀ z : ℂ,
      lowCompactRegion z →
      XiPullback z ≠ 0 →
      |(xiResidualError M z).im| ≤ lowResidualExplicitBoundAt T gamma1 D z

/-- 📦 **`LowExplicitArithmeticBound_11_14_half`** — Path B model arithmetic
Prop. Pure rational/log inequality on the compact low region. Worst-case
margin `≈ 9.7×10⁻³` at `(x, y) = (0, 4)`. -/
abbrev LowExplicitArithmeticBound_11_14_half : Prop :=
  LowExplicitArithmeticBoundAt 11 14 (1 / 2)

/-- 📦 **Guarded `XiResidualLowIBPRepresentationAt`.** -/
structure XiResidualLowIBPRepresentationAtAwayFromZeros
    (T gamma1 D : ℝ) (M : CloudDensityTailModelDecomposition) : Prop where
  residual_low_ibp :
    ∀ z : ℂ,
      lowCompactRegion z →
      XiPullback z ≠ 0 →
      |(xiResidualError M z).im|
        ≤ closedFormFirstZeroErrorBound z.im T gamma1 D

/-- 📦 **Guarded `XiLowResidualFiniteIBPDomination`.** -/
structure XiLowResidualFiniteIBPDominationAwayFromZeros
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop where
  residual_le_finite_ibp :
    ∀ z : ℂ,
      lowCompactRegion z →
      XiPullback z ≠ 0 →
      |(xiResidualError M z).im|
        ≤ |lowFirstZeroBoundaryTerm Dzero T0 z.re z.im 11|

/-- ⭐ **PROVED — Helper: `simpleCloudSum` admissible-T bound.** -/
lemma simpleCloudSum_ge_admissible_T_bound
    (zeros : List ℝ) {x y T : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y)
    (hreg : 2 * (1 + x + y) ≤ T) :
    2 * y * cloudK_T zeros T ≤ simpleCloudSum zeros x y := by
  have hy0 : 0 ≤ y := le_of_lt hy
  have hbox : x^2 + y^2 ≤ (T / 2 - 1)^2 :=
    x2_add_y2_le_T_half_sub_one_sq hx hy0 hreg
  exact simpleCloudSum_ge_T_box_bound zeros x y (T / 2 - 1) hbox hy

/-- ⭐ **PROVED — Helper 5: affine LB for `zeroDensityRho` on `[12, 13]`.**
Direct division of the log bound by `2π`. -/
lemma zeroDensityRho_ge_affine_12_13
    {T : ℝ} (hT12 : 12 ≤ T) (hT13 : T ≤ 13) :
    ((2 / 5 : ℝ) + (T - 12) / 10) / (2 * Real.pi)
      ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_affine_12_13 hT12 hT13
  -- Goal: ((2/5) + (T-12)/10) / (2π) ≤ (1/(2π)) · log(T/(2π))
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[10, 12]`.** -/
lemma zeroDensityRho_ge_const_10_12
    {T : ℝ} (hT10 : 10 ≤ T) (hT12 : T ≤ 12) :
    ((9 / 25 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_const_10_12 hT10 hT12
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `cloudK_T zeros25ceil T ≥ 37/2500`** on `[12, 13]`.
Termwise comparison via `one_div_Tbox_le_one_div_12_13_of_gamma_sq_pos`
+ the static rational sum bound. -/
lemma cloudK_T_zeros25ceil_ge_const_12_13
    {T : ℝ} (hT12 : 12 ≤ T) (hT13 : T ≤ 13) :
    cloudK12_const ≤ cloudK_T zeros25ceil T := by
  have h_static := cloudK12_const_le_zeros25ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros25ceil.map (fun γ : ℝ => 1 / (((11 / 2 : ℝ)^2) + γ^2))).sum
        ≤ (zeros25ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    exact one_div_Tbox_le_one_div_12_13 hT12 hT13
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros25ceil T ≥ 37/2500`** on `[10, 12]`. -/
lemma cloudK_T_zeros25ceil_ge_const_10_12
    {T : ℝ} (hT10 : 10 ≤ T) (hT12 : T ≤ 12) :
    cloudK10_const ≤ cloudK_T zeros25ceil T := by
  have h_static := cloudK10_const_le_zeros25ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros25ceil.map (fun γ : ℝ => 1 / (((5 : ℝ)^2) + γ^2))).sum
        ≤ (zeros25ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    exact one_div_Tbox_le_one_div_10_12 hT10 hT12
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[13, 14]`.** -/
lemma zeroDensityRho_ge_const_13_14
    {T : ℝ} (hT13 : 13 ≤ T) (hT14 : T ≤ 14) :
    ((1 / 2 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_const_13_14 hT13 hT14
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 3593/200000`** on `[13, 14]`. -/
lemma cloudK_T_zeros100ceil_ge_const_13_14
    {T : ℝ} (hT13 : 13 ≤ T) (hT14 : T ≤ 14) :
    cloudK13_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK13_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((6 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 6)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[14, 19]`.** -/
lemma zeroDensityRho_ge_const_14_19
    {T : ℝ} (hT14 : 14 ≤ T) (hT19 : T ≤ 19) :
    ((3 / 4 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_const_14_19 hT14 hT19
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 171/10000`** on `[14, 19]`. -/
lemma cloudK_T_zeros100ceil_ge_const_14_19
    {T : ℝ} (hT14 : 14 ≤ T) (hT19 : T ≤ 19) :
    cloudK14_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK14_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((17 / 2 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 17/2)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[80, 140]`.** -/
lemma zeroDensityRho_ge_const_80_140
    {T : ℝ} (hT80 : 80 ≤ T) (hT140 : T ≤ 140) :
    ((2 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_const_80_140 hT80 hT140
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 57/10000`** on `[80, 140]`. -/
lemma cloudK_T_zeros100ceil_ge_const_80_140
    {T : ℝ} (hT80 : 80 ≤ T) (hT140 : T ≤ 140) :
    cloudK80_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK80_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((69 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 69)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — Affine LB for `zeroDensityRho` on `[19, 32]`.** -/
lemma zeroDensityRho_ge_affine_19_32
    {T : ℝ} (hT19 : 19 ≤ T) (hT32 : T ≤ 32) :
    logAffine_19_32 T / (2 * Real.pi) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_affine_19_32 hT19 hT32
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `tailK19_rat T ≤ tailK_19_32 T` on `[19, 32]`.** -/
lemma tailK19_rat_le_tailK_19_32
    {T : ℝ} (hT19 : 19 ≤ T) (_hT32 : T ≤ 32) :
    tailK19_rat T ≤ tailK_19_32 T := by
  unfold tailK19_rat tailK_19_32 logAffine_19_32
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have hT_pos : 0 < T := by linarith
  have h_pi_inv : (7 / 44 : ℝ) ≤ 1 / (2 * Real.pi) :=
    one_div_two_pi_ge_seven_fortyfour
  have h_aff_nn : (0 : ℝ) ≤ (11 / 10 : ℝ) + (T - 19) / 26 := by linarith
  have h_factor_nn : (0 : ℝ) ≤ (22 / 15 : ℝ) * ((11 / 10 : ℝ) + (T - 19) / 26) := by
    positivity
  have h_step1 :
      (22 / 15 : ℝ) * ((11 / 10 : ℝ) + (T - 19) / 26) * (7 / 44)
        ≤ (22 / 15 : ℝ) * ((11 / 10 : ℝ) + (T - 19) / 26) * (1 / (2 * Real.pi)) :=
    mul_le_mul_of_nonneg_left h_pi_inv h_factor_nn
  have h_form_eq :
      (22 / 15 : ℝ) * (((11 / 10 : ℝ) + (T - 19) / 26) / (2 * Real.pi)) / T
        = (22 / 15 : ℝ) * ((11 / 10 : ℝ) + (T - 19) / 26) * (1 / (2 * Real.pi)) / T := by
    ring
  rw [h_form_eq]
  apply div_le_div_of_nonneg_right h_step1 (le_of_lt hT_pos)

/-- ⭐ **PROVED — `tailK19_rat` is anti-monotone in `T`** on `[19, 32]`. -/
lemma tailK19_rat_antitone_T {T₁ T₂ : ℝ}
    (hT₁_19 : 19 ≤ T₁) (_hT₂_32 : T₂ ≤ 32) (h_T_le : T₁ ≤ T₂) :
    tailK19_rat T₂ ≤ tailK19_rat T₁ := by
  unfold tailK19_rat logAffine_19_32
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₂_pos : 0 < T₂ := by linarith
  rw [div_le_div_iff₀ hT₂_pos hT₁_pos]
  nlinarith [h_T_le, hT₁_19]

/-- ⭐ **PROVED — Numerical check for piece [19, 19.5].**
At T_hi = 19.5: 17/19² ≤ 2·cloudK_T zeros100ceil (39/2) + tailK19_rat (39/2). -/
lemma scalar_19_32_piece1_num :
    (17 : ℝ) / (19 : ℝ)^2
      ≤ 2 * cloudK_T zeros100ceil (39/2 : ℝ) + tailK19_rat (39/2 : ℝ) := by
  unfold cloudK_T tailK19_rat logAffine_19_32 zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — Numerical check for piece [19.5, 22].** -/
lemma scalar_19_32_piece2_num :
    (17 : ℝ) / (39/2 : ℝ)^2
      ≤ 2 * cloudK_T zeros100ceil (22 : ℝ) + tailK19_rat (22 : ℝ) := by
  unfold cloudK_T tailK19_rat logAffine_19_32 zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — Numerical check for piece [22, 32].** -/
lemma scalar_19_32_piece3_num :
    (17 : ℝ) / (22 : ℝ)^2
      ≤ 2 * cloudK_T zeros100ceil (32 : ℝ) + tailK19_rat (32 : ℝ) := by
  unfold cloudK_T tailK19_rat logAffine_19_32 zeros100ceil
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  norm_num

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[48, 80]`.** -/
lemma zeroDensityRho_ge_const_48_80
    {T : ℝ} (hT48 : 48 ≤ T) (_hT80 : T ≤ 80) :
    ((2 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_2_of_ge_48 hT48
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 9/1000`** on `[64, 80]`. -/
lemma cloudK_T_zeros100ceil_ge_const_64_80
    {T : ℝ} (hT64 : 64 ≤ T) (hT80 : T ≤ 80) :
    cloudK64_80_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK64_80_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((39 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 39)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 21/2000`** on `[56, 64]`. -/
lemma cloudK_T_zeros100ceil_ge_const_56_64
    {T : ℝ} (hT56 : 56 ≤ T) (hT64 : T ≤ 64) :
    cloudK56_64_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK56_64_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((31 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 31)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 57/5000`** on `[54, 56]`. -/
lemma cloudK_T_zeros100ceil_ge_const_54_56
    {T : ℝ} (hT54 : 54 ≤ T) (hT56 : T ≤ 56) :
    cloudK54_56_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK54_56_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((27 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 27)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 29/2500`** on `[50, 54]`. -/
lemma cloudK_T_zeros100ceil_ge_const_50_54
    {T : ℝ} (hT50 : 50 ≤ T) (hT54 : T ≤ 54) :
    cloudK50_54_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK50_54_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((26 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 26)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 3/250`** on `[49, 50]`. -/
lemma cloudK_T_zeros100ceil_ge_const_49_50
    {T : ℝ} (hT49 : 49 ≤ T) (hT50 : T ≤ 50) :
    cloudK49_50_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK49_50_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((24 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 24)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — `cloudK_T zeros100ceil T ≥ 61/5000`** on `[48, 49]`. -/
lemma cloudK_T_zeros100ceil_ge_const_48_49
    {T : ℝ} (hT48 : 48 ≤ T) (hT49 : T ≤ 49) :
    cloudK48_49_const ≤ cloudK_T zeros100ceil T := by
  have h_static := cloudK48_49_const_le_zeros100ceil_sum
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map (fun γ : ℝ => 1 / (((47 / 2 : ℝ)^2) + γ^2))).sum
        ≤ (zeros100ceil.map (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    apply one_div_Tbox_le_one_div_of_box (B := 47/2)
    · linarith
    · linarith
    · linarith
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — cloud-K T-box monotonicity** specialized helper. -/
lemma cloudK_T_zeros100ceil_ge_const_of_box
    {K B T : ℝ}
    (h_static :
      K ≤ (zeros100ceil.map
        (fun γ : ℝ => 1 / (B^2 + γ^2))).sum)
    (hlo : 0 ≤ T / 2 - 1)
    (hhi : T / 2 - 1 ≤ B)
    (hpos : 0 < T / 2 - 1) :
    K ≤ cloudK_T zeros100ceil T := by
  unfold cloudK_T
  have h_sum_le :
      (zeros100ceil.map
        (fun γ : ℝ => 1 / (B^2 + γ^2))).sum
        ≤
      (zeros100ceil.map
        (fun γ : ℝ => 1 / (((T / 2 - 1)^2) + γ^2))).sum := by
    apply List.sum_le_sum
    intro a _ha
    exact one_div_Tbox_le_one_div_of_box hlo hhi hpos
  linarith [h_static, h_sum_le]

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[32, 36]`.** -/
lemma zeroDensityRho_ge_const_32_36
    {T : ℝ} (hT32 : 32 ≤ T) (hT36 : T ≤ 36) :
    ((8 / 5 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have h_2pi_pos : 0 < 2 * Real.pi := by linarith
  have h_log_ge := log_T_over_2pi_ge_const_32_36 hT32 hT36
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right h_log_ge (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — Constant LB for `zeroDensityRho` on `[36, 48]`.** -/
lemma zeroDensityRho_ge_const_36_48
    {T : ℝ} (hT36 : 36 ≤ T) :
    ((5 / 3 : ℝ) / (2 * Real.pi)) ≤ zeroDensityRho T := by
  unfold zeroDensityRho
  have h_2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog := log_T_over_2pi_ge_5_3_of_ge_36 hT36
  rw [show (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
        = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) by ring]
  exact div_le_div_of_nonneg_right hlog (le_of_lt h_2pi_pos)

/-- ⭐ **PROVED — `∫ trueKernelLogMajorant = primitive sub`** via FTC. -/
lemma trueKernelLogMajorant_integral_eq_sub
    (C D T X : ℝ) (hT : 0 < T) (hTX : T ≤ X) :
    (∫ u in T..X, trueKernelLogMajorant C D u)
      = trueKernelLogMajorantPrimitive C D X
        - trueKernelLogMajorantPrimitive C D T := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hTX] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hT hu.1
    exact hasDerivAt_trueKernelLogMajorantPrimitive C D u hu_pos
  · exact trueKernelLogMajorant_intervalIntegrable C D T X hT hTX

/-- ⭐ **PROVED — adaptive `8y/T²` kernel bound** at the boundary.
On the adaptive regime `2(1 + |x| + y) ≤ T`,
`|pairedCauchyImKernel x y T| ≤ 8 · y / T²`. -/
lemma abs_pairedCauchyImKernel_adaptive_8
    {x y T : ℝ} (hy : 0 ≤ y) (h_reg : 2 * (1 + |x| + y) ≤ T) :
    |pairedCauchyImKernel x y T| ≤ 8 * y / T ^ 2 := by
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  have hT_pos : 0 < T := by linarith
  have h_x_lt_T : |x| < T := by linarith
  have h_kbnd : |pairedCauchyImKernel x y T| ≤ 2 * y / (T - |x|) ^ 2 :=
    abs_pairedCauchyImKernel_le_quadratic_tail x y T hy h_x_lt_T
  have h_T_minus_x_ge : T / 2 ≤ T - |x| := by linarith
  have h_T_minus_x_nn : (0 : ℝ) ≤ T / 2 := by linarith
  have h_T_minus_x_pos : 0 < T - |x| := by linarith
  have h_sq_ge : (T / 2) ^ 2 ≤ (T - |x|) ^ 2 :=
    pow_le_pow_left₀ h_T_minus_x_nn h_T_minus_x_ge 2
  have h_half_sq_eq : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
  rw [h_half_sq_eq] at h_sq_ge
  have h_sq_pos : 0 < (T - |x|) ^ 2 := pow_pos h_T_minus_x_pos 2
  have h_T_sq_pos : 0 < T ^ 2 := by positivity
  have h_target : 2 * y / (T - |x|) ^ 2 ≤ 8 * y / T ^ 2 := by
    rw [div_le_div_iff₀ h_sq_pos h_T_sq_pos]
    nlinarith [h_sq_ge, hy]
  linarith

/-- 🌟 **PROVED — cloud-sum norm lower bound** on the low compact region. -/
theorem simpleCloudSumNorm_zeros100ceil_lower_bound
    {z : ℂ} (hz : lowCompactRegion z) :
    cloudLBConst ≤ simpleCloudSumNorm zeros100ceil z.re z.im := by
  unfold cloudLBConst simpleCloudSumNorm
  have hy : 0 < z.im := hz.1
  have hxy : z.re ^ 2 + z.im ^ 2 ≤ 16 :=
    lowCompactRegion_sq_re_add_sq_im_le_16 hz
  exact list_sum_le_sum_of_pointwise
    (fun γ _ => simpleCloudSumNorm_term_lower hxy hy)

/-- 🌟🌟 **PROVED — uniform smooth lower bound** on the low compact
region: `smoothLBConst ≤ smoothTailRationalLowerBoundAbsNorm z.re z.im 10`. -/
theorem smoothTailRationalLowerBoundAbsNorm_uniform_lowBox
    {z : ℂ} (hz : lowCompactRegion z) :
    smoothLBConst
      ≤ smoothTailRationalLowerBoundAbsNorm z.re z.im 10 := by
  unfold smoothLBConst smoothTailRationalLowerBoundAbsNorm
  have hy : 0 < z.im := hz.1
  have hxy : z.re ^ 2 + z.im ^ 2 ≤ 16 :=
    lowCompactRegion_sq_re_add_sq_im_le_16 hz
  have h_rho := zeroDensityRho_10_ge_259_div_3586
  have h_factor := smoothKernelNormFactor_ge_five_div_twentyNine hy hxy
  have h_rho_nn : (0 : ℝ) ≤ 259 / 3586 := by norm_num
  have h_factor_nn : (0 : ℝ) ≤ 5 / 29 := by norm_num
  have h_rho_nn' : (0 : ℝ) ≤ zeroDensityRho 10 := le_trans h_rho_nn h_rho
  exact mul_le_mul h_rho h_factor h_factor_nn h_rho_nn'

/-- 📦 **Guarded `XiLowResidualExplicitData_11_14_half`.** -/
abbrev XiLowResidualExplicitData_11_14_halfAwayFromZeros
    (M : CloudDensityTailModelDecomposition) : Prop :=
  XiLowResidualExplicitDataAtAwayFromZeros 11 14 (1 / 2) M

/-- 📦 **Guarded `XiLowFirstZeroResidualBridge`.** -/
structure XiLowFirstZeroResidualBridgeAwayFromZeros
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop where
  residual_low_firstZero :
    XiLowResidualExplicitDataAtAwayFromZeros 11 14 (1 / 2) M

/-- ⭐ **PROVED — guarded explicit data from guarded IBP representation.** -/
theorem XiLowResidualExplicitDataAtAwayFromZeros_of_lowIBPAt
    {T gamma1 D : ℝ} {M : CloudDensityTailModelDecomposition}
    (H : XiResidualLowIBPRepresentationAtAwayFromZeros T gamma1 D M) :
    XiLowResidualExplicitDataAtAwayFromZeros T gamma1 D M :=
  ⟨H.residual_low_ibp⟩

/-- 🌟🌟🌟 **PROVED — bridge from normalized to original `HlowArith`.**
Multiplies the normalized inequality by `y > 0` to recover the
y-scaled form. -/
theorem LowExplicitArithmeticBound_11_14_half_of_norm
    (h : LowExplicitArithmeticBoundNorm_11_14_half) :
    LowExplicitArithmeticBound_11_14_half := by
  intro z hz
  have hy : 0 < z.im := hz.1
  have h_norm := h z hz
  -- Rewrite LHS and RHS in y-factored form
  change lowResidualExplicitBoundAt 11 14 (1 / 2) z
        ≤ simpleCloudSum zeros100ceil z.re z.im
          + smoothTailRationalLowerBoundAbs z.re z.im 10
  change closedFormFirstZeroErrorBound z.im 11 14 (1 / 2)
        ≤ simpleCloudSum zeros100ceil z.re z.im
          + smoothTailRationalLowerBoundAbs z.re z.im 10
  rw [closedFormFirstZeroErrorBound_11_14_half_eq_y_mul_const,
      simpleCloudSum_eq_y_mul_norm,
      smoothTailRationalLowerBoundAbs_eq_y_mul_norm]
  have h_combine :
      z.im * simpleCloudSumNorm zeros100ceil z.re z.im
        + z.im * smoothTailRationalLowerBoundAbsNorm z.re z.im 10
        = z.im * (simpleCloudSumNorm zeros100ceil z.re z.im
                  + smoothTailRationalLowerBoundAbsNorm z.re z.im 10) := by
    ring
  rw [h_combine]
  exact mul_le_mul_of_nonneg_left h_norm (le_of_lt hy)

end OverflowResidueRH
