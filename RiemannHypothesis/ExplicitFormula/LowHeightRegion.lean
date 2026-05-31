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
          + |lowFirstZeroDerivativeSide Dzero T0 z.re z.im 11 14|

end OverflowResidueRH
