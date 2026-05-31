/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import RiemannHypothesis.ExplicitFormula.IntegrationByParts
import RiemannHypothesis.ExplicitFormula.Stieltjes
import RiemannHypothesis.XiDecomposition.Model
import RiemannHypothesis.XiDecomposition.Residual
import RiemannHypothesis.XiDecomposition.ErrorBounds
import RiemannHypothesis.ZeroCounting.Backlund

/-!
# High-height region of the explicit-formula error band

The high band `T ≥ 140` of the adaptive `[10, 140]`-and-above split for the
explicit-formula S-error estimate. Packages the high-region predicate, the
admissible adaptive-`T` witness, the closed-form high-`T` bound, and the
`upperHalfPoint` coordinate encoding.

## Main definitions

* `highComplementRegion z` — the complement (within the open UHP) of the adaptive
  mid-band.
* `upperHalfPoint x y` — the complex number `x + I·y`.
* `highTClosedFormBound y T` — the deterministic high-`T` closed-form bound.

## Main results

* `exists_highT` — an admissible adaptive `T ≥ 140` exists for any UHP point.
-/

namespace OverflowResidueRH

open Complex
open Filter
open scoped Topology

/-- **High-region predicate.** The complement (within the open upper
half-plane) of the adaptive mid-band: equivalent to
`140 < 2 * (1 + |z.re| + z.im)` (via §CCXLIX.4 `midRegion_iff_le_140`).
Designed so that
`lowMidHighCover_of_high_complement` discharges the three-way cover
for the package built below. -/
def highComplementRegion (z : ℂ) : Prop :=
  ¬ ∃ T : ℝ, 10 ≤ T ∧ T ≤ 140 ∧ 2 * (1 + |z.re| + z.im) ≤ T

/-- **`upperHalfPoint x y`** — convenience for the complex number
`x + I·y`, used as a uniform encoding so that the bridge theorems can
quantify cleanly over real coordinates `(x, y)` while landing in `ℂ`. -/
noncomputable def upperHalfPoint (x y : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (y : ℂ)

/-- **Deterministic high-`T` closed-form bound.** At all `T ≥ 140` we know
the closed form at `(C, D) = (1/2, 49/20)` is dominated by
`smoothTailRationalLowerBoundAbs`, which in turn is bounded by `-Im(densityTail)`. -/
noncomputable def highTClosedFormBound (y T : ℝ) : ℝ :=
  closedFormSErrorBoundCD (1 / 2) (49 / 20) y T

/-- ⭐ **PROVED — admissible adaptive `T ≥ 140` for any UHP point.**
Take `T := max 140 (2 * (1 + |z.re| + z.im))`. Works regardless of
whether `z` is in the high-region complement; this lemma is what makes
the high-band `errorMargin` chain go through. -/
lemma exists_highT (z : ℂ) :
    ∃ T : ℝ, 140 ≤ T ∧ 2 * (1 + |z.re| + z.im) ≤ T :=
  ⟨max 140 (2 * (1 + |z.re| + z.im)),
    le_max_left _ _, le_max_right _ _⟩

/-- **High-`T` closed-form error control.** The IBP/large-T-side
hypothesis: `|Im(error z)| ≤ highTClosedFormBound z.im T` on `[140, ∞)`. -/
def highTErrorControlled (error : ℂ → ℂ) : Prop :=
  ∀ {z : ℂ} {T : ℝ},
    140 ≤ T →
    0 < z.im →
    2 * (1 + |z.re| + z.im) ≤ T →
      |(error z).im| ≤ highTClosedFormBound z.im T

/-- **High-`T` error control, only away from zeros of `XiPullback`.**
The guarded version of `highTErrorControlled`. Discharging this
predicate does *not* require any claim about `|Im(error z)|` at
hypothetical UHP zeros of Ξ — exactly the points where the totalization
`logDerivativeResponse XiPullback z = 0` would force an unprovable
equality with the certificate's strict-slack bound. -/
def highTErrorControlledAwayFromZeros (error : ℂ → ℂ) : Prop :=
  ∀ {z : ℂ} {T : ℝ},
    140 ≤ T →
    0 < z.im →
    2 * (1 + |z.re| + z.im) ≤ T →
    XiPullback z ≠ 0 →
      |(error z).im| ≤ highTClosedFormBound z.im T

/-- ⭐ **PROVED — `upperHalfPoint` recovers any complex number from
its components.** Lets the bridge theorems written in `(x, y)`-form
specialize directly to a complex `z` via `z.re, z.im`. -/
lemma upperHalfPoint_re_im (z : ℂ) : upperHalfPoint z.re z.im = z := by
  unfold upperHalfPoint
  apply Complex.ext <;> simp

/-- ⭐ **PROVED — UHP non-vanishing of `z - u`.** The
denominator `upperHalfPoint x y - (u : ℂ)` is non-zero for every
real `u` (its imaginary part is `y ≠ 0`). -/
lemma upperHalfPoint_sub_real_ne_zero
    (x y u : ℝ) (hy : y ≠ 0) :
    upperHalfPoint x y - (u : ℂ) ≠ 0 := by
  intro h
  have him_eq : (upperHalfPoint x y - (u : ℂ)).im = 0 := by
    rw [h]; rfl
  have him_val : (upperHalfPoint x y - (u : ℂ)).im = y := by
    unfold upperHalfPoint
    simp
  rw [him_val] at him_eq
  exact hy him_eq

/-- ⭐ **PROVED — UHP non-vanishing of `z + u`.** -/
lemma upperHalfPoint_add_real_ne_zero
    (x y u : ℝ) (hy : y ≠ 0) :
    upperHalfPoint x y + (u : ℂ) ≠ 0 := by
  intro h
  have him_eq : (upperHalfPoint x y + (u : ℂ)).im = 0 := by
    rw [h]; rfl
  have him_val : (upperHalfPoint x y + (u : ℂ)).im = y := by
    unfold upperHalfPoint
    simp
  rw [him_val] at him_eq
  exact hy him_eq

/-- ⭐ **PROVED — `‖UHP - u‖ ≥ u/2` when `u ≥ 2|x|`.** Lower bound on
the denominator of the first true-kernel term. -/
lemma upperHalfPoint_sub_real_norm_ge_half
    (x y u : ℝ) (hu : 2 * |x| ≤ u) :
    u / 2 ≤ ‖upperHalfPoint x y - (u : ℂ)‖ := by
  have h_re : (upperHalfPoint x y - (u : ℂ)).re = x - u := by
    simp [upperHalfPoint]
  have h_abs_x : |x| ≤ u / 2 := by linarith
  have hu_nn : 0 ≤ u := by linarith [abs_nonneg x]
  have h_x_upper : x ≤ u / 2 := le_trans (le_abs_self x) h_abs_x
  have h_nonneg : 0 ≤ u - x := by linarith
  have h_abs_eq : |x - u| = u - x := by
    rw [abs_sub_comm]
    exact abs_of_nonneg h_nonneg
  have h_abs_ge : u / 2 ≤ |x - u| := by
    rw [h_abs_eq]; linarith
  have h_norm_ge : |x - u| ≤ ‖upperHalfPoint x y - (u : ℂ)‖ := by
    have := Complex.abs_re_le_norm (upperHalfPoint x y - (u : ℂ))
    rw [h_re] at this
    exact this
  linarith

/-- ⭐ **PROVED — `‖UHP + u‖ ≥ u/2` when `u ≥ 2|x|`.** Lower bound on
the denominator of the second true-kernel term. -/
lemma upperHalfPoint_add_real_norm_ge_half
    (x y u : ℝ) (hu : 2 * |x| ≤ u) :
    u / 2 ≤ ‖upperHalfPoint x y + (u : ℂ)‖ := by
  have h_re : (upperHalfPoint x y + (u : ℂ)).re = x + u := by
    simp [upperHalfPoint]
  have h_abs_x : |x| ≤ u / 2 := by linarith
  have hu_nn : 0 ≤ u := by linarith [abs_nonneg x]
  have h_neg_x_le : -x ≤ |x| := neg_le_abs x
  have h_x_lower : -(u / 2) ≤ x := by linarith
  have h_nonneg : 0 ≤ x + u := by linarith
  have h_abs_eq : |x + u| = x + u := abs_of_nonneg h_nonneg
  have h_abs_ge : u / 2 ≤ |x + u| := by
    rw [h_abs_eq]; linarith
  have h_norm_ge : |x + u| ≤ ‖upperHalfPoint x y + (u : ℂ)‖ := by
    have := Complex.abs_re_le_norm (upperHalfPoint x y + (u : ℂ))
    rw [h_re] at this
    exact this
  linarith

/-- 📦 **Guarded high tail-limit.** -/
structure XiHighResidualAsTailLimitAwayFromZeros
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop where
  tendsto_high :
    ∀ {z : ℂ} {T : ℝ},
      140 ≤ T → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
      XiPullback z ≠ 0 →
      Tendsto
        (fun X : ℝ =>
          complexDensityTailPartial pairedCauchyComplexKernelTrue
            (fun u => finiteFluctuationPrimitive Dzero T0 u)
            T X z)
        Filter.atTop
        (𝓝 (xiResidualError M z))

/-- ⭐ **PROVED — `c = 22/15` scalar condition ⟹ closed-form domination
at `(C, D) = (1/2, 49/20)`** for `T ≥ 140`. -/
theorem largeTScalarConditionTwentyTwoFifteenths_implies_domination
    {x y T : ℝ}
    (hT140 : 140 ≤ T)
    (hy : 0 < y)
    (hadapt : 2 * (1 + |x| + y) ≤ T)
    (hscalar : largeTScalarMarginConditionTwentyTwoFifteenths T) :
    closedFormSErrorBoundCD (1 / 2 : ℝ) (49 / 20 : ℝ) y T
      ≤ smoothTailRationalLowerBoundAbs x y T := by
  have h_2pi_lt_140 : 2 * Real.pi < 140 := by
    have h_pi_lt : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hT2pi : 2 * Real.pi ≤ T := le_trans (le_of_lt h_2pi_lt_140) hT140
  have h_pi_pos : 0 < Real.pi := Real.pi_pos
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have hT2_pos : 0 < T^2 := by positivity
  have hy_nn : 0 ≤ y := le_of_lt hy
  rw [closedFormSErrorBoundCD_half_4920_eq hT_ne]
  unfold closedFormSErrorBoundHalf4920
  have h_yT2_nn : 0 ≤ y / T^2 := div_nonneg hy_nn (le_of_lt hT2_pos)
  have h_step2 :
      (y / T^2) * ((17 / 2) * Real.log T + 439 / 10)
        ≤ (y / T^2) *
            (((22 / 15) * T / (2 * Real.pi)) *
              Real.log (T / (2 * Real.pi))) :=
    mul_le_mul_of_nonneg_left hscalar h_yT2_nn
  have h_step3 :
      (y / T^2) *
          (((22 / 15) * T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)))
        = (22 / 15) * zeroDensityRho T * y / T := by
    unfold zeroDensityRho
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := ne_of_gt h_pi_pos
    field_simp
  rw [h_step3] at h_step2
  have h_geom :
      (22 / 15) * zeroDensityRho T * y / T
        ≤ smoothTailRationalLowerBoundAbs x y T :=
    smoothTailRationalLowerBoundAbs_ge_22_15 hT2pi hy hadapt
  linarith

end OverflowResidueRH
