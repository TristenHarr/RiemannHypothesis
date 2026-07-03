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

/-- 📦 **`ComplexTailImaginaryPartMatchesRealIBP`** — the kernel-specific
obligation: the complex tail partial's imaginary part agrees eventually
with the real IBP derivative-side partial. -/
structure ComplexTailImaginaryPartMatchesRealIBP
    (kernel : ℝ → ℂ → ℂ) (S : ℝ → ℝ) (x y T : ℝ) : Prop where
  finite_im_eq :
    ∀ᶠ X in Filter.atTop,
      (complexDensityTailPartial kernel S T X (upperHalfPoint x y)).im
        = derivativeSidePartial S x y T X

/-- **`ComplexKernelImCompatible kernel₁ kernel₂`** — pointwise
imaginary-part equality on UHP coordinates: the two complex kernels
agree on the imaginary axis where the bridge cares. -/
structure ComplexKernelImCompatible (kernel₁ kernel₂ : ℝ → ℂ → ℂ) : Prop where
  im_eq : ∀ (u x y : ℝ),
    (kernel₁ u (upperHalfPoint x y)).im
      = (kernel₂ u (upperHalfPoint x y)).im

/-- ⭐ **PROVED — pointwise Im of the wrapper kernel at `upperHalfPoint`.** -/
lemma pairedCauchyComplexKernelDeriv_im (u x y : ℝ) :
    (pairedCauchyComplexKernelDeriv u (upperHalfPoint x y)).im
      = pairedCauchyImKernelDeriv x y u := by
  unfold pairedCauchyComplexKernelDeriv
  have h1 : (upperHalfPoint x y).re = x := by simp [upperHalfPoint]
  have h2 : (upperHalfPoint x y).im = y := by simp [upperHalfPoint]
  rw [h1, h2]
  simp

/-- 🌟🌟 **PROVED — finite-X Im identity for the complex partial.**
For the wrapper kernel, the imaginary part of the complex partial
integral equals the real `derivativeSidePartial`:

  `Im (∫ u in T..X, kernel u (UHP) · (S u : ℂ))
      = ∫ u in T..X, S u · pairedCauchyImKernelDeriv x y u`.

Proof skeleton:
1. Pointwise: integrand = `((S u · realKernel : ℝ) : ℂ) · I`.
2. Pull `I` out via `intervalIntegral.integral_mul_const`.
3. Pull `ofReal` out via `intervalIntegral.integral_ofReal`.
4. `(((r : ℝ) : ℂ) · I).im = r` closes by `simp`. -/
lemma complexDensityTailPartial_im_eq_derivativeSidePartial
    (S : ℝ → ℝ) (x y T X : ℝ) :
    (complexDensityTailPartial
        pairedCauchyComplexKernelDeriv S T X (upperHalfPoint x y)).im
      = derivativeSidePartial S x y T X := by
  unfold complexDensityTailPartial derivativeSidePartial
  -- Step 1: pointwise simplification of integrand
  have hpoint : ∀ u : ℝ,
      pairedCauchyComplexKernelDeriv u (upperHalfPoint x y) * (S u : ℂ)
        = ((S u * pairedCauchyImKernelDeriv x y u : ℝ) : ℂ)
          * Complex.I := by
    intro u
    unfold pairedCauchyComplexKernelDeriv
    have h1 : (upperHalfPoint x y).re = x := by simp [upperHalfPoint]
    have h2 : (upperHalfPoint x y).im = y := by simp [upperHalfPoint]
    rw [h1, h2]
    push_cast
    ring
  -- Step 2: rewrite the interval integral via pointwise equality
  have hint :
      (∫ u in T..X,
          pairedCauchyComplexKernelDeriv u (upperHalfPoint x y) * (S u : ℂ))
        = ∫ u in T..X,
            ((S u * pairedCauchyImKernelDeriv x y u : ℝ) : ℂ)
              * Complex.I :=
    intervalIntegral.integral_congr (fun u _ => hpoint u)
  rw [hint]
  -- Step 3: pull `I` out via `integral_mul_const`
  rw [intervalIntegral.integral_mul_const]
  -- Step 4: pull `ofReal` out via `integral_ofReal`
  rw [intervalIntegral.integral_ofReal]
  -- Step 5: `(((r : ℝ) : ℂ) · I).im = r`
  simp

/-- 🌟🌟 **PROVED — continuity of the true complex kernel in `u`.**
At fixed `z = upperHalfPoint x y` with `y ≠ 0`, the map
`u ↦ pairedCauchyComplexKernelTrue u z` is continuous on `ℝ`. The
denominators `(z ± u)²` never vanish (Im is `y ≠ 0`), so division is
well-defined and continuous. -/
lemma continuous_pairedCauchyComplexKernelTrue_u
    (x y : ℝ) (hy : y ≠ 0) :
    Continuous fun u : ℝ =>
      pairedCauchyComplexKernelTrue u (upperHalfPoint x y) := by
  unfold pairedCauchyComplexKernelTrue
  refine Continuous.sub ?_ ?_
  · apply Continuous.div₀ continuous_const
    · exact (continuous_const.sub Complex.continuous_ofReal).pow 2
    · intro u
      exact pow_ne_zero 2 (upperHalfPoint_sub_real_ne_zero x y u hy)
  · apply Continuous.div₀ continuous_const
    · exact (continuous_const.add Complex.continuous_ofReal).pow 2
    · intro u
      exact pow_ne_zero 2 (upperHalfPoint_add_real_ne_zero x y u hy)

/-- ⭐ **PROVED — pointwise factorization of wrapper integrand.**
The §CCXVI wrapper kernel integrand at `upperHalfPoint x y` equals
`((real integrand : ℝ) : ℂ) · I`. -/
lemma pairedDerivWrapper_integrand_eq_ofReal_mul_I
    (S : ℝ → ℝ) (x y u : ℝ) :
    pairedCauchyComplexKernelDeriv u (upperHalfPoint x y) * (S u : ℂ)
      = ((S u * pairedCauchyImKernelDeriv x y u : ℝ) : ℂ) * Complex.I := by
  unfold pairedCauchyComplexKernelDeriv
  have h1 : (upperHalfPoint x y).re = x := by simp [upperHalfPoint]
  have h2 : (upperHalfPoint x y).im = y := by simp [upperHalfPoint]
  rw [h1, h2]
  push_cast
  ring

/-- 🌟🌟 **PROVED — true-kernel `8/u²` bound for `u ≥ 2|x|`.**
Triangle inequality on `1/(z-u)² - 1/(z+u)²` plus the per-term `4/u²`
bound from `norm_inv_sq_le_four_div_sq_of_norm_ge_half`. -/
lemma norm_pairedCauchyComplexKernelTrue_le_eight_div_sq
    (x y u : ℝ) (hu_pos : 0 < u) (hu_large : 2 * |x| ≤ u) :
    ‖pairedCauchyComplexKernelTrue u (upperHalfPoint x y)‖
      ≤ 8 / u^2 := by
  unfold pairedCauchyComplexKernelTrue
  have hsub :=
    norm_inv_sq_le_four_div_sq_of_norm_ge_half
      (w := upperHalfPoint x y - (u : ℂ)) hu_pos
      (upperHalfPoint_sub_real_norm_ge_half x y u hu_large)
  have hadd :=
    norm_inv_sq_le_four_div_sq_of_norm_ge_half
      (w := upperHalfPoint x y + (u : ℂ)) hu_pos
      (upperHalfPoint_add_real_norm_ge_half x y u hu_large)
  calc
    ‖(1 : ℂ) / (upperHalfPoint x y - (u : ℂ))^2
        - (1 : ℂ) / (upperHalfPoint x y + (u : ℂ))^2‖
        ≤ ‖(1 : ℂ) / (upperHalfPoint x y - (u : ℂ))^2‖
          + ‖(1 : ℂ) / (upperHalfPoint x y + (u : ℂ))^2‖ := norm_sub_le _ _
    _ ≤ 4 / u^2 + 4 / u^2 := add_le_add hsub hadd
    _ = 8 / u^2 := by ring

/-- 🌟🌟 **PROVED — Im of the true kernel at UHP equals the real
kernel derivative.** -/
lemma pairedCauchyComplexKernelTrue_im (u x y : ℝ) (hy : y ≠ 0) :
    (pairedCauchyComplexKernelTrue u (upperHalfPoint x y)).im
      = pairedCauchyImKernelDeriv x y u := by
  unfold pairedCauchyComplexKernelTrue
  rw [Complex.sub_im]
  have h1 : upperHalfPoint x y - (u : ℂ)
            = ((x - u : ℝ) : ℂ) + Complex.I * ((y : ℝ) : ℂ) := by
    unfold upperHalfPoint
    push_cast
    ring
  have h2 : upperHalfPoint x y + (u : ℂ)
            = ((x + u : ℝ) : ℂ) + Complex.I * ((y : ℝ) : ℂ) := by
    unfold upperHalfPoint
    push_cast
    ring
  rw [show ((1 : ℂ) / (upperHalfPoint x y - (u : ℂ))^2)
        = ((upperHalfPoint x y - (u : ℂ))^2)⁻¹ from one_div _]
  rw [show ((1 : ℂ) / (upperHalfPoint x y + (u : ℂ))^2)
        = ((upperHalfPoint x y + (u : ℂ))^2)⁻¹ from one_div _]
  rw [h1, h2]
  have hd1 : (x - u)^2 + y^2 ≠ 0 := by
    have h_pos : 0 < (x - u)^2 + y^2 := by
      have : 0 < y^2 := by positivity
      linarith [sq_nonneg (x - u)]
    exact ne_of_gt h_pos
  have hd2 : (x + u)^2 + y^2 ≠ 0 := by
    have h_pos : 0 < (x + u)^2 + y^2 := by
      have : 0 < y^2 := by positivity
      linarith [sq_nonneg (x + u)]
    exact ne_of_gt h_pos
  rw [im_inv_sq_complex (x - u) y hd1, im_inv_sq_complex (x + u) y hd2]
  unfold pairedCauchyImKernelDeriv
  ring

/-- 🌟 **PROVED — `ρ · paired Cauchy kernel` interval-integrable on UHP.** -/
theorem zeroDensityRho_pairedCauchyKernel_intervalIntegrable_UHP
    (T X : ℝ) {z : ℂ}
    (hTpos : 0 < T) (hTX : T ≤ X) (hz : 0 < z.im) :
    IntervalIntegrable
      (fun u =>
        (zeroDensityRho u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
      MeasureTheory.volume T X := by
  -- ρ continuous on Icc T X (subset of Ioi 0)
  have hρ_real : ContinuousOn zeroDensityRho (Set.Icc T X) := by
    apply zeroDensityRho_continuousOn_Ioi.mono
    intro u hu
    exact lt_of_lt_of_le hTpos hu.1
  have hρ : ContinuousOn (fun u : ℝ => (zeroDensityRho u : ℂ))
      (Set.Icc T X) :=
    Complex.continuous_ofReal.comp_continuousOn hρ_real
  -- Kernel continuous on UHP for fixed z
  have hk : ContinuousOn
      (fun u : ℝ =>
        (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))
      (Set.Icc T X) :=
    (continuous_pairedCauchyKernel_u_of_im_pos hz).continuousOn
  have hprod : ContinuousOn
      (fun u =>
        (zeroDensityRho u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
      (Set.Icc T X) :=
    hρ.mul hk
  exact ContinuousOn.intervalIntegrable_of_Icc hTX hprod

end OverflowResidueRH
