/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz

/-!
# ZeroCounting.SmoothMainTerm

The Riemann–von Mangoldt smooth main term for the zero-counting function and its
density, together with the abstract density-tail model skeletons that the concrete
analytic objects inhabit.

For the zero count `N(u) := # {γ : ζ-zero with 0 < Im γ ≤ u}`, the leading-order
smooth approximation is

  `N₀(u) = (u/(2π))·log(u/(2π)) − u/(2π) + 7/8`,   density   `ρ(u) = N₀'(u) = (1/(2π))·log(u/(2π))`.

We prove the two facts needed downstream: nonnegativity of `ρ` on `[2π, ∞)` and the
derivative identity `deriv N₀ = ρ`.

## Main declarations

* `zeroDensityRho`, `smoothZeroCountingN0` — density and smooth main term.
* `zeroDensityRho_nonneg_of_ge_two_pi` — `ρ ≥ 0` on `[2π, ∞)`.
* `deriv_smoothZeroCountingN0` — `deriv N₀ u = ρ u` for `u > 0`.
* `ZeroCountingDensityTailModel`, `SmoothDensityPairedTail` — abstract model skeletons.
-/

namespace OverflowResidueRH

/-- **Zero-counting density-tail model skeleton.** Names the analytic
data for the density model `M_{N,M}(z)` without yet formalizing the
integral. Fields:

* `threshold` — `T` (typically `T = 2π` or larger), beyond which the
  density `ρ` is nonneg;
* `gamma` — known real-axis zero ordinates `γ_n`;
* `rho` — the density function (the natural choice is
  `ρ(u) = (1 / (2π)) · log (u / (2π))`, which is `≥ 0` for `u ≥ 2π`);
* `rho_nonneg_on_tail` — `ρ ≥ 0` on `[threshold, ∞)`;
* `model` — the actual model `M_{N,M}` (cloud + smooth density tail);
* `modelAnti` — the model is anti-Herglotz (follows for the positive
  density tail since `K_u(z)` has nonpositive imaginary part for
  `Im z > 0` and `ρ ≥ 0` on the relevant range).

This is the analytic skeleton the next phase fills in. -/
structure ZeroCountingDensityTailModel where
  threshold : ℝ
  gamma : ℕ → ℝ
  rho : ℝ → ℝ
  rho_nonneg_on_tail : ∀ u : ℝ, threshold ≤ u → 0 ≤ rho u
  model : ℂ → ℂ
  modelAnti : AntiHerglotzUHP model

-- ---------------------------------------------------------------------
-- Concrete zero-counting density model
-- ---------------------------------------------------------------------
-- The Riemann–von Mangoldt smooth main term for the zero-counting
-- function `N(u) := # {γ : ζ-zero with 0 < Im γ ≤ u}` is
--   `N_0(u) = (u/(2π)) · log(u/(2π)) − u/(2π) + 7/8`,
-- with density `ρ(u) = N_0'(u) = (1/(2π)) · log(u/(2π))`.
-- This section makes those concrete and proves the two facts needed
-- to inhabit the `rho` / `rho_nonneg_on_tail` / model fields of
-- `ZeroCountingDensityTailModel`: nonnegativity of `ρ` on `[2π, ∞)`,
-- and the derivative identity `deriv N_0 = ρ`.

/-- **Riemann–von Mangoldt zero density** `ρ(u) := (1/(2π)) · log(u/(2π))`.
This is the natural smooth density for the zero count `N(u)` of nontrivial
ζ-zeros on the critical line up to height `u`. -/
noncomputable def zeroDensityRho (u : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))

/-- **Smooth zero count** `N_0(u) := (u/(2π))·log(u/(2π)) − u/(2π) + 7/8`,
the leading-order Riemann–von Mangoldt approximation to the zero-counting
function. Its derivative is `zeroDensityRho`. -/
noncomputable def smoothZeroCountingN0 (u : ℝ) : ℝ :=
  (u / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))
    - u / (2 * Real.pi)
    + 7 / 8

/-- **PROVED — `ρ(u) ≥ 0` for `u ≥ 2π`.** Because `u/(2π) ≥ 1`, so
`log(u/(2π)) ≥ 0`, and `1/(2π) > 0`. -/
theorem zeroDensityRho_nonneg_of_ge_two_pi
    {u : ℝ} (hu : 2 * Real.pi ≤ u) :
    0 ≤ zeroDensityRho u := by
  unfold zeroDensityRho
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_ratio_ge_one : (1 : ℝ) ≤ u / (2 * Real.pi) := by
    rw [le_div_iff₀ h2pi_pos]
    linarith
  have h_log_nonneg : 0 ≤ Real.log (u / (2 * Real.pi)) :=
    Real.log_nonneg h_ratio_ge_one
  have h_coef_pos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  exact mul_nonneg (le_of_lt h_coef_pos) h_log_nonneg

/-- **PROVED — `deriv smoothZeroCountingN0 u = zeroDensityRho u` for
`u > 0`.** Calculus chase:

  `N_0(u) = (u/(2π))·log(u/(2π)) − u/(2π) + 7/8`

Derivatives:

  `deriv (u ↦ u/(2π)) u = 1/(2π)`
  `deriv (u ↦ log(u/(2π))) u = 1/u`              (chain rule, log composed with linear)
  `deriv ((u/(2π))·log(u/(2π))) u`
      `= (1/(2π))·log(u/(2π)) + (u/(2π))·(1/u)`  (product rule)
      `= (1/(2π))·log(u/(2π)) + 1/(2π)`
  `deriv N_0 u`
      `= (1/(2π))·log(u/(2π)) + 1/(2π) − 1/(2π) + 0`
      `= (1/(2π))·log(u/(2π)) = ρ(u)`.
-/
theorem deriv_smoothZeroCountingN0
    {u : ℝ} (hu : 0 < u) :
    deriv smoothZeroCountingN0 u = zeroDensityRho u := by
  unfold smoothZeroCountingN0 zeroDensityRho
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hq_pos : (0 : ℝ) < u / (2 * Real.pi) := div_pos hu h2pi_pos
  have hq_ne : u / (2 * Real.pi) ≠ 0 := ne_of_gt hq_pos
  -- HasDerivAt for u ↦ u/(2π)
  have h_lin : HasDerivAt (fun u : ℝ => u / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.pi)
  -- HasDerivAt for u ↦ log(u/(2π))
  have h_log_inner :
      HasDerivAt (fun u : ℝ => Real.log (u / (2 * Real.pi))) (1 / u) u := by
    have hlog := Real.hasDerivAt_log hq_ne
    have h_comp := hlog.comp u h_lin
    have h_simp : (u / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) = 1 / u := by
      field_simp
    rw [h_simp] at h_comp
    simpa [Function.comp_def] using h_comp
  -- HasDerivAt for the product
  have h_prod :
      HasDerivAt
        (fun u : ℝ => (u / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)))
        ((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))
          + (u / (2 * Real.pi)) * (1 / u)) u :=
    h_lin.mul h_log_inner
  -- Subtract u/(2π)
  have h_sub :
      HasDerivAt
        (fun u : ℝ =>
          (u / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)) - u / (2 * Real.pi))
        ((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))
          + (u / (2 * Real.pi)) * (1 / u) - 1 / (2 * Real.pi)) u :=
    h_prod.sub h_lin
  -- Add the constant 7/8
  have h_final :
      HasDerivAt
        (fun u : ℝ =>
          (u / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)) - u / (2 * Real.pi)
            + 7 / 8)
        ((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))
          + (u / (2 * Real.pi)) * (1 / u) - 1 / (2 * Real.pi)) u :=
    h_sub.add_const (7 / 8)
  rw [h_final.deriv]
  -- Cancel `(u/(2π)) · (1/u) − 1/(2π) = 0`, leaving `(1/(2π))·log(u/(2π))`
  field_simp
  ring

/-- **Smooth-density paired tail skeleton.** Bundles a real-axis density
`ρ` (nonneg above a threshold) with its associated paired-Cauchy tail
function on the upper half-plane and a hypothesis that the tail is
anti-Herglotz. The eventual integral instantiation is

  `tail z = ∫_{threshold}^∞ pairedCauchyKernel u z · ρ(u) du`,

at which point `tailAnti` becomes a theorem (each `pairedCauchyKernel`
contribution has nonpositive imaginary part on the UHP, and `ρ ≥ 0`).
For now `tailAnti` is a hypothesis. -/
structure SmoothDensityPairedTail where
  threshold : ℝ
  rho : ℝ → ℝ
  rho_nonneg_on_tail : ∀ u : ℝ, threshold ≤ u → 0 ≤ rho u
  tail : ℂ → ℂ
  tailAnti : AntiHerglotzUHP tail

/-- **Smooth-tail rational lower bound (absolute form).** The elementary
rational lower bound for `−Im(densityTail z)` at probe `(x, y)` with cutoff `T`:
  `ρ(T) · ( y(T − |x|)/((T − |x|)² + y²) + y(T + |x|)/((T + |x|)² + y²) )`
where `ρ(T) = (1/(2π))·log(T/(2π))`. Pulled from
`arctan s ≥ s/(1 + s²)` applied to the elementary
`∫ y/((u ± x)² + y²) du = arctan(y/(T ∓ x))`. -/
noncomputable def smoothTailRationalLowerBoundAbs (x y T : ℝ) : ℝ :=
  zeroDensityRho T *
    (y * (T - |x|) / ((T - |x|)^2 + y^2)
      + y * (T + |x|) / ((T + |x|)^2 + y^2))

end OverflowResidueRH
