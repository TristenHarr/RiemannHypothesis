/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# ZeroCounting.FiniteVerification

Finite-band certificate data for the first-zero verification window. A
`FirstZeroBandCertInputs` packages the four sub-slab margin certificates covering the band
`[2π, 10]`, and a `FirstZeroBandCertificate` is the assembled per-probe domination
`errorBound ≤ −Im(model z)` valid up to the first ordinate `γ₁`. Identity content only.

## Main declarations

* `FirstZeroBandCertificate` — assembled first-zero-band margin certificate.
* `FirstZeroBandCertInputs` — the four sub-slab margin certificates for `[2π, 10]`.
-/

namespace OverflowResidueRH

/-- 📦 **`FirstZeroBandCertificate`** — per-probe domination
`errorBound z.im T ≤ −Im(model z)` on the first-zero band `[Tmin, Tmax] ⊆ [2π, γ₁]`. -/
structure FirstZeroBandCertificate where
  Tmin : ℝ
  Tmax : ℝ
  gamma1 : ℝ
  Tmin_ge_two_pi : 2 * Real.pi ≤ Tmin
  Tmin_le_Tmax : Tmin ≤ Tmax
  Tmax_le_gamma1 : Tmax ≤ gamma1
  model : ℂ → ℂ
  /-- The sharper error bound exploiting `S = -N₀` on this slab.
  Left as a function field rather than a hard-coded formula since the
  exact polynomial form depends on the integral evaluation
  technique used. -/
  errorBound : ℝ → ℝ → ℝ
  cert :
    ∀ z : ℂ, ∀ T : ℝ,
      Tmin ≤ T → T ≤ Tmax →
      0 < z.im → 2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z.im T ≤ -(model z).im

/-- 📦 **`FirstZeroBandCertInputs`** — the four sub-slab margin certificates covering
`[2π, 7]`, `[7, 8]`, `[8, 9]`, `[9, 10]`, which assemble into a `FirstZeroBandCertificate`. -/
structure FirstZeroBandCertInputs (model : ℂ → ℂ) (errorBound : ℝ → ℝ → ℝ) where
  cert_2pi_7 : ∀ z : ℂ, ∀ T : ℝ,
      2 * Real.pi ≤ T → T ≤ 7 → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z.im T ≤ -(model z).im
  cert_7_8 : ∀ z : ℂ, ∀ T : ℝ,
      7 ≤ T → T ≤ 8 → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z.im T ≤ -(model z).im
  cert_8_9 : ∀ z : ℂ, ∀ T : ℝ,
      8 ≤ T → T ≤ 9 → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z.im T ≤ -(model z).im
  cert_9_10 : ∀ z : ℂ, ∀ T : ℝ,
      9 ≤ T → T ≤ 10 → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z.im T ≤ -(model z).im

end OverflowResidueRH
