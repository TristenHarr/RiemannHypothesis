/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RiemannHypothesis.ExplicitFormula.IntegrationByParts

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

end OverflowResidueRH
