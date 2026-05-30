/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Topology.Order.Basic

/-!
# ExplicitFormula.StieltjesIntegral

The Stieltjes-integral limit identity behind the explicit-formula decomposition. If on
every finite truncation `[T, X]` the error integral agrees with a finite decomposition and
both sides converge as `X → ∞`, then their limits agree. Identity content only.

## Main declarations

* `stieltjes_limit_identity_of_finite_decompositions` — uniqueness of the limit of a
  family of finite decompositions agreeing with the error integral on every truncation.
-/

namespace OverflowResidueRH

open Filter Topology

/-- ⭐ **PROVED — Stieltjes limit identity from finite decompositions.**
If on every finite truncation `[T, X]` the error integral equals a finite
decomposition `N(X) − S_smooth(X) − (boundary)`, and both sides converge as
`X → ∞`, then the limiting error equals the limiting decomposition. -/
theorem stieltjes_limit_identity_of_finite_decompositions
    {errIntegral decomp : ℝ → ℝ} {errLimit decompLimit : ℝ}
    (hErr : Tendsto errIntegral Filter.atTop (𝓝 errLimit))
    (hDecomp : Tendsto decomp Filter.atTop (𝓝 decompLimit))
    (hEq : ∀ X : ℝ, errIntegral X = decomp X) :
    errLimit = decompLimit := by
  have hErr' : Tendsto decomp Filter.atTop (𝓝 errLimit) := by
    rwa [show errIntegral = decomp from funext hEq] at hErr
  exact tendsto_nhds_unique hErr' hDecomp

end OverflowResidueRH
