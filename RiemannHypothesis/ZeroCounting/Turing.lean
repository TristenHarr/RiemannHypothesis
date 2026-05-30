/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ZeroCounting.Turing

The Turing-style fluctuation bound envelope `B(u) = C·log u + D` packaged with the
`TuringStyleSBound` data it dominates. This is the analytic envelope used to bound the
zero-counting fluctuation `|S(u)|` in the Backlund–Turing argument.

## Main declarations

* `TuringStyleSBound` — bundles `S`, log coefficient `C`, constant `D`, threshold
  `lower`, and the bound `|S u| ≤ C·log u + D` for `u ≥ lower`.
* `turingStyleBoundFunction` — the envelope `B(u) = C·log u + D`.
-/

namespace OverflowResidueRH

/-- **Turing-style fluctuation-bound data.** Bundles a fluctuation
function `S(u)` with a logarithmic envelope `C·log u + D` valid past a
threshold `lower`. -/
structure TuringStyleSBound where
  /-- The fluctuation function `S(u)` to be bounded. -/
  S : ℝ → ℝ
  /-- Log coefficient. -/
  C : ℝ
  /-- Constant term. -/
  D : ℝ
  /-- Threshold `u ≥ lower`. -/
  lower : ℝ
  /-- The bound `|S u| ≤ C·log u + D` for `u ≥ lower`. -/
  bound : ∀ u : ℝ, lower ≤ u → |S u| ≤ C * Real.log u + D

/-- **Turing-style bound function** `B(u) = C · log u + D` (with the
`C`, `D`, `S`, `lower` packaged in a `TuringStyleSBound`). The
envelope used to dominate `|S(u)|` in the Backlund–Turing argument. -/
noncomputable def turingStyleBoundFunction
    (H : TuringStyleSBound) (u : ℝ) : ℝ :=
  H.C * Real.log u + H.D

end OverflowResidueRH
