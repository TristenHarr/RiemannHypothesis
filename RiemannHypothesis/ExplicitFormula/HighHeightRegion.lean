/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RiemannHypothesis.ExplicitFormula.IntegrationByParts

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

end OverflowResidueRH
