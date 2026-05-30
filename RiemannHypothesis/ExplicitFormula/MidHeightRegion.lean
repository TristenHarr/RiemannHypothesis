/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Data.Real.Basic

/-!
# Mid-height region slab selector

The deterministic `(C, D)` selector for the adaptive `[10, 140]` mid band of the
explicit-formula S-error estimate. Replaces the existential `∃ C D` in the slab
certificate with a function that picks the right pair per `T`, so the IBP/Stieltjes
error bound can use the same `(C, D)` as the slab certificate.

## Main definitions

* `slabCD T` — the slab-specific `(C, D)` pair from the nine slab inequalities.
-/

namespace OverflowResidueRH

/-- **Deterministic slab `(C, D)` selector.** Maps `T ∈ [10, 140]` to the
slab-specific `(C, D)` pair from `NineSlabSimplePolyInequalities`. -/
noncomputable def slabCD (T : ℝ) : ℝ × ℝ :=
  if T ≤ 12 then (0, 21/100)
  else if T ≤ 13 then (0, 31/100)
  else if T ≤ 14 then (0, 44/100)
  else if T ≤ 19 then (0, 1/2)
  else if T ≤ 32 then (0, 1)
  else if T ≤ 36 then (1/2, 1/2)
  else if T ≤ 48 then (1/2, 1)
  else if T ≤ 80 then (1/2, 49/20)
  else (1/2, 49/20)

end OverflowResidueRH
