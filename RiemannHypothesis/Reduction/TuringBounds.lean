/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannHypothesis.ExplicitFormula.MidHeightRegion
import RiemannHypothesis.ExplicitFormula.Stieltjes

/-!
# Reduction.TuringBounds

The Backlund/Turing envelope side of the reduction: the mid-band and high-band
log-envelope bounds on the finite fluctuation primitive that the Backlund/Turing
estimates discharge.

## Main declarations

* `TuringEnvelopeInputs` — the Backlund/Turing envelope bundle.
-/

namespace OverflowResidueRH

/-- 📦 **`TuringEnvelopeInputs`** — the Backlund/Turing envelope side
of the reduction. This is intentionally the only bundle left for the parallel
Backlund/Turing agent to inhabit. -/
structure TuringEnvelopeInputs
    (Dzero : OrderedFluctuationMeasureData) : Prop where
  turing_envelope :
    ∀ {z : ℂ} {T u : ℝ},
      10 ≤ T → T ≤ 140 → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
      T ≤ u →
      |finiteFluctuationPrimitive Dzero 10 u|
        ≤ (slabCD T).1 * Real.log u + (slabCD T).2
  high_log_envelope :
    ∀ {z : ℂ} {T u : ℝ},
      140 ≤ T → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
      T ≤ u →
      |finiteFluctuationPrimitive Dzero 10 u|
        ≤ (1 / 2 : ℝ) * Real.log u + (49 / 20 : ℝ)

end OverflowResidueRH
