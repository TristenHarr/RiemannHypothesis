/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannHypothesis.ExplicitFormula.MidHeightRegion
import RiemannHypothesis.ExplicitFormula.Stieltjes
import RiemannHypothesis.Reduction.StieltjesIdentities
import RiemannHypothesis.XiDecomposition.ErrorBounds

/-!
# Reduction.TuringBounds

`TuringBoundHypotheses` and the Backlund–Turing zero-counting bound interfaces feeding the
final reduction. Currently a stub: the precise bound bundles are still being ported from
the monolith.
-/

open Filter Topology

namespace OverflowResidueRH

/-- 📦 **Guarded mid tail-limit.** Same as `XiCanonicalResidualAsTailLimit`
but the Tendsto target identity is only asserted at `z` with
`XiPullback z ≠ 0`. At totalized zeros the identity has no chance of
holding (the LHS integral is continuous in `z`, the RHS is the forced
value `−M.model(ρ)`), so this guard is what makes the hypothesis
genuinely weaker than RH. -/
structure XiCanonicalResidualAsTailLimitAwayFromZeros
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (M : CloudDensityTailModelDecomposition) : Prop where
  tendsto_canonical :
    ∀ {z : ℂ},
      0 < z.im →
      (∃ T : ℝ, 10 ≤ T ∧ T ≤ 140 ∧
        2 * (1 + |z.re| + z.im) ≤ T) →
      XiPullback z ≠ 0 →
      Tendsto
        (fun X : ℝ =>
          complexDensityTailPartial pairedCauchyComplexKernelTrue
            (fun u => finiteFluctuationPrimitive Dzero T0 u)
            (canonicalAdaptiveT z) X z)
        Filter.atTop
        (𝓝 (xiResidualError M z))

end OverflowResidueRH
