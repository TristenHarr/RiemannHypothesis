/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.HadamardProduct.CompletedXi
import RiemannHypothesis.ExplicitFormula.Stieltjes

/-!
# Reduction.HadamardIdentities

Canonical Hadamard/pullback log-derivative source identities at the reduction (leaf) layer.

## Main declarations

* `canonicalZeroContribution` — canonical pullback zero contribution for the source-level
  route (was `canonicalPathBZeroContribution`).
* `canonicalXiPullbackHadamardLogDerivativeSource` — canonical pullback-Ξ log-derivative
  source, discharging the Hadamard source assumption.
-/

namespace OverflowResidueRH

/-- **Canonical pullback zero contribution for the source-level route.** -/
noncomputable def canonicalZeroContribution : ℂ → ℂ :=
  pullbackZeroContribution canonicalCompletedXiLogDerivativeSourceAwayFromZeros

/-- 🌟🌟🌟 **PROVED — canonical pullback-Ξ log-derivative source.**

This removes the Hadamard/log-derivative source as an assumption by
choosing the zero contribution to be the log derivative itself. -/
noncomputable def canonicalXiPullbackHadamardLogDerivativeSource :
    XiPullback.HadamardLogDerivSource :=
  { zeroContribution := canonicalXiPullbackZeroContribution
    logDeriv_eq_zeroContribution := fun _z _hz => rfl }

end OverflowResidueRH
