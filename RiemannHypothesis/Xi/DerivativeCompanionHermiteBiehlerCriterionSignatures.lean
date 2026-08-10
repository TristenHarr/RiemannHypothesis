/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterion

/-!
# Compile-checked signatures for the xi derivative-companion criterion
-/

namespace OverflowResidueRH

example :
    EntireXiPullback.DerivativeCompanionHermiteBiehlerSign ↔
      EntireXiPullback.StrictAntiHerglotzSign :=
  entireXiPullback_derivativeCompanionHermiteBiehler_iff_strictAntiHerglotz

example :
    RiemannHypothesis ↔
      EntireXiPullback.DerivativeCompanionHermiteBiehlerSign :=
  riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional

end OverflowResidueRH
