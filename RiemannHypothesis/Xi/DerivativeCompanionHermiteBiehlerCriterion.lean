/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehler
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence

/-!
# An unconditional derivative-companion norm criterion for xi

This is a thin corollary of the unconditional strict anti-Herglotz criterion.
It translates that sign condition through the elementary derivative-companion
norm identity.  The result is **not** a formalization of the full classical
Hermite--Biehler theorem or de Branges theory.
-/

namespace OverflowResidueRH

/-- Derivative-companion upper-half-plane norm dominance for the centered xi
pullback. -/
def EntireXiPullback.DerivativeCompanionHermiteBiehlerSign : Prop :=
  DerivativeCompanionHermiteBiehlerUHP EntireXiPullback

/-- The xi derivative-companion condition is exactly the already-formalized
strict anti-Herglotz condition. -/
theorem entireXiPullback_derivativeCompanionHermiteBiehler_iff_strictAntiHerglotz :
    EntireXiPullback.DerivativeCompanionHermiteBiehlerSign ↔
      EntireXiPullback.StrictAntiHerglotzSign := by
  unfold EntireXiPullback.DerivativeCompanionHermiteBiehlerSign
    EntireXiPullback.StrictAntiHerglotzSign
  exact derivativeCompanionHermiteBiehlerUHP_iff_strictAntiHerglotz
    EntireXiPullback

/-- Assumption-free derivative-companion norm characterization of Mathlib's
literal Riemann hypothesis. -/
theorem
    riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional :
    RiemannHypothesis ↔
      EntireXiPullback.DerivativeCompanionHermiteBiehlerSign :=
  riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional.trans
    entireXiPullback_derivativeCompanionHermiteBiehler_iff_strictAntiHerglotz.symm

end OverflowResidueRH
