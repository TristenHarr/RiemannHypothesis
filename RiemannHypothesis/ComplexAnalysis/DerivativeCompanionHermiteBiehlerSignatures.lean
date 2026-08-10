/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehler

/-!
# Compile-checked signatures for the derivative-companion bridge
-/

namespace OverflowResidueRH

example (a b : ℂ) :
    ‖a + Complex.I * b‖ > ‖a - Complex.I * b‖ ↔
      (b / a).im < 0 :=
  norm_add_I_mul_gt_norm_sub_I_mul_iff_div_im_neg a b

example (F : ℂ → ℂ) (z : ℂ) :
    DerivativeCompanionHermiteBiehlerAt F z ↔
      (logDerivativeResponse F z).im < 0 :=
  derivativeCompanionHermiteBiehlerAt_iff_logDerivative_im_neg F z

example {F : ℂ → ℂ} {z : ℂ}
    (h : DerivativeCompanionHermiteBiehlerAt F z) :
    F z ≠ 0 :=
  h.ne_zero

example (F : ℂ → ℂ) :
    DerivativeCompanionHermiteBiehlerUHP F ↔
      StrictAntiHerglotzUHP (logDerivativeResponse F) :=
  derivativeCompanionHermiteBiehlerUHP_iff_strictAntiHerglotz F

end OverflowResidueRH
