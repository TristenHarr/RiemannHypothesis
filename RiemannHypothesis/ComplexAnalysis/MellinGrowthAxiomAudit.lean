/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.MellinGrowth

/-!
# Axiom audit for explicit Mellin growth

These commands expose the complete trusted dependency boundary of the new
factorial-envelope lemmas in compiler output.
-/

#print axioms OverflowResidueRH.integral_Ioi_one_rpow_mul_exp_neg_mul_le_factorial
#print axioms OverflowResidueRH.integral_Ioi_zero_inv_rpow_mul_exp_neg_mul_eq_factorial
#print axioms OverflowResidueRH.integrableOn_Ioi_zero_inv_rpow_mul_exp_neg_mul
#print axioms OverflowResidueRH.MellinTwoSidedExponentialDecay.norm_mellin_le_factorial
