/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.FactorialDyadicGrowth

/-!
# Axiom audit for the factorial-to-dyadic bridge

These commands expose the trusted dependency boundary of the pointwise and
packaged dyadic order-one estimates.
-/

namespace OverflowResidueRH

#print axioms mul_pow_factorial_le_exp_dyadic
#print axioms mul_rpow_factorial_le_exp_dyadic
#print axioms MellinTwoSidedExponentialDecay.norm_mellin_le_exp_dyadic
#print axioms exists_factorialDyadic_orderOne_bound
#print axioms FactorialDyadicEnvelopeData.toDyadicOrderOneGrowthData

end OverflowResidueRH
