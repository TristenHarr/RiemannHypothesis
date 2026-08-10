/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/

import RiemannHypothesis.ComplexAnalysis.EntireQuotient
import RiemannHypothesis.ComplexAnalysis.ProximityGrowth
import RiemannHypothesis.ComplexAnalysis.RealPartGrowth
import RiemannHypothesis.ComplexAnalysis.GrowthRigidity
import RiemannHypothesis.HadamardProduct.CanonicalProductDivisor
import RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowth
import RiemannHypothesis.HadamardProduct.CanonicalProductGrowth
import RiemannHypothesis.HadamardProduct.DyadicZeroCount
import RiemannHypothesis.HadamardProduct.LogDerivative
import RiemannHypothesis.HadamardProduct.PairedCanonicalProductGrowth
import RiemannHypothesis.HadamardProduct.PairedGenusOne

/-!
# Generic upstream-facing analysis bundle

This aggregate deliberately imports only the arithmetic-independent divisor,
canonical-product (including exact opposite pairing), quotient,
Poisson-growth, and Cauchy-rigidity layers used by
the xi development.  It is the local build target for proposed extraction into
Mathlib.  No xi, zeta, theta-kernel, argument-principle, or RH declaration is
imported.
-/
