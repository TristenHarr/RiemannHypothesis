/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.RealZeros.EntireFunctions
import RiemannHypothesis.RealZeros.Polynomial
import RiemannHypothesis.RealZeros.JensenPolynomial
import RiemannHypothesis.ComplexAnalysis.DeBrangesSpace
import RiemannHypothesis.ComplexAnalysis.EntireQuotient
import RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehler
import RiemannHypothesis.ComplexAnalysis.MellinGrowth
import RiemannHypothesis.ComplexAnalysis.RealPartGrowth
import RiemannHypothesis.HadamardProduct.IndexedRealZeroSign
import RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowth
import RiemannHypothesis.HadamardProduct.CompletedLFunctionProducts
import RiemannHypothesis.HadamardProduct.PairedCanonicalProductGrowth
import RiemannHypothesis.HadamardProduct.RealZeroSign
import RiemannHypothesis.HadamardProduct.StrictRealZeroCriterion
import RiemannHypothesis.HadamardProduct.OriginMultiplicityCriterion

/-!
# Logarithmic-derivative criteria for real zeros

This is the aggregate module for the paper-oriented core. It contains the
generic analytic criterion, its exact weak and strict polynomial
specializations, the genus-one canonical-product criteria, moving-center
Cauchy growth rigidity, and the matched-divisor entire-quotient lemmas. It
deliberately does not import the
experimental Riemann-xi, explicit-formula, numerical, reduction, certificate,
or deprecated layers.

The current public analytic capstone is
`entire_function_roots_real_of_analytic_nontrivial`. Its assumptions are global
analyticity, nontriviality, a logarithmic-derivative sign condition away from
zeros, and Schwarz reflection.

`infiniteHadamardProduct_strictAntiHerglotz_of_nat_invSqData` proves the
strict sign condition for a genus-one product from nonzero real zero locations
and inverse-square summability. Eventual escape, locally uniform convergence,
and the logarithmic-derivative formula are derived rather than supplied as
interface fields. The preceding series-level sign argument is also exported
over an arbitrary index type; its strict form needs only a nonempty index and
does not silently impose an infinite natural-number enumeration. Schwarz
reflection derives the reality of the affine slope.
The strongest product capstone,
`expAffineGenusOneProductWithOriginMultiplicity_strictAntiHerglotz_iff_zeros_real_of_schwarz`,
also permits an arbitrary finite-order zero at the origin and gives an exact
symmetric criterion without a separate slope hypothesis.

The quotient layer proves that matching finite analytic-order divisors yield
an entire nowhere-zero completed quotient with an entire logarithm.
Borel--Caratheodory then reduces the affine-exponential conclusion to a
one-sided subquadratic upper bound on the real part of that logarithm.  The
Mellin layer gives an explicit factorial envelope for transforms of kernels
with two-sided exponential decay; this is the quantitative analytic bridge
used by the xi-specific theta-growth route.  The generic dyadic divisor layer
also turns a cumulative `O(2^n n)` count into an explicit
`exp (D * r * (K + 1)^2)` genus-one product bound for `r <= 2^K`, with
visible constants; this is the expected order-one logarithmic-square scale.
Finally,
the derivative-companion identity equates strict negativity of `Im (F'/F)`
with `||F + I F'|| > ||F - I F'||`; this is a lightweight
Hermite--Biehler-style bridge, not the full classical theory.

The generic completed-L Hadamard interface is also closed under pointwise
products. Its disjoint-sum occurrence divisor preserves exact multiplicity,
adds the dyadic count constants, and yields square/product instances without
silently asserting a real-zero theorem for either factor.
-/
