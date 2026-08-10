# `RiemannHypothesis.Xi`

This directory contains the Riemann-xi specialization of the generic
logarithmic-derivative library.  It defines Mathlib-grounded entire xi,
centers it on the critical line,

```text
EntireXiPullback(z) = entireRiemannXi(1/2 + I*z),
```

constructs its exact analytic-order divisor and canonical product, proves the
growth estimates needed to identify the remaining zero-free factor, and
exports the assumption-free theorem

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis <-> EntireXi.LagariasPositivity
```

This theorem formalizes a classical equivalence.  It does **not** prove RH or
the Lagarias positivity statement.

All active declarations are in namespace `OverflowResidueRH`.  The
reviewer-facing aggregate is `RiemannHypothesis.PaperXiBridge`.

## Proof route

The unconditional route is:

```text
Mathlib modified theta kernel
  -> two-sided exponential decay
  -> factorial Mellin bound for completed zeta and xi
  -> concrete dyadic boundary growth at the Jensen center I/2
  -> Jensen multiplicity count
  -> inverse-square canonical zero distribution
  -> entire multiplicity-matched genus-one product
  -> explicit count-only log-norm O(r (log r + 1)^2) for the nonzero product
  -> subquadratic characteristic of the product

theta/Jensen boundary growth
  -> maximum modulus
  -> explicit one-sided log-norm O(r log r) growth of xi
  -> pointwise subquadratic log-norm growth of xi

xi growth + product characteristic + exact divisor matching
  -> entire nowhere-zero completed quotient and entire log
  -> First Main Theorem quotient proximity
  -> Poisson pointwise quotient bound
  -> Borel--Caratheodory and Cauchy rigidity
  -> affine quotient log
  -> evenness kills the slope
  -> constant-times-product factorization
  -> canonical logarithmic-derivative response
  -> RH iff strict pullback sign iff strict Lagarias positivity
  -> RH iff strict derivative-companion norm dominance in the upper half-plane
```

The use of Nevanlinna proximity is substantive: it replaces a pointwise lower
bound for the canonical product.  Common zeros are handled by the completed
quotient and exact analytic-order matching.

## Modules

### Xi and RH foundations

**`Definitions.lean`** defines `entireRiemannXi`, `EntireXiPullback`, and the
textbook compatibility interfaces.

**`FunctionalEquation.lean`** proves entire regularity, the functional
equation, evenness of the pullback, and Schwarz reflection.

**`Pullback.lean`** proves the derivative and logarithmic-derivative chain
rules under `s = 1/2 + I*z`.

**`RiemannHypothesisBridge.lean`** proves:

- exact equivalence between entire-xi zeros and Mathlib's nontrivial zeta
  zeros, including the exceptional points;
- strict critical-strip geometry;
- preservation of analytic order through the xi/zeta local unit; and
- `riemannHypothesis_iff_entireXiPullback_zeros_real`.

**`StrictLagariasCriterion.lean`** defines punctured Lagarias positivity,
transports the strict sign between the xi and pullback planes, and proves the
factorization-free implication from positivity to RH.  It also retains a
stronger legacy factorization package for compatibility.

### Exact canonical divisor and products

**`CanonicalDivisor.lean`** constructs:

- the finite origin multiplicity;
- `EntireXiPullbackZeroOccurrence`, whose fiber over a nonzero zero is
  `Fin (analyticOrderNatAt EntireXiPullback rho)`;
- exact zero exhaustion and negation pairing; and
- local finiteness, norm properness, and countability.

**`ZetaMultiplicityBridge.lean`** identifies each pullback occurrence-fiber
cardinality with the analytic multiplicity of `riemannZeta` at the
corresponding nontrivial zero.

**`HadamardProduct/CanonicalProductMultiplicity.lean`** is the cross-layer
module that proves arbitrary-index product analyticity, exact fiber-cardinality
analytic order, and the regularized response series.  Its xi specialization
defines `entireXiPullbackCanonicalProduct` with the origin monomial separated
from the nonzero occurrences.

**`CanonicalQuotientCriterion.lean`** uses exact divisor equality to complete
the pullback/product quotient across common zeros, proves the completion
entire and nowhere zero, constructs a global entire logarithm, and proves
`EntireXiPullback = exp(h) * P` everywhere.

### Theta, Mellin, Jensen, and xi growth

**`ThetaKernelMellinGrowth.lean`** works with Mathlib's actual modified
self-dual Hurwitz theta kernel.  It proves:

- its exact inversion law;
- global two-sided exponential decay;
- convergence of the Mellin transform; and
- the factorial bound `norm_completedRiemannZeta₀_le_factorial`.

**`JensenDyadicCountBridge.lean`** chooses the nonzero center `I / 2`, where
the pullback value is exactly `1/2`.  It proves the
multiplicity-preserving comparison between canonical occurrences and
Mathlib's analytic divisor, applies Jensen's inequality on concrete dyadic
circles, and turns order-one boundary growth into cumulative
`O(R log R)` count data and inverse-square summability.  It also records the
sharp geometric principle that a fixed count rate below `4^n` is sufficient;
bare `o(4^n)` is not treated as summable.

**`EntireXiMellinGrowth.lean`** transfers the theta Mellin factorial envelope
through xi's polynomial prefactor, constructs
`entireXiPullbackThetaDyadicBoundaryGrowthData`, and exports the unconditional
distribution
`entireXiPullbackCanonicalZeroDistributionFromTheta`.

**`EntireXiLogNormGrowth.lean`** applies maximum modulus to the same dyadic
circles and proves
`entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity`.

**`EntireXiOrderOneGrowth.lean`** retains the sharper radial information that
the subquadratic interface discards.  It constructs exposed nonnegative
constants `C`, `C0`, and `R` such that, for `R <= ||z||`,

```text
log ||EntireXiPullback z|| <= C ||z|| (log ||z|| + 1) + C0.
```

The final value is
`entireXiPullback_orderOneLogNormUpperGrowthData`.  This is a one-sided
`O(r log r)` logarithmic norm bound.  It is the usual order-at-most-one scale,
but it does **not** establish finite exponential type, which would require an
`O(r)` logarithmic norm bound.

### Product and quotient growth

**`HadamardProduct/CanonicalProductDyadicGrowth.lean`** extracts a direct
quantitative product estimate from any cumulative dyadic count.  If the count
is bounded by `C (n + 1) 2^n + C₀`, then for `||z|| <= 2^K` the clean exponent
has coefficient

```text
2 * lowMass + 20 * C + 14 * C₀
```

and scale `||z|| (K + 1)^2`.  Before simplification, its inverse-square tail
is bounded exactly by

```text
4 * C * (K + 3) * 2^(-K) + (4/3) * C₀ * 4^(-K).
```

Here `lowMass` is the finite reciprocal-norm mass below
`max 1 lower`.  It cannot be bounded from the cumulative count alone because
finitely many zeros can lie arbitrarily close to the origin.  The theorem
uses no symmetry cancellation and proves an `O(r (log r + 1)^2)` logarithmic
norm bound, not finite exponential type.

**`CanonicalProductOrderOneGrowth.lean`** instantiates this package for
`infiniteHadamardProduct entireXiPullbackZeroOccurrenceLoc`, the product over
the nonzero multiplicity-bearing xi occurrences.  The separate finite origin
monomial is not included.  The concrete declarations are
`entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData` and
`entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_logSq`.

**`CanonicalProductCharacteristicGrowth.lean`** splits the canonical product
into a finite head and inverse-square tail.  It proves subquadratic pointwise
logarithmic norm growth and then subquadratic Nevanlinna characteristic growth
of the actual canonical product.

**`CanonicalQuotientCharacteristicGrowth.lean`** combines exact divisor
matching with the First Main Theorem and Poisson's formula.  Upper growth of
xi and characteristic growth of the product yield the pointwise one-sided
quotient log-norm estimate without a reciprocal estimate or denominator lower
bound.

**`CanonicalQuotientLogNormGrowth.lean`** applies Borel--Caratheodory to a
global entire quotient logarithm.  A one-sided upper bound on
`log ||quotient||` is enough to obtain full subquadratic norm growth of that
logarithm; Cauchy rigidity then makes it affine.

**`CanonicalQuotientThetaCharacteristicGrowth.lean`** assembles the concrete
theta distribution, xi upper growth, and product characteristic theorem.

**`UnconditionalLagariasEquivalence.lean`** is the final assembly.  It
constructs:

- `entireXiPullbackCanonicalQuotientLogNormGrowthDataUnconditional`;
- `entireXiPullbackCanonicalHadamardLogDerivativeDataUnconditional`;
- `entireXiPullback_exists_constant_factorization_unconditional`;
- `entireXiPullback_logDerivative_canonicalExpansion_unconditional`;
- `riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional`;
- `riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_unconditional`;
  and
- `riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional`.

The factorization is constant-times-product, not merely
exponential-affine: exact evenness forces the affine slope to vanish.

**`ComplexAnalysis/DerivativeCompanionHermiteBiehler.lean`** proves the exact
pointwise identity

```text
||F(z) + I F'(z)|| > ||F(z) - I F'(z)||
  <-> Im (F'(z) / F(z)) < 0.
```

It includes the zero case: totalized division makes the right side false and
the companion norms are equal.  The global upper-half-plane version is
`derivativeCompanionHermiteBiehlerUHP_iff_strictAntiHerglotz`.
**`DerivativeCompanionHermiteBiehlerCriterion.lean`** transports this exact
dictionary to xi and proves
`riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional`.
This is not the full Hermite--Biehler theorem, an interlacing theorem, or de
Branges theory, and it gives no independent proof of RH.

### Generic completed-L-function instance and stress tests

**`HadamardProduct/CompletedLFunction.lean`** defines the reusable
`CompletedLFunctionHadamardData F ι` interface.  Its assumptions are visible:
entire nontrivial even Schwarz-symmetric `F`, an exact occurrence-indexed
analytic divisor, cumulative dyadic zero-count data, a real constant response
coefficient, the punctured response expansion, and nonempty support.  It
derives inverse-square summability, an entire canonical product with the same
divisor, subquadratic product characteristic, and

```text
HasOnlyRealZeros F <->
  StrictAntiHerglotzUHP (logDerivativeResponse F).
```

**`CompletedLFunctionInstance.lean`** constructs
`entireXiPullbackCompletedLFunctionHadamardData` from the already proved
theta/Jensen distribution and unconditional response expansion.  Thus the
generic capstone genuinely specializes to actual xi; no new assumption or
second proof of RH is introduced.

Three generic modules clarify the logical boundary:

- **`RealZeros/LaguerrePolyaApproximation.lean`** proves that a nontrivial
  locally uniform limit of nonzero Schwarz-symmetric real-rooted polynomials
  is entire, retains the anti-Herglotz response sign away from zeros, and has
  only real zeros.  The structure packages this approximation property; no
  xi approximant sequence is constructed and no full characterization of the
  classical Laguerre--Polya class is claimed.
- **`RealZeros/SymmetricQuartetProbe.lean`** builds the even
  Schwarz-symmetric orbit polynomial at
  `rho, conj rho, -rho, -conj rho`.  If `Im rho > 0`, it constructs an explicit
  non-root point below `rho`, still in the upper half-plane, where the
  logarithmic derivative has positive imaginary part.
- **`ComplexAnalysis/SymmetryGrowthObstruction.lean`** proves that
  `exp(z^2)` is zero-free, even, and Schwarz symmetric, but has response
  exactly `2z`, violates the anti-Herglotz sign, and lacks subquadratic
  logarithmic growth.  Multiplying by it preserves zeros and the two
  symmetries while shifting the response by exactly `2z` away from zeros.

None of these stress tests proves RH or Lagarias positivity.

### Alternative interfaces retained in the library

**`BacklundTuringBridge.lean`** and
**`Reduction/BacklundCanonicalDivisor.lean`** prove that an eventual
logarithmic exact-shell count, or a concrete `N = N0 + S` decomposition with
a logarithmic Turing remainder bound, supplies the canonical inverse-square
distribution.  The repository identifies the canonical count exactly with
Mathlib's multiplicity-weighted zeta-zero count.  It does not prove the final
classical remainder estimate.  This route is no longer needed by the
unconditional capstone.

The newer direct interface is intentionally more explicit.  The files
**`ArgumentPrinciple/Rectangles.lean`** and
**`ArgumentPrinciple/BoundaryIntegrals.lean`** construct safe contour heights
and the fixed four-edge interval integral of `zeta' / zeta`.
**`ArgumentPrinciple/ZetaCounts.lean`** identifies the actual rectangle
support and separates the two remaining analytic inputs:

1. `ZetaRiemannVonMangoldtArgumentFormula`, an actual weighted-zeta-count
   formula with a named argument term; and
2. `ZetaBacklundArgumentBound F`, an `O(log T)` estimate for that same term.

**`Reduction/ArgumentPrincipleBacklund.lean`** proves that these two inputs
produce `ZetaBacklundTuringRemainderBound` and the canonical distribution,
and that this distribution is propositionally equal to the unconditional
theta/Jensen one.  Neither analytic input is constructed.  In particular,
the rectangle integral is explicit, but the residue/Riemann--von Mangoldt
identity evaluating it is still an assumption of this optional route.
`ZetaRectangle.ArgumentPrincipleFormula R` is the rectangle-level theorem
target inside the first analytic job; no family-to-global assembly theorem is
claimed.

**`DyadicZeroCountBridge.lean`** is the generic cumulative-count handoff used
by the concrete Jensen module.

**`HadamardLogDerivativeCriterion.lean`** retains smaller response-level and
entire-remainder interfaces.  They are useful for reuse and for separating
rigidity from xi-specific input, but their conditional capstones should not
be mistaken for the final theorem.

## Trust boundary

`UnconditionalLagariasEquivalenceAxiomAudit.lean` and the aggregate
`PaperXiBridgeAxiomAudit.lean` print the axioms of the concrete growth,
factorization, response, and equivalence declarations.  The accepted output
contains only:

```text
propext, Classical.choice, Quot.sound
```

There are no project `axiom`, `sorry`, or `admit` declarations in the paper
boundary.

Focused audit modules additionally cover `EntireXiOrderOneGrowth`, the
generic and xi canonical-product logarithmic-square bounds, the derivative-
companion bridge and xi criterion, the generic completed-L-function layer and
xi instance, Laguerre--Polya closure, the symmetric-quartet probe, the
quadratic-exponential obstruction, and the direct argument-principle/Backlund
adapter.

## Build

```bash
lake build \
  RiemannHypothesis.Xi.UnconditionalLagariasEquivalence \
  RiemannHypothesis.Xi.UnconditionalLagariasEquivalenceAxiomAudit \
  RiemannHypothesis.Xi.EntireXiOrderOneGrowthAxiomAudit \
  RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowthAxiomAudit \
  RiemannHypothesis.Xi.CanonicalProductOrderOneGrowthAxiomAudit \
  RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehlerAxiomAudit \
  RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehlerSignatures \
  RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterionAxiomAudit \
  RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterionSignatures \
  RiemannHypothesis.HadamardProduct.CompletedLFunctionAxiomAudit \
  RiemannHypothesis.Xi.CompletedLFunctionInstanceAxiomAudit \
  RiemannHypothesis.Reduction.ArgumentPrincipleBacklundAxiomAudit \
  RiemannHypothesis.PaperXiBridge \
  RiemannHypothesis.PaperXiBridgeAxiomAudit \
  RiemannHypothesis.PaperSignatures
```
