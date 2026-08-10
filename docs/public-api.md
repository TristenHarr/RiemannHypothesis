# Reviewer-facing public API

The supported paper surface is defined by the aggregates
`RiemannHypothesis.PaperCore` and
`RiemannHypothesis.PaperXiBridge`.  Historical exploratory names in
`Deprecated/` are compatibility material, not the publication API.

## Headline theorem

```lean
theorem riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
    RiemannHypothesis <-> EntireXi.LagariasPositivity
```

This is an assumption-free equivalence and not a proof of either proposition.

Related concrete capstones are:

```lean
theorem riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional
theorem riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_unconditional
theorem riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional
theorem entireXiPullback_exists_constant_factorization_unconditional
theorem entireXiPullback_logDerivative_canonicalExpansion_unconditional
```

## Concrete xi construction

The principal construction values and growth theorems are:

```lean
OrderOneLogNormUpperGrowthData
EntireXiPullbackDyadicBoundaryGrowthData.log_norm_le_orderOne
EntireXiPullbackDyadicBoundaryGrowthData.toOrderOneLogNormUpperGrowthData
entireXiPullbackThetaDyadicBoundaryGrowthData
entireXiPullbackCanonicalZeroDistributionFromTheta
entireXiPullback_orderOneLogNormUpperGrowthData
entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData
entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_logSq
entireXiPullbackPairedCanonicalProductDyadicRLogRGrowthData
entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_rLogR
entireXiPullback_rLogRRayIndicator_le_rLogRRate
entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity
entireXiPullbackCanonicalProduct_characteristic_subquadraticAtInfinity
entireXiPullbackCanonicalQuotientLogNormGrowthDataUnconditional
entireXiPullbackCanonicalHadamardLogDerivativeDataUnconditional
entireXiPullbackCompletedLFunctionHadamardData
entireXiPullback_onlyRealZeros_iff_strictAntiHerglotz_generic
EntireXiPullback.DerivativeCompanionHermiteBiehlerSign
entireXiPullback_derivativeCompanionHermiteBiehler_iff_strictAntiHerglotz
riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional
```

`entireXiPullback_orderOneLogNormUpperGrowthData` gives a one-sided
`O(r log r)` bound for the logarithmic norm.  It does not claim finite
exponential type, which would require an `O(r)` bound.

`entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData` is a separate
count-only `O(r (log r + 1)^2)` package for the product over nonzero xi
occurrences.  Exact fixed-point-free negation pairing then proves that the
full radial count is twice the representative count, halves both count
constants, reindexes the product into quadratic factors, and yields
`entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_rLogR`.  This sharper
`O(r log r)` bound still makes no finite-type claim.  The literal `EReal`
ray-limsup is exposed by `rLogRRayIndicator`; the proved result is only the
upper bound above. `EntireXiPullbackExactRLogRIndicator` states the expected
matching profile and is deliberately uninhabited.

The concrete theta/Jensen foundation is exposed through:

```lean
hurwitzThetaMellinTwoSidedExponentialDecay
norm_mellin_hurwitzThetaMellinKernel_le_factorial
norm_completedRiemannZeta₀_le_factorial
entireXiPullback_jensenCenter_value
EntireXiPullbackDyadicBoundaryGrowthData.toCanonicalZeroDistribution
```

## Generic reusable API

The recommended generic declarations include:

```lean
entire_function_no_upper_zeros_of_analytic_nontrivial
entire_function_roots_real_of_analytic_nontrivial
polynomial_antiHerglotz_iff_roots_closedLower
polynomial_strictAntiHerglotz_iff_roots_closedLower
polynomial_strictAntiHerglotz_iff_roots_real
differentiable_eq_const_of_sublinearNormGrowth
differentiable_eq_affine_of_subquadraticNormGrowth
infiniteHadamardProduct_analyticOrderAt_eq_fiber_natCard
logDerivativeResponse_infiniteHadamardProduct_eq_tsum_indexed
hadamardZeroDyadicLowInvMass
HadamardZeroDyadicCumulativeCountData.tailInvSqMass_le
HadamardZeroDyadicCumulativeCountData.norm_infiniteHadamardProduct_le_exp_logSq
HadamardZeroDyadicCumulativeCountData.log_norm_infiniteHadamardProduct_le_logSq
HadamardCanonicalProductDyadicLogSqGrowthData
HadamardZeroDyadicCumulativeCountData.toCanonicalProductDyadicLogSqGrowthData
HadamardNegationPairingData.dyadicBallCard_eq_two_mul_repLoc
HadamardNegationPairingData.repLocDyadicCumulativeCountDataHalved
HadamardZeroDyadicCumulativeCountData.norm_pairedQuadraticProduct_le_exp_rLogR
entireQuotientCompletion_differentiable
entireQuotientCompletion_ne_zero
exists_differentiable_log_entireQuotientCompletion
hasSubquadraticNormGrowth_of_upperRealGrowth
HasSubquadraticProximityGrowthAtInfinity.toLogNormGrowthAtInfinity
hasSubquadraticProximityGrowthAtInfinity_of_characteristic_factors
canonicalProductWithOrigin_analyticOrderAt
canonicalProductWithOrigin_hasSubquadraticCharacteristicGrowthAtInfinity
CompletedLFunctionHadamardData.canonicalProduct_analyticOrderAt
CompletedLFunctionHadamardData.canonicalProduct_characteristicGrowth
CompletedLFunctionHadamardData.onlyRealZeros_iff_strictAntiHerglotz
LaguerrePolyaApproximationData.logDerivative_im_nonpos_away
LaguerrePolyaApproximationData.roots_real
polynomial_upper_root_has_lowerProbe_signViolation
symmetricZeroQuartet_forces_lowerProbe_signViolation
logDerivativeResponse_quadraticExponential_mul
quadraticExponential_not_subquadraticLogNormGrowthAtInfinity
DerivativeCompanionHermiteBiehlerAt
DerivativeCompanionHermiteBiehlerUHP
derivativeCompanionHermiteBiehlerAt_iff_logDerivative_im_neg
DerivativeCompanionHermiteBiehlerAt.ne_zero
derivativeCompanionHermiteBiehlerUHP_iff_strictAntiHerglotz
PolynomialHyperbolic.derivative
jensenPolynomial_derivative_succ
polynomial_derivative_root_between
polynomial_derivative_roots_real
realPolynomial_derivativeCompanion_hermiteBiehler_iff_roots_real
realPolynomial_derivativeCompanion_hermiteBiehlerNoRealZeros_iff
```

The main generic structures have nontrivial fields:

- `CompletedLFunctionHadamardData F ι` assumes the analytic symmetries,
  exact divisor with dyadic count, real response constant, punctured response
  expansion, and nonempty support.  The xi instance constructs every field.
- `LaguerrePolyaApproximationData F` assumes locally uniform convergence of
  nonzero Schwarz-symmetric real-rooted polynomial approximants.  The
  `roots_real` theorem additionally assumes that the limit is nontrivial; no
  xi inhabitant is exported.
- `HadamardCanonicalProductDyadicLogSqGrowthData zeroLoc` packages the
  threshold, coefficient, and dyadic norm bound.  The canonical constructor
  uses coefficient `2 lowMass + 20 C + 14 C₀`; its sharper inverse-square
  tail is `4 C (K + 3) 2^(-K) + (4/3) C₀ 4^(-K)`.  The low finite reciprocal
  mass is not controlled by cumulative count data.

The symmetric-quartet and `exp(z^2)` declarations are diagnostics.  They do
not prove RH; they show respectively how an off-real orbit violates the sign
and why divisor plus symmetry data cannot replace quotient growth.

The derivative-companion API is an exact norm/sign dictionary.  Its xi/RH
biconditional is a corollary of the existing strict anti-Herglotz theorem.
The repository also exports Jensen-polynomial identities and hyperbolicity
closure, polynomial Rolle/Gauss--Lucas and finite interlacing consequences,
the unconditional real-polynomial derivative-companion Hermite--Biehler
criterion, and the general predicates and theorem interfaces.  It does not
construct inhabitants of `EntireXiJensenCriterionData`,
`NormalizedPolynomialHermiteBiehlerTheoremData`,
`EntireHermiteBiehlerInterlacingTheoremData`, or
`DeBrangesHilbertRealization`.

## Direct rectangle/Backlund API

The concrete geometric and integral surface is:

```lean
ZetaRectangle.exists_zetaGoodHeight_between
ZetaRectangle.admissibleForZeta_of_wide_positive_good
ZetaRectangle.rectangleLogDerivIntegral
ZetaRectangle.norm_standard_rightLogDerivIntegral_le
ZetaRectangle.rectangleBoundaryIntegral_finitePrincipalPart_eq
ZetaRectangle.rectangleBoundaryIntegral_zetaSlabPrincipalPart_eq
ZetaRectangle.isNontrivialZetaZeroInside_iff_heightSlab
ZetaRectangle.ArgumentPrincipleFormula.rectangleLogDerivIntegral_eq_canonicalSlabCard
```

The two exact analytic inputs are:

```lean
F : ZetaRectangle.ZetaStandardRectangleResidueFormula A
B : ZetaRectangle.ZetaStandardRectangleBacklundBound F
```

Neither is inhabited.  Given both, the public adapters are:

```lean
F.toBacklundTuringRemainderBound B
F.toCanonicalZeroDistribution B
standardRectangleBacklund_zeroDistribution_eq_thetaJensen F B
```

Thus the explicit rectangle route is an honest conditional second route.  The
finite-principal-part residue calculation and right-edge bound are proved, but
the zeta/principal-part holomorphic-remainder theorem and complete four-edge
Backlund estimate are not.  The older
`ZetaRiemannVonMangoldtArgumentFormula` and `ZetaBacklundArgumentBound` are
legacy abstract interfaces not tied to the contour.  The unconditional
headline theorem continues to use theta--Mellin/Jensen.

## Alternative interfaces

The following structures remain supported for reuse and comparison, but are
not hypotheses of the headline theorem:

```lean
EntireXiPullbackCanonicalBacklundTuringHeightCountData
EntireXiPullbackCanonicalHadamardLogDerivativeData
EntireXiPullbackCanonicalRemainderData
EntireXiPullbackCanonicalQuotientLogNormGrowthData
EntireXiPullbackExpAffineHadamardData
```

In particular, the concrete Backlund--Turing remainder bound is not
constructed.  The exact fixed-contour interface refines that missing work into
the two analytic inputs above.  The unconditional theorem instead instantiates
the zero distribution with the theta--Mellin/Jensen construction.

## Stability checks

`RiemannHypothesis.PaperSignatures` is the authoritative exact-type
regression module.  Assumptions are checked by
`RiemannHypothesis.PaperCoreAxiomAudit`,
`RiemannHypothesis.PaperXiBridgeAxiomAudit`, and
`RiemannHypothesis.Xi.UnconditionalLagariasEquivalenceAxiomAudit`.

Focused audits also cover:

```text
RiemannHypothesis.Xi.EntireXiOrderOneGrowthAxiomAudit
RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowthAxiomAudit
RiemannHypothesis.Xi.CanonicalProductOrderOneGrowthAxiomAudit
RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehlerAxiomAudit
RiemannHypothesis.ComplexAnalysis.DerivativeCompanionHermiteBiehlerSignatures
RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterionAxiomAudit
RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterionSignatures
RiemannHypothesis.HadamardProduct.CompletedLFunctionAxiomAudit
RiemannHypothesis.Xi.CompletedLFunctionInstanceAxiomAudit
RiemannHypothesis.RealZeros.LaguerrePolyaApproximationAxiomAudit
RiemannHypothesis.RealZeros.SymmetricQuartetProbeAxiomAudit
RiemannHypothesis.ComplexAnalysis.SymmetryGrowthObstructionAxiomAudit
RiemannHypothesis.Reduction.ArgumentPrincipleBacklundAxiomAudit
RiemannHypothesis.Reduction.ArgumentPrincipleBacklundSignatures
```

The accepted axiom set is:

```text
propext, Classical.choice, Quot.sound
```
