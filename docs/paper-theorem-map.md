# Paper theorem map

This file maps the mathematical claims in `paper/main.tex` to declarations
built by CI.  The headline declaration is

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis <-> EntireXi.LagariasPositivity
```

Its type has no auxiliary analytic hypothesis.  It is an equivalence, not a
proof of either side.

## Generic zero-location core

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Upper-half-plane zero exclusion | `entire_function_no_upper_zeros_of_analytic_nontrivial` | `RealZeros/EntireFunctions.lean` | Proved from entire analyticity, nontriviality, and the punctured weak sign. |
| Real-zero criterion | `entire_function_roots_real_of_analytic_nontrivial` | same | Proved after adding Schwarz reflection. |
| Weak polynomial criterion | `polynomial_antiHerglotz_iff_roots_closedLower` | `RealZeros/Polynomial.lean` | Exact iff for a nonzero complex polynomial. |
| Strict polynomial criterion | `polynomial_strictAntiHerglotz_iff_roots_closedLower` | same | Strict sign iff positive degree and all roots lie in the closed lower half-plane. |
| Schwarz-symmetric strict criterion | `polynomial_strictAntiHerglotz_iff_roots_real` | same | Strict sign iff positive degree and real-rootedness. |
| Sublinear rigidity | `differentiable_eq_const_of_sublinearNormGrowth` | `ComplexAnalysis/GrowthRigidity.lean` | Entire `o(||z||)` functions are constant. |
| Subquadratic rigidity | `differentiable_eq_affine_of_subquadraticNormGrowth` | same | Entire `o(||z||^2)` functions are affine. |
| One-sided real-part upgrade | `hasSubquadraticNormGrowth_of_upperRealGrowth` | `ComplexAnalysis/RealPartGrowth.lean` | Borel--Caratheodory turns an upper real-part bound into full norm growth. |
| Pointwise companion identity | `derivativeCompanionHermiteBiehlerAt_iff_logDerivative_im_neg` | `ComplexAnalysis/DerivativeCompanionHermiteBiehler.lean` | `||F + I F'|| > ||F - I F'||` iff `Im (F'/F) < 0`, including zeros via totalized division. |
| Global companion/sign dictionary | `derivativeCompanionHermiteBiehlerUHP_iff_strictAntiHerglotz` | same | Exact upper-half-plane equivalence for the derivative companion; the general `A+iB`, entire interlacing, and de Branges realization boundaries are tracked separately below. |

## Genus-one products and exact multiplicity

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Nat inverse-square data imply escape | `NatHadamardZeroInvSqData.eventually_large` | `HadamardProduct/NatZeroData.lean` | Proved; escape is not an input field. |
| Arbitrary-index nonpositive response | `hadamardRegularizedLogDerivSeries_real_im_nonpos_indexed` | `HadamardProduct/IndexedRealZeroSign.lean` | Proved for real indexed locations. |
| Arbitrary-index strict response | `hadamardRegularizedLogDerivSeries_real_im_neg_indexed` | same | Proved from one chosen occurrence; no Nat enumeration is required. |
| Entire arbitrary-index product | `infiniteHadamardProduct_differentiable_of_invSq_normProper` | `HadamardProduct/CanonicalProductMultiplicity.lean` | Proved from inverse-square summability and norm properness. |
| Exact product multiplicity | `infiniteHadamardProduct_analyticOrderAt_eq_fiber_natCard` | same | Analytic order equals the cardinality of the location fiber, including repeated locations. |
| Indexed response formula | `logDerivativeResponse_infiniteHadamardProduct_eq_tsum_indexed` | same | Proved away from indexed locations. |
| Low reciprocal mass | `hadamardZeroDyadicLowInvMass`, `hadamardZeroDyadicBelow_finite` | `HadamardProduct/CanonicalProductDyadicGrowth.lean` | Defines the low-bin reciprocal mass; norm properness makes the underlying low-bin occurrence set finite. The term is unavoidable because cumulative cardinality does not control proximity to the origin. |
| Exact inverse-square tail | `HadamardZeroDyadicCumulativeCountData.tailInvSqMass_le` | same | Tail is at most `4 C (K + 3) 2^(-K) + (4/3) C₀ 4^(-K)`. |
| Explicit dyadic product bound | `HadamardZeroDyadicCumulativeCountData.norm_infiniteHadamardProduct_le_exp_logSq`, `.log_norm_infiniteHadamardProduct_le_logSq` | same | For `||z|| <= 2^K`, coefficient is `2 lowMass + 20 C + 14 C₀` at scale `||z|| (K + 1)^2`; no symmetry cancellation or finite-type conclusion. |
| Packaged log-square growth | `HadamardCanonicalProductDyadicLogSqGrowthData`, `HadamardZeroDyadicCumulativeCountData.toCanonicalProductDyadicLogSqGrowthData` | same | Reusable count-to-`O(r (log r + 1)^2)` constructor. |
| Exact negation-pair count | `HadamardNegationPairingData.dyadicBallCard_eq_two_mul_repLoc`, `.repLocDyadicCumulativeCountDataHalved` | `HadamardProduct/PairedCanonicalProductGrowth.lean` | Full radial count is exactly twice the representative count; both visible count constants are halved. |
| Paired product bound | `HadamardZeroDyadicCumulativeCountData.norm_pairedQuadraticProduct_le_exp_rLogR` | same | Exact pairing cancels the genus-one exponentials and gives an explicit `O(r log r)` annular norm bound. It is not finite type. |
| Normalized strict product sign | `infiniteHadamardProduct_strictAntiHerglotz_of_nat_invSqData` | `HadamardProduct/RealZeroSign.lean` | Real nonzero locations imply strict sign. |
| Exact affine criterion | `expAffineGenusOneProduct_strictAntiHerglotz_iff_zeros_real_of_schwarz` | `HadamardProduct/StrictRealZeroCriterion.lean` | Schwarz symmetry derives the real slope. |
| Origin-multiplicity criterion | `expAffineGenusOneProductWithOriginMultiplicity_strictAntiHerglotz_iff_zeros_real_of_schwarz` | `HadamardProduct/OriginMultiplicityCriterion.lean` | Handles an arbitrary finite zero at the origin. |

## Entire quotient and proximity tools

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Completed quotient is entire | `entireQuotientCompletion_differentiable` | `ComplexAnalysis/EntireQuotient.lean` | Equal finite analytic-order divisors remove all quotient singularities. |
| Completed quotient is zero-free | `entireQuotientCompletion_ne_zero` | same | Proved under the same divisor hypotheses. |
| Entire logarithm | `exists_differentiable_log_entireQuotientCompletion` | same | Constructed for the completed quotient. |
| Proximity from pointwise log growth | `HasSubquadraticLogNormGrowthAtInfinity.toProximityGrowthAtInfinity` | `ComplexAnalysis/ProximityGrowth.lean` | Circle-average `log+` growth follows from a pointwise upper bound. |
| Quotient proximity from factor characteristics | `hasSubquadraticProximityGrowthAtInfinity_of_characteristic_factors` | same | Uses meromorphic factorization and the First Main Theorem. |
| Poisson pointwise upgrade | `HasSubquadraticProximityGrowthAtInfinity.toLogNormGrowthAtInfinity` | same | Proximity `o(r^2)` gives a pointwise upper logarithmic norm bound for an entire logarithm. |

## Generic completed-L-function criterion

| Result | Lean declaration | Source | Status and explicit assumptions |
|---|---|---|---|
| Origin-plus-occurrence product | `canonicalProductWithOrigin` | `HadamardProduct/CompletedLFunction.lean` | Generic definition `z^m` times an occurrence-indexed genus-one product. |
| Exact product divisor | `canonicalProductWithOrigin_analyticOrderAt` | same | Requires inverse-square summability and norm properness; gives origin multiplicity or exact location-fiber cardinality. |
| Product log growth | `canonicalProductWithOrigin_hasSubquadraticLogNormGrowthAtInfinity` | same | Requires inverse-square summability. |
| Product characteristic | `canonicalProductWithOrigin_hasSubquadraticCharacteristicGrowthAtInfinity` | same | Also requires norm properness/entireness. |
| Completed-L-function data | `CompletedLFunctionHadamardData` | same | Assumes analytic/nontrivial/even/Schwarz `F`, exact occurrence divisor with dyadic count, real response constant, punctured response expansion, and nonempty support. |
| Matched canonical product | `CompletedLFunctionHadamardData.canonicalProduct_analyticOrderAt` | same | Derived from the structure's exact divisor and dyadic count. |
| Generic characteristic bound | `CompletedLFunctionHadamardData.canonicalProduct_characteristicGrowth` | same | Derived from the structure; no xi import. |
| Generic strict criterion | `CompletedLFunctionHadamardData.onlyRealZeros_iff_strictAntiHerglotz` | same | Exact iff under all fields of `CompletedLFunctionHadamardData`; the count alone does not supply the response expansion. |
| Actual xi instance | `entireXiPullbackCompletedLFunctionHadamardData` | `Xi/CompletedLFunctionInstance.lean` | Constructed without auxiliary hypotheses from the unconditional xi divisor/count and response expansion. |
| Generic criterion specialized to xi | `entireXiPullback_onlyRealZeros_iff_strictAntiHerglotz_generic` | same | Integration theorem; neither side is asserted. |
| Completed zeta-square instance | `entireCompletedZetaSquarePullbackHadamardData` | `Xi/ZetaSquareCompletedLFunctionInstance.lean` | Fully constructed via generic square closure; product reuse test with xi's zero set and doubled multiplicity, not an independent primitive L-function. |
| Zeta-square sign criterion | `riemannHypothesis_iff_entireCompletedZetaSquarePullback_strictAntiHerglotz` | same | Equivalent to RH because squaring does not change the zero set; not independent evidence. |

## Approximation, quartet probe, and symmetry obstruction

| Result | Lean declaration | Source | Status and explicit assumptions |
|---|---|---|---|
| LP approximation data | `LaguerrePolyaApproximationData` | `RealZeros/LaguerrePolyaApproximation.lean` | Assumes locally uniform convergence on `univ` of nonzero Schwarz-symmetric polynomials whose zeros are real. It is an approximation-property package, not a full classical class characterization. |
| Limit is entire and Schwarz | `.differentiable`, `.schwarz` on `LaguerrePolyaApproximationData` | same | Proved from the approximation fields. |
| Response sign closes under the limit | `LaguerrePolyaApproximationData.logDerivative_im_nonpos_away`, `.antiHerglotz` | same | Proved at points where the limit is nonzero, then totalized at zeros. |
| LP real-zero closure | `LaguerrePolyaApproximationData.roots_real` | same | Additionally assumes a nontrivial limit; no xi approximation inhabitant is constructed. |
| General lower probe | `polynomial_upper_root_has_lowerProbe_signViolation` | `RealZeros/SymmetricQuartetProbe.lean` | A nonzero polynomial with an upper-half-plane root has an explicit upper-half-plane non-root probe with positive response imaginary part. |
| Symmetric quartet | `symmetricZeroQuartetPolynomial` | same | Degree-four orbit product, retaining multiplicities if orbit points coincide; proved even and Schwarz symmetric. |
| Quartet sign obstruction | `symmetricZeroQuartet_forces_lowerProbe_signViolation`, `symmetricZeroQuartet_not_antiHerglotz` | same | Requires only that the generating point have positive imaginary part. This is a polynomial diagnostic, not a theorem that xi has such a quartet. |
| Quadratic exponential | `quadraticExponential` | `ComplexAnalysis/SymmetryGrowthObstruction.lean` | `exp(z^2)` is proved entire, zero-free, even, and Schwarz symmetric. |
| Exact response | `logDerivativeResponse_quadraticExponential` | same | Response is exactly `2z`; hence it has an explicit positive upper-half-plane escape. |
| Exact multiplicative drift | `logDerivativeResponse_quadraticExponential_mul` | same | At a point where `F` is differentiable and nonzero, multiplying by `exp(z^2)` adds exactly `2z`. |
| Growth obstruction | `quadraticExponential_not_subquadraticLogNormGrowthAtInfinity` | same | Proves symmetry and zero-freeness alone cannot supply the quotient-growth hypothesis. |

## Jensen, interlacing, Hermite--Biehler, and de Branges layer

| Result or interface | Lean declaration | Source | Status |
|---|---|---|---|
| Jensen identities | `jensenPolynomial_coeff`, `jensenPolynomial_natDegree_eq`, `jensenPolynomial_derivative_succ` | `RealZeros/JensenPolynomial.lean` | Exact coefficient, degree (under visible nonvanishing), and differentiation formulas. |
| Hyperbolicity closure | `PolynomialHyperbolic.derivative`, `jensenPolynomial_hyperbolic_shift_of_succ`, `JensenPolynomialHyperbolicityAtOrigin.allShifts_of_ne_zero` | same | Gauss--Lucas derivative closure and shift propagation under explicit coefficient nonvanishing. |
| Jensen convergence handoff | `JensenConvergenceData.toLaguerrePolyaApproximationData`, `roots_real_of_jensen_hyperbolicity` | same | Proved from a supplied convergence package; no xi inhabitant of the missing analytic convergence/RH-hyperbolicity data is claimed. |
| Polynomial Rolle theorem | `polynomial_derivative_root_between` | `RealZeros/Interlacing.lean` | A derivative root lies between two distinct real roots. |
| Derivative real-root closure | `polynomial_derivative_roots_real` | same | Gauss--Lucas consequence; repeated roots are allowed. |
| Finite interlacing consequences | `OrientedStrictInterlacingPolynomialData.no_common_real_root`, `.derivative_root_between_a` | same | Exhaustion/no-common-root and gap derivative-root results from explicit factorization/interlacing data. |
| Polynomial derivative-companion criterion | `realPolynomial_derivativeCompanion_hermiteBiehler_iff_roots_real` | `ComplexAnalysis/HermiteBiehler.lean` | Unconditional iff: for nonzero real `p`, strict Hermite--Biehler dominance for `p+i p'` is equivalent to positive degree and all complex roots real. |
| No-real-zero refinement | `realPolynomial_derivativeCompanion_hermiteBiehlerNoRealZeros_iff` | same | Adds exactly the absence of common real roots of `p` and `p'`; does not conflate RH with simplicity. |
| General normalized polynomial theorem | `NormalizedPolynomialHermiteBiehlerTheoremData` | same | Exact forward/reverse interface for arbitrary normalized `A+iB`; no inhabitant is constructed. |
| Entire interlacing theorem | `EntireHermiteBiehlerInterlacingTheoremData` | same | Pair-specific exact interface with the necessary growth/bounded-type work left explicit; no inhabitant is constructed. |
| de Branges definitions | `UpperHalfPlaneHardyTwo`, `DeBrangesSpaceMember`, `deBrangesKernel` | `ComplexAnalysis/DeBrangesSpace.lean` | Definitions are formalized. |
| de Branges realization | `DeBrangesHilbertRealization` | same | Hilbert completion, evaluation, kernel, and reproducing theorem remain an explicit uninhabited interface. |

## Exact xi/zeta bridge and canonical divisor

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Exact xi/zeta zero set | `entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero` | `Xi/RiemannHypothesisBridge.lean` | Proved including exceptional values. |
| RH iff real pullback zeros | `riemannHypothesis_iff_entireXiPullback_zeros_real` | same | Exact bridge to Mathlib's `RiemannHypothesis`. |
| Strict critical-strip geometry | `entireRiemannXi_zero_re_mem_Ioo`, `entireXiPullback_zero_im_abs_lt_half` | same | Proved without RH. |
| Finite pullback analytic order | `entireXiPullback_analyticOrderAt_ne_top` | `Xi/CanonicalDivisor.lean` | Proved at every point. |
| Canonical occurrence type | `EntireXiPullbackZeroOccurrence` | same | Repeats each nonzero zero according to `analyticOrderNatAt`. |
| Exact occurrence fiber | `entireXiPullbackZeroOccurrence_fiber_natCard` | same | Fiber cardinality equals pullback analytic multiplicity. |
| Pullback/zeta multiplicity | `entireXiPullbackZeroOccurrence_fiber_natCard_eq_riemannZeta_order` | `Xi/ZetaMultiplicityBridge.lean` | Exact local multiplicity transfer to `riemannZeta`. |
| Negation pairing | `entireXiPullbackZeroOccurrenceNegEquiv` | `Xi/CanonicalDivisor.lean` | Evenness preserves locations and multiplicities. |
| Norm properness and countability | `entireXiPullbackZeroOccurrenceNormProper`, `entireXiPullbackZeroOccurrence_countable_holds` | same | Proved unconditionally. |

## Concrete theta--Mellin and Jensen construction

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Actual theta kernel | `hurwitzThetaMellinKernel` | `Xi/ThetaKernelMellinGrowth.lean` | Mathlib's modified self-dual Hurwitz theta kernel, not assumed data. |
| Exact inversion | `hurwitzThetaMellinKernel_inversion` | same | Proved with weight `1/2`. |
| Two-sided decay | `hurwitzThetaMellinTwoSidedExponentialDecay` | same | Constructed from the actual kernel. |
| Mellin factorial envelope | `norm_mellin_hurwitzThetaMellinKernel_le_factorial` | same | Proved for all complex parameters and suitable natural exponent. |
| Completed-zeta Mellin identity | `completedRiemannZeta₀_eq_thetaMellin` | same | Exact identity with Mathlib's pole-subtracted completed zeta. |
| Completed-zeta factorial bound | `norm_completedRiemannZeta₀_le_factorial` | same | Proved from the concrete Mellin estimate. |
| Jensen center value | `entireXiPullback_jensenCenter_value` | `Xi/JensenDyadicCountBridge.lean` | `EntireXiPullback (I/2) = 1/2`, hence the center is nonzero. |
| Occurrence/divisor comparison | `entireXiPullbackZeroOccurrence_dyadicBallCard_le_divisor` | same | Multiplicity-bearing canonical occurrences inject into the analytic divisor counted by Jensen. |
| Jensen count constructor | `EntireXiPullbackDyadicBoundaryGrowthData.toDyadicCumulativeCountData` | same | Concrete boundary growth gives cumulative dyadic count data. |
| Jensen distribution constructor | `EntireXiPullbackDyadicBoundaryGrowthData.toCanonicalZeroDistribution` | same | Count data give inverse-square canonical distribution. |
| Xi factorial envelope | `norm_entireXiPullback_le_factorial_of_norm_le_nat` | `Xi/EntireXiMellinGrowth.lean` | Theta bound survives xi's polynomial prefactor. |
| Concrete boundary package | `entireXiPullbackThetaDyadicBoundaryGrowthData` | same | Fully constructed order-one dyadic boundary data. |
| Concrete zero distribution | `entireXiPullbackCanonicalZeroDistributionFromTheta` | same | Fully constructed inverse-square distribution for the actual xi divisor. |
| Explicit radial order-one bound | `EntireXiPullbackDyadicBoundaryGrowthData.log_norm_le_orderOne` | `Xi/EntireXiOrderOneGrowth.lean` | `log ||Xi(z)|| <= C r (log r + 1) + C0` outside the dyadic threshold. |
| Concrete order-one data | `entireXiPullback_orderOneLogNormUpperGrowthData` | same | Unconditional one-sided `O(r log r)` logarithmic norm bound. This is not finite exponential type (`O(r)`). |
| Literal ray limsup | `rLogRRayIndicator`, `entireXiPullback_rLogRRayIndicator_add_pi`, `entireXiPullback_rLogRRayIndicator_neg` | `Xi/EntireXiIndicatorUpper.lean` | `EReal` limsup of the normalized ray quotient, with exact pi-periodicity and reflection. |
| Ray-indicator upper bound | `entireXiPullback_rLogRRayIndicator_le_rLogRRate` | same | Unconditional direction-uniform upper bound inherited from radial `O(r log r)` growth. |
| Exact profile target | `EntireXiPullbackExactRLogRIndicator` | same | Precisely states the predicted `|sin θ|/2` equality; no inhabitant is constructed because matching lower asymptotics are absent. |

The Jensen route proves the cumulative estimate needed for inverse-square
summability.  It does not claim a unit-shell Backlund--Turing estimate.  The
generic fixed-geometric-rate variant explicitly requires a base `< 4`.

## Canonical product, xi growth, and quotient growth

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Entire canonical product | `entireXiPullbackCanonicalProduct_differentiable` | `HadamardProduct/CanonicalProductMultiplicity.lean` | Instantiated with the concrete theta/Jensen distribution. |
| All-point divisor equality | `entireXiPullbackCanonicalProduct_analyticOrderAt` | same | Product and pullback have equal analytic order everywhere, including zero. |
| Global product response | `logDerivativeResponse_entireXiPullbackCanonicalProduct` | `Xi/CanonicalQuotientCriterion.lean` | Origin pole plus regularized occurrence series. |
| Xi pointwise upper growth | `entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity` | `Xi/EntireXiLogNormGrowth.lean` | Unconditional `log ||Xi(z)|| = o(||z||^2)` upper bound via maximum modulus. |
| Genus-one tail growth | `infiniteHadamardProduct_hasSubquadraticLogNormGrowthAtInfinity` | `Xi/CanonicalProductCharacteristicGrowth.lean` | Proved from inverse-square summability by finite-head/tail splitting. |
| Canonical-product log growth | `entireXiPullbackCanonicalProduct_logNorm_subquadraticAtInfinity` | same | Includes the finite origin monomial. |
| Canonical-product characteristic | `entireXiPullbackCanonicalProduct_characteristic_subquadraticAtInfinity` | same | Unconditional after instantiating the concrete distribution. |
| Nonzero xi product log-square data | `entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData` | `Xi/CanonicalProductOrderOneGrowth.lean` | Unconditional instance for the multiplicity-bearing nonzero occurrence product; the separate origin monomial is excluded. |
| Concrete nonzero product bound | `entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_logSq` | same | Packaged count-only `O(r (log r + 1)^2)` bound; it does not assert finite exponential type. |
| Paired xi product identity | `entireXiPullbackInfiniteHadamardProduct_eq_pairedQuadraticProduct` | `Xi/CanonicalProductPairedGrowth.lean` | Exact reindexing by the fixed-point-free negation involution. |
| Paired xi product bound | `entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_rLogR` | same | Unconditional explicit `O(r log r)` annular bound for the nonzero xi product. |
| Completed canonical quotient | `entireXiPullbackCanonicalQuotient_differentiable`, `entireXiPullbackCanonicalQuotient_ne_zero` | `Xi/CanonicalQuotientCriterion.lean` | Entire and nowhere zero from exact divisor matching. |
| Global quotient logarithm | `exists_differentiable_log_entireXiPullbackCanonicalQuotient` | same | Constructed, not assumed. |
| Quotient proximity | `entireXiPullbackCanonicalQuotient_proximity_subquadratic_of_xiProximity` | `Xi/CanonicalQuotientCharacteristicGrowth.lean` | First Main Theorem avoids a pointwise denominator lower bound. |
| Pointwise quotient bound | `entireXiPullbackCanonicalQuotient_logNorm_subquadraticAtInfinity_of_xiLogNorm` | same | Poisson upgrades quotient proximity. |
| One-sided growth package | `EntireXiPullbackCanonicalQuotientLogNormGrowthData.of_xiLogNorm_and_productCharacteristic` | same | Combines concrete distribution, xi upper growth, and product characteristic. |
| Full log growth | `EntireXiPullbackCanonicalQuotientLogNormGrowthData.toQuotientGrowthData` | `Xi/CanonicalQuotientLogNormGrowth.lean` | Borel--Caratheodory controls the entire logarithm. |
| Affine then constant log | `.quotientLog_eq_affine`, `.quotientLog_eq_const` on `EntireXiPullbackCanonicalQuotientLogNormGrowthData` | same | Cauchy rigidity gives affine form; evenness kills the slope. |

## Unconditional factorization, response, and equivalence

| Result | Lean declaration | Source | Status |
|---|---|---|---|
| Fully constructed quotient-growth data | `entireXiPullbackCanonicalQuotientLogNormGrowthDataUnconditional` | `Xi/UnconditionalLagariasEquivalence.lean` | No unproved count or growth field remains. |
| Fully constructed response data | `entireXiPullbackCanonicalHadamardLogDerivativeDataUnconditional` | same | Obtained from the concrete quotient-growth package. |
| Constant canonical factorization | `entireXiPullback_exists_constant_factorization_unconditional` | same | `Exists c != 0, EntireXiPullback = c * canonicalProduct`. |
| Canonical response expansion | `entireXiPullback_logDerivative_canonicalExpansion_unconditional` | same | Punctured origin-plus-occurrence expansion with zero affine coefficient. |
| Pullback sign equivalence | `riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional` | same | No auxiliary hypothesis. |
| Right-half-plane sign equivalence | `riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_unconditional` | same | No auxiliary hypothesis. |
| Strict Lagarias equivalence | `riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional` | same | Fully formalized classical equivalence; not a proof of RH. |
| Xi companion/sign identity | `entireXiPullback_derivativeCompanionHermiteBiehler_iff_strictAntiHerglotz` | `Xi/DerivativeCompanionHermiteBiehlerCriterion.lean` | Exact translation of the existing pullback sign predicate. |
| RH iff companion dominance | `riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional` | same | Assumption-free biconditional; neither side is proved, and no uninhabited general Hermite--Biehler/de Branges interface is used. |

The forward implication from Lagarias positivity to RH is independently
available as `riemannHypothesis_of_entireXi_lagariasPositivity` and uses the
local pole probe rather than the canonical factorization.

## Direct rectangle/Backlund interface

| Result or interface | Lean declaration | Source | Status |
|---|---|---|---|
| Safe contour heights | `ZetaRectangle.exists_zetaGoodHeight_between`, `ZetaRectangle.safeContourHeight_nonempty` | `ArgumentPrinciple/Rectangles.lean` | Proved from finiteness of actual zeta-zero heights; no contour theorem assumed. |
| Geometric admissibility | `ZetaRectangle.admissibleForZeta_of_wide_positive_good` | same | Proved for a wide positive rectangle with good horizontal heights. |
| Fixed four-edge integral | `ZetaRectangle.rectangleLogDerivIntegral` | `ArgumentPrinciple/BoundaryIntegrals.lean` | Explicit sum of four oriented interval integrals of `zeta' / zeta`; independent of the zero count. |
| Uniform right-edge bound | `ZetaRectangle.norm_standard_rightLogDerivIntegral_le` | same | A single von-Mangoldt-series constant bounds the entire standard right edge uniformly in height. |
| Finite principal-part residue identity | `ZetaRectangle.rectangleBoundaryIntegral_finitePrincipalPart_eq` | `ArgumentPrinciple/Residues.lean` | Exact rectangle integral of arbitrary finite inside/outside pole sums with visible coefficients. |
| Zeta-slab principal part | `ZetaRectangle.rectangleBoundaryIntegral_zetaSlabPrincipalPart_eq` | `ArgumentPrinciple/ZetaCounts.lean` | Exact `2πi` times the multiplicity-weighted slab count for the finite zeta-zero principal part. It is not yet the integral of actual `zeta'/zeta`. |
| Rectangle/slab support | `ZetaRectangle.isNontrivialZetaZeroInside_iff_heightSlab` | `ArgumentPrinciple/ZetaCounts.lean` | Proved for wide rectangles with good top height. |
| Rectangle argument-principle interface | `ZetaRectangle.ArgumentPrincipleFormula` | same | Stores realization of the explicit boundary index and its equality to the actual weighted slab count. No inhabitant is constructed. |
| Exact canonical slab count | `ZetaRectangle.ArgumentPrincipleFormula.argumentIndex_eq_canonicalSlabCard`, `.rectangleLogDerivIntegral_eq_canonicalSlabCard` | `Reduction/ArgumentPrincipleBacklund.lean` | Proved from a supplied rectangle formula and the exact xi/zeta multiplicity bridge. |
| Standard-rectangle residue input | `ZetaRectangle.ZetaStandardRectangleResidueFormula A` | `ArgumentPrinciple/ZetaCounts.lean` | **First analytic gap:** actual `zeta'/zeta` must be reduced to the proved principal-part identity on every large safe rectangle, including the zeta pole. No inhabitant is constructed. |
| Fixed-contour Backlund input | `ZetaRectangle.ZetaStandardRectangleBacklundBound F` | same | **Second analytic gap:** the full four-edge term from that same residue formula is `O(log T)`. The right edge alone is already bounded. No inhabitant is constructed. |
| Direct-route remainder | `ZetaRectangle.ZetaStandardRectangleResidueFormula.toBacklundTuringRemainderBound` | `Reduction/ArgumentPrincipleBacklund.lean` | The two exact fixed-contour inputs produce the concrete zeta remainder package. |
| Direct-route distribution | `ZetaRectangle.ZetaStandardRectangleResidueFormula.toCanonicalZeroDistribution` | same | Conditional on the same two inputs. |
| Route comparison | `standardRectangleBacklund_zeroDistribution_eq_thetaJensen` | same | Both constructions land in the same proposition for the same exact occurrence divisor; equality uses proof irrelevance. |

The optional direct route is therefore explicit but incomplete at exactly two
analytic inputs.  The older `ZetaRiemannVonMangoldtArgumentFormula` and
`ZetaBacklundArgumentBound` remain legacy abstract interfaces not tied to the
contour.  This route is not used by the unconditional xi--Lagarias theorem.

## Retained alternative interfaces

These declarations remain mathematically useful but are not prerequisites of
the unconditional theorem:

| Interface | Role | Current status |
|---|---|---|
| `EntireXiPullbackCanonicalBacklundTuringHeightCountData` | Older abstract construction of canonical distribution from `N = N0 + S` and a logarithmic remainder bound. | The direct rectangle layer now refines the missing remainder into the two analytic inputs listed above. |
| `EntireXiPullbackCanonicalHadamardLogDerivativeData` | Direct response-level input. | A concrete inhabitant is now constructed by the unconditional quotient route. |
| `EntireXiPullbackCanonicalRemainderData` | Entire sublinear response-remainder route. | Remains a conditional reusable interface. |
| `EntireXiPullbackExpAffineHadamardData` | Stronger Nat-indexed legacy factorization bundle. | Remains a compatibility interface; it is unnecessary for the headline result. |

## Trust boundary

CI builds:

```text
RiemannHypothesis.PaperCoreAxiomAudit
RiemannHypothesis.PaperXiBridgeAxiomAudit
RiemannHypothesis.Xi.UnconditionalLagariasEquivalenceAxiomAudit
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
RiemannHypothesis.PaperSignatures
```

The xi audit explicitly checks the concrete distribution, xi growth,
canonical-product characteristic, explicit order-one xi bound, explicit
canonical-product dyadic growth and its xi instance, quotient-growth data,
constant factorization, response expansion, the derivative-companion
dictionary and xi criterion, generic completed-L-function instance,
LP/quartet/obstruction results, direct-route adapter, and the unconditional
equivalences.
Fresh output contains only:

```text
propext, Classical.choice, Quot.sound
```

No paper theorem uses a project-defined axiom, `sorry`, or `admit`.

## Explicitly absent results

The artifact does not contain:

1. a proof of `RiemannHypothesis`;
2. a proof of `EntireXi.LagariasPositivity`;
3. simplicity of xi or zeta zeros;
4. an inhabitant of `ZetaStandardRectangleResidueFormula A` or of
   `ZetaStandardRectangleBacklundBound F` for the direct rectangle route;
5. a finite-exponential-type xi bound—the proved one-sided logarithmic norm
   bound is `O(r log r)`, not `O(r)`;
6. a finite-type conclusion from cumulative product counts—the direct
   nonzero-product estimate is `O(r (log r + 1)^2)`, retains the low finite
   reciprocal mass, and uses no symmetry cancellation;
7. `LaguerrePolyaApproximationData EntireXiPullback` or a claim that the new
   approximation package is a full characterization of the classical class;
8. an inhabitant of the general normalized polynomial or entire
   Hermite--Biehler/interlacing theorem, or of `DeBrangesHilbertRealization`;
9. a numerical verification of RH; or
10. a claim that the underlying classical equivalence is new.

The publication contribution is the formal theorem, the construction of all
previously isolated analytic inputs on the active route, the reusable Lean
infrastructure, and the audited dependency boundary.
