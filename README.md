# Strict Logarithmic-Derivative Criteria for Zero Location in Lean

This repository is a Lean 4 / Mathlib formalization of logarithmic-derivative
criteria for locating zeros of analytic functions.  It develops reusable
results for entire functions, polynomials, genus-one canonical products,
growth rigidity, and quotients of entire functions with matching divisors.
The Riemann-xi specialization culminates in the assumption-free theorem

```lean
theorem riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
    RiemannHypothesis <-> EntireXi.LagariasPositivity
```

This is a fully formalized equivalence, **not a proof of the Riemann
hypothesis**.  Neither `RiemannHypothesis` nor
`EntireXi.LagariasPositivity` is proved.  The theorem says that the two
classical statements are equivalent, with no auxiliary count, factorization,
or growth hypothesis left in its signature.

## What is new in the formal package

The generic layer proves:

- a local pole-probe theorem: a nontrivial entire function whose punctured
  logarithmic derivative has the anti-Herglotz sign has no upper-half-plane
  zeros;
- exact weak and strict polynomial criteria, including the nonconstant edge
  condition forced by strictness and the distinction between totalized and
  punctured division;
- arbitrary-index sign theorems for regularized genus-one response series,
  with strictness obtained from one retained occurrence;
- product convergence, differentiability, exact fiber multiplicity, and the
  logarithmic-derivative series under inverse-square summability and norm
  properness;
- an explicit dyadic head/tail estimate turning a cumulative
  `C (n + 1) 2^n + C₀` zero count into count-only
  `O(r (log r + 1)^2)` logarithmic-norm growth for the genus-one product;
- moving-center Cauchy rigidity: sublinear entire functions are constant and
  subquadratic entire functions are affine;
- completion of `f / g` across common zeros when `f` and `g` have the same
  finite analytic-order divisor, including a nowhere-zero entire quotient
  and an entire logarithm;
- a Poisson--Nevanlinna bridge from circle-average proximity growth to a
  pointwise upper logarithmic norm bound; and
- the exact derivative-companion identity equating
  `||F + I F'|| > ||F - I F'||` with strict negativity of
  `Im (F'/F)`, pointwise and on the upper half-plane.

A reusable follow-up layer packages these ingredients in
`CompletedLFunctionHadamardData F ι`.  Its fields deliberately expose the
assumptions: entire nontrivial even Schwarz-symmetric `F`, an
occurrence-indexed exact analytic divisor with a cumulative dyadic count, a
real constant response term, the punctured logarithmic-derivative expansion,
and nonempty residue support.  From those fields it constructs the canonical
product and proves
`HasOnlyRealZeros F ↔ StrictAntiHerglotzUHP (logDerivativeResponse F)`.
The actual xi pullback inhabits this generic interface without additional
hypotheses.  `CompletedLFunctionHadamardData.mul` and `.sq` prove closure
under products using a disjoint-sum occurrence divisor, retaining exact
analytic multiplicity and adding count/response constants.  The centered
entire completion of the self-dual product L-function `ζ(s)^2` is a second
fully inhabited instance.  It is a product example, not an independent
primitive L-function: its zero set is xi's zero set with doubled
multiplicity.

Three further modules stress-test the boundary rather than assert new RH
evidence.  `LaguerrePolyaApproximationData` proves closure of the sign and
real-zero property under locally uniform limits of nonzero Schwarz-symmetric
real-rooted polynomials, assuming the limit is nontrivial.  A symmetric
degree-four zero-orbit polynomial gives an explicit lower probe where an
off-real quartet violates the sign.  Finally, multiplication by `exp(z^2)`
is proved to preserve zeros, evenness, and Schwarz symmetry while shifting
the logarithmic derivative by exactly `2z`.

The dyadic product-growth layer keeps all constants visible.  Its count-only
coefficient is `2 * lowMass + 20 * C + 14 * C₀`, while the inverse-square
tail beyond bin `K` is bounded by
`4 * C * (K + 3) * 2^(-K) + (4/3) * C₀ * 4^(-K)`.  The finite reciprocal
mass of the bins below `max 1 lower` is unavoidable from cumulative counts
alone, since finitely many zeros may approach the origin.  A separate exact
fixed-point-free negation pairing reindexes the xi product into quadratic
factors, proves that the full radial count is twice the representative count,
halves both visible count constants, and improves the nonzero xi product to
an `O(r log r)` annular bound.  Neither result is a finite-exponential-type
theorem.

The xi layer then constructs the classical data rather than assuming it:

1. `entireRiemannXi` is connected exactly to Mathlib's nontrivial zeta zeros,
   and Mathlib's `RiemannHypothesis` is proved equivalent to real-rootedness of
   the centered pullback `EntireXiPullback`.
2. `EntireXiPullbackZeroOccurrence` repeats every nonzero pullback zero by its
   exact `analyticOrderNatAt`.  Its fibers have the correct multiplicity, and
   the divisor is locally finite, norm-proper, and countable.
3. Mathlib's modified self-dual Hurwitz theta kernel is given global
   two-sided exponential decay.  Its Mellin transform receives a factorial
   envelope, which transfers to the completed zeta function and to xi.
4. Jensen's inequality at the concrete center `I / 2` converts the dyadic
   boundary bound into a multiplicity-aware cumulative zero count and hence
   inverse-square summability.  This constructs
   `entireXiPullbackCanonicalZeroDistributionFromTheta` unconditionally.
5. Maximum modulus propagates the same dyadic estimate to the explicit
   one-sided bound `log ||Xi(z)|| = O(r log r)`, packaged as
   `entireXiPullback_orderOneLogNormUpperGrowthData`.  Its previously used
   subquadratic consequence is
   `entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity`.  The sharper
   result is **not** a finite-exponential-type theorem.
6. The same cumulative count directly instantiates explicit
   `O(r (log r + 1)^2)` dyadic growth data for the nonzero occurrence product.
   This count-only estimate excludes the separate origin monomial and makes no
   symmetry-cancellation or finite-type claim.
7. A finite-head/inverse-square-tail majorant proves subquadratic logarithmic
   growth and Nevanlinna characteristic growth for the canonical genus-one
   product.
8. Exact divisor matching completes the xi/product quotient and constructs
   its global entire logarithm.  The First Main Theorem controls quotient
   proximity without a pointwise lower bound on the product; Poisson upgrades
   this to the one-sided pointwise quotient bound used by
   Borel--Caratheodory and Cauchy rigidity.
9. The quotient logarithm is affine.  Evenness kills its slope, yielding a
   nonzero constant-times-canonical-product factorization and the punctured
   canonical logarithmic-derivative expansion.
10. Real pullback zeros give the strict anti-Herglotz sign through the
   regularized series, while the pole probe gives the converse zero-location
   implication.  Transport through the critical-line pullback gives the
   strict Lagarias equivalence above.

The final sign statement also has an unconditional derivative-companion norm
form: RH is equivalent to strict upper-half-plane dominance of
`EntireXiPullback + I * deriv EntireXiPullback` over the companion with the
minus sign.  The repository additionally proves Jensen-polynomial coefficient,
degree, derivative, shift, and hyperbolicity-closure identities; polynomial
Rolle/Gauss--Lucas results; finite interlacing consequences; and an
unconditional derivative-companion Hermite--Biehler criterion for real
polynomials.  The full normalized `A + iB` interlacing theorem, the general
entire Hermite--Biehler theorem, and the de Branges Hilbert realization remain
explicit uninhabited interfaces.

The zero-counting path is therefore concrete and assumption-free in the
headline proof.  The repository also makes the conditional classical route
explicit: it constructs safe zeta rectangles, fixes the four oriented edge
integrals of `zeta' / zeta`, proves their equality with Mathlib's rectangle
boundary convention, and constructs the exact multiplicity-bearing slab
occurrence type.  It now directly evaluates the rectangle integral of every
finite principal-part sum, including the multiplicity-weighted zeta slab
principal part, and proves a height-uniform von-Mangoldt-series bound on the
right edge `Re s = 2`.  The remaining analytic work is still exactly (1) an
inhabitant of `ZetaRectangle.ZetaStandardRectangleResidueFormula A`, which
must prove that the actual zeta logarithmic derivative differs from that
principal part by a holomorphic remainder through all enclosed zeros and
handles the zeta pole, and (2) an inhabitant of
`ZetaRectangle.ZetaStandardRectangleBacklundBound F` controlling the complete
fixed four-edge argument term.  Neither is constructed.  From them Lean proves
the safe-height-to-all-height remainder estimate with threshold `T₀ + 2` and
constants `C + 1`, `D + C + 1`, then obtains the canonical distribution.
This optional route is not used by the unconditional theta--Mellin/Jensen
theorem.  The older `ZetaRiemannVonMangoldtArgumentFormula` and
`ZetaBacklundArgumentBound` are retained as legacy abstract interfaces not
tied to the fixed contour.

## Reviewer-facing entry points

- `RiemannHypothesis.PaperCore` contains the reusable analytic core and has no
  xi import, including generic dyadic product growth and the
  derivative-companion identity, completed-L product closure, Jensen
  definitions, Hermite--Biehler predicates, interlacing interfaces, and de
  Branges membership/realization interfaces.
- `RiemannHypothesis.PaperXiBridge` contains the xi/zeta bridge, canonical
  divisor, theta--Mellin/Jensen construction, xi and product growth results,
  Poisson--Nevanlinna quotient argument, constant factorization, response
  expansion, unconditional equivalence, generic completed-L-function xi and
  completed-zeta-square instances, approximation/probe/obstruction tests,
  and the explicit
  rectangle/Backlund interface, together with the concrete xi product-growth
  package and derivative-companion corollary.
- `RiemannHypothesis.PaperCoreAxiomAudit` and
  `RiemannHypothesis.PaperXiBridgeAxiomAudit` print the assumptions of the
  public capstones.
- `RiemannHypothesis.PaperSignatures` fixes the exact public theorem types and
  key edge cases.

The principal xi declarations are:

| Lean declaration | Content |
|---|---|
| `entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero` | Exact xi/zeta zero correspondence, including exceptional points. |
| `riemannHypothesis_iff_entireXiPullback_zeros_real` | Mathlib RH is exactly real-rootedness of the centered xi pullback. |
| `entireXiPullbackZeroOccurrence_fiber_natCard_eq_riemannZeta_order` | Canonical occurrence fibers carry the exact zeta analytic multiplicity. |
| `hurwitzThetaMellinTwoSidedExponentialDecay` | Two-sided exponential decay for Mathlib's actual modified theta kernel. |
| `norm_completedRiemannZeta₀_le_factorial` | Factorial Mellin envelope for the completed zeta function. |
| `entireXiPullbackThetaDyadicBoundaryGrowthData` | Concrete dyadic boundary-growth data for the actual xi pullback. |
| `entireXiPullbackCanonicalZeroDistributionFromTheta` | Unconditional multiplicity-weighted inverse-square xi-zero distribution from theta and Jensen. |
| `entireXiPullback_orderOneLogNormUpperGrowthData` | Explicit one-sided `O(r log r)` bound for `log ||EntireXiPullback||`; no finite-exponential-type claim. |
| `entireXiPullbackNonzeroCanonicalProductDyadicLogSqGrowthData` | Explicit count-only `O(r (log r + 1)^2)` dyadic growth data for the nonzero xi occurrence product. |
| `entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_logSq` | Concrete dyadic exponential norm bound using the packaged threshold and coefficient. |
| `entireXiPullbackNonzeroCanonicalProduct_norm_le_exp_rLogR` | Exact negation-paired `O(r log r)` bound for the nonzero xi product. |
| `entireXiPullback_rLogRRayIndicator_le_rLogRRate` | Literal `EReal` ray-limsup upper bound at the `r log r` scale. |
| `EntireXiPullbackExactRLogRIndicator` | Precisely stated matching-profile target; deliberately not proved or inhabited. |
| `entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity` | Unconditional pointwise `log ||Xi|| = o(||z||^2)` upper growth. |
| `entireXiPullbackCanonicalProduct_characteristic_subquadraticAtInfinity` | Subquadratic Nevanlinna characteristic of the canonical product. |
| `entireXiPullbackCanonicalQuotientLogNormGrowthDataUnconditional` | Fully constructed one-sided quotient-growth package. |
| `entireXiPullback_exists_constant_factorization_unconditional` | `EntireXiPullback = c * P` globally for some `c != 0`. |
| `entireXiPullback_logDerivative_canonicalExpansion_unconditional` | Punctured origin-plus-occurrence response expansion; symmetry removes the affine constant. |
| `riemannHypothesis_iff_entireXiPullback_strictAntiHerglotz_unconditional` | Assumption-free pullback sign characterization of RH. |
| `riemannHypothesis_iff_entireXi_rightHalfPlaneStrictLogDerivSign_unconditional` | Assumption-free right-half-plane logarithmic-derivative characterization. |
| `riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional` | Fully formalized strict xi--Lagarias equivalence. |
| `riemannHypothesis_iff_entireXiPullback_derivativeCompanionHermiteBiehler_unconditional` | RH iff strict upper-half-plane derivative-companion norm dominance; an exact sign reformulation, not full Hermite--Biehler theory. |
| `entireXiPullbackCompletedLFunctionHadamardData` | Assumption-free xi instance of the generic completed-L-function data structure. |
| `entireXiPullback_onlyRealZeros_iff_strictAntiHerglotz_generic` | The generic completed-L-function capstone specialized back to actual xi. |
| `entireCompletedZetaSquarePullbackHadamardData` | Fully inhabited product-L instance for the centered completion of `ζ(s)^2`, with doubled occurrence multiplicity. |
| `riemannHypothesis_iff_entireCompletedZetaSquarePullback_strictAntiHerglotz` | The product-L sign criterion; equivalent to RH because squaring does not change the zero set. |
| `LaguerrePolyaApproximationData.roots_real` | Nontrivial locally uniform limits of the specified real-rooted polynomial approximants have only real zeros. |
| `symmetricZeroQuartet_forces_lowerProbe_signViolation` | An off-real symmetric quartet has an explicit upper-half-plane non-root sign-violation probe. |
| `logDerivativeResponse_quadraticExponential_mul` | Multiplication by `exp(z^2)` preserves the zero set and adds the exact response drift `2z`. |
| `rectangleBoundaryIntegral_finitePrincipalPart_eq` | Exact rectangle integral for an arbitrary finite principal-part sum. |
| `ZetaRectangle.rectangleBoundaryIntegral_zetaSlabPrincipalPart_eq` | Exact integral of the multiplicity-bearing zeta-slab principal part. |
| `ZetaRectangle.norm_standard_rightLogDerivIntegral_le` | Height-uniform von-Mangoldt-series bound for the standard right edge. |
| `ZetaRectangle.ZetaStandardRectangleResidueFormula.toBacklundTuringRemainderBound` | Conditional safe-height-to-all-height Backlund transfer for the fixed standard rectangles. |
| `ZetaRectangle.natCard_zetaZeroOccurrenceInHeightSlab` | Exact multiplicity-bearing slab occurrence cardinality. |

Conditional interfaces such as
`EntireXiPullbackCanonicalBacklundTuringHeightCountData`,
`EntireXiPullbackCanonicalRemainderData`, and
`EntireXiPullbackExpAffineHadamardData` remain useful alternative entry
points.  They are not dependencies of the unconditional capstone.

## Build and audit

Lean and Mathlib are pinned to `v4.31.0`.  From a fresh clone:

```bash
lake build \
  RiemannHypothesis \
  RiemannHypothesis.PaperCore \
  RiemannHypothesis.PaperCoreAxiomAudit \
  RiemannHypothesis.PaperXiBridge \
  RiemannHypothesis.PaperXiBridgeAxiomAudit \
  RiemannHypothesis.PaperSignatures \
  RiemannHypothesis.GenericUpstream \
  RiemannHypothesis.GenericUpstreamAxiomAudit

./scripts/no-bad-placeholders.sh
python3 scripts/check_generic_upstream_boundary.py
```

Build the manuscript from `paper/`:

```bash
tectonic main.tex
```

The audited paper capstones use only Lean/Mathlib's standard foundational
assumptions:

```text
propext, Classical.choice, Quot.sound
```

No paper theorem relies on a project-defined `axiom`, `sorry`, or `admit`.
The audit and signature modules are part of CI so that theorem drift is
visible.

## Why the argument is delicate

At an isolated zero `rho` of multiplicity `m`, local analytic factorization
gives

```text
F(z) = (z - rho)^m g(z),  g(rho) != 0,
F'(z) / F(z) = m / (z - rho) + g'(z) / g(z).
```

Approaching a zero from above makes the imaginary part of the pole term
positive and unbounded.  A punctured anti-Herglotz sign therefore excludes
upper-half-plane zeros.  Schwarz reflection excludes lower-half-plane zeros.
For the reverse direction, a real canonical divisor contributes terms with
negative imaginary part in the upper half-plane; strictness requires at least
one actual occurrence or a positive origin multiplicity.

The global xi proof cannot stop at zero counting.  The formal obstruction is
exact: `quadraticExponential z = exp(z^2)` is entire, zero-free, even, and
Schwarz symmetric; multiplying any differentiable nonzero `F` by it preserves
the zero set and shifts the response by `2z`.  It is not anti-Herglotz and
does not have subquadratic logarithmic growth.  This is why the proof also
establishes growth of xi, the canonical product, and their quotient.  The
Nevanlinna route is useful precisely because it avoids a fragile pointwise
lower bound for the denominator.

The symmetric-quartet probe supplies the complementary local picture.  For
the even Schwarz-symmetric polynomial with orbit
`rho, conj rho, -rho, -conj rho`, an upper-half-plane generating zero forces a
specific point immediately below it—still in the upper half-plane and not a
root—where the response has positive imaginary part.  This is a diagnostic
for the sign criterion, not a proof that xi has or lacks such a quartet.

The derivative-companion identity provides another exact view of the same
sign.  At every point, including a zero of `F`,
`||F + I F'|| > ||F - I F'||` iff `Im (F'/F) < 0`; at a zero both strict
statements are false under totalized division.  Its xi/RH corollary therefore
adds a norm formulation, not an independent route to RH.

## Scope boundary

This repository proves:

- the exact classical equivalence
  `RiemannHypothesis <-> EntireXi.LagariasPositivity`;
- the associated constant canonical factorization and response expansion;
- the generic analytic and canonical-product infrastructure listed above;
  and
- a checked dependency boundary with no project axioms or admitted proofs.

It does **not** prove:

- `RiemannHypothesis`;
- `EntireXi.LagariasPositivity`;
- simplicity of xi or zeta zeros;
- a numerical verification of RH;
- an inhabitant of either exact fixed-contour input
  `ZetaRectangle.ZetaStandardRectangleResidueFormula A` or
  `ZetaRectangle.ZetaStandardRectangleBacklundBound F`;
- a finite-exponential-type bound for xi (the proved upper bound is
  `O(r log r)` for the logarithmic norm);
- a finite-exponential-type conclusion from the canonical-product estimates:
  count alone gives `O(r (log r + 1)^2)`, while exact negation pairing improves
  the xi product to `O(r log r)`, still not `O(r)`;
- a `LaguerrePolyaApproximationData EntireXiPullback` construction;
- an inhabitant of the full normalized `A+iB` polynomial interlacing theorem,
  the general entire Hermite--Biehler/interlacing theorem, or the de Branges
  Hilbert realization (their predicates and interfaces are formalized); or
- novelty of the underlying classical equivalence.  The publication claim is
  the formalization, reusable constructions, and machine-checked integration.

See [the theorem map](docs/paper-theorem-map.md),
[architecture](docs/paper-architecture.md), and
[publication roadmap](docs/publication-roadmap.md) for the exact module and
claim boundaries.

## Repository layout

```text
RiemannHypothesis/ComplexAnalysis/   sign, growth, quotient, and Nevanlinna tools
RiemannHypothesis/RealZeros/         local zero exclusion and polynomial criteria
RiemannHypothesis/HadamardProduct/   genus-one products, multiplicity, and response
RiemannHypothesis/Xi/                xi/zeta bridge and unconditional Lagarias equivalence
RiemannHypothesis/ArgumentPrinciple/ explicit rectangle geometry and boundary integrals
RiemannHypothesis/Reduction/         optional Backlund--Turing adapters
docs/                                architecture, theorem map, and publication guidance
paper/                               manuscript source
```

## Citation

Citation metadata are in [`CITATION.cff`](CITATION.cff).  The mathematical
motivation is Lagarias's strict logarithmic-derivative criterion for the
Riemann xi function; the classical result is not claimed as new.
