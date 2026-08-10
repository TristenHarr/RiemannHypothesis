# Paper artifact architecture

> [!IMPORTANT]
> This document describes the reviewer-facing aggregates
> `RiemannHypothesis.PaperCore` and
> `RiemannHypothesis.PaperXiBridge`.  Historical reduction documents and
> deprecated modules are not part of the paper claim boundary.

## Headline boundary

The xi aggregate now proves, with no project-specific hypothesis in the
theorem type,

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis <-> EntireXi.LagariasPositivity
```

This is an unconditional formalization of a classical equivalence.  It is
not a proof of `RiemannHypothesis`, because the formalization proves neither
side of the biconditional.

The proof is not obtained by declaring an xi Hadamard factorization as data.
The active route constructs, in order:

1. the exact analytic-order divisor of the centered xi pullback;
2. its inverse-square distribution from the actual modified theta kernel and
   Jensen's inequality;
3. the multiplicity-matched canonical product;
4. an explicit one-sided `O(r log r)` logarithmic upper bound for xi, its
   subquadratic consequence, a direct count-only `O(r (log r + 1)^2)` bound
   for the nonzero product, and subquadratic Nevanlinna characteristic of the
   product;
5. an entire nowhere-zero completed quotient and a global entire logarithm;
6. one-sided quotient growth through the First Main Theorem and Poisson;
7. affine rigidity through Borel--Caratheodory and Cauchy estimates;
8. constant factorization by evenness;
9. the punctured response expansion and strict sign equivalence; and
10. the exact derivative-companion norm reformulation of that sign.

The Backlund--Turing, response-data, entire-remainder, and legacy
factorization structures remain available as conditional alternative
interfaces.  They are not assumptions of the headline theorem.

## Layering

`PaperCore` is independent of xi.  It contains:

- totalized and punctured logarithmic-derivative sign predicates;
- the local pole probe and Schwarz-reflection zero exclusion;
- exact weak and strict polynomial criteria;
- arbitrary-index regularized-series signs;
- genus-one product convergence, multiplicity, and response formulas;
- explicit cumulative-count-to-dyadic-product growth with visible head and
  tail constants;
- the derivative-companion norm/sign identity;
- sublinear/constant and subquadratic/affine Cauchy rigidity;
- entire quotient completion and entire logarithms; and
- Borel--Caratheodory one-sided growth rigidity and the generic Mellin
  factorial bound.

`PaperXiBridge` adds the concrete xi construction and all arrows leading to
the unconditional theorem.  It also exports the reusable completed-L-function
criterion, Laguerre--Polya closure layer, symmetric-quartet probe,
quadratic-exponential obstruction, direct rectangle/Backlund interface,
concrete xi nonzero-product growth data, and the derivative-companion RH
corollary.

```mermaid
flowchart TD
  Core["PaperCore: zero exclusion, products, rigidity, quotients, Mellin"]
  Prox["ComplexAnalysis.ProximityGrowth: First Main Theorem and Poisson"]
  Xi["Xi definitions, functional equation, pullback"]
  RH["Exact xi/zeta zero bridge and RH iff real pullback zeros"]
  Div["Canonical analytic-order divisor with exact multiplicities"]
  Theta["Modified theta decay and Mellin factorial bound"]
  Jensen["Concrete Jensen circles centered at I/2"]
  Dist["Unconditional inverse-square canonical distribution"]
  Prod["Entire canonical product with matching analytic-order divisor"]
  ProdLogSq["Count-only nonzero-product log-norm O(r log^2 r)"]
  XiGrowth["Explicit xi log-norm O(r log r), hence o(r^2)"]
  ProdGrowth["Canonical-product characteristic is o(r^2)"]
  Quot["Entire zero-free completed quotient and entire logarithm"]
  Nev["First Main Theorem plus Poisson: quotient upper log-norm"]
  Rigid["Borel--Caratheodory plus Cauchy: quotient log affine"]
  Const["Evenness: slope zero, Xi = c P"]
  Response["Canonical punctured response expansion"]
  Equiv["RH iff strict pullback sign iff Lagarias positivity"]
  Companion["RH iff derivative-companion norm dominance"]

  Core --> Prod
  Core --> Quot
  Prox --> Nev
  Core --> Rigid
  Xi --> RH
  Xi --> Div
  Theta --> Jensen
  Div --> Jensen
  Jensen --> Dist
  Dist --> Prod
  Dist --> ProdLogSq
  Jensen --> XiGrowth
  Dist --> ProdGrowth
  Prod --> Quot
  XiGrowth --> Nev
  ProdGrowth --> Nev
  Quot --> Nev
  Nev --> Rigid
  Rigid --> Const
  Const --> Response
  RH --> Equiv
  Response --> Equiv
  Equiv --> Companion
```

The optional direct rectangle/Backlund route reaches `Dist` through a
different edge:

```mermaid
flowchart LR
  Rect["Safe wide rectangles and explicit four-edge integral (proved)"]
  Formula["ZetaStandardRectangleResidueFormula A (not inhabited)"]
  Bound["ZetaStandardRectangleBacklundBound F (not inhabited)"]
  Remainder["Concrete O(log T) remainder package"]
  Dist["Canonical inverse-square distribution"]

  Rect -.-> Formula
  Formula --> Remainder
  Bound --> Remainder
  Remainder --> Dist
```

The rectangle geometry, good-height existence, explicit boundary integral,
support/slab identifications, exact finite-principal-part residue calculation,
and height-uniform right-edge estimate are proved.  The two named structures
are the exact remaining analytic gaps: extending the principal-part identity
to the actual zeta logarithmic derivative (including the zeta pole) and the
full Backlund estimate for that same fixed four-edge term.  Neither is on the
active theta--Jensen proof path.  The older
`ZetaRiemannVonMangoldtArgumentFormula` and `ZetaBacklundArgumentBound` are
legacy abstract interfaces not tied to the contour.

## Concrete theorem chain

### 1. Zero correspondence and exact divisor

`RiemannHypothesisBridge.lean` proves that zeros of `entireRiemannXi` are
exactly Mathlib's nontrivial zeta zeros and that
`RiemannHypothesis` is equivalent to real-rootedness of
`EntireXiPullback`.

`CanonicalDivisor.lean` defines

```text
EntireXiPullbackZeroOccurrence =
  Sigma (rho : EntireXiPullbackNonzeroZero),
    Fin (analyticOrderNatAt EntireXiPullback rho)
```

and proves zero exhaustion, exact fiber cardinality, negation pairing, local
finiteness, norm properness, and countability.  The origin order is stored
separately.  `ZetaMultiplicityBridge.lean` proves that each occurrence fiber
has the same cardinality as the analytic order of `riemannZeta` at the
corresponding nontrivial zero.  None of this assumes RH, simplicity, or zero
infinitude.

### 2. Theta--Mellin and Jensen distribution

`ThetaKernelMellinGrowth.lean` uses Mathlib's modified Hurwitz theta kernel,
not an abstract placeholder.  Exact self-duality turns the upper-tail
exponential estimate into two-sided exponential decay.  The generic Mellin
lemma converts that decay into factorial growth, and the completed-zeta
identity transfers the estimate to xi.

`EntireXiMellinGrowth.lean` absorbs xi's polynomial prefactor and packages a
dyadic order-one boundary estimate.  `JensenDyadicCountBridge.lean` applies
Mathlib's Jensen theorem at `I / 2`, where
`EntireXiPullback (I / 2) = 1 / 2`, so the center is provably nonzero.  Its
multiplicity-aware divisor comparison gives cumulative dyadic count data and
then inverse-square summability.  The resulting concrete value is

```lean
entireXiPullbackCanonicalZeroDistributionFromTheta :
  EntireXiPullbackCanonicalZeroDistribution
```

The fixed geometric count variant requires a base strictly below `4`.
The development deliberately does not infer summability from bare
`o(4^n)`, which is too weak without a summable rate.

### 3. Xi and canonical-product growth

`EntireXiLogNormGrowth.lean` uses maximum modulus on the Jensen circles to
prove the one-sided pointwise estimate

```lean
entireXiPullback_hasSubquadraticLogNormGrowthAtInfinity :
  HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback
```

`EntireXiOrderOneGrowth.lean` retains the sharper quantitative estimate:

```text
log ||EntireXiPullback z|| <= C ||z|| (log ||z|| + 1) + C0
```

outside a fixed radius, with exposed nonnegative constants.  The constructed
value is `entireXiPullback_orderOneLogNormUpperGrowthData`.  This is a
one-sided `O(r log r)` logarithmic norm bound, not a finite-exponential-type
bound `O(r)`.

`CanonicalProductCharacteristicGrowth.lean` splits the genus-one product
into a finite head and inverse-square tail.  The head contributes only linear
growth; the tail coefficient can be made arbitrarily small.  This proves
subquadratic pointwise log-norm growth, then subquadratic Nevanlinna
characteristic growth, for the canonical product built from the concrete
distribution.

`HadamardProduct/CanonicalProductDyadicGrowth.lean` extracts a separate,
fully explicit count-only estimate.  For cumulative count constants `C` and
`C₀`, threshold `lower`, and `||z|| <= 2^K`, its clean logarithmic-norm
coefficient is

```text
2 * hadamardZeroDyadicLowInvMass zeroLoc (max 1 lower)
  + 20 * C + 14 * C₀,
```

at scale `||z|| (K + 1)^2`.  The inverse-square tail retained by the sharper
head/tail theorem is

```text
4 * C * (K + 3) * 2^(-K) + (4/3) * C₀ * 4^(-K).
```

The low-bin reciprocal mass is finite by norm properness but cannot be
controlled by cumulative cardinalities: finitely many zeros can be
arbitrarily close to zero.  No symmetry cancellation is used.  Thus the
result has `O(r (log r + 1)^2)` scale and does not prove finite exponential
type.  `Xi/CanonicalProductOrderOneGrowth.lean` instantiates the packaged
data for the nonzero multiplicity-bearing xi occurrence product; it excludes
the separate origin monomial.

### 4. Quotient, Nevanlinna, and affine rigidity

Exact all-point divisor equality between `EntireXiPullback` and its canonical
product lets `EntireQuotient.lean` fill their common zeros.  The completed
quotient is entire and nowhere zero and therefore has a global entire
logarithm.

The crucial upper-growth argument does not divide pointwise estimates.  In
`ProximityGrowth.lean` and `CanonicalQuotientCharacteristicGrowth.lean`, the
First Main Theorem bounds the proximity of `f / g` using upper information on
`f` and the characteristic of `g`.  Poisson's formula upgrades the
circle-average proximity estimate to a pointwise upper estimate for the
entire quotient logarithm.  This avoids assuming a lower bound for the
canonical product or a growth bound for the reciprocal quotient.

`CanonicalQuotientLogNormGrowth.lean` then applies Borel--Caratheodory: a
one-sided upper bound for the real part of an entire logarithm controls its
full norm on a smaller disk.  Moving-center Cauchy rigidity makes the
logarithm affine.  Since the pullback and canonical product are even, the
quotient is even; its affine logarithm has zero slope.  Thus

```text
EntireXiPullback(z) = c * entireXiPullbackCanonicalProduct(z),  c != 0.
```

### 5. Response and strict equivalence

Differentiating the constant factorization gives the punctured expansion

```text
Xi'/Xi = m0/z + sum_i (1/(z-rho_i) + 1/rho_i).
```

Exact negation pairing makes the regularized series odd and removes any
affine response constant.  If RH holds, every `rho_i` is real and each
response term has negative imaginary part in the upper half-plane.  The
origin term and nonempty occurrence support provide strictness.  Conversely,
the local pole probe shows that strict anti-Herglotz behavior excludes every
nonreal pullback zero.  Pullback transport identifies this with strict
right-half-plane Lagarias positivity.

`ComplexAnalysis/DerivativeCompanionHermiteBiehler.lean` adds an exact
algebraic dictionary:

```text
||F(z) + I F'(z)|| > ||F(z) - I F'(z)||
  <-> Im (F'(z) / F(z)) < 0.
```

It remains valid at zeros under totalized division, where both strict
propositions are false.  The upper-half-plane predicate is therefore exactly
`StrictAntiHerglotzUHP (logDerivativeResponse F)`.  The xi specialization
gives an unconditional biconditional between RH and companion dominance.
The classical layer also proves Jensen-polynomial identities and
hyperbolicity closure, polynomial Rolle/Gauss--Lucas and finite interlacing
consequences, and the derivative-companion Hermite--Biehler criterion for a
nonzero real polynomial.  The general normalized `A+iB` and entire
Hermite--Biehler/interlacing theorem structures and the de Branges Hilbert
realization remain uninhabited.

### 6. Reusable completed-L-function layer

`HadamardProduct/CompletedLFunction.lean` abstracts the response argument from
xi.  `CompletedLFunctionHadamardData F ι` assumes:

- entire analyticity, nontriviality, evenness, and Schwarz symmetry;
- an occurrence-indexed nonzero divisor with cumulative dyadic count data;
- exact analytic order, including a separate origin multiplicity;
- a real constant coefficient and punctured regularized response expansion;
  and
- nonempty origin or occurrence support.

The count supplies inverse-square summability and hence an entire canonical
product with the same divisor and subquadratic characteristic.  The capstone
is `CompletedLFunctionHadamardData.onlyRealZeros_iff_strictAntiHerglotz`.
`Xi/CompletedLFunctionInstance.lean` constructs every field for actual
`EntireXiPullback` using the unconditional theta/Jensen and response results.
This is an integration/generalization theorem, not an independent proof of
RH.

### 7. Closure, local probes, and the exact symmetry obstruction

`LaguerrePolyaApproximationData F` assumes locally uniform convergence on the
whole plane of nonzero Schwarz-symmetric polynomials whose zeros are real.
It proves the limit entire and Schwarz symmetric, passes the anti-Herglotz
response sign at nonzeros, and—assuming the limit is nontrivial—proves all
its zeros real.  It does not construct such an approximation for xi or claim
all classical Laguerre--Polya characterizations.

`SymmetricQuartetProbe.lean` turns the pole argument into an explicit finite
diagnostic.  An upper-half-plane member of the orbit
`rho, conj rho, -rho, -conj rho` yields a concrete non-root probe immediately
below it where the response has positive imaginary part.  The orbit
polynomial is separately proved even and Schwarz symmetric.

`SymmetryGrowthObstruction.lean` proves the global obstruction exactly:
`exp(z^2)` is entire, zero-free, even, and Schwarz symmetric; its response is
`2z`; it is not anti-Herglotz and not subquadratic in logarithmic norm.
Multiplication preserves zeros and the two symmetries but adds `2z` to the
response away from zeros.  This rules out deriving the growth/sign conclusion
from symmetry and divisor data alone.

### 8. Direct rectangle/Backlund interface

`ArgumentPrinciple/Rectangles.lean` proves safe heights exist and constructs
geometrically admissible wide positive rectangles.
`BoundaryIntegrals.lean` fixes the four oriented interval integrals and their
sum `rectangleLogDerivIntegral`; the count is not smuggled into this
definition.  It also proves a height-uniform von-Mangoldt-series bound on the
right edge. `Residues.lean` evaluates arbitrary finite principal-part sums,
and `ZetaCounts.lean` specializes this to the multiplicity-bearing zeta-slab
principal part, proves the rectangle/slab support equivalence, and introduces
two separate analytic interfaces:

1. `ZetaStandardRectangleResidueFormula A`, tying the actual zeta logarithmic
   derivative on every sufficiently large safe standard rectangle to the
   weighted count; and
2. `ZetaStandardRectangleBacklundBound F`, bounding that same fixed contour
   term by `C log T + D`.

`Reduction/ArgumentPrincipleBacklund.lean` proves that these two inputs imply
the concrete remainder bound and canonical distribution, and that its output
equals the theta/Jensen distribution by proof irrelevance on the same fixed
occurrence divisor.  No inhabitant of either input is constructed.  In
particular, proving that `zetaLogDeriv - zetaSlabPrincipalPart` extends
holomorphically through the enclosed zeros, with the zeta pole handled, and
closing the other edge estimates remain analytic work on this optional route.

## Assumption ledger

| Result family | Explicit project hypotheses | Constructed conclusion |
|---|---|---|
| Generic pole probe | Entire analyticity, nontriviality, punctured sign | Upper-half-plane zero exclusion |
| Generic real-zero theorem | Pole-probe inputs plus Schwarz reflection | All zeros real |
| Product multiplicity | Inverse-square data and norm properness | Entire product, exact fiber analytic order, response series |
| Explicit dyadic product growth | Cumulative `C (n + 1) 2^n + C₀` count and norm properness | `O(r (log r + 1)^2)` log-norm bound with coefficient `2 lowMass + 20 C + 14 C₀`; no cancellation or finite-type conclusion |
| Derivative-companion dictionary | None beyond the definitions using `deriv` and totalized division | Exact pointwise and upper-half-plane equivalence with the strict anti-Herglotz sign; not full Hermite--Biehler theory |
| Growth rigidity | Entire differentiability plus stated growth | Constant or affine form |
| Quotient completion | Equal finite analytic orders for two entire functions | Entire nowhere-zero completion and entire logarithm |
| Xi/zeta bridge | None | Exact zero correspondence and RH iff real pullback zeros |
| Canonical xi divisor | None | Exact multiplicities, local finiteness, norm properness, countability |
| Theta kernel and Mellin growth | None | Two-sided decay and factorial completed-zeta/xi bounds |
| Jensen distribution | Concrete theta boundary data, constructed internally | Canonical inverse-square zero distribution |
| Xi upper growth | Concrete theta boundary data, constructed internally | Explicit one-sided `O(r log r)` bound, hence `log ||Xi(z)|| = o(||z||^2)`; no finite-exponential-type theorem |
| Canonical-product growth | Constructed inverse-square distribution | Subquadratic log-norm and Nevanlinna characteristic |
| Actual nonzero xi product dyadic growth | Constructed cumulative xi count | Packaged count-only `O(r (log r + 1)^2)` norm bound; finite origin monomial excluded |
| Canonical quotient growth | Constructed xi and product growth | Pointwise one-sided quotient growth; affine entire log |
| Constant factorization and response | Constructed quotient-growth package plus proved evenness | `Xi = c P`, canonical response expansion |
| Headline RH--Lagarias theorem | None | Exact biconditional; neither side is proved |
| RH--derivative-companion theorem | None beyond the proved strict-sign equivalence and algebraic dictionary | Exact biconditional; neither RH nor the norm-dominance side is proved |
| Generic completed-L-function criterion | Entire/nontrivial/even/Schwarz data, exact occurrence divisor with dyadic count, real-coefficient punctured expansion, nonempty support | Canonical-product divisor/growth and all-real-zeros iff strict anti-Herglotz |
| Actual xi generic instance | None beyond the already constructed xi results | Inhabitant of `CompletedLFunctionHadamardData` and its generic equivalence |
| Laguerre--Polya closure | Specified locally uniform real-rooted polynomial approximants; nontrivial limit for the root conclusion | Entire limit, inherited Schwarz/sign properties, all zeros real |
| Symmetric quartet probe | A generating point in the upper half-plane | Explicit upper-half-plane non-root sign violation for the orbit polynomial |
| Quadratic-exponential obstruction | None | Exact `2z` response drift; zeros/evenness/Schwarz preserved; sign and subquadratic growth fail |
| Direct rectangle/Backlund alternative | `ZetaStandardRectangleResidueFormula A` and `ZetaStandardRectangleBacklundBound F` | Concrete remainder bound and alternative construction of the same distribution |
| Remainder/legacy alternatives | Their explicit response or factorization fields | Conditional compatibility capstones |

## Trust boundary

The reviewer-facing audits include the concrete theta decay, Jensen
distribution, explicit order-one xi growth, product characteristic,
explicit dyadic canonical-product growth and its xi instance, quotient-growth
package, constant factorization, response expansion, derivative-companion
dictionary and xi criterion, completed-L-function instance,
approximation/probe/obstruction results, direct rectangle adapter, and
unconditional equivalence.
Fresh `#print axioms` output contains only:

```text
propext, Classical.choice, Quot.sound
```

No public paper theorem uses a project-defined axiom, `sorry`, or `admit`.
`PaperSignatures.lean` separately checks the exact headline theorem types.

## Public aggregates

- `RiemannHypothesis.PaperCore`: generic analytic results, with no xi import.
- `RiemannHypothesis.PaperXiBridge`: the full concrete xi chain and retained
  alternative interfaces, plus the reusable completed-L-function and
  stress-test modules, concrete product-growth instance, and
  derivative-companion criterion described above.
- `RiemannHypothesis.PaperCoreAxiomAudit` and
  `RiemannHypothesis.PaperXiBridgeAxiomAudit`: assumption reports.
- `RiemannHypothesis.PaperSignatures`: theorem-type regression checks.

See [paper-theorem-map.md](paper-theorem-map.md) for exact declaration names
and [publication-roadmap.md](publication-roadmap.md) for claim discipline and
remaining publication work.
