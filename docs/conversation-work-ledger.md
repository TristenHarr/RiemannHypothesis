# Conversation work ledger

Status date: 2026-08-10.

## Purpose and claim boundary

This document accompanies the repository changes developed during the
collaborative review and strengthening of `TristenHarr/RiemannHypothesis`.
It records the requested work, the resulting source modules, the mathematical
status of the principal claims, and the release checks. It is a technical
ledger, not a verbatim chat transcript.

The strongest proved headline statement is

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis ↔ EntireXi.LagariasPositivity
```

This is an unconditional formalization of a classical equivalence. It does
not prove `RiemannHypothesis` and does not prove
`EntireXi.LagariasPositivity`.

## Work requested during the collaboration

The work proceeded through six linked requests:

1. audit the original repository and distinguish its actual contents from
   results that a reader might mistakenly infer from names or scaffolding;
2. choose a defensible paper goal and replace informal RH rhetoric with a
   fully formalized classical equivalence;
3. construct a reviewer-facing package containing Lean sources, a manuscript,
   theorem maps, trust audits, and reproducibility checks;
4. strengthen the direct Backlund--Turing route, quantitative growth theory,
   classical real-zero frameworks, completed-L abstraction, and generic
   library boundary;
5. probe contradiction, symmetry, pairing, and exponential-factor traps
   without treating a reformulation as evidence for RH; and
6. prepare the complete result for publication to GitHub with this
   accompanying ledger.

## Unconditional formal chain

The active proof route is:

```text
Mathlib theta kernel and inversion
  -> two-sided exponential decay
  -> Mellin factorial envelope
  -> dyadic xi boundary growth
  -> Jensen multiplicity count
  -> inverse-square summability of the canonical occurrence divisor
  -> entire genus-one product with the exact xi divisor
  -> completed zero-free xi/product quotient
  -> global entire logarithm
  -> Nevanlinna, Poisson, and Borel--Caratheodory growth transfer
  -> affine rigidity
  -> constant quotient by evenness
  -> canonical logarithmic-derivative expansion
  -> RH iff strict anti-Herglotz response iff Lagarias positivity
```

Every divisor and count in this chain retains analytic multiplicity. The
construction assumes neither simplicity nor infinitude of zeta zeros.

## Principal artifacts constructed

### Exact xi and zeta bridge

- `Xi/RiemannHypothesisBridge.lean` identifies the zeros of the entire
  completion with Mathlib's nontrivial zeta zeros and transports the literal
  Mathlib RH statement to real zeros of the centered pullback.
- `Xi/CanonicalDivisor.lean` constructs the occurrence-indexed divisor,
  including the origin order, exact fibers, norm properness, countability,
  and negation pairing.
- `Xi/ZetaMultiplicityBridge.lean` identifies each occurrence fiber with the
  analytic multiplicity of the corresponding zeta zero.

### Distribution, product, and quotient construction

- `Xi/ThetaKernelMellinGrowth.lean`, `Xi/EntireXiMellinGrowth.lean`, and
  `Xi/JensenDyadicCountBridge.lean` construct the unconditional dyadic count
  and inverse-square distribution from Mathlib's theta kernel.
- `HadamardProduct/CanonicalProductMultiplicity.lean` proves entire
  arbitrary-index genus-one convergence and exact occurrence multiplicity.
- `ComplexAnalysis/EntireQuotient.lean`,
  `ComplexAnalysis/ProximityGrowth.lean`,
  `ComplexAnalysis/RealPartGrowth.lean`, and
  `ComplexAnalysis/GrowthRigidity.lean` complete the quotient, construct an
  entire logarithm, transfer one-sided growth, and prove affine rigidity.
- `Xi/UnconditionalLagariasEquivalence.lean` packages the constant
  factorization, canonical response expansion, and the three unconditional
  RH-equivalent sign formulations.

### Exact sign criteria and falsification probes

- `RealZeros/EntireFunctions.lean` contains the local logarithmic-derivative
  pole probe and the generic real-zero theorem.
- `RealZeros/Polynomial.lean` proves exact weak and strict polynomial
  criteria, including the constant-polynomial edge case.
- `HadamardProduct/IndexedRealZeroSign.lean` and the product criterion modules
  prove arbitrary-index response signs and retain strictness through a fixed
  residue.
- `RealZeros/SymmetricQuartetProbe.lean` constructs a witnessed sign
  violation near an upper-half-plane root, including a symmetric quartet.
- `ComplexAnalysis/SymmetryGrowthObstruction.lean` proves that multiplication
  by `exp(z^2)` preserves the zero set, evenness, and Schwarz symmetry while
  adding exactly `2z` to the response and violating the required growth.

### Quantitative growth

- `Xi/EntireXiOrderOneGrowth.lean` gives an explicit one-sided
  `O(r log r)` upper bound for the xi pullback. This is not a finite
  exponential-type statement.
- `HadamardProduct/CanonicalProductDyadicGrowth.lean` and
  `Xi/CanonicalProductOrderOneGrowth.lean` give the generic and xi-specific
  count-only `O(r (log r + 1)^2)` product bounds with visible finite-head and
  tail constants.
- `HadamardProduct/PairedCanonicalProductGrowth.lean` uses an exact
  fixed-point-free negation involution to pair genus-one factors as
  `(1-z/ρ)(1+z/ρ)=1-z²/ρ²`. The cancellation is formal, and the refined
  dyadic summation proves an `O(r log r)` bound for the paired product. It also
  proves that the full radial count is exactly twice the representative count,
  so both explicit cumulative-count constants are halved.
- `Xi/CanonicalProductPairedGrowth.lean` constructs the pairing for the
  actual nonzero xi occurrence divisor and transfers that sharper bound back
  to its canonical product.
- `Xi/EntireXiIndicatorUpper.lean` packages the proved xi estimate as a
  literal `EReal` ray-limsup at the `r log r` scale, proves reflection and
  pi-periodicity, and bounds it by the unconditional radial rate. It also
  defines the predicted `|sin θ|/2` profile and the exact target proposition.
  That target is not inhabited: no matching lower asymptotic or directional
  Stirling/zeta analysis is present.

### Classical-framework layer

- `RealZeros/LaguerrePolyaApproximation.lean` proves closure of analyticity,
  Schwarz symmetry, weak response sign, and real-zero location under the
  stated locally uniform real-rooted polynomial approximation data.
- `ComplexAnalysis/DerivativeCompanionHermiteBiehler.lean` proves the exact
  norm/sign dictionary
  `‖F + iF'‖ > ‖F - iF'‖ ↔ Im(F'/F) < 0`, including the totalized zero case.
- `Xi/DerivativeCompanionHermiteBiehlerCriterion.lean` transports this
  dictionary to an unconditional RH equivalence without asserting either
  side.
- `RealZeros/JensenPolynomial.lean` defines shifted real/complex Jensen
  polynomials, literal hyperbolicity, the standard rescaling, and the exact
  locally uniform convergence package. It proves exact map, coefficient,
  degree, differentiation, shift, and rescaling identities, together with
  Gauss--Lucas derivative closure and propagation from origin hyperbolicity
  under explicit coefficient nonvanishing. Hyperbolicity plus the supplied
  convergence package yields a Laguerre--Pólya approximation and real zeros.
- `RealZeros/Interlacing.lean` defines finite strict interlacing, complete
  oriented polynomial factorization data, and function-level entire strict
  interlacing with real/simple zeros, alternating gaps, and Wronskian
  orientation. It proves a polynomial Rolle theorem, derivative real-root
  closure, exact root exhaustion/no-common-root facts, and derivative roots
  in each stated gap.
- `ComplexAnalysis/HermiteBiehler.lean` defines `E#`, the strict
  upper-half-plane Hermite--Biehler predicate, and the separate no-real-zero
  side condition. It proves that `E = F + iF'` is Hermite--Biehler exactly
  when the derivative-companion/anti-Herglotz criterion holds. For every
  nonzero real polynomial `p`, it additionally proves the unconditional iff
  between positive-degree real-rootedness and the Hermite--Biehler inequality
  for `p+i p'`, with the no-real-zero refinement exposing exactly the absence
  of common real roots of `p` and `p'`. The general normalized `A+iB` and
  entire interlacing theorems remain exact proposition-valued interfaces, not
  asserted inhabitants.
- `ComplexAnalysis/DeBrangesSpace.lean` defines upper-half-plane Hardy
  `H²`, function-level `B(E)` membership, boundary norm/pairing, and the raw
  reproducing-kernel formula. `DeBrangesHilbertRealization` exposes the
  completion, continuous evaluation, norm identity, removable kernel, and
  reproducing theorem that remain to be proved from missing Hardy-space
  infrastructure.
- `Xi/JensenHermiteBiehlerCriterion.lean` gives an unconditional
  `RH ↔ HermiteBiehlerUHP (Xi + i Xi')` theorem. Its Jensen equivalence is
  conditional on explicit convergence and RH-to-hyperbolicity data. Its
  strict interlacing statement correctly includes the companion-no-real-zero
  condition, since RH alone does not imply zero simplicity.

There is no claimed inhabitant of `EntireXiJensenCriterionData`,
`NormalizedPolynomialHermiteBiehlerTheoremData`,
`EntireHermiteBiehlerInterlacingTheoremData`, or
`DeBrangesHilbertRealization`. Thus the exact objects and theorem boundaries
are formalized, while the absent deep classical library results remain
visible instead of being smuggled in as global axioms.

### Completed-L-function reuse

- `HadamardProduct/CompletedLFunction.lean` is the arithmetic-independent
  divisor, growth, and strict-response package.
- `HadamardProduct/CompletedLFunctionProducts.lean` proves closure under
  products using a disjoint-sum occurrence divisor. It preserves exact
  multiplicity, adds dyadic count constants, adds regularized responses, and
  supplies square instances.
- `Xi/CompletedLFunctionInstance.lean` fully instantiates the package for the
  centered xi pullback.
- `Xi/ZetaSquareCompletedLFunctionInstance.lean` fully instantiates it for
  the degree-two self-dual product completion of `ζ(s)^2`. This is a genuine
  second product L-function instance, but not an arithmetically independent
  primitive example: its zeros are xi's zeros with doubled multiplicity.

### Upstream-facing generic bundle

- `RiemannHypothesis.GenericUpstream` aggregates the arithmetic-independent
  divisor, arbitrary-index product, quotient, Poisson, and rigidity modules.
- `GenericUpstreamAxiomAudit.lean` exposes the trust dependencies of its
  public capstones.
- `scripts/check_generic_upstream_boundary.py` rejects transitive imports
  through xi, zeta-counting, theta, Mellin, argument-principle, reduction, and
  real-zero application layers.
- `docs/upstream-extraction.md` proposes a six-part Mathlib pull-request
  sequence and states the normalization and maintainer-review work still
  required. No upstream acceptance is claimed.

### Direct rectangle and Backlund route

- `ArgumentPrinciple/Residues.lean` identifies the exact Mathlib
  rectangle-boundary expression, proves the available Cauchy--Goursat
  zero-integral wrapper, directly evaluates the rectangle integral of
  `1/(z-rho)` inside and outside the rectangle, and proves the arbitrary
  finite-principal-part sum formula with visible coefficients.
- `ArgumentPrinciple/BoundaryIntegrals.lean` proves the derivatives and
  affine substitutions of all four oriented rectangle edges and identifies
  the hand-written `ζ'/ζ` contour with Mathlib's boundary convention. It also
  proves one height-independent von-Mangoldt-series bound on the line
  `Re s = 2` and the resulting standard right-edge integral estimate.
- `ArgumentPrinciple/Rectangles.lean` proves safe-height existence,
  admissibility of the standard `[-1,2]` rectangles, zeta differentiability
  on positive rectangles, and boundary nonvanishing.
- `ArgumentPrinciple/ZetaCounts.lean` constructs the finite zeta-slab
  principal part, proves its exact rectangle integral equals `2*pi*i` times
  the independently defined multiplicity-weighted zeta slab count, and
  introduces the two exact remaining inputs:
  `ZetaStandardRectangleResidueFormula A` and
  `ZetaStandardRectangleBacklundBound F`.
- `Reduction/ArgumentPrincipleBacklund.lean` proves the safe-height to
  all-height transfer. A safe-height bound with constants `C,D` yields the
  full remainder bound with threshold increased by `2` and constants
  `C + 1` and `D + C + 1`. It then transports the result to the canonical xi
  divisor and compares it with the unconditional Jensen construction.

Neither of the two standard-rectangle input structures is inhabited. What
remains is to prove that actual `zetaLogDeriv` differs from the constructed
principal part by a holomorphic remainder through every enclosed zero while
handling the zeta pole, and to combine all four edges into the classical
Backlund estimate. The proved finite-pole identity and right-edge bound are
genuine subresults, not inhabitants of the full structures.

## Direct-route and classical-theory truth boundary

The repository distinguishes three statuses:

1. **Proved and inhabited:** declarations whose inputs are constructed in the
   repository, including the unconditional xi distribution, quotient package,
   canonical response, equivalence, completed-L product closure, and
   completed-zeta-square instance.
2. **Proved implication or exact interface:** a theorem may be fully proved
   from explicitly named data even when that data is not inhabited for xi.
   Such a theorem is useful architecture but not an unconditional analytic
   result.
3. **Absent:** no declaration is described as proving a classical theorem if
   the required residue, asymptotic, hyperbolicity, or Hilbert-space theorem
   has merely been packaged as a premise.

In particular, the artifact does not claim RH, zero simplicity, a numerical
verification of RH, or novelty of the classical xi--Lagarias equivalence.

## Reviewer entry points

- `RiemannHypothesis.lean`: default full artifact.
- `RiemannHypothesis.PaperCore`: generic analytic layer.
- `RiemannHypothesis.PaperXiBridge`: xi, zeta, and RH specialization.
- `RiemannHypothesis.PaperSignatures`: exact public-type regression checks.
- `RiemannHypothesis.PaperCoreAxiomAudit` and
  `RiemannHypothesis.PaperXiBridgeAxiomAudit`: trust reports.
- `RiemannHypothesis.GenericUpstream` and its audit: extraction boundary.
- `paper/main.tex`: manuscript source.
- `docs/paper-theorem-map.md`: claim-to-declaration map.
- `docs/publication-roadmap.md`: review and submission plan.

## Release and authorship boundary

### Frozen local release snapshot

The final local verification completed on 2026-08-10:

- the full Lean aggregate built successfully (3,701 jobs in the final full
  aggregate run), and the paper-facing audit aggregates also built;
- the axiom allowlist accepted 244 audited declarations, with only
  `propext`, `Classical.choice`, and `Quot.sound` reported;
- the generic-upstream boundary check accepted 16 project modules without an
  arithmetic-specific transitive import;
- all 161 active Lean source files outside `Deprecated/`, `work/`, and the
  build cache passed the guard
  against `sorry`, `admit`, and project `axiom` declarations; and
- the manuscript was rebuilt after the final claim audit and its rendered
  pages were visually inspected before packaging.

The release archive contains the working tree, including all new and modified
source, documentation, CI, audit, and manuscript files, while excluding only
local build caches, Git metadata, and scratch output.

The repository remains the work of its authors and owner. Before public
submission they should independently review the mathematics and Lean code,
agree on authorship and attribution, and disclose AI assistance according to
the target venue's policy.

The GitHub invitation from Tristan was verified through the connected Gmail
account and accepted; `alejandrozu` now has push access to
`TristenHarr/RiemannHypothesis`. A separate public repository,
`alejandrozu/RiemannHypothesis-Formalization`, was created empty for the same
release snapshot. Publishing the prepared commit remains a separate
state-changing operation until staging, commit, and push are explicitly
authorized.

The release record must
state the branch, commit, remote, checksums, and whether publication was a
direct push or a fork-based pull request. Local verification alone does not
imply that files were staged, committed, pushed, reviewed, or accepted
upstream.
