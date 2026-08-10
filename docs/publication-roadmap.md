# Publication roadmap

Status date: 2026-08-05.

## Publication thesis

The strongest defensible result is now a fully formalized classical
equivalence:

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis <-> EntireXi.LagariasPositivity
```

The theorem has no auxiliary count, factorization, or growth argument.  It is
an unconditional equivalence and **not a proof of the Riemann hypothesis**:
neither side of the biconditional is established.

The paper should be presented as a formalized-mathematics and reusable-library
contribution.  The underlying xi--Lagarias equivalence is classical.  The
novelty claim should be limited to the Lean development and its formal
constructions, including:

1. local pole-probe zero exclusion compatible with totalized division;
2. exact weak and strict polynomial criteria;
3. arbitrary-index genus-one response signs and exact product multiplicity;
4. an analytic-order occurrence divisor for the actual xi pullback;
5. exact transfer of occurrence multiplicity to Mathlib's zeta zeros;
6. two-sided decay for Mathlib's modified theta kernel and a factorial Mellin
   envelope;
7. a concrete Jensen construction of the canonical inverse-square divisor;
8. maximum-modulus propagation to subquadratic xi log-norm growth;
9. a finite-head/inverse-square-tail proof of subquadratic characteristic for
   the canonical product;
10. a Nevanlinna/Poisson quotient argument that avoids pointwise denominator
    lower bounds;
11. Borel--Caratheodory and Cauchy rigidity for the entire quotient log;
12. constant-times-product factorization forced by evenness;
13. the unconditional punctured canonical response expansion;
14. exact transport to Mathlib's `RiemannHypothesis` and Lagarias predicate,
    with explicit axiom and signature audits;
15. an explicit one-sided `O(r log r)` logarithmic norm bound for actual xi,
    with no stronger finite-exponential-type claim;
16. a reusable `CompletedLFunctionHadamardData` criterion and an
    assumption-free actual-xi instance;
17. locally uniform Laguerre--Polya approximation closure under explicit
    approximation and nontriviality assumptions;
18. an explicit lower-probe sign witness for an off-real symmetric quartet;
19. the exact `2z` response drift and growth obstruction produced by
    multiplication with `exp(z^2)`;
20. an explicit rectangle/Backlund route with exact finite-principal-part
    residue calculation and a uniform right-edge bound, whose remaining work
    is factored into a standard-rectangle zeta residue formula and a Backlund
    bound for that same fixed four-edge term;
21. generic explicit dyadic canonical-product growth with coefficient
    `2 lowMass + 20 C + 14 C₀`, exact geometric inverse-square tail, and an
    unconditional instance for the nonzero xi occurrence product; and
22. the exact derivative-companion norm/sign dictionary and its unconditional
    xi/RH biconditional;
23. exact negation pairing, representative-count halving, and an
    `O(r log r)` bound for the nonzero xi product; and
24. Jensen-polynomial identities and hyperbolicity closure, polynomial
    Rolle/interlacing consequences, and the real-polynomial
    derivative-companion Hermite--Biehler theorem.

## Current checked boundary

Already formalized and included in the paper aggregate:

- generic entire-function, polynomial, genus-one product, growth-rigidity,
  quotient-completion, and proximity tools;
- exact xi/zeta zero correspondence and RH iff real pullback zeros;
- finite analytic order and exact multiplicity-bearing canonical occurrences;
- local finiteness, norm properness, countability, and negation pairing;
- exact pullback/zeta analytic multiplicity;
- actual theta-kernel self-duality and global two-sided exponential decay;
- factorial Mellin bounds for completed zeta and xi;
- the concrete nonzero Jensen center `I / 2` and exact
  occurrence-to-divisor count comparison;
- unconditional dyadic boundary data and
  `entireXiPullbackCanonicalZeroDistributionFromTheta`;
- unconditional pointwise subquadratic xi log-norm growth;
- the sharper concrete one-sided `O(r log r)` xi logarithmic norm bound, with
  visible constants and no assertion of finite exponential type;
- unconditional canonical-product subquadratic log-norm and Nevanlinna
  characteristic growth;
- generic count-only `O(r (log r + 1)^2)` canonical-product growth, with the
  exact coefficient `2 lowMass + 20 C + 14 C₀`, tail
  `4 C (K + 3) 2^(-K) + (4/3) C₀ 4^(-K)`, and a concrete nonzero-xi-product
  instance;
- exact all-point divisor equality, entire quotient completion, nowhere-zero
  quotient, and global entire logarithm;
- quotient proximity from the First Main Theorem and pointwise growth from
  Poisson;
- one-sided-to-full logarithm growth via Borel--Caratheodory;
- affine rigidity, vanishing slope from evenness, and constant factorization;
- the unconditional canonical logarithmic-derivative expansion;
- unconditional equivalences in pullback, right-half-plane, and punctured
  Lagarias forms;
- the generic completed-L-function divisor/growth/sign criterion and its
  actual-xi inhabitant;
- Laguerre--Polya locally uniform approximation closure under the fields of
  `LaguerrePolyaApproximationData` and a nontrivial-limit hypothesis;
- the symmetric-quartet lower probe and anti-Herglotz obstruction;
- the zero-preserving `exp(z^2)` multiplication theorem with exact response
  drift `2z` and failure of subquadratic log growth;
- the exact derivative-companion identity, its upper-half-plane strict-sign
  equivalence, and the unconditional RH iff xi companion-dominance corollary;
- explicit limits stating that this companion result is not full
  Hermite--Biehler, interlacing, or de Branges theory; and
- safe zeta rectangle geometry, the explicit four-edge `zeta'/zeta` integral,
  exact rectangle/slab support and multiplicity comparison, and the adapter
  from the two named direct-route analytic inputs to the canonical divisor.

The audit output for the paper capstones is restricted to
`propext`, `Classical.choice`, and `Quot.sound`.  The source boundary contains
no project `axiom`, `sorry`, or `admit`.

## Remaining publication work

The theorem is formalized; the remaining work is verification, exposition,
and artifact hardening rather than filling a mathematical premise in the
headline theorem.

### 1. Independent proof audit

- Review every transition in the concrete theta--Mellin normalization,
  especially the factor `1/2`, the modified-kernel inversion weight, and the
  completed-zeta identity.
- Check the Jensen disk geometry, center value, multiplicity injection, and
  all conversions between natural and real cardinalities.
- Audit the dyadic factorial arithmetic and the strict `< 4` threshold used
  for inverse-square summability.
- Review the finite-head/tail canonical-product majorant for dependence on
  inverse-square summability only.
- Verify the hypotheses of the First Main Theorem and Poisson formula at the
  completed quotient, including codiscrete agreement away from common zeros.
- Check that Borel--Caratheodory uses only an upper real-part estimate and that
  the global compact-disk extension is explicit.
- Recheck the argument that evenness removes the affine slope and that the
  resulting constant is nonzero.
- Confirm strictness in the response sign theorem in both possible cases:
  positive origin multiplicity and nonempty nonzero occurrence support.
- Check the conversion from dyadic index `n` to the exposed radial
  `C r (log r + 1) + C0` bound and retain the explicit statement that this is
  not finite exponential type.
- Audit the canonical-product dyadic head/tail split, especially the exact
  tail `4 C (K + 3) 2^(-K) + (4/3) C₀ 4^(-K)` and the algebra leading to
  `2 lowMass + 20 C + 14 C₀`.
- Confirm that the finite low-bin reciprocal mass is proved finite from norm
  properness but is not silently bounded by cumulative cardinality, and that
  the xi instance concerns the nonzero occurrence product rather than an
  origin monomial.
- Audit every field of `entireXiPullbackCompletedLFunctionHadamardData` against
  the generic `CompletedLFunctionHadamardData` structure; the response
  expansion and nonempty support are genuine fields of the generic theorem.
- Recheck locally uniform logarithmic-derivative convergence in the
  Laguerre--Polya closure theorem and the separate nontrivial-limit premise.
- Verify the lower-probe point is both in the upper half-plane and away from
  every root, so the quartet witness is not an artifact of totalized division.
- Confirm the exact `2z` drift calculation and the real-axis proof that
  `exp(z^2)` fails subquadratic logarithmic growth.
- Check the derivative-companion norm-square algebra, including the
  zero-denominator case where both strict propositions are false, and verify
  that the xi corollary is only transport through the existing sign theorem.
- Review the rectangle orientation, endpoint conventions, good-height
  geometry, and the precise separation between
  `ZetaStandardRectangleResidueFormula A` and
  `ZetaStandardRectangleBacklundBound F`; keep the older Riemann--von
  Mangoldt structures labeled as legacy contour-free interfaces.

### 2. Reproducibility and trust

- Run the complete build from a clean clone with the pinned Lean and Mathlib
  versions.
- Keep exact public signatures in `PaperSignatures.lean`.
- Keep focused axiom audits for Mellin growth, Jensen, xi growth, product
  characteristic, quotient growth, order-one xi growth, generic and concrete
  dyadic product growth, the derivative-companion dictionary and xi
  criterion, completed-L-function data and xi instance,
  LP/quartet/obstruction modules, direct rectangle adapter, and the final
  equivalences.
- Preserve the automated placeholder guard and reject unresolved manuscript
  references.
- Archive the exact source revision, dependency lock files, generated PDF,
  and audit logs together.
- Record any AI assistance and human verification according to the target
  venue's policy.

### 3. Exposition

- Lead with the theorem boundary: unconditional equivalence, not proof of RH.
- Separate classical mathematics from formalization novelty in the abstract,
  introduction, and conclusion.
- Explain why zero counting alone is insufficient; the formal obstruction
  `q(z) = exp(z^2)` preserves zeros, evenness, and Schwarz symmetry while
  adding exactly `2z` to the response and failing subquadratic quotient
  growth.
- Distinguish the proved one-sided `O(r log r)` xi logarithmic norm bound from
  the stronger, unproved finite-exponential-type bound `O(r)`.
- Separate that xi estimate from the generic count-only canonical-product
  estimate `O(r (log r + 1)^2)`.  Display its low reciprocal mass and state
  why cardinality counts cannot remove it without additional information.
- Present derivative-companion norm dominance as an exact algebraic encoding
  of the strict anti-Herglotz sign, including its behavior at zeros, not as a
  proof of the full Hermite--Biehler theorem or de Branges theory.
- Motivate the Nevanlinna route as a way to avoid a pointwise lower bound on
  the canonical product.
- State the actual theta kernel and Jensen center, not abstract placeholders.
- Give a dependency figure that distinguishes the active theta--Jensen path
  from the optional Backlund--Turing path.
- Include exact declaration names for the distribution, xi growth, product
  characteristic, quotient package, constant factorization, response
  expansion, and final equivalence.
- Present the generic completed-L-function theorem with its full hypothesis
  ledger rather than implying the dyadic count alone yields the response.
- Present the LP closure theorem as an implication from approximation data,
  not as an xi approximation theorem or a complete formalization of the
  classical Laguerre--Polya class.
- Draw the optional rectangle route through its two uninhabited analytic
  structures rather than describing a vague “remaining Backlund theorem.”

### 4. Library extraction

Prepare narrow, independently useful contributions for upstream review:

- the local logarithmic-derivative pole probe;
- arbitrary-index regularized-series sign lemmas;
- analytic-order multiplicity for norm-proper genus-one products;
- entire quotient completion across matching finite divisors;
- moving-center sublinear/subquadratic Cauchy rigidity;
- Borel--Caratheodory conversion from upper real-part growth;
- proximity-to-pointwise growth via Poisson;
- the factorial-to-dyadic and dyadic-to-explicit-`O(r log r)` conversions;
- the cumulative-count-to-explicit-canonical-product head/tail and
  logarithmic-square estimates;
- the derivative-companion norm/sign dictionary;
- the reusable completed-L-function criterion;
- the Laguerre--Polya approximation closure theorem;
- the symmetric-quartet lower-probe diagnostic; and
- the quadratic-exponential symmetry/growth obstruction.

Upstreaming is not required for correctness, but it would strengthen the
reuse claim and expose the most general parts to independent maintainers.

## Further mathematical strengthening

These are optional extensions, not gaps in the current equivalence.

### Independent Backlund--Turing route

The repository already proves:

- exact equality between the canonical positive-height occurrence count and
  Mathlib's multiplicity-weighted nontrivial-zeta-zero count;
- the width-two shell/height comparison; and
- the implication from a logarithmic remainder bound to canonical
  inverse-square distribution;
- existence of safe contour heights and admissible wide rectangles;
- a fixed, positively oriented four-edge interval integral of `zeta'/zeta`;
- exact support equivalence between rectangle zeros and half-open height
  slabs; and
- the adapter identifying a supplied rectangle argument index with the exact
  canonical multiplicity-bearing slab count.

The finite-principal-part rectangle residue identity and the uniform right-edge
estimate are now proved.  The remaining analytic work on this route is exactly:

1. construct `ZetaStandardRectangleResidueFormula A` by proving that actual
   `zetaLogDeriv` differs from the multiplicity-bearing slab principal part by
   a holomorphic remainder through the enclosed zeros, including the zeta pole
   and endpoint conventions; and
2. construct `ZetaStandardRectangleBacklundBound F` for that same fixed
   four-edge term, combining the proved right edge with the remaining
   top/left cancellation estimates.

The proved adapter combines them into the concrete remainder bound and the
same canonical distribution obtained from theta/Jensen.  Completing these
two inputs would give independent classical corroboration, but is not needed
for `riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional`.

### Generalization

- Abstract the theta/Jensen pipeline to other completed L-functions with a
  self-dual kernel and factorial Mellin envelope.
- Package the quotient argument for any pair of entire functions with equal
  finite divisors, numerator upper growth, and denominator characteristic
  growth.
- Extend `CompletedLFunctionHadamardData` toward families of completed
  L-functions by constructing its response-expansion and support fields from
  their own functional equations and kernels.
- Exact paired divisor symmetry is now represented in the product and proved:
  it halves the representative count constants and improves the xi product to
  `O(r log r)`.  The remaining growth target is a matching directional lower
  asymptotic and exact ray indicator.
- Extend the proved Jensen/polynomial derivative-companion results to the
  general normalized `A+iB`, entire interlacing, and de Branges Hilbert
  realization interfaces.
- Generalize the evenness argument to finite-order symmetries that constrain
  the residual polynomial in Hadamard factorization.
- Compare the canonical response package with Laguerre--Polya and de Branges
  formulations, without asserting equivalence until formalized.

### Legacy compatibility

The older `EntireXiPullbackExpAffineHadamardData` is no longer needed.  A Nat
enumeration and zero-infinitude theorem could still be added to inhabit it for
historical presentation, but doing so would not strengthen the headline
equivalence.

## Claim discipline

Safe claims:

- a fully formalized, assumption-free statement of the classical strict
  xi--Lagarias equivalence;
- an unconditional construction of the exact xi divisor and its
  inverse-square distribution along the theta--Jensen route;
- unconditional xi and canonical-product growth sufficient for quotient
  rigidity;
- the explicit xi `O(r log r)` logarithmic norm upper bound, stated without a
  finite-exponential-type claim;
- the generic explicit `O(r (log r + 1)^2)` canonical-product bound, its exact
  head/tail constants and low-mass term, and its nonzero-xi-product instance;
- a checked constant-times-canonical-product factorization and punctured
  response expansion;
- a generic completed-L-function criterion with an actual-xi instance;
- the LP closure, quartet probe, and exact quadratic-exponential obstruction
  under their stated assumptions;
- the exact derivative-companion norm/sign dictionary and RH biconditional,
  described only as a reformulation of the established sign criterion;
- a direct rectangle/Backlund interface with proved finite-principal-part and
  right-edge pieces but exactly two uninhabited full-contour analytic inputs,
  not a completed second proof route;
- reusable formal constructions and an explicit audited dependency boundary;
  and
- no project axioms or admitted proofs in the paper boundary.

Unsafe claims:

- a proof of RH;
- a proof or independent verification of Lagarias positivity;
- evidence that RH is true merely because the equivalence is formalized;
- simplicity of xi or zeta zeros;
- finite exponential type of xi;
- finite exponential type of the canonical product from the cumulative count
  alone, or removal of the low reciprocal mass without additional input;
- an xi Laguerre--Polya approximation sequence;
- an inhabitant of the general normalized polynomial or entire
  Hermite--Biehler/interlacing theorem, or of the de Branges Hilbert
  realization (finite-dimensional derivative-companion and interface results
  are formalized);
- an inhabitant of either direct rectangle/Backlund analytic input;
- novelty of the classical equivalence;
- an absolute priority claim across all proof assistants without a broader
  literature search; or
- replacing peer review of the mathematics with successful compilation.

## Venue strategy

A formalized-mathematics venue is the natural target.  The submission should
foreground general library results, reproducibility, and the exact
assumption-free equivalence while keeping the claim boundary prominent.
Conference submission is plausible if the manuscript is shortened around
the transferable proof-engineering lessons; a journal format better supports
the full analytic chain and audit documentation.  Venue requirements and
deadlines should be rechecked immediately before submission rather than
hard-coded here.
