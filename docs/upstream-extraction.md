# Upstream extraction plan for the generic analytic layer

## Status

The repository contains a buildable arithmetic-independent aggregate,
`RiemannHypothesis.GenericUpstream`, together with an axiom audit and a
dependency-boundary checker.  These files are the review gate for extracting
the generic results into Mathlib.  They do not claim that Mathlib maintainers
have reviewed or merged the code.

The checker rejects any transitive project import through `Xi`, `Theta`,
`Mellin`, `ZeroCounting`, `ArgumentPrinciple`, `Reduction`,
`GammaCancellation`, or `RealZeros`:

```bash
python scripts/check_generic_upstream_boundary.py
lake build RiemannHypothesis.GenericUpstream \
  RiemannHypothesis.GenericUpstreamAxiomAudit
```

## Proposed pull-request sequence

Upstreaming should be split because the divisor/product and
Nevanlinna/quotient layers have different reviewers and dependency surfaces.

1. **Cauchy growth rigidity**

   Source: `ComplexAnalysis/GrowthRigidity.lean`.

   Candidate content: sublinear entire functions are constant;
   subquadratic entire functions are affine; quantitative Cauchy estimates
   used by both statements.

2. **One-sided real-part rigidity**

   Sources: `ComplexAnalysis/RealPartGrowth.lean` and the generic portion of
   `ComplexAnalysis/ProximityGrowth.lean`.

   Candidate content: Borel--Caratheodory conversion from a real-part upper
   bound to a norm bound, Poisson circle-average control, and the resulting
   affine-rigidity theorem.

3. **Matched-divisor quotients**

   Source: `ComplexAnalysis/EntireQuotient.lean`.

   Candidate content: removable completion of `f / g` when analytic orders
   agree, nowhere-vanishing of the completion, and existence of a global
   entire logarithm.

4. **Arbitrary-index genus-one products and exact divisors**

   Sources: `HadamardProduct/LogDerivative.lean`,
   `HadamardProduct/CanonicalProductDivisor.lean`, and
   `HadamardProduct/CanonicalProductGrowth.lean`.

   Candidate content: local uniform convergence, logarithmic derivative,
   exact analytic order as occurrence-fiber cardinality, and minimal
   quadratic type.  Occurrence indexing deliberately retains multiplicity and
   avoids a simplicity hypothesis.

5. **Dyadic cumulative counts and explicit product bounds**

   Sources: `HadamardProduct/DyadicZeroCount.lean` and
   `HadamardProduct/CanonicalProductDyadicGrowth.lean`.

   Candidate content: `O(R log R)` cumulative dyadic counts imply
   inverse-square summability, with explicit shell and tail constants, plus
   the canonical-product `O(r(log r + 1)^2)` estimate.

6. **Exact opposite pairing and the sharpened product estimate**

   Sources: `HadamardProduct/PairedGenusOne.lean` and
   `HadamardProduct/PairedCanonicalProductGrowth.lean`.

   Candidate content: decomposition of a fixed-point-free involution into a
   representative type times `Bool`, exact reindexing of a multipliable
   genus-one product into quadratic factors, equality of the full radial
   occurrence count with twice the representative count, halving of both
   visible cumulative-count constants, and the resulting explicit
   `O(r log r)` product estimate.  The exact cardinality theorem is important:
   a mere injection into the full divisor loses a factor of two even though
   every opposite pair has identical norm.

## Required normalization before a Mathlib PR

- Move declarations from `OverflowResidueRH` into the Mathlib namespaces
  selected by maintainers.
- Replace project terminology in docstrings with neutral entire-function and
  divisor terminology.
- Split large files according to existing Mathlib import policy.
- Add focused examples and documentation entries expected by Mathlib.
- Rebase onto current Mathlib and resolve any duplicated lemmas that have
  landed since this package pinned its toolchain.
- Obtain repository-owner and author approval for the proposed attribution.

## Publication boundary

The local code is upstream-ready research software: it builds independently
of the arithmetic layer and has explicit axiom auditing.  Actual upstreaming
still means maintainer review and merge into Mathlib.  A local build or a pull
request submission is not evidence that the upstream project accepts the API
or theorem names.
