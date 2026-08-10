# Release handoff: 2026-08-10

## Result being handed off

The publication claim is the assumption-free Lean theorem

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis ↔ EntireXi.LagariasPositivity
```

This is a complete formalization of a classical equivalence. It proves
neither side and is not a proof of the Riemann hypothesis.

The release also contains the exact multiplicity-bearing xi divisor,
theta--Mellin/Jensen construction of its inverse-square distribution,
canonical-product and quotient completion, Poisson/Nevanlinna growth transfer,
constant factorization, and logarithmic-derivative expansion used to close the
equivalence.

## Strengthening completed after the first package

- Exact fixed-point-free negation pairing reindexes the nonzero xi product
  into quadratic factors, proves the full radial count is twice the
  representative count, halves both visible count constants, and gives an
  explicit `O(r log r)` annular product bound.
- A literal `EReal` ray-limsup at the `r log r` scale, its reflection and
  pi-periodicity, and an unconditional upper bound are formalized. The
  expected `|sin θ|/2` equality is stated as
  `EntireXiPullbackExactRLogRIndicator` but is not proved.
- Jensen-polynomial coefficient, degree, differentiation, rescaling, shift,
  and hyperbolicity-closure results are proved, together with polynomial
  Rolle/Gauss--Lucas and finite interlacing consequences.
- For every nonzero real polynomial `p`, the strict derivative-companion
  Hermite--Biehler inequality for `p+i p'` is proved equivalent to positive
  degree and real-rootedness. The no-real-zero refinement exposes the extra
  no-common-root condition instead of conflating real-rootedness with
  simplicity.
- The generic completed-L layer is closed under products and instantiated for
  xi and the completed product `ζ(s)^2`. The latter is explicitly a product
  reuse test with doubled multiplicity, not an independent primitive
  L-function.
- The direct rectangle route now has an exact arbitrary finite-principal-part
  residue identity, its multiplicity-weighted zeta-slab specialization, and a
  single height-uniform von-Mangoldt-series estimate for the standard right
  edge.
- The arithmetic-independent divisor, arbitrary-index product, quotient,
  Poisson, rigidity, and paired-product modules are aggregated behind a
  checked generic-upstream boundary and a six-part extraction plan.

## Explicitly unfinished

- RH and Lagarias positivity themselves.
- The zeta/principal-part holomorphic-remainder theorem, including the zeta
  pole, needed to inhabit `ZetaStandardRectangleResidueFormula A`.
- The top/left cancellation and complete four-edge `O(log T)` estimate needed
  to inhabit `ZetaStandardRectangleBacklundBound F`.
- Matching directional lower asymptotics for the exact xi ray indicator.
- An arithmetically independent primitive self-dual completed-L instance.
- Inhabitants of the xi Jensen convergence/RH-hyperbolicity package, the
  general normalized `A+iB` and entire Hermite--Biehler/interlacing theorem
  packages, and `DeBrangesHilbertRealization`.

## Verification record

- Lean/Mathlib: pinned to `v4.31.0`.
- Final aggregate build: success, 3,703 jobs for the complete requested target
  set (3,701 jobs for the root aggregate alone).
- Axiom allowlist: 244 declarations; only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Generic-upstream boundary: 16 project modules, no arithmetic-specific
  transitive import.
- Placeholder scan: 161 active Lean files; no `sorry`, `admit`, or
  declaration-level project `axiom`.
- Git whitespace check: passed; line-ending conversion notices only.
- Manuscript: 23 pages, compiled without TeX layout warnings and visually
  inspected after rendering every page.

## Repository topology

- Upstream working repository: `TristenHarr/RiemannHypothesis`.
- Prepared branch: `paper/lagarias-criterion`.
- Alejandro's empty publication mirror:
  `alejandrozu/RiemannHypothesis-Formalization`.
- The verified GitHub invitation grants `alejandrozu` push access to Tristan's
  repository.

At the time this handoff document was written, the local tree was deliberately
not staged, committed, or pushed. Those three Git operations require explicit
authorization and should use the confirmed release path list while excluding
`.git/`, `.lake/`, and `work/`.

## Review and attribution

The repository owner and collaborators should independently review the
mathematics, agree on authorship and attribution, and disclose AI assistance
according to the target venue's policy. Successful compilation is evidence of
formal kernel checking under the reported trust boundary; it is not a
substitute for peer review or a claim that uninhabited premise structures have
been proved.
