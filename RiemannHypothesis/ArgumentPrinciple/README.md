# `ArgumentPrinciple`

*Rectangle-contour and argument-principle infrastructure for the zero-counting routes.*

Isolates the contour machinery used by the Backlund/Turing and zero-counting routes —
rectangle geometry, boundary integrals, residue scaffolding, and the zeta
argument-principle zero counts. Kept separate from `ZeroCounting` because contour proofs
can be slow and their imports broad.

**Status:** scaffolding — every file is a 3-line migration stub; no declarations ported
yet. Target namespace: `OverflowResidueRH`.

## Planned scope

- rectangle geometry, sides, admissibility, and boundary definitions;
- boundary-integral interfaces;
- Cauchy / residue-theorem scaffolding;
- zeta rectangle argument-principle / zero-count interfaces;
- residue-free / singularity-removal certificate interfaces.

## Files (all stubs)

- `Rectangles.lean` — geometry and admissibility.
- `BoundaryIntegrals.lean` — side / boundary integrals.
- `Residues.lean` — residue-theorem scaffolding.
- `ZetaCounts.lean` — argument-principle zero counts for zeta.

## Architecture & imports

- **May import:** `ComplexAnalysis`, `ZeroCounting.ZetaZeros`; narrow Mathlib
  complex-analysis modules.
- **Must not import:** `ExplicitFormula`, `XiDecomposition`, `HadamardProduct`,
  `Reduction`.

## Public names

Avoid `autoRect`, `autoBottom`, `fixedPiExp` in public theorem names (see
`docs/naming.md`).

## Build

```bash
lake env lean RiemannHypothesis/ArgumentPrinciple/<File>.lean
```
