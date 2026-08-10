# `ArgumentPrinciple`

Rectangle-contour infrastructure for the optional direct zeta-zero-counting
route.

## Status

This directory is active Lean code, not migration scaffolding. It fixes the
four oriented edge integrals of `ζ'/ζ`, proves their affine identification
with Mathlib's rectangle-boundary convention, constructs safe positive
rectangles, and connects a supplied residue identity to the independently
defined multiplicity-weighted zeta count.

The installed Mathlib version provides rectangular Cauchy--Goursat but not a
meromorphic residue theorem or argument principle. Consequently the actual
zeta residue identity remains the explicit, uninhabited field

```lean
ZetaRectangle.ZetaStandardRectangleResidueFormula.residue
```

The classical boundary estimate remains the separate, uninhabited field

```lean
ZetaRectangle.ZetaStandardRectangleBacklundBound.bound
```

No project axiom or admitted proof supplies either field.

## Files

- `Rectangles.lean` defines rectangle geometry, safe heights, standard
  `[-1,2]` rectangles, admissibility, zeta regularity, and boundary
  nonvanishing.
- `Residues.lean` defines the exact Mathlib boundary integral, proves the
  available Cauchy--Goursat wrapper, and states a generic
  `RectangleResidueIdentity` proposition without claiming an inhabitant.
- `BoundaryIntegrals.lean` defines all four parameterized edges and proves
  their derivatives, orientations, affine substitutions, and equality with
  Mathlib's standard boundary expression.
- `ZetaCounts.lean` defines the positive-ordinate slab predicates/count
  increments, the geometry-bearing zeta `ResidueIdentity`, the fixed
  `rectangleArgumentTerm`, and the two standard-rectangle theorem packages.

The zeta-specific residue proposition carries wide-strip, positive-bottom,
and good-horizontal-edge conditions, so its positive-ordinate divisor mass
cannot be reused accidentally for an unrelated rectangle.

## Reviewer boundary

The reviewer-facing direct-route pair is:

1. `ZetaStandardRectangleResidueFormula A`, which asks for the residue
   identity on every sufficiently large safe standard rectangle; and
2. `ZetaStandardRectangleBacklundBound F`, which asks for `O(log T)` control
   of that same fixed four-edge term.

`ZetaRiemannVonMangoldtArgumentFormula` and
`ZetaBacklundArgumentBound` are retained only as legacy compatibility
interfaces. The first alone is a normalization because its argument term can
be chosen as `Nζ-N₀`; it is not evidence that a contour theorem was proved.

The safe-height-to-all-height transfer, canonical-divisor adapter, and route
comparison are in `Reduction/ArgumentPrincipleBacklund.lean`.

## Architecture and imports

- May import narrow Mathlib complex-analysis modules and
  `ZeroCounting.ZetaZeros`/`SmoothMainTerm`.
- Does not import canonical products, quotient-growth machinery, or RH
  criteria; those adapters live in `Reduction` and `Xi`.

## Build

```bash
lake build \
  RiemannHypothesis.Reduction.ArgumentPrincipleBacklundSignatures \
  RiemannHypothesis.Reduction.ArgumentPrincipleBacklundAxiomAudit
```
