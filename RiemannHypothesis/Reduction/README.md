# `Reduction`

*Leaf-level reductions from zero-counting or analytic identities to the xi
interfaces used downstream.*

This leaf layer contains both the historical scaffold aimed at the Ξ
anti-Herglotz sign and a narrow, active paper bridge from Backlund--Turing
height-count data to the canonical xi divisor.  The latter does not prove a
sign law: it proves that the standard `N = N₀ + S` ingredients imply the
eventual exact-multiplicity shell count needed for inverse-square summability.

**Status:** the height-count-to-shell adapter in
`BacklundCanonicalDivisor.lean` is fully proved as a conditional theorem.  No
concrete value of its canonical height-count record is constructed: the active
tree still lacks a Riemann--von Mangoldt decomposition and Turing theorem for
the canonical multiplicity-weighted positive-height count. The required
multiplicity-aware shell-to-height geometry is now proved in this module. The
historical
identity-side bridges (`StieltjesIdentities`, `HadamardIdentities`) are ported;
the larger sign theorem remains scaffolded. Namespace: `OverflowResidueRH`.

## Planned scope

```text
Turing/Backlund bounds
+ entire-Ξ Hadamard product identity
+ Stieltjes explicit-formula identities
+ zero-start / gap data
⟹ XiPullback.AntiHerglotzSign
```

## Contents

**`BacklundCanonicalDivisor.lean`** — Backlund--Turing height counts to the
canonical exact-multiplicity divisor (imports `Xi.BacklundTuringBridge` and
`Xi.RiemannHypothesisBridge` together with `ZeroCounting.SmoothMainTerm`).
- `smoothZeroCountingN0_sub_le_width_mul_density` controls a smooth
  Riemann--von Mangoldt increment by the interval width times the density at
  the right endpoint.
- Defines the exact finite canonical positive-height occurrence count and its
  half-open slab counts. It proves that each norm-ceiling shell injects into
  two copies of the width-two positive-height slab, using the strict
  critical-strip bound and the multiplicity-preserving negation equivalence.
- `EntireXiPullbackBacklundTuringHeightCountData` records `N = N₀ + S`, a
  Turing envelope `|S(T)| ≤ C * log T + D`, and the explicit comparison of a
  norm shell with height slabs. This remains the reusable interface for an
  arbitrary count, where the comparison is deliberately explicit.
- `EntireXiPullbackCanonicalBacklundTuringHeightCountData` specializes `N` to
  the canonical positive-height occurrence count. It has no shell/slab field:
  `.toHeightCountData` discharges that field with the proved width-two
  geometry theorem.
- `.toShellBound` proves an eventual `O(log n)` bound for
  `entireXiPullbackCanonicalShellCard`; `.toCanonicalZeroDistribution` then
  proves multiplicity-weighted inverse-square summability. No inhabitant of
  the canonical height-count record is provided, and this route does not
  prove the separate punctured logarithmic-derivative expansion.

**`StieltjesIdentities.lean`** — canonical Stieltjes/shell-mass helpers and the source-to-direct pullback bridge (imports `HadamardProduct.{CompletedXi, EntireXi}`, `ExplicitFormula.Stieltjes`).
- `canonicalAdaptiveT` — deterministic adaptive cutoff `z ↦ T` in the band `10 ≤ T ≤ 140` (sentinel `10` off the region).
- `canonicalShellCard`, `canonicalShellInvSqMass` — the count and inverse-square mass of canonical nonzero entire-ξ zeros in a norm-ceiling shell (the per-shell term of the canonical inverse-square series).
- `pullbackZeroContribution_eq_canonicalXiPullbackZeroContribution` — any `CompletedXi.LogDerivSourceAwayFromZeros` pulls back, via the chain rule, to `logDerivativeResponse XiPullback` away from zeros.

**`HadamardIdentities.lean`** — canonical Hadamard/pullback log-derivative source identities (imports `HadamardProduct.CompletedXi`, `ExplicitFormula.Stieltjes`).
- `canonicalZeroContribution` — the canonical pullback zero contribution for the source-level route.
- `canonicalXiPullbackHadamardLogDerivativeSource` — the canonical `XiPullback.HadamardLogDerivSource`, removing the Hadamard source as an assumption by taking the zero contribution to be the log derivative itself.

## Historical files (remaining stubs)

- `Hypotheses.lean` — migration stub with no active declarations.
- `TuringBounds.lean` — partially ported identity-side material; it contains
  `XiCanonicalResidualAsTailLimitAwayFromZeros`, but no active
  `TuringBoundHypotheses` declaration.
- `MainTheorem.lean` — migration stub with no active declarations.

These stubs are not used to claim a concrete Backlund--Turing count in the
paper aggregate.  The reviewed handoff is the explicit conditional record
above.

## Architecture & imports

- **May import:** `ExplicitFormula`, `HadamardProduct`, `GammaCancellation`,
  `XiDecomposition`, `ZeroCounting`.
- **Must not be imported by:** any foundational file (leaf layer).

## Historical naming note

Names proposed in `docs/naming.md` for the unfinished reduction are planning
guidance, not active Lean declarations or public API. The reviewed public
handoff in this directory is `BacklundCanonicalDivisor.lean`.

## Build

```bash
lake env lean RiemannHypothesis/Reduction/<File>.lean
```
