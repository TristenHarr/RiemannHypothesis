# `Reduction`

*The final reduction from analytic hypotheses to the Ξ anti-Herglotz sign law.*

The leaf layer assembling the headline theorem: Turing/Backlund bounds + the entire-Ξ
Hadamard product identity + Stieltjes explicit-formula identities + zero-start/gap data
⟹ `XiPullback.AntiHerglotzSign`. Hypotheses split into two classes — **sign/envelope**
(Backlund/Turing estimates, zero-counting/gap data) and **identity** (Hadamard and
Stieltjes identities, guarded away from zeros) — the split the `HypothesisAudit` layer
certifies.

**Status:** scaffolding in progress — the identity-side bridges (`StieltjesIdentities`,
`HadamardIdentities`) are ported and fully proved; the hypothesis bundles, Turing bounds,
and the final theorem remain stubs. Namespace: `OverflowResidueRH`.

## Planned scope

```text
Turing/Backlund bounds
+ entire-Ξ Hadamard product identity
+ Stieltjes explicit-formula identities
+ zero-start / gap data
⟹ XiPullback.AntiHerglotzSign
```

## Contents

**`StieltjesIdentities.lean`** — canonical Stieltjes/shell-mass helpers and the source-to-direct pullback bridge (imports `HadamardProduct.{CompletedXi, EntireXi}`, `ExplicitFormula.Stieltjes`).
- `canonicalAdaptiveT` — deterministic adaptive cutoff `z ↦ T` in the band `10 ≤ T ≤ 140` (sentinel `10` off the region).
- `canonicalShellCard`, `canonicalShellInvSqMass` — the count and inverse-square mass of canonical nonzero entire-ξ zeros in a norm-ceiling shell (the per-shell term of the canonical inverse-square series).
- `pullbackZeroContribution_eq_canonicalXiPullbackZeroContribution` — any `CompletedXi.LogDerivSourceAwayFromZeros` pulls back, via the chain rule, to `logDerivativeResponse XiPullback` away from zeros.

**`HadamardIdentities.lean`** — canonical Hadamard/pullback log-derivative source identities (imports `HadamardProduct.CompletedXi`, `ExplicitFormula.Stieltjes`).
- `canonicalZeroContribution` — the canonical pullback zero contribution for the source-level route.
- `canonicalXiPullbackHadamardLogDerivativeSource` — the canonical `XiPullback.HadamardLogDerivSource`, removing the Hadamard source as an assumption by taking the zero contribution to be the log derivative itself.

## Files (remaining stubs)

- `Hypotheses.lean` — `ReductionHypotheses` and the hypothesis structures.
- `TuringBounds.lean` — `TuringBoundHypotheses`.
- `MainTheorem.lean` — the single polished final theorem.

## Architecture & imports

- **May import:** `ExplicitFormula`, `HadamardProduct`, `GammaCancellation`,
  `XiDecomposition`, `ZeroCounting`.
- **Must not be imported by:** any foundational file (leaf layer).

## Public names

Prefer `TuringBoundHypotheses`, `AnalyticIdentityHypotheses`,
`XiLogDerivativeSourceHypotheses`, `PullbackStieltjesHypotheses`,
`xiPullback_antiHerglotz_of_reductionHypotheses`,
`xiPullback_antiHerglotz_of_hadamard_stieltjes_turing`. Avoid `PathB`, `NonTuringInputs`,
`DirectInputs`, `SourceInputs`, `FullBundle`, `FrontDoor`. See `docs/naming.md`.

## Build

```bash
lake env lean RiemannHypothesis/Reduction/<File>.lean
```
