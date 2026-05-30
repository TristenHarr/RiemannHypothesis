# `Reduction`

*The final reduction from analytic hypotheses to the Ξ anti-Herglotz sign law.*

The leaf layer assembling the headline theorem: Turing/Backlund bounds + the entire-Ξ
Hadamard product identity + Stieltjes explicit-formula identities + zero-start/gap data
⟹ `XiPullback.AntiHerglotzSign`. Hypotheses split into two classes — **sign/envelope**
(Backlund/Turing estimates, zero-counting/gap data) and **identity** (Hadamard and
Stieltjes identities, guarded away from zeros) — the split the `HypothesisAudit` layer
certifies.

**Status:** scaffolding — every file is a 3-line migration stub; no declarations ported
yet. Target namespace: `OverflowResidueRH`.

## Planned scope

```text
Turing/Backlund bounds
+ entire-Ξ Hadamard product identity
+ Stieltjes explicit-formula identities
+ zero-start / gap data
⟹ XiPullback.AntiHerglotzSign
```

## Files (all stubs)

- `Hypotheses.lean` — `ReductionHypotheses` and the hypothesis structures.
- `StieltjesIdentities.lean` — `PullbackStieltjesIdentities`.
- `HadamardIdentities.lean` — `EntireXiHadamardIdentity` and friends.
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
