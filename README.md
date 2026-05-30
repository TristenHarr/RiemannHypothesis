# RiemannHypothesis

Lean 4 / Mathlib refactor of the anti-Herglotz approach to the Riemann Hypothesis.

This project is a structured replacement for the former monolithic `rh.lean` file
(~99,559 lines, ~4,142 declarations). The refactor extracts the **mathematical spine**
and gives it professional, paper-like names — it does not preserve every exploratory
route. It is also designed to make Lean build caching useful: small foundational
modules check quickly; expensive analytic and numerical layers are isolated as leaves.

## Main namespace

The legacy formalization uses:

```lean
namespace OverflowResidueRH
```

During migration we preserve **mathematically meaningful** declaration names, but rename
exploratory packaging names (see the naming policy below).

## Architectural principle

The clean development reads as a paper:

```text
Sign law → real zeros
Xi log-derivative decomposition
Model terms are anti-Herglotz
Residual controlled by the explicit formula
Hadamard source identifies the zero contribution
Gamma cancellation relates textbook Xi to Mathlib Xi
Turing/Backlund estimates supply the remaining bounds
Final RH reduction
```

The final reduction has the shape:

```text
Turing/Backlund bounds
+ Hadamard product identity for entire Xi
+ Stieltjes explicit-formula identities
⇒ XiPullbackAntiHerglotzTarget
```

with Hadamard/Stieltjes inputs being **identity-only** and the Turing/envelope/gap data
the only RH-strength boundary (enforced by `HypothesisAudit/`).

## Public API policy

The monolith contains many historical names from exploratory development. The refactor
distinguishes:

1. **Mathematical API** — stable, readable names intended for users.
2. **Internal implementation** — helper lemmas and local adapters.
3. **Deprecated compatibility** — wrappers preserving old names in
   `Deprecated/LegacyNames.lean`.

### Avoid in public names

`PathB`, `Phase1`, `FrontDoor`, `FullBundle`, `RawComponents`, `DirectInputs`,
`SourceInputs`, `CWxx`, `grid2`, `autoRect`, `autoBottom`, `fixedPiExp`, `turingBundle`,
`turingEnvelopes`.

### Prefer in public names

`AntiHerglotz`, `LogDerivative`, `RealZeros`, `XiPullback`, `CauchyKernel`,
`ZeroCounting`, `BacklundTuring`, `StieltjesIntegral`, `ExplicitFormula`,
`HadamardProduct`, `GammaCancellation`, `XiDecomposition`, `ReductionHypotheses`,
`AnalyticIdentityHypotheses`, `TuringBoundHypotheses`, `PullbackStieltjesIdentities`,
`AwayFromZeros`.

Full policy: `docs/naming.md`, `docs/migration-policy.md`, `docs/public-api.md`.

## Build discipline

Do not compile the old monolith casually. Default check for an edit:

```bash
lake env lean RiemannHypothesis/ComplexAnalysis/AntiHerglotz.lean
```

Use `lake build` only when intentionally checking integration. Do not import
`RiemannHypothesis.All` or root aggregate files from internal modules.

## No placeholders

No executable `sorry`, `admit`, or new `axiom` are allowed.

```bash
./scripts/no-bad-placeholders.sh
```

## Legacy file

The old monolith may live under `RiemannHypothesis/Deprecated/Monolith.lean`, but it is
reference-only and must not be imported by default.
