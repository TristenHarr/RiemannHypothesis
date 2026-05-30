# CLAUDE.md — RiemannHypothesis

Project-specific instructions for agents working in this repository.

## What this project is

A Lean 4 / Mathlib refactor of the anti-Herglotz approach to the Riemann Hypothesis,
replacing a former ~99,559-line, ~4,142-declaration monolithic `rh.lean`. The legacy
namespace is `OverflowResidueRH`. The refactor extracts the mathematical spine and gives
it professional names; it does not preserve every exploratory route.

## Naming policy (important)

Public names describe **mathematics**, not the history of discovery.

- Avoid in public names: `PathB`, `Phase1`, `FrontDoor`, `FullBundle`, `RawComponents`,
  `DirectInputs`, `SourceInputs`, `CWxx`, `grid2`, `autoRect`, `autoBottom`,
  `fixedPiExp`, `turingBundle`, `turingEnvelopes`.
- Prefer: `ComplexAnalysis`, `RealZeros`, `XiPullback`, `CauchyKernel`, `ZeroCounting`,
  `BacklundTuring`, `StieltjesIntegral`, `ExplicitFormula`, `HadamardProduct`,
  `GammaCancellation`, `XiDecomposition`, `ReductionHypotheses`,
  `AnalyticIdentityHypotheses`, `TuringBoundHypotheses`, `PullbackStieltjesIdentities`,
  `AwayFromZeros`.
- Do NOT create `PathB/`, `Phase1/`, or `FrontDoors/` directories or public names.
- Old names live ONLY in `Deprecated/LegacyNames.lean` as compatibility wrappers.
- Mathematically meaningful declaration names from the monolith may be preserved.

Full policy: `docs/naming.md`, `docs/migration-policy.md`, `docs/public-api.md`.

## Build discipline

- Default check for any single edit:
  ```bash
  lake env lean RiemannHypothesis/<Path>/<File>.lean
  ```
- Use `lake build` ONLY when intentionally running an integration check.
- Do NOT import `RiemannHypothesis.All` or root aggregate files from internal modules.
- Do NOT create new monolithic files.
- The root `RiemannHypothesis.lean` stays small (clean foundation only); it must not
  "import everything".

## Import DAG (do not violate)

```text
ComplexAnalysis
  ↓
RealZeros
  ↓
Xi
  ↓
CauchyKernel, ZeroCounting, ArgumentPrinciple
  ↓
ExplicitFormula
  ↓
XiDecomposition
  ↓
HadamardProduct, GammaCancellation
  ↓
Reduction   (MainTheorem is the leaf)
```

`HypothesisAudit` may inspect bundles but must not be required by foundations.
`Deprecated` is never imported by default.

Each directory's `README.md` states its precise "May import" / "Must not import" rules.
Read the directory README before adding imports.

## No placeholders

No executable `sorry`, `admit`, or new `axiom`. Verify with:

```bash
./scripts/no-bad-placeholders.sh
```

## Migration order

See `docs/migration-ledger.md`. The first serious refactor targets are
`ComplexAnalysis/` and `RealZeros/` — they can be made small, fast, beautiful, and
independent before the Xi/Stieltjes/Hadamard/Gamma layers are cleaned one at a time.

## Reading code

READ ENTIRE FILES WHEN LOOKING AT CODE.
