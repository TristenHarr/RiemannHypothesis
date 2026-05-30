# `RiemannHypothesis/`

Main Lean source tree, organized as a dependency DAG. The design goal is that most
agent edits check one small file, not the full project.

## Naming policy

This project intentionally does not preserve exploratory names from the monolithic file
as public architecture. Names describe **mathematics**, not the history of discovery.

Avoid in public names: `PathB`, `Phase1`, `FrontDoor`, `FullBundle`, `RawComponents`,
`DirectInputs`, `SourceInputs`, `CWxx`, `grid2`, `autoRect`, `autoBottom`, `fixedPiExp`,
`turingBundle`, `turingEnvelopes`.

Prefer: `ComplexAnalysis`, `RealZeros`, `XiPullback`, `CauchyKernel`, `ZeroCounting`,
`BacklundTuring`, `StieltjesIntegral`, `ExplicitFormula`, `HadamardProduct`,
`GammaCancellation`, `XiDecomposition`, `ReductionHypotheses`,
`AnalyticIdentityHypotheses`, `TuringBoundHypotheses`, `PullbackStieltjesIdentities`,
`AwayFromZeros`.

Legacy names may be kept only in `Deprecated/LegacyNames.lean` as compatibility
wrappers. See `docs/naming.md` and `docs/public-api.md`.

## Layers (top of DAG to leaves)

```text
ComplexAnalysis → RealZeros → Xi
  → CauchyKernel, ZeroCounting, ArgumentPrinciple
  → ExplicitFormula → XiDecomposition
  → HadamardProduct, GammaCancellation
  → Reduction
HypothesisAudit inspects bundles; Deprecated is isolated.
```

## Rule of thumb

If a file is likely to be imported by many modules, keep it small and stable. If a file
is experimental, computational, certificate-heavy, or contains final reduction
assembly, put it near the leaves of the import graph.

## Do not

- Do not import the root `RiemannHypothesis` module inside submodules.
- Do not put convenience lemmas in `Basic.lean` just because they are useful once.
- Do not import `Reduction` into foundational material.
- Do not create new `PathB`, `Phase1`, or `FrontDoors` directories or public names.
- Do not make a new monolithic file.
