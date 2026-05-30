# Proof Map

Theorem-level mathematical roadmap. Companion to the import layering in
`architecture.md` and the declaration ledger in
`../RiemannHypothesis/Deprecated/MigrationMap.md`.

> All theorem/declaration names below come from the project spec and are **unverified**
> against the monolith.

## Spine

```text
sign-law engine            (ComplexAnalysis, RealZeros)
  → Xi targets             (Xi)
  → kernel / model         (CauchyKernel, XiDecomposition)
  → explicit formula       (ExplicitFormula)
  → Hadamard identities    (HadamardProduct)
  → Gamma cancellation     (GammaCancellation)
  → zero counting / Turing (ZeroCounting, ArgumentPrinciple)
  → final reduction        (Reduction)
  → hypothesis audit       (HypothesisAudit)
```

## Key target

```lean
XiPullbackAntiHerglotzTarget
```

reached from a reduction of the shape:

```text
Turing/Backlund bounds
+ Hadamard product identity for entire Xi
+ Stieltjes explicit-formula identities
⇒ XiPullbackAntiHerglotzTarget
```

## RH-strength boundary

The only RH-strength inputs are the Turing/Backlund/envelope/gap data. Hadamard and
Stieltjes contributions are identity-only (recorded and enforced in `HypothesisAudit/`).
AFZ ("away from zeros") guards localize the residual identities.

## To fill in during migration

- precise statements of `XiPullbackAntiHerglotzTarget` and the hypothesis structures
- the chain of composition lemmas in `Reduction/MainTheorem.lean`
- where each numerical certificate enters (Backlund/Turing, SOS, zero tables)
- the resolved `ExplicitFormula` ↔ `XiDecomposition` edge
