# Historical architecture: exploratory reduction

> [!WARNING]
> This document records the repository's earlier monolith-refactor and
> explicit-formula reduction plan. It is **not** the architecture or claim
> boundary of the reviewer-facing paper artifact, and its proposed edges and
> declaration names are not maintained as a current public API. See
> [`paper-architecture.md`](paper-architecture.md) for the authoritative
> dependency graph of `RiemannHypothesis.PaperCore` and
> `RiemannHypothesis.PaperXiBridge`.

Conceptual structure and import DAG for the RiemannHypothesis refactor.

> Provenance note: the layer grouping and "owns" content derive from the project
> spec (the proof-sketch + representative-declaration lists). They have **not** been
> verified against the monolith, which is not yet in the repo. Exact import edges and
> declaration placement are confirmed only once `Deprecated/Monolith.lean` lands.

## Four conceptual columns

1. **General complex-analysis engine** (`ComplexAnalysis/`, `RealZeros/`)
   ```text
   anti-Herglotz log-derivative + reflection + local zero factorization
   ⇒ all zeros are real
   ```
   Reusable; knows nothing about zeta.

2. **Xi and the model decomposition** (`Xi/`, `CauchyKernel/`, `XiDecomposition/`)
   ```text
   Λ[Ξ] = finite cloud + smooth tail + residual
   finite cloud + smooth tail are anti-Herglotz
   ```

3. **Explicit formula and classical analytic identities**
   (`ExplicitFormula/`, `HadamardProduct/`, `GammaCancellation/`)
   ```text
   Hadamard product + Stieltjes explicit formula + Gamma cancellation
   ⇒ residual identities needed for the sign law
   ```

4. **Final reduction and hypothesis audit**
   (`ZeroCounting/`, `ArgumentPrinciple/`, `Reduction/`, `HypothesisAudit/`)
   ```text
   Turing/Backlund bounds + Hadamard identities + Stieltjes identities
   ⇒ Xi anti-Herglotz sign law ⇒ RH-style real-zero target
   ```

## Import layering (foundation at top)

```text
ComplexAnalysis
  → RealZeros
    → Xi
      ├─ CauchyKernel
      ├─ ZeroCounting ── ArgumentPrinciple
      ├─ HadamardProduct ── GammaCancellation
      └─ XiDecomposition
            … ExplicitFormula …            (see open question below)
                    ↓
                Reduction        ← also HadamardProduct, GammaCancellation, ZeroCounting
```

`HypothesisAudit` inspects bundles but is not required by foundations. `Deprecated` is
never imported by default.

## Open question (deferred to the monolith)

The spec is internally inconsistent about one edge:

- The first-message DAG: `Phase1 → Model` — i.e. `XiDecomposition` (Model) imports
  `ExplicitFormula` (Phase1).
- The second-message `ExplicitFormula/README`: ExplicitFormula *may import*
  `XiDecomposition`.

These are opposite directions. Both stubs currently import nothing, so no edge is
asserted; the real direction is read off the monolith's actual imports during migration.

## Import rules (per directory README, authoritative)

1. `ComplexAnalysis` imports Mathlib and `Basic` only.
2. `RealZeros` imports `ComplexAnalysis` only.
3. `Xi` imports `ComplexAnalysis` + `RealZeros`.
4. `CauchyKernel` imports `ComplexAnalysis`, optionally `Xi.Definitions`,
   `ZeroCounting.SmoothMainTerm`.
5. `ZeroCounting` imports `ComplexAnalysis`, optionally `CauchyKernel.Basic`.
6. `ArgumentPrinciple` imports `ComplexAnalysis`, `ZeroCounting.ZetaZeros`.
7. `XiDecomposition` imports `Xi`, `CauchyKernel`, `ZeroCounting.SmoothMainTerm`.
8. `ExplicitFormula` imports `CauchyKernel`, `ZeroCounting`, `Xi`, `XiDecomposition`.
9. `HadamardProduct` imports `ComplexAnalysis`, `Xi`.
10. `GammaCancellation` imports `Xi`, `HadamardProduct`.
11. `Reduction` imports `ExplicitFormula`, `HadamardProduct`, `GammaCancellation`,
    `XiDecomposition`, `ZeroCounting`. Nothing foundational imports it.
12. `HypothesisAudit` inspects `HadamardProduct`/`ExplicitFormula`/`Reduction`; core
    never depends on it.
13. `Deprecated` is never imported by default.

## Build-caching rationale

Stable foundations low in the graph; expensive analytic/numerical/reduction material as
leaves; no accidental "import everything" modules in the middle. The root
`RiemannHypothesis.lean` stays small. A deliberate full-integration aggregate, if
needed, lives at `RiemannHypothesis/All.lean` and is opt-in only.
