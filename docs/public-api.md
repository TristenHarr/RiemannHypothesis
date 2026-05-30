# Public API

The monolith contains many historical names from exploratory development. The refactor
distinguishes:

1. **Mathematical API** — stable, readable names intended for users.
2. **Internal implementation** — helper lemmas and local adapters.
3. **Deprecated compatibility** — wrappers preserving old names
   (`Deprecated/LegacyNames.lean`).

Public API names describe mathematical content, not development history. The avoid/prefer
lists live in `docs/naming.md`.

## Target public surface

A clean public API might expose only a handful of theorems:

```lean
theorem XiPullback.antiHerglotz_of_explicitFormulaReduction
theorem XiPullback.antiHerglotz_of_standardReductionHypotheses
theorem EntireXiPullback.zeros_real_of_explicitFormulaReduction
```

Everything else is an internal helper or a deprecated wrapper.

## Suggested hypothesis structures

```lean
structure TuringBoundHypotheses ...
structure AnalyticIdentityHypotheses ...
structure XiLogDerivativeSourceHypotheses ...
structure PullbackStieltjesHypotheses ...
structure ReductionHypotheses ...
```

## Final theorem shapes

Bundled:

```lean
theorem XiPullback.antiHerglotz_of_reductionHypotheses
    (H : ReductionHypotheses) :
    XiPullbackAntiHerglotzTarget := ...
```

Explicit:

```lean
theorem xiPullback_antiHerglotz_of_turing_hadamard_stieltjes
    (Hturing : TuringBoundHypotheses)
    (Hhadamard : EntireXiHadamardIdentity)
    (Hstieltjes : PullbackStieltjesIdentities) :
    XiPullbackAntiHerglotzTarget := ...
```

The old theorem `XiPullbackAntiHerglotzTarget_of_directNonTuringInputsAFZ_turingBundle`
becomes a wrapper in `Deprecated/LegacyNames.lean` pointing at the new theorem.

> All names on this page are **proposals** from the spec, not verified against the
> monolith. Confirm exact target names and statements once `Deprecated/Monolith.lean`
> is in place.
