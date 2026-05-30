# Migration policy

How the monolith (`Deprecated/Monolith.lean`, ~99,559 lines, ~4,142 declarations,
namespace `OverflowResidueRH`) is decomposed into the clean tree. The goal is to extract
the mathematical spine, not to preserve every exploratory route.

## Keep / rename / quarantine / drop

### Keep as core (real mathematical layers)

Anti-Herglotz sign law · pole-probe contradiction · polynomial sanity check ·
entire-function local factorization · Xi definitions and pullback chain rules · Cauchy
kernel · finite zero cloud · smooth density tail · Riemann–von Mangoldt smooth main term
· residual decomposition · Stieltjes explicit formula · Hadamard product · Gamma
cancellation · Backlund/Turing estimates · hypothesis audit.

### Rename and professionalize (real, but named like workflow artifacts)

`PathB` → `Reduction`; `Phase1` → `ExplicitFormula`; `DirectInputs`/`SourceInputs`/
`FullInputBundle` → named hypothesis structures; `FrontDoors` → `Reduction/MainTheorem`;
canonical source front doors → `StandardXiSource`; raw component views → projections.

### Quarantine (useful, but not imported by ordinary development)

Hundreds of Backlund finite-band endpoint variants · `grid2`/`row0`/`row1`/`row114`
certificate rows · all `CWxx` historical improvements · old unguarded compatibility
routes · method-form duplicate theorem variants · the family of
direct/source/full/raw-component conversion theorems.

Put these under `ZeroCounting/FiniteVerification.lean`, a
`ZeroCounting/VerificationTables/` directory, or `Deprecated/LegacyNames.lean` — or keep
them out of the first migration entirely.

### Drop from public API

`FrontDoors` · `FullBundle` · `RawComponents` · `PathBDirectFullInputBundleAFZ` ·
`PathBSourceFullInputBundle` · `PathBFullInputBundle` · `*_turingBundle` /
`*_turingEnvelopes` duplicate theorem pairs · `of_unguarded...` public routes ·
CW-numbered section labels. Some may exist internally, but not as names people learn.

## Migration stages

### Stage 0 — documentation first (no code moves)

`docs/naming.md`, `docs/migration-policy.md`, `docs/public-api.md`,
`Deprecated/README.md`. (Done.)

### Stage 1 — migrate clean foundations

Move only declarations whose names are already mathematically clean: `AntiHerglotzUHP`,
`PositiveUpperImaginaryEscape`, `logDerivativeResponse`, `LocalLogDerivPoleDecomposition`,
`antiHerglotz_plus_symmetry_forces_real_zeros_complex`. Do not rename heavily yet.

### Stage 2 — rename exploratory namespaces

Choose final names before moving, e.g.
`Phase1IBP.finiteFluctuationPrimitive` → `ExplicitFormula.FluctuationPrimitive`;
`Phase1IBP.derivativeSidePartial` → `ExplicitFormula.kernelDerivativeContribution`.
Keep old aliases later only if needed.

### Stage 3 — extract statements, not a wrapper explosion

Migrate the structures that define the mathematical obligations, not every theorem
variant. Migrate: `StieltjesMidTailEqualityAFZ`, `StieltjesHighTailEqualityAFZ`,
`LowZeroContributionSplitAFZ`, `EntireXiClassicalHadamardTheorem`,
`CompletedXiLogDerivativeSourceAFZ`. Delay: `PathBFullInputBundle`,
`PathBDirectFullInputBundleAFZ`, `PathBNonTuringRawComponents`, all
turingBundle/turingEnvelopes duplicates.

### Stage 4 — one elegant final theorem

Create one polished theorem in `Reduction/MainTheorem.lean`, then add compatibility
wrappers in `Deprecated/LegacyNames.lean` only if needed.

## Theorem-variant rule

The monolith has many `..._turingBundle`, `..._turingEnvelopes`, `..._direct`,
`..._source`, `..._directFull`, `..._rawComponents`, `..._unguarded`, `..._canonical`
variants. Do not migrate them all. Pick one canonical public theorem shape, one
source-level shape, one compatibility wrapper; leave the rest in the monolith until a
demonstrated need.

## What "Path B" means (for the record)

The route proving Xi anti-Herglotz via `finite cloud + smooth tail + residual`, with the
residual controlled by the Stieltjes explicit formula, the Hadamard zero contribution,
and Backlund/Turing estimates. Public name: `Reduction` (or `ExplicitFormulaReduction`
when disambiguation is needed). The name `PathB` survives only in deprecated wrappers.
