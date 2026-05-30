# Naming policy

This project intentionally does not preserve exploratory names from the monolithic file
as public architecture. Public names describe **mathematics**, not the history of
discovery.

## Avoid in public names

- `PathB`
- `Phase1`
- `FrontDoor`
- `FullBundle`
- `RawComponents`
- `DirectInputs`
- `SourceInputs`
- `CWxx`
- `grid2` in public theorem names
- `autoRect`, `autoBottom`, `fixedPiExp` in public theorem names
- `turingBundle`, `turingEnvelopes`

## Prefer in public names

- `AntiHerglotz`, `LogDerivative`, `RealZeros`, `XiPullback`
- `CauchyKernel`, `ZeroCounting`, `BacklundTuring`
- `StieltjesIntegral`, `ExplicitFormula`
- `HadamardProduct`, `GammaCancellation`, `XiDecomposition`
- `ReductionHypotheses`, `AnalyticIdentityHypotheses`, `TuringBoundHypotheses`
- `PullbackStieltjesIdentities`
- `AwayFromZeros`

## Declaration rename map (exploratory → professional)

| Exploratory name | New professional name |
|---|---|
| `PathB` | `Reduction` / `ExplicitFormulaReduction` |
| `PathBTuringEnvelopeInputs` | `TuringBoundHypotheses` |
| `PathBNonTuringInputs` | `AnalyticIdentityHypotheses` |
| `PathBNonTuringSourceInputs` | `XiLogDerivativeSourceHypotheses` |
| `PathBDirectNonTuringInputsAFZ` | `PullbackStieltjesHypotheses` |
| `PathBFullInputBundle` | drop; use theorem parameters or one named structure |
| `FrontDoors` | `Reduction/MainTheorem.lean` |
| `Phase1IBP` | `ExplicitFormula.IntegrationByParts` |
| `Phase1Measure` | `ExplicitFormula.StieltjesIntegral` |
| `DirectInputs` | avoid; name what is direct (`PullbackStieltjesHypotheses`) |
| `SourceInputs` | avoid; name source (`XiLogDerivativeSourceHypotheses`) |
| `Canonical...` | keep only when truly canonical; else `standard` or omit |
| `AFZ` | docs say "away from zeros"; Lean suffix may stay `AwayFromZeros` |
| `Hlow` / `Hmid` / `Hhigh` | local vars only; public: `lowHeight` / `midHeight` / `highHeight` |
| `lowIBP` | `lowHeightIntegrationByParts` |
| `lowZeroSplit` | `lowHeightZeroContributionSplit` |
| `turingBundle` | `turingBounds` |
| `turingEnvelopes` | `turingEnvelopeBounds` (only if both variants survive) |
| `rawComponents` | mostly drop; use projections or local structures |
| `FullBundle` | mostly drop; one theorem-specific `Hypotheses` structure only if useful |
| `golden`, `overflow`, `CW34`, `CXXX...` | legacy/prose only, not public architecture |

Mathematically meaningful declaration names from the monolith may be **preserved**;
only the exploratory packaging names are renamed. Legacy names may be kept solely in
`Deprecated/LegacyNames.lean` as compatibility wrappers.
