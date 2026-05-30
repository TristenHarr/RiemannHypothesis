# Migration Ledger

High-level log of the refactor from the monolithic `rh.lean` to the structured tree.
For declaration-level mapping and the rename map, see
`../RiemannHypothesis/Deprecated/MigrationMap.md`. For policy, see
`migration-policy.md` and `naming.md`.

## Source snapshot

- Legacy file: `RiemannHypothesis/Deprecated/Monolith.lean`
- ~99,559 lines, ~4,142 top-level declarations
- 26 Mathlib imports
- Main namespace: `OverflowResidueRH`

## Toolchain

Pinned to **Lean `v4.31.0-rc1` / Mathlib `v4.31.0-rc1`** — the latest tagged release
candidate. We deliberately target current Mathlib (not the monolith's original
`v4.21.0-rc3`) to pick up new material, notably Jensen's formula
(`Mathlib/Analysis/Complex/JensenFormula.lean`), which feeds the entire-function /
Hadamard / zero-counting layers.

Consequence: the *original* monolith (written against `v4.21.0-rc3`) will not elaborate
here — it is a non-compiling reference only. An **updated monolith**, authored against
this Mathlib, will be supplied and dropped in at `Deprecated/Monolith.lean`. Migration
ports mathematics onto current Mathlib APIs.

(History: briefly trialed `v4.28.1` — the newest rev where the old monolith's *imports*
still resolved, since `Mathlib.Data.Complex.Norm`, `Mathlib.Data.Real.Pi.Bounds`, and
`Mathlib.Data.Complex.ExponentialBounds` were deleted in `v4.29.0` — then chose to move
forward to the latest rc instead.)

## Migration order

1. `ComplexAnalysis` + `RealZeros` — sign-law engine, pole-probe, polynomial sanity,
   entire-function lift. (First serious target: small, fast, independent.)
2. `Xi` — definitions, functional equation, pullback, sign targets.
3. `CauchyKernel` — paired Cauchy, finite cloud, smooth tail.
4. `ZeroCounting` — smooth main term, fluctuation; then Backlund/Turing; finite
   verification as leaves.
5. `ArgumentPrinciple` — rectangle/contour machinery.
6. `XiDecomposition` — model and residual definition.
7. `ExplicitFormula` — Stieltjes integral, IBP, fluctuation kernel, tail limits,
   region residual identities.
8. `HadamardProduct` — identity-only Hadamard infrastructure.
9. `GammaCancellation` — textbook ↔ entire Xi bridge.
10. `Reduction` — hypothesis structures and one polished main theorem.
11. `HypothesisAudit` — identity/sign content classification.
12. `Deprecated/LegacyNames` — compatibility wrappers, only as needed.

## Conventions

- Preserve mathematically meaningful declaration names; rename exploratory packaging
  names (`PathB`, `Phase1`, `FrontDoors`, `*Inputs`, `*Bundle`, …) per `naming.md`.
- Keep the `OverflowResidueRH` namespace unless a rename is explicitly approved.
- No executable `sorry` / `admit` / new `axiom` (enforced by
  `scripts/no-bad-placeholders.sh`).
- Record any change to a theorem name, import boundary, or conceptual ownership here.

## Open items

- Resolve the `ExplicitFormula` ↔ `XiDecomposition` import direction from the monolith's
  actual imports (see `architecture.md`).

## Spine analysis (2026-05-29)

Dependency-cone analysis of the remaining monolith (`docs/spine.txt`,
`docs/non-spine-orphans.txt`). The transitive reference cone of the headline
capstone `XiPullbackAntiHerglotzTarget_of_directNonTuringInputsAFZ_turingBundle`
is **971 decls / ~23,059 lines** out of 3,913 decls / 96k lines. The other
~2,942 decls are NOT in the spine: **1,070 orphans** (referenced by nothing in
the monolith or the migrated tree) plus a variant explosion — 453 `Backlund*`
finite-verification variants, 318 finite-band/grid/slab certificates, 316
`PathB*` (banned), 312 `XiPullbackAntiHerglotzTarget_of_*` capstone permutations,
232 `turingBundle`/`Envelopes` variants.

**Migration strategy (user-confirmed): spine-only, keep ONE best representative
per family, drop the rest** (they stay frozen in `Monolith.lean`). Spine layers
by line count: CauchyKernel/ZeroCounting model (~4.9k), XiDecomposition (~3.4k),
ExplicitFormula/P3 (~3.9k), HadamardProduct/P2 (~1.8k), ZeroCounting-Backlund/P1
(~1.7k), plus ~6.3k currently-unclassified (first-zero gap, fluctuation, zeta
multiplicity helpers). The 3 open math obligations are P1 (Backlund/Turing
envelopes), P2 (entire-ξ Hadamard), P3 (AFZ Stieltjes); engine, model, Γ-bridge,
low-box arithmetic, and audit are all DONE in the monolith.

## Log

| Date | Change | Modules touched | Notes |
|---|---|---|---|
| 2026-05-29 | Initial scaffold: directories + READMEs created (exploratory names) | (scaffold) | superseded same day |
| 2026-05-29 | Restructured to professional names; all Lean files created as bare stubs; docs (naming/policy/public-api) added; scripts repointed to `Deprecated/` | whole tree | monolith not yet dropped in; stub contents/imports deferred to it |
| 2026-05-29 | **Batch 1**: migrated the abstract sign-law engine (former §§1–10-bis) out of `StrippingMonolith.lean` into `ComplexAnalysis/{AntiHerglotz,RealSymmetry,LogDerivative,PoleProbe}` + `RealZeros/{Engine,Polynomial,EntireFunctions}` | those 7 modules + `Deprecated/StrippingMonolith.lean` | All names preserved; 1368 lines stripped from the monolith; each module `lake env lean`-clean and `lake build`-clean (zero warnings). See detail below. |
| 2026-05-29 | **Batch 1.5**: migrated the generic engine remainder left behind by Batch 1 — §11 `AbstractXiOverflowPackage` → `RealZeros/Engine.lean` (renamed) and §16.4/§16.4-A analytic-factorization discharge → `RealZeros/EntireFunctions.lean` | `RealZeros/{Engine,EntireFunctions}`, `Deprecated/{LegacyNames,StrippingMonolith}` | Both are generic (no Xi); they are prerequisites for the entire-Xi capstone, so they belong in `RealZeros`, not Xi/Reduction. 220 lines stripped. `AbstractXiOverflowPackage` (banned "overflow", misleading "Xi") → `AntiHerglotzReflectionData`, old name `abbrev`-aliased. §16.4 names already clean → preserved. Modules `lake build`-clean (zero warnings). |
| 2026-05-29 | **Batch 2 (textbook Xi)**: migrated the textbook completed-ξ layer — definitions, sign conditions, pullback chain rule, completed-ξ regularity + Schwarz reflection, the full energy-monotonicity route, and the pullback RH capstones | `Xi/{Definitions,Pullback,FunctionalEquation,SignTargets,Energy}`, `Deprecated/{LegacyNames,StrippingMonolith}` | 752 lines stripped as one contiguous block [439,1190]. `…Target` sign-condition names → mathematician-style `…Sign` (e.g. `XiPullbackAntiHerglotzTarget` → `XiPullback.AntiHerglotzSign`); 5 old names aliased in `LegacyNames`. Energy double-kernel scaffold namespaced under `XiDoubleKernel`. Verbatim-extracted proofs cleaned of `simp at h` (flexible linter): `convert … using 2`/`simpa`/`scomp`. All 5 modules `lake build`-clean (zero warnings). Entire-Xi (`entireRiemannXi`, `EntireXiPullback`, Mellin/Hurwitz Schwarz discharge) is Batch 2b. |
| 2026-05-29 | **Batch 2b-i (entire-ξ core)**: migrated the Mathlib-grounded entire ξ — `entireRiemannXi`, `EntireXiPullback`, differentiability/analyticity, `EntireRiemannXiRegularity`, functional equation, Schwarz reflection, chain rule, sign conditions, and the regularity/Schwarz RH capstones | `Xi/{Definitions,Pullback,FunctionalEquation,SignTargets}`, `Deprecated/{LegacyNames,StrippingMonolith}` | 288 lines stripped [47295,47582] (the non-Xi cloud aux interleaved in the §17 region is left for Batch 3). `…Target` → `…Sign` (`EntireXiPullbackAntiHerglotzTarget` → `EntireXiPullback.AntiHerglotzSign`, `EntireXiLeftHalfLogDerivSignTarget` → `EntireXi.leftHalfPlaneLogDerivSign`, `entireRiemannXi_schwarz_target` → `EntireXi.schwarzReflection`), `EntireXiPullback_overflowPackage` → `EntireXiPullback.antiHerglotzReflectionData`; 7 old names aliased in `LegacyNames` (incl. a `noncomputable alias`). Pullback now imports FunctionalEquation (entire chain rule needs `entireRiemannXi_differentiableAt`). All modules `lake build`-clean. |
| 2026-05-29 | **Batch 3a (CauchyKernel core)**: migrated the paired-Cauchy kernel + cloud–tail decomposition (former §12 cloud-tail / CXXXV-B/C) | `CauchyKernel/Basic.lean`, `Deprecated/StrippingMonolith.lean` | 316 lines stripped as one contiguous block [466,781]. `pairedCauchyKernel` and friends, `CloudTailDecomposition`, `XiRealCloudTailPackage`, `finitePositivePairedTail` (+anti-Herglotz), `PositivePairedCauchyTail`, `XiPositiveCloudTailPackage`. The two `…implies_XiPullbackAntiHerglotzTarget` bridge methods → clean `…implies_xiAntiHerglotzSign` (internal-only, no aliases needed). `Basic.lean` imports `Xi.{Definitions,SignTargets}` per the DAG. `lake build`-clean (zero warnings). Remaining CauchyKernel material (`FiniteCloud`, `SmoothTail`, `LowerBounds`) is scattered deeper in the monolith — Batch 3b. |
| 2026-05-29 | **Batch 3b (imaginary kernel)**: migrated the imaginary paired-Cauchy kernel + its derivative bounds (former CXLIV..CXLVII-B) | `CauchyKernel/Basic.lean`, `Deprecated/StrippingMonolith.lean` | 341 lines stripped [1426,1766]. `pairedCauchyImKernel`, `pairedCauchyKernel_im_eq_imKernel`, `pairedCauchyImKernel_nonpos`, `pairedCauchyImKernelDeriv`, `ImaginaryStieltjesTailIBPBound`, `deriv_pairedCauchyImKernel`, `abs_pairedCauchyImKernelDeriv_le_{triangle,sep,split}`. `…_le_adaptive_18` left in monolith (needs un-migrated `closedFormSErrorBound`). Imports added: `Deriv.{Mul,Pow,Inv}`, `Tactic.FieldSimp`. `Basic.lean` `lake env lean`-clean (zero warnings); monolith checkpoint exit 0. |
| 2026-05-29 | **Batch 4a (ZeroCounting smooth main term)**: migrated the zero-counting density model + Riemann–von Mangoldt smooth main term (former CXXXVI-B..CXXXVII) | `ZeroCounting/SmoothMainTerm.lean` (new), `Deprecated/StrippingMonolith.lean` | 140 lines stripped [560,706]. `ZeroCountingDensityTailModel`, `zeroDensityRho`, `smoothZeroCountingN0`, `zeroDensityRho_nonneg_of_ge_two_pi`, `deriv_smoothZeroCountingN0`, `SmoothDensityPairedTail`. Names already policy-clean → relocated verbatim, **no aliases**. Imports `ComplexAnalysis.AntiHerglotz` + `Trigonometric.Basic`/`Log.Deriv` for `Real.pi`/`Real.log` derivative. `lake env lean`-clean (zero warnings); monolith now 96,067 lines. | 2026-05-29 | **Batch 2b-ii (Schwarz discharge)**: migrated the unconditional ξ Schwarz reflection — Mellin keystone `mellin_star_ofReal`, abstract FE-pair lift, the Hurwitz even FE-pair real-lifting chain, `EntireXi.schwarzReflection_holds`, and the unconditional entire-ξ RH capstone | `Xi/{FunctionalEquation,SignTargets}`, `Deprecated/{LegacyNames,StrippingMonolith}` | Two ranges stripped (252 lines) around the interleaved non-Xi cloud aux, which stays for Batch 3. Schwarz discharge (Mellin/Hurwitz) → `FunctionalEquation` (imports `Mathlib.Analysis.MellinTransform`, `Mathlib.NumberTheory.LSeries.HurwitzZetaEven`); `EntireXiPullback_nontrivial_holds` + capstones → `SignTargets`. Renames: `entireRiemannXi_schwarz_target_holds` → `EntireXi.schwarzReflection_holds`, `EntireXiPullback_zeros_real_of_signTarget` → `EntireXiPullback.zeros_real_of_sign`, `…_of_hurwitz_target_and_signTarget` → `…zeros_real_of_hurwitzReality_and_sign`; 3 old names aliased. The **entire-ξ RH chain is now complete in `Xi/`**: `EntireXiPullback.zeros_real_of_sign` (every zero real, modulo only the s-plane sign condition). All Xi modules `lake build`-clean (zero warnings). |
| 2026-05-29 | **GammaCancellation batch**: migrated the full Γ-cancellation spine — the bridge between the textbook Γ-based `completedXiFunction` and Mathlib's entire `entireRiemannXi` — into clean standalone modules (strategy B; **monolith NOT stripped**) | `GammaCancellation/{PoleSet,CompletedZeta,TextbookXi,EntireXiBridge}` (4 new modules) | ~55 decls, names preserved verbatim (all already policy-clean — no banned tokens; the banned `XiPullbackAntiHerglotzTarget_of_*`/`PathB` capstone permutations that consume these were deliberately left behind, not migrated). `PoleSet`: `gammaPoleSet`, `isClosed_gammaPoleSet`, `GammaPoleAvoidingNeighborhoodSource`. `CompletedZeta`: `completedRiemannZetaRawOffPoleFormula`, `…ZeroCorrectionFormula`, `xi_completedZeta_correction_algebra`. `TextbookXi`: `rawCompletedXiFormula`, `completedXiVanishesOnGammaPolePullback`, `completedXiRawEntireXiOffPolePointwiseFormula`, `rawCompletedXiCorrectness`. `EntireXiBridge`: the source ladder + headline **`entireXiToCompletedXiLogDerivBridge`** (unconditional: raw ξ is differentiable and shares its log-derivative response with entire ξ at every AFZ point). DAG: PoleSet → CompletedZeta → TextbookXi → EntireXiBridge, all on Xi/ComplexAnalysis + narrow Mathlib. All 4 `lake build`-clean (zero warnings), `no-bad-placeholders` OK. **NOT stripped from `StrippingMonolith`**: the monolith was being concurrently rewritten by a slop-removal script (and per `monolith-deletion-pitfalls`, these decls are load-bearing at 100s of sites — the bridge alone ~154); under strategy B the monolith is dropped wholesale once the spine is fully extracted, so no strip/aliases needed. |
| 2026-05-29 | **GammaCancellation strip (follow-up)**: stripped all 76 Γ decls from the monolith by name + added the 4 module imports | `Deprecated/StrippingMonolith.lean` | Refs resolve verbatim (no aliases). 96,069→95,072 lines. Hit + fixed a strip bug — naive comment-scan mis-cut 6 capstones' multi-line `/-- … -/` doc comments (orphaned `-/` tails + unterminated `/--` heads → parse errors, not identifier errors); fixed by deleting orphan fragments + verifying comment-nesting depth 0. Checkpoint exit-0 clean. Backlund dangle (separate, user's script) independently fixed. See `monolith-deletion-pitfalls`. |
| 2026-05-29 | **XiDecomposition.Model batch**: the model + error-margin decomposition (margin theorem + adaptive-window covering family) | `XiDecomposition/Model.lean`, `Deprecated/{LegacyNames,StrippingMonolith}` | 19 decls in two contiguous single-block strips (67 + 232 lines): error-margin engine (`AntiHerglotzWithErrorMargin`, `antiHerglotz_of_model_plus_error_margin`, `XiCloudDensityErrorPackage`) + covering family (`LocalXiCloudDensityErrorPackage`, `gammaCutoffRegion`, `XiCloudDensityCoveringFamily`, `AdaptiveWindowData`, `adaptiveWindow_covers_UHP`, `AdaptiveXiMarginFamily`, `canonicalGammaCutoffRegion`, `XiAdaptiveErrorMarginHypothesis`, + projections). 3 method renames `…implies_XiPullbackAntiHerglotzTarget` → `…implies_xiAntiHerglotzSign` (returns `XiPullback.AntiHerglotzSign`); 3 aliases in `LegacyNames` (one — `AdaptiveXiMarginFamily` — needed none, 0 external refs). Imports `Mathlib.Order.Filter.AtTopBot.Basic` (note: `AtTopBot` is split in v4.31 — use `.Basic`). Single-block anchor strips → no doc-comment mis-cut. Monolith 95,072→94,776, checkpoint exit-0 clean. Blocked remainder (`XiKnownZerosDensityModel`→`FiniteCloudPlusDensityLimitModel`, Stieltjes-fluctuation family) stays for later. |

## 2026-05-29 — Batch 1: ComplexAnalysis + RealZeros sign-law engine

Clean-room migration of the abstract overflow-residue engine. **No renames** —
every declaration name is preserved verbatim during movement (per the
"improve module names now, improve theorem names later via aliases" policy).
Stripping mechanic: declarations removed from `Deprecated/StrippingMonolith.lean`,
which now `import`s the seven new modules at its top and carries a `MIGRATED`
marker block in place of the old §§1–10-bis region (former lines 326–1695).

### Declaration → file map

| Declaration | New file | New public name | Notes |
|---|---|---|---|
| `AntiHerglotzUHP` | `ComplexAnalysis/AntiHerglotz.lean` | same | generic sign law |
| `PositiveUpperImaginaryEscape` | `ComplexAnalysis/AntiHerglotz.lean` | same | |
| `antiHerglotz_iff_no_positiveUpperEscape` | `ComplexAnalysis/AntiHerglotz.lean` | same | |
| `positive_escape_kills_antiHerglotz` | `ComplexAnalysis/AntiHerglotz.lean` | same | |
| `complex_real_root_residue_imag_nonpos` | `ComplexAnalysis/AntiHerglotz.lean` | same | residue atom |
| `real_residue_cloud_antiHerglotz_list` | `ComplexAnalysis/AntiHerglotz.lean` | same | |
| `real_weighted_residue_cloud_antiHerglotz_list` | `ComplexAnalysis/AntiHerglotz.lean` | same | |
| `complex_star_im` | `ComplexAnalysis/RealSymmetry.lean` | same | split from §6 |
| `logDerivativeResponse` | `ComplexAnalysis/LogDerivative.lean` | same | used everywhere |
| `logDerivativeResponse_eq_zero_at_zero` | `ComplexAnalysis/LogDerivative.lean` | same | |
| `antiHerglotz_at_zero_is_vacuous` | `ComplexAnalysis/LogDerivative.lean` | same | |
| `engine_probe_is_not_the_zero` | `ComplexAnalysis/LogDerivative.lean` | **`lowerProbe_ne_pole`** | dup of `probe_ne_pole`, by design; old name aliased |
| `antiHerglotz_iff_antiHerglotz_away_from_zeros` | `ComplexAnalysis/LogDerivative.lean` | same | |
| `escape_exceeds_bounded_background` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `residual_escape_positive` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `complex_probe_subtraction` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `upper_pole_probe_imag` | `ComplexAnalysis/PoleProbe.lean` | **`im_principalPart_at_lowerProbe`** | old name aliased |
| `upper_pole_probe_imag_positive` | `ComplexAnalysis/PoleProbe.lean` | **`im_principalPart_at_lowerProbe_pos`** | old name aliased |
| `upper_pole_escape_with_background_complex` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `polynomial_upper_root_forces_escape_complex` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `LocalLogDerivPoleDecomposition` | `ComplexAnalysis/PoleProbe.lean` | same | core pole-probe abstraction |
| `localLogDerivPoleDecomposition_forces_escape` | `ComplexAnalysis/PoleProbe.lean` | **`positiveEscape_of_localLogDerivPole`** | the analytic engine; old name aliased |
| `complex_local_pole_decomposition_simple_root` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `complex_local_pole_decomposition_double_root` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `complex_local_pole_decomposition_triple_root` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `complex_local_pole_decomposition_general` | `ComplexAnalysis/PoleProbe.lean` | same | |
| `continuousAt_implies_probe_bounded` | `ComplexAnalysis/PoleProbe.lean` | same | pulled from §8 (generic) |
| `probe_ne_pole` | `ComplexAnalysis/PoleProbe.lean` | same | pulled from §9 (generic) |
| `continuousAt_implies_probe_nonzero` | `ComplexAnalysis/PoleProbe.lean` | same | pulled from §9 (generic) |
| `LogDerivPoleWitnessLaw` | `RealZeros/Engine.lean` | same | |
| `antiHerglotz_forbids_upper_zeros` | `RealZeros/Engine.lean` | same | |
| `antiHerglotz_plus_symmetry_forces_real_zeros_complex` | `RealZeros/Engine.lean` | **`realZeros_of_antiHerglotz_logDerivative`** | core theorem; old name aliased |
| `polynomialLogDerivResponse` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_local_pole_forces_escape` | `RealZeros/Polynomial.lean` | same | |
| `PolynomialPoleWitnessHypothesis` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_logDeriv_poleWitness` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_logDeriv_background_continuousAt` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_logDeriv_background_bounded_on_probe` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_factor_at_root_with_nonzero_remainder` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_logDeriv_local_decomposition_of_factor` | `RealZeros/Polynomial.lean` | same | |
| `localLogDerivPoleDecomposition_of_polynomial_factor` | `RealZeros/Polynomial.lean` | same | |
| `polynomialPoleWitnessHypothesis_of_nonzero_polynomial` | `RealZeros/Polynomial.lean` | same | unconditional discharge |
| `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'` | `RealZeros/Polynomial.lean` | same | hypothesis-free finite RH |
| `PolynomialRealLinearFactorization` | `RealZeros/Polynomial.lean` | same | |
| `polynomialLogDeriv_of_linearProd_eq_cloud` | `RealZeros/Polynomial.lean` | same | |
| `polynomialLogDeriv_eq_real_residue_cloud_of_factorization` | `RealZeros/Polynomial.lean` | same | |
| `polynomial_antiHerglotz_of_realLinearFactorization` | `RealZeros/Polynomial.lean` | same | converse direction |
| `polynomial_realLinearFactorized_antiHerglotz_iff` | `RealZeros/Polynomial.lean` | same | |
| (`prodLinearReal_eval`, `prodLinearReal_eval_ne_zero`, `polynomialLogDeriv_C_mul`, `prodLinearReal_eval_zero_of_mem`) | `RealZeros/Polynomial.lean` | same | `private` algebra helpers; not referenced past §9-bis |
| `eventually_nhds_implies_probe_eventually` | `RealZeros/EntireFunctions.lean` | same | |
| `eventually_nhds_implies_probe_eventually_nhds` | `RealZeros/EntireFunctions.lean` | same | |
| `EntireLocalPoleDecompositionHypothesis` | `RealZeros/EntireFunctions.lean` | same | |
| `entireLocalPoleDecomposition_gives_poleWitness` | `RealZeros/EntireFunctions.lean` | same | |
| `entire_function_roots_real_of_logDeriv_antiHerglotz_and_conjSymm` | `RealZeros/EntireFunctions.lean` | same | entire template |
| `LocalAnalyticZeroFactorization` | `RealZeros/EntireFunctions.lean` | same | |
| `logDeriv_of_eventual_factorization` | `RealZeros/EntireFunctions.lean` | same | |
| `localAnalyticZeroFactorization_gives_LocalLogDerivPoleDecomposition` | `RealZeros/EntireFunctions.lean` | same | |
| `EntireZeroFactorizationHypothesis` | `RealZeros/EntireFunctions.lean` | same | |
| `entireZeroFactorization_gives_EntireLocalPoleDecompositionHypothesis` | `RealZeros/EntireFunctions.lean` | same | |
| `entire_function_roots_real_of_analytic_factor_antiHerglotz_and_conjSymm` | `RealZeros/EntireFunctions.lean` | same | analytic-input template |

### Translation notes (monolith v4.21 → repo v4.31 Mathlib)

Two proof idioms were re-expressed onto current Mathlib APIs; statements and
names unchanged:

- `logDeriv_of_eventual_factorization`: `simpa using (hasDerivAt_id z).sub_const ρ`
  → the direct term `(hasDerivAt_id z).sub_const ρ` (the old `simpa` now
  over-reduces into `HasFDerivAtFilter` form).
- same lemma: `simp at h; convert h using 2; push_cast; ring`
  → `simp only [Nat.add_sub_cancel, mul_one] at h; convert h using 2`
  (avoids the `linter.flexible` warning on the bare `simp at h`).

### Clean renames

Five exploratory/verbose names were given clean professional names in the new
modules (the clean name is the real declaration; the old name is an alias).
All other Batch-1 names were already mathematical and policy-compliant, so they
were preserved verbatim.

| Old name | Clean name | Module |
|---|---|---|
| `antiHerglotz_plus_symmetry_forces_real_zeros_complex` | `realZeros_of_antiHerglotz_logDerivative` | `RealZeros/Engine.lean` |
| `localLogDerivPoleDecomposition_forces_escape` | `positiveEscape_of_localLogDerivPole` | `ComplexAnalysis/PoleProbe.lean` |
| `upper_pole_probe_imag` | `im_principalPart_at_lowerProbe` | `ComplexAnalysis/PoleProbe.lean` |
| `upper_pole_probe_imag_positive` | `im_principalPart_at_lowerProbe_pos` | `ComplexAnalysis/PoleProbe.lean` |
| `engine_probe_is_not_the_zero` | `lowerProbe_ne_pole` | `ComplexAnalysis/LogDerivative.lean` |

### Compatibility aliases

The five old names above are kept as `alias`es in
`Deprecated/LegacyNames.lean` (each marked `DEPRECATED: use <clean name>`).
`StrippingMonolith.lean` now `import`s `LegacyNames` and is the **only**
consumer — its not-yet-migrated §11+ regions still reference the old names.
The new structured modules contain no aliases (100% clean). As later batches
migrate the remaining regions, these aliases can be deleted.

### Checks

```
lake env lean RiemannHypothesis/ComplexAnalysis/AntiHerglotz.lean    # clean
lake env lean RiemannHypothesis/ComplexAnalysis/RealSymmetry.lean    # clean
lake env lean RiemannHypothesis/ComplexAnalysis/LogDerivative.lean   # clean
lake env lean RiemannHypothesis/ComplexAnalysis/PoleProbe.lean       # clean
lake env lean RiemannHypothesis/RealZeros/Engine.lean                # clean
lake env lean RiemannHypothesis/RealZeros/Polynomial.lean            # clean
lake env lean RiemannHypothesis/RealZeros/EntireFunctions.lean       # clean
lake build (all 7 modules)                                           # zero warnings
./scripts/no-bad-placeholders.sh                                     # OK
```

`Deprecated/StrippingMonolith.lean` checkpoint compile: **run, exit 0, zero
output** — the stripped monolith (now importing the seven new modules, §§1–10-bis
replaced by a `MIGRATED` marker) compiles cleanly. Batch 1 strip confirmed sound.
