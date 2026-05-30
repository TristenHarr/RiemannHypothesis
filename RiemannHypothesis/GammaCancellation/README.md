# `GammaCancellation`

*The Γ-cancellation bridge: the textbook Γ-based ξ and Mathlib's entire ξ share a
log-derivative.*

Quarantines the one delicate analytic hazard the textbook `completedXiFunction`
(`½·s·(s−1)·π^(−s/2)·Γ(s/2)·ζ(s)`) carries — its `Γ(s/2)` poles colliding with trivial
ζ-zeros — by proving it agrees, off those poles, with the genuinely entire
`entireRiemannXi` (`½·s·(s−1)·completedRiemannZeta₀ s + ½`). The capstone
`entireXiToCompletedXiLogDerivBridge` shows **unconditionally** that wherever the raw ξ is
nonzero, it is differentiable and `Λ[completedXi] = Λ[entireXi]`. Fully proved: no
`sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

1. **Γ-poles are a closed discrete set.** `gammaPoleSet = {−n : n ∈ ℕ}` is closed
   (`isClosed_gammaPoleSet`), so every off-pole point has a pole-avoiding open
   neighbourhood (`gammaPoleAvoidingNeighborhoodSource`). The raw ξ carries `Γ(s/2)`, so it
   *vanishes* on the pullback `s/2 ∈ gammaPoleSet` (`completedXiVanishesOnGammaPolePullback`)
   — hence a nonzero raw ξ avoids the poles (`completedXiNonzeroExcludesGammaPole`).
2. **Off-pole the two ξ's coincide.** Mathlib's `completedRiemannZeta` equals the raw
   `π^(−s/2)Γ(s/2)ζ(s)` off Γ-poles (`completedRiemannZetaRawOffPoleFormula`); combined
   with `completedRiemannZeta = completedRiemannZeta₀ − 1/s − 1/(1−s)` and the `+½`
   correction algebra (`xi_completedZeta_correction_algebra`), raw ξ `=` entire ξ
   pointwise for `s ≠ 1` (`completedXiRawEntireXiOffPolePointwiseFormula`). Bundled as
   `rawCompletedXiCorrectness`.
3. **Pointwise ⟹ local ⟹ log-derivative bridge.** Pole-avoidance upgrades the pointwise
   identity to eventual equality on `𝓝 s` at every nonzero point; equal on a neighbourhood
   ⟹ equal value and derivative ⟹ equal `Λ`. `entireXiToCompletedXiLogDerivBridge`
   discharges the hazard, letting downstream layers reason with the entire ξ while phrasing
   zeros through the textbook ξ.

The `…Source` structures form a ladder of progressively weaker hypotheses (pointwise →
open-neighbourhood → eventually-equal → bridge); each `.of_…` lemma climbs one rung, and
unconditional inhabitants discharge the whole ladder.

## Contents

**`PoleSet.lean`** — the Γ-pole set and its topology (imports narrow Mathlib).
- `gammaPoleSet`, `completedXiGammaPolePullbackSet`, `isClosed_gammaPoleSet`, `gammaPoleAvoidingNeighborhoodSource` (+ `…Source` targets and `mem_…_iff` unfolds).

**`CompletedZeta.lean`** — the Mathlib ζ-identities driving cancellation (imports `Xi.Definitions`, `PoleSet`).
- `GammaReal_eq_exp_gamma`, `completedRiemannZetaRawOffPoleFormula` (raw Γ·ζ off-pole), `completedRiemannZetaZeroCorrectionFormula` (the `₀` correction), `entireRiemannXiFormulaSource`, `xi_completedZeta_correction_algebra` (the `+½` algebra).

**`TextbookXi.lean`** — raw ξ behaviour at and off the poles (imports `Xi.Definitions`, `PoleSet`, `CompletedZeta`).
- `completedXiFunction_eq_rawFormula`, `completedXiFunction_one_eq_zero`, `completedXiVanishesOnGammaPolePullback`, `completedXiNonzeroExcludesGammaPole`, `completedXiRawEntireXiOffPolePointwiseFormula`, `rawCompletedXiCorrectness`.

**`EntireXiBridge.lean`** — the log-derivative bridge (imports `ComplexAnalysis.LogDerivative`, `Xi.FunctionalEquation`, `TextbookXi`).
- `EntireXiToCompletedXiLogDerivBridge` + the `…Source` ladder and `.of_…` climbers; `entireXiToCompletedXiLogDerivBridge` — **the unconditional capstone**.

## Architecture & imports

```text
PoleSet ─→ CompletedZeta ─→ TextbookXi ─→ EntireXiBridge
                              (Xi ─→ CompletedZeta, TextbookXi, EntireXiBridge)
```

- **May import:** `Xi`, `HadamardProduct`; narrow Mathlib Gamma/zeta files.
- **Must not import:** `ZeroCounting.Backlund`, `ZeroCounting.Turing`, `Reduction`.

## Build

```bash
lake env lean RiemannHypothesis/GammaCancellation/<File>.lean
```

Algebraically fiddly but conceptually closed; once stable, most agents should not touch it.
