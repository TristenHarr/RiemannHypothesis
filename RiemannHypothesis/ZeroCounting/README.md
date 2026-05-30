# `ZeroCounting`

*The Riemann–von Mangoldt smooth main term and density for the zero-counting function.*

Defines the leading-order smooth approximation to the zero count
`N(u) = #{γ : ζ-zero, 0 < Im γ ≤ u}` and its density, proving the two facts the
density-tail model downstream consumes, plus the abstract model skeletons those analytic
objects inhabit. Fully proved: no `sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

With `N₀(u) = (u/2π)·log(u/2π) − u/2π + 7/8` and density `ρ(u) = N₀'(u) = (1/2π)·log(u/2π)`:

1. **Density is nonnegative past `2π`.** `u/2π ≥ 1 ⟹ log(u/2π) ≥ 0`, so `ρ(u) ≥ 0` on
   `[2π, ∞)` (`zeroDensityRho_nonneg_of_ge_two_pi`).
2. **`N₀` integrates `ρ`.** The product/chain-rule chase gives `deriv N₀ u = ρ(u)` for
   `u > 0` (`deriv_smoothZeroCountingN0`), the cancellation
   `(u/2π)·(1/u) − 1/2π = 0` leaving exactly `ρ`.
3. **Model skeletons.** `ZeroCountingDensityTailModel` and `SmoothDensityPairedTail` name
   the analytic data (threshold, density, anti-Herglotz tail) that `CauchyKernel`'s paired
   tails fill in — `tailAnti` becomes a theorem once the density integral is wired up.

## Contents

**`SmoothMainTerm.lean`** — the smooth main term, density, and model skeletons (imports `ComplexAnalysis.AntiHerglotz`, Mathlib log/deriv).
- `zeroDensityRho`, `smoothZeroCountingN0` — density `ρ` and smooth count `N₀`.
- `zeroDensityRho_nonneg_of_ge_two_pi`, `zeroDensityRho_le_T`, `zeroDensityRho_abs_le_log_div_two_pi_of_ge_two_pi`, `zeroDensityRho_mono_on_tail` (+ `_le_of_tail`), `zeroDensityRho_continuousAt`, `zeroDensityRho_log_growth_eventually` — on `[2π, ∞)`: `ρ ≥ 0`, `ρ(T) ≤ T`, `|ρ(u)| ≤ (1/2π)·log u`, monotonicity, continuity at `X > 0`, and the eventual `|ρ| ≤ (1/2π)·log u` growth envelope.
- `deriv_smoothZeroCountingN0`, `hasDerivAt_smoothZeroCountingN0` — `N₀′ = ρ` for `u > 0`, in `deriv` and `HasDerivAt` form.
- `smoothZeroCountingN0_monotoneOn_Ici_two_pi`, `smoothZeroCountingN0_at_two_pi` (`= −1/8`), `smoothZeroCountingN0_at_10_le_half`/`_at_10_ge_neg_one_twentieth`, `smoothZeroCountingN0_at_14_le_half`/`_at_14_le_nine_twentieth`, `abs_smoothZeroCountingN0_le_half_on_first_band_param`, `smoothZeroCountingN0_14_sub_10_le_half` — monotonicity of `N₀` on `[2π, ∞)`, the sharp endpoint evaluations/bounds at `u = 2π, 10, 14`, the parameterized `|N₀| ≤ 1/2` band bound, and `N₀(14) − N₀(10) ≤ 1/2`.
- `smoothTailRationalLowerBoundAbs` — the elementary rational lower bound for `−Im` of the density tail at probe `(x, y)` with cutoff `T`.
- `ZeroCountingDensityTailModel`, `SmoothDensityPairedTail` — abstract density-tail model skeletons.

**`FiniteVerification.lean`** — finite-band certificate data for the first-zero window (imports Mathlib trig).
- `FirstZeroBandCertificate` — per-probe domination `errorBound z.im T ≤ −Im(model z)` on a band `[Tmin, Tmax] ⊆ [2π, γ₁]`.
- `FirstZeroBandCertInputs` — the four sub-slab certificates over `[2π,7]`, `[7,8]`, `[8,9]`, `[9,10]` that assemble into one.

**`Backlund.lean`** — the `c = 22/15` scalar large-`T` margin condition and the per-band constant slab certificates (imports `CauchyKernel.{FiniteCloud, SmoothTail}`, Mathlib log).
- `largeTScalarMarginConditionTwentyTwoFifteenths`, `scalarGap22_15` — the sharper sufficient margin `(17/2)·log T + 439/10 ≤ ((22/15)·T/2π)·log(T/2π)` (crossing zero near `T ≈ 135`, hence the safe `T₀ = 140`) and its gap function.
- `scalar_{10_12,12_13,13_14,14_19,80_140}_const_cert`, `scalar_32_36_piece{1,2}_num`, `scalar_{36_365,365_38,38_40,40_44,44_48}_const_cert` — the per-band constant scalar inequalities `(17/2)·log T + 439/10`-shaped bound `≤ 2·cloudK* + tailK*` that the slab certificates consume.

**`Turing.lean`** — the Turing-style fluctuation envelope (imports Mathlib log).
- `TuringStyleSBound` — bundles `S`, log coefficient `C`, constant `D`, threshold `lower`, and the bound `|S u| ≤ C·log u + D` for `u ≥ lower`; `turingStyleBoundFunction` is the envelope `B(u) = C·log u + D`.

**`ZetaZeros.lean`** — zero-height predicates for the nontrivial ζ-zeros (imports Mathlib reals).
- `zetaWeightedZeroCountUpToHeight`, `zetaWeightedZeroCountUpToHeight_eq_zero_of_le_fourteen_First182ZeroBracketTable` — the weighted zero count up to height `T` (the spine model returns `0` on the pre-first-zero band) and the proof that it vanishes for `T ≤ 14` (first zero at `≈ 14.13`).

**`Fluctuation.lean`** — migration stub (not yet ported): the `S = N − N₀` fluctuation API.

## Architecture & imports

```text
ComplexAnalysis ─→ ZeroCounting.SmoothMainTerm
```

- **May import:** `ComplexAnalysis`; `CauchyKernel` (`Basic`, `FiniteCloud`, `SmoothTail`)
  for the slab estimates; relevant Mathlib number-theory files.
- **Must not import:** `ExplicitFormula`, `XiDecomposition`, `HadamardProduct`,
  `GammaCancellation`, `Reduction`.

## Public names

Prefer `Backlund`, `Turing`, `turingBounds`; avoid `turingBundle`, `turingEnvelopes`,
`grid2`, `row114`, `CWxx` (see `docs/naming.md`).

## Build

```bash
lake env lean RiemannHypothesis/ZeroCounting/<File>.lean
```

Aggressively split; finite-verification files should be leaf modules so editing
foundations does not rebuild thousands of certificate declarations.
