# `RealZeros`

*The sign-law engine: anti-Herglotz log-derivative + Schwarz symmetry ⇒ all zeros real.*

Turns the abstract `ComplexAnalysis` primitives into the reusable theorem **"every zero
is real"**, then discharges it end-to-end on two concrete classes: polynomials
(hypothesis-free, via `rootMultiplicity`) and entire functions (the local factorization
is now discharged from Mathlib's isolated-zeros machinery, leaving only non-degeneracy,
anti-Herglotz, and Schwarz reflection as inputs). Knows nothing about ζ or `Ξ`. Fully
proved: no `sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

For a function `f` with response `R` (in practice `R = Λ[f] = f'/f`):

1. **Pole witness ⇒ no upper zeros.** If every upper-half-plane zero of `f` forces a
   `PositiveUpperImaginaryEscape` of `R`, then anti-Herglotz `R` has no upper zeros
   (`antiHerglotz_forbids_upper_zeros`, one line via the `ComplexAnalysis` iff).
2. **Schwarz symmetry ⇒ no lower zeros.** A lower zero `ρ` reflects to an upper zero
   `star ρ` via `f(star z) = star(f z)`, again excluded. Trichotomy on `Im ρ` closes the
   engine theorem `realZeros_of_antiHerglotz_logDerivative`.
3. **Discharge the pole witness.** A local factorization `f(z) = (z−ρ)^m·g(z)`
   (`g ρ ≠ 0`) gives `Λ[f] = m/(z−ρ) + g'/g`, an instance of
   `LocalLogDerivPoleDecomposition`, whose escape is the `ComplexAnalysis` engine
   `positiveEscape_of_localLogDerivPole`. For polynomials the factorization comes from
   `rootMultiplicity`; for analytic `F` it is **proved** from Mathlib's isolated-zeros
   theorem `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`
   (`analytic_zero_admits_factorization`), so the entire-function path needs no
   factorization hypothesis — only that each upper zero is a non-degenerate analytic zero.

## Contents

**`Engine.lean`** — the abstract capstone (imports `ComplexAnalysis.{AntiHerglotz, RealSymmetry}`).
- `LogDerivPoleWitnessLaw f R` — every upper zero of `f` forces escape of `R`.
- `antiHerglotz_forbids_upper_zeros` — pole witness + anti-Herglotz ⇒ no upper zeros.
- `realZeros_of_antiHerglotz_logDerivative` — **the engine**: + Schwarz symmetry ⇒ all zeros real.
- `AntiHerglotzReflectionData` + `.zeros_real` — the three engine inputs (`poleWitness`, `antiHerglotz`, `conjugationSymmetry`) bundled into one generic record, with the all-zeros-real corollary.

**`Polynomial.lean`** — hypothesis-free instantiation (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative, PoleProbe}`, `Engine`, Mathlib polynomial APIs).
- `polynomialLogDerivResponse p` ≝ `z ↦ p'(z)/p(z)`.
- `PolynomialPoleWitnessHypothesis p`, `polynomial_logDeriv_poleWitness`, `polynomial_local_pole_forces_escape` — package → engine.
- `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm` — roots-real, hypothesis form.
- `polynomial_logDeriv_background_continuousAt`, `…_bounded_on_probe`, `polynomial_factor_at_root_with_nonzero_remainder` — §8 discharge (continuity + `rootMultiplicity` factorization).
- `polynomial_logDeriv_local_decomposition_of_factor`, `localLogDerivPoleDecomposition_of_polynomial_factor`, `polynomialPoleWitnessHypothesis_of_nonzero_polynomial` — §9 bridge: build the decomposition unconditionally for `p ≠ 0`.
- `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'` — **hypothesis-free finite RH-equivalence** for any `p ≠ 0`.
- `PolynomialRealLinearFactorization p`, `polynomialLogDeriv_of_linearProd_eq_cloud`, `polynomialLogDeriv_eq_real_residue_cloud_of_factorization`, `polynomial_antiHerglotz_of_realLinearFactorization`, `polynomial_realLinearFactorized_antiHerglotz_iff` — the converse: real linear factorization ⇒ `Λ[p]` is the real residue cloud ⇒ anti-Herglotz, giving the **iff** with "all roots real".

**`EntireFunctions.lean`** — analytic generalization (imports `ComplexAnalysis.{AntiHerglotz, LogDerivative, PoleProbe}`, `Engine`, Mathlib calculus + `Analysis.Analytic.IsolatedZeros`).
- `eventually_nhds_implies_probe_eventually`, `…_probe_eventually_nhds` — neighborhood-of-`ρ` ⇒ on/near the probe segment (for `Filter.EventuallyEq.deriv_eq`).
- `EntireLocalPoleDecompositionHypothesis F`, `entireLocalPoleDecomposition_gives_poleWitness`.
- `entire_function_roots_real_of_logDeriv_antiHerglotz_and_conjSymm` — template theorem, pole-decomposition-input form.
- `LocalAnalyticZeroFactorization F ρ` — the analytic input: `F =ᶠ (·−ρ)^m·g` near `ρ`, `g ρ ≠ 0`, `g'/g` continuous at `ρ`.
- `logDeriv_of_eventual_factorization`, `localAnalyticZeroFactorization_gives_LocalLogDerivPoleDecomposition` — lift the eventual factorization to `Λ[F]` and build the decomposition.
- `EntireZeroFactorizationHypothesis F`, `entireZeroFactorization_gives_EntireLocalPoleDecompositionHypothesis`.
- `entire_function_roots_real_of_analytic_factor_antiHerglotz_and_conjSymm` — template theorem, analytic-factorization-input form.

  *§16.4 — Mathlib isolated-zeros discharge (the factorization is now a theorem):*
- `AnalyticZeroNonDegenerate F ρ` — `F` analytic at `ρ` and not eventually zero there.
- `AnalyticZeroAdmitsFactorization` / `EntireAnalyticZerosAdmitFactorization` / `EntireZerosNonDegenerate` — the promise that non-degenerate analytic zeros factor, and its global / non-degeneracy forms.
- `analytic_zero_admits_factorization` — **PROVED via `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`**; `entireAnalyticZerosAdmitFactorization_holds` — every `F : ℂ → ℂ` satisfies the promise automatically.
- `entireZeroFactorization_of_analytic`, `entireLocalPoleDecomposition_of_analytic`, `entire_function_roots_real_of_analytic_inputs` — compose the discharge up the chain.
- `entire_function_roots_real_of_analytic_nondeg` — **strengthened capstone**: anti-Herglotz `Λ[F]` + Schwarz + non-degenerate UHP zeros ⇒ all zeros real (factorization hypothesis eliminated).

## Architecture & imports

```text
ComplexAnalysis ─→ Engine ─┬─→ Polynomial
                           └─→ EntireFunctions
```

`Polynomial` and `EntireFunctions` are parallel, independent instantiations of `Engine`.

- **May import:** `ComplexAnalysis`; narrow Mathlib analytic / polynomial / calculus /
  isolated-zero APIs.
- **Must not import:** `Xi` or anything above it in the DAG.

## Build

```bash
lake env lean RiemannHypothesis/RealZeros/<File>.lean
```

A medium regression layer; must stay independent of the RH-specific layers.
