# `ComplexAnalysis`

*An abstract Herglotz sign-law / pole-escape engine on the upper half-plane.*

For a generic `R : ℂ → ℂ`, this module formalises the incompatibility of two facts about
`ℍ = {Im z > 0}`:

- a real-rooted residue cloud `Σ mⱼ/(z − rⱼ)` is **anti-Herglotz** (`Im R ≤ 0` on `ℍ`);
- a nonreal pole, probed from just below, forces a point of `ℍ` with `Im R > 0`.

No arithmetic content (ζ, `Ξ`, zero-counting, explicit formula) appears or may be
imported. Fully proved: no `sorry`/`admit`/`axiom`. Namespace: `OverflowResidueRH`.

## Argument

Write `Λ[f] := f'/f`.

1. **Sign law ≡ no escape.** `AntiHerglotzUHP R` (≝ `∀ z, Im z > 0 → Im R(z) ≤ 0`) is
   the exact negation of `PositiveUpperImaginaryEscape R` (≝ `∃ z, Im z > 0 ∧ Im R(z) > 0`);
   one escape point refutes the law.
2. **Real clouds satisfy it.** `Im(1/(z−r)) = −Im z/|z−r|² ≤ 0` on `ℍ` for real `r`; the
   bound is closed under finite sums and non-negative weighting.
3. **A pole breaks it.** Near `ρ ∈ ℍ` of order `m`, `Λ[f](z) = m/(z−ρ) + B(z)`; at the
   probe `z_ε = ρ − ε·I` one has `Im(m/(z_ε−ρ)) = m/ε`, which exceeds any bound `K` on
   `Im B` once `ε < m/K`. This is the engine `positiveEscape_of_localLogDerivPole`.
4. **Totalization is inert.** `a/0 = 0` makes `Λ[f]` vanish (hence the law trivial) at
   zeros of `f`, but the engine only probes `z_ε ≠ ρ`, and the law is equivalent to its
   restriction to `{f ≠ 0}`.

## Contents

**`AntiHerglotz.lean`** — the sign law (Mathlib only).
- `AntiHerglotzUHP`, `PositiveUpperImaginaryEscape` — the two dual predicates.
- `antiHerglotz_iff_no_positiveUpperEscape`, `positive_escape_kills_antiHerglotz`.
- `complex_real_root_residue_imag_nonpos` — the atom `Im(1/(z−r)) ≤ 0`.
- `real_residue_cloud_antiHerglotz_list`, `real_weighted_residue_cloud_antiHerglotz_list`.
- `AntiHerglotzUHP.of_eventual_pointwise_tendsto_UHP` — UHP-restricted limit closure: an eventually-anti-Herglotz family converging pointwise on `ℍ` has an anti-Herglotz limit.

**`LogDerivative.lean`** — the response field `Λ[f]`, totalization soundness, and the analytic-helper library (imports `AntiHerglotz`, Mathlib arctan/log/`PSeries`/interval-integration).
- `logDerivativeResponse f` ≝ `z ↦ deriv f z / f z`.
- `logDerivativeResponse_eq_zero_at_zero`, `antiHerglotz_at_zero_is_vacuous` — degeneracy at zeros.
- `lowerProbe_ne_pole` — `ε > 0 ⟹ ρ − ε·I ≠ ρ`.
- `antiHerglotz_iff_antiHerglotz_away_from_zeros` — law ≡ its restriction to `{f ≠ 0}`.
- *Real/complex analysis atoms* feeding the Cauchy-kernel and zero-counting layers: `Real.secant_le_log` (log concavity secant bound), `im_inv_sq_complex` (`Im(1/(a+ib)²)`), `arctan_shift_deriv_algebra`, `tendsto_arctan_shift_atTop`, `hasDerivAt_arctan_minus_div_one_add_sq`, `pi_div_two_sub_arctan_eq_arctan_inv`, `complex_{sub,add}_real_ne_zero_of_im_pos`, `norm_inv_sq_le_four_div_sq_of_norm_ge_half`, `log_div_id_atTop_tendsto_zero`, `kernel_factor_den_le_aux`, `list_sum_le_sum_of_pointwise`.
- *Convergence engines:* `intervalIntegrable_ofReal`, `cauchy_one_side_intervalIntegrable`, `improperComplexIntegralConverges_of_normMajorant` (complex improper convergence from a real norm-majorant), `summable_of_nonneg_fiber_tsum_le` (finite-fiber regrouping for nonnegative series), `summable_log_natCast_mul_pred_sq_inv` (the `log n/(n−1)²` summability behind the Riemann–von Mangoldt inverse-square mass).
- *Arctan rational bounds + `log(T/2π)` endpoint estimates* for the Backlund–Turing layer: `hasDerivAt_arctan_shift_div`, `div_one_add_sq_le_arctan` (`s/(1+s²) ≤ arctan s` via FTC), `pi_div_two_sub_arctan_shift_eq_arctan_div`; the explicit numeric bounds `log_{10,12,13,14,19,32,36,48,80}_div_2pi_ge_*` (`log(N/2π) ≥ c` by `add_one_le_exp` + a `π` bound), `one_div_two_pi_ge_{seven_fortyfour,three_nineteenths}`, and the Padé pair `pade_log_5_div_pi` (`2(5−π)/(5+π) ≤ log(5/π)`), `pade_rational_lb_at_5_div_pi`.

**`PoleProbe.lean`** — the probe engine (imports `AntiHerglotz`).
- `escape_exceeds_bounded_background`, `residual_escape_positive` — `ε < m/K ⟹ m/ε > K`.
- `complex_probe_subtraction`; `im_principalPart_at_lowerProbe` (`Im(m/(−εi)) = m/ε`) and `…_pos`.
- `upper_pole_escape_with_background_complex`, `polynomial_upper_root_forces_escape_complex` — residue + bounded `B` escapes.
- `LocalLogDerivPoleDecomposition R ρ` — datum: order `m`, background `B`, radius `ε₀ < Im ρ`, bound `K`, the decomposition and `|Im B| ≤ K` on the probe segment.
- `positiveEscape_of_localLogDerivPole` — **the engine**: that datum `⟹ PositiveUpperImaginaryEscape R` (take `ε = min(ε₀, m/K)/2`).
- `complex_local_pole_decomposition_{simple,double,triple,general}` — `Λ` identities `m/(z−ρ) + q'/q`.
- `continuousAt_implies_probe_bounded`, `probe_ne_pole`, `continuousAt_implies_probe_nonzero` — target-agnostic probe mechanics.

**`RealSymmetry.lean`** — conjugation (Mathlib only; imports nothing in-module).
- `complex_star_im` — `(star z).im = −z.im`.

## Architecture & imports

```text
AntiHerglotz ─┬─→ LogDerivative
              └─→ PoleProbe        RealSymmetry  (standalone)
```

`RealSymmetry` is isolated so `RealZeros.Engine` can take the conjugation lemma without
the analytic engine.

- **May import:** Mathlib complex/real analysis (`Analysis.Complex.Basic`,
  `Analysis.Calculus.Deriv.*`, arctan / log / `Pow.Asymptotics` special functions,
  `Analysis.PSeries`, interval integration, infinite sums) and tactics; in-module
  `AntiHerglotz`. No ζ/`Ξ`/zero-counting content.
- **Must not import:** `RealZeros`, `Xi`, or anything above them in the DAG.

## Build

```bash
lake env lean RiemannHypothesis/ComplexAnalysis/<File>.lean
```

Each file elaborates fast; split rather than relax the import discipline.
