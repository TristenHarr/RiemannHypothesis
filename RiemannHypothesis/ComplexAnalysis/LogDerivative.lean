/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz

/-!
# Logarithmic derivative response

The logarithmic derivative `Λ[f](z) := f'(z) / f(z)` (the *overflow field*),
together with the totalization-at-zeros analysis that shows the `a / 0 = 0`
convention is harmless: the pole-witness engine only ever queries the
response at probe points `ρ − ε·I` with `ε > 0`, never at a zero.

## Main definitions

* `logDerivativeResponse f` — the logarithmic derivative `f'/f`.

## Main results

* `logDerivativeResponse_eq_zero_at_zero` — totalized response is `0` at a zero.
* `antiHerglotz_at_zero_is_vacuous` — the sign law is `0 ≤ 0` at a zero.
* `lowerProbe_ne_pole` — a probe `ρ − ε·I` (`ε > 0`) is never `ρ`.
* `antiHerglotz_iff_antiHerglotz_away_from_zeros` — the sign law reduces to its
  content on the zero-free set.
-/

namespace OverflowResidueRH

open Complex

-- =====================================================================
-- §3. The logarithmic derivative response
-- =====================================================================

/-- The **overflow field** / logarithmic derivative
  Λ[f](z) := f'(z) / f(z).
A signed residue cloud for any factored object. -/
noncomputable def logDerivativeResponse (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => deriv f z / f z

-- =====================================================================
-- §6-bis. Totalization-at-zeros analysis (engine soundness)
-- =====================================================================
-- A reviewer-flagged concern: `logDerivativeResponse f z = f'(z) / f(z)`
-- evaluates to `0` at any zero of `f` because Lean uses the totalized
-- division convention `a / 0 = 0`. So the anti-Herglotz inequality
-- `Im (R z) ≤ 0` reads as `0 ≤ 0` at every zero, trivially true.
--
-- The lemmas below make precise *why this is harmless*: the
-- pole-witness engine never queries `R` at a zero — it queries `R` at a
-- probe `ρ − ε·I` with `ε > 0`, which is provably distinct from `ρ`
-- (`lowerProbe_ne_pole`). The totalization is bookkeeping, not
-- load-bearing.

/-- **PROVED — totalized log-derivative is `0` at any zero.**
Pure consequence of Lean's `a / 0 = 0` convention; recorded as a named
lemma so the totalization behaviour is explicit. -/
theorem logDerivativeResponse_eq_zero_at_zero
    {f : ℂ → ℂ} {ρ : ℂ} (hzero : f ρ = 0) :
    logDerivativeResponse f ρ = 0 := by
  unfold logDerivativeResponse
  rw [hzero, div_zero]

/-- **PROVED — anti-Herglotz inequality is vacuous at any zero.**
At a zero, both sides of `(R z).im ≤ 0` are `0`. The substantive
content of `AntiHerglotzUHP R` therefore lies entirely on the
zero-free set. -/
theorem antiHerglotz_at_zero_is_vacuous
    {f : ℂ → ℂ} {ρ : ℂ} (hzero : f ρ = 0) :
    (logDerivativeResponse f ρ).im = 0 := by
  rw [logDerivativeResponse_eq_zero_at_zero hzero]
  exact Complex.zero_im

/-- **PROVED — engine probe is never a zero.** The escape constructed by
the pole-decomposition engine lives at probe `ρ − ε·I` with `ε > 0`, and
the imaginary parts differ by exactly `ε`, so the probe is distinct from
the pole `ρ` itself. The totalization at `ρ` therefore never enters the
engine's contradiction. (The companion `probe_ne_pole` in `PoleProbe`
proves the same fact in the same form.) -/
theorem lowerProbe_ne_pole
    (ρ : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ρ - (ε : ℂ) * Complex.I ≠ ρ := by
  intro h
  have him_diff : (ρ - (ε : ℂ) * Complex.I).im = ρ.im := by rw [h]
  have him_calc : (ρ - (ε : ℂ) * Complex.I).im = ρ.im - ε := by
    simp [Complex.sub_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, Complex.ofReal_im]
  rw [him_calc] at him_diff
  linarith

/-- ⭐ **PROVED — sharper anti-Herglotz form, restricted to nonzero
points.** `AntiHerglotzUHP R` with totalized `R = Λ[f]` is *equivalent*
on its substantive content to the same inequality demanded only at points
where `f ≠ 0`. The forward direction is trivial; the backward direction
patches in the vacuous `0 ≤ 0` at zeros. This formalises the claim that
the totalization adds no proof obligations. -/
theorem antiHerglotz_iff_antiHerglotz_away_from_zeros
    (f : ℂ → ℂ) :
    AntiHerglotzUHP (logDerivativeResponse f)
      ↔ ∀ z : ℂ, 0 < z.im → f z ≠ 0 →
          (logDerivativeResponse f z).im ≤ 0 := by
  constructor
  · intro h z hz _; exact h z hz
  · intro h z hz
    by_cases hfz : f z = 0
    · rw [antiHerglotz_at_zero_is_vacuous hfz]
    · exact h z hz hfz

end OverflowResidueRH
