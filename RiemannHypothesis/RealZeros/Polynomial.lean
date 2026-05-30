/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Topology.Algebra.Polynomial
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.ComplexAnalysis.PoleProbe
import RiemannHypothesis.RealZeros.Engine

/-!
# Polynomial instantiation of the real-zeros engine

The polynomial sanity check: the abstract engine, discharged end-to-end for
polynomials with no remaining hypotheses. Validates the engine without any
Xi/zeta input.

## Main results

* `polynomialPoleWitnessHypothesis_of_nonzero_polynomial` — unconditional
  discharge of the pole-witness package via root multiplicity.
* `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'` — the
  hypothesis-free finite RH-equivalence for polynomials.
* `polynomial_realLinearFactorized_antiHerglotz_iff` — the iff for a polynomial
  with a real linear factorization.
-/

namespace OverflowResidueRH

open Complex

-- =====================================================================
-- §7. Polynomial instantiation  (CXXXI Layers 3–4)
-- =====================================================================

/-- **Polynomial logDeriv response (value form):** `Λ[p](z) = p'(z) / p(z)`. -/
noncomputable def polynomialLogDerivResponse (p : Polynomial ℂ) : ℂ → ℂ :=
  fun z => p.derivative.eval z / p.eval z

/-- **PROVED — applied to the abstract engine: any polynomial supplying
a `LocalLogDerivPoleDecomposition` at an upper root has a positive
escape.** -/
theorem polynomial_local_pole_forces_escape
    (p : Polynomial ℂ) (ρ : ℂ)
    (D : LocalLogDerivPoleDecomposition (polynomialLogDerivResponse p) ρ) :
    PositiveUpperImaginaryEscape (polynomialLogDerivResponse p) :=
  positiveEscape_of_localLogDerivPole D

/-- **Polynomial pole-witness hypothesis (deferred Mathlib instantiation).**
For every upper-half-plane root `ρ` of `p` we have a
`LocalLogDerivPoleDecomposition` at `ρ`. The general construction of such
a decomposition from `p ≠ 0` and `p.eval ρ = 0` requires Mathlib's
polynomial root-multiplicity + bounded-continuity machinery and lives in
§8 / §9 below. -/
structure PolynomialPoleWitnessHypothesis (p : Polynomial ℂ) : Prop where
  decomp_at_each_upper_root :
    ∀ ρ : ℂ, p.eval ρ = 0 → 0 < ρ.im →
      Nonempty (LocalLogDerivPoleDecomposition
        (polynomialLogDerivResponse p) ρ)

/-- **PROVED — polynomial log-derivative pole-witness law:** the
hypothesis package implies the abstract `LogDerivPoleWitnessLaw`. -/
theorem polynomial_logDeriv_poleWitness
    (p : Polynomial ℂ)
    (H : PolynomialPoleWitnessHypothesis p) :
    LogDerivPoleWitnessLaw
      (fun z => p.eval z)
      (polynomialLogDerivResponse p) where
  upper_zero_forces_escape := by
    intro ρ hroot hupper
    obtain ⟨D⟩ := H.decomp_at_each_upper_root ρ hroot hupper
    exact positiveEscape_of_localLogDerivPole D

/-- ⭐ **PROVED — finite RH-equivalence for polynomials.** Anti-Herglotz
of the log-derivative response + the polynomial pole-witness package +
conjugation symmetry ⇒ all roots of `p` are real. One-line composition
with the engine. -/
theorem polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm
    (p : Polynomial ℂ)
    (H : PolynomialPoleWitnessHypothesis p)
    (hanti : AntiHerglotzUHP (polynomialLogDerivResponse p))
    (hsym : ∀ z : ℂ, p.eval (star z) = star (p.eval z)) :
    ∀ ρ : ℂ, p.eval ρ = 0 → ρ.im = 0 :=
  realZeros_of_antiHerglotz_logDerivative
    (polynomial_logDeriv_poleWitness p H) hanti hsym

-- =====================================================================
-- §8. Discharging the polynomial pole-witness  (CXXXII A–D)
-- =====================================================================

/-- **CXXXII-B — polynomial logDeriv background is continuous at any
non-root.** `q'(z)/q(z)` is continuous at `ρ` whenever `q.eval ρ ≠ 0`. -/
theorem polynomial_logDeriv_background_continuousAt
    {q : Polynomial ℂ} {ρ : ℂ} (hqρ : q.eval ρ ≠ 0) :
    ContinuousAt (fun z => q.derivative.eval z / q.eval z) ρ := by
  apply ContinuousAt.div
  · exact (Polynomial.continuous q.derivative).continuousAt
  · exact (Polynomial.continuous q).continuousAt
  · exact hqρ

/-- **CXXXII-C — polynomial logDeriv background is probe-bounded.**
One-line composition of CXXXII-A and CXXXII-B. -/
theorem polynomial_logDeriv_background_bounded_on_probe
    {q : Polynomial ℂ} {ρ : ℂ}
    (hqρ : q.eval ρ ≠ 0)
    (hupper : 0 < ρ.im) :
    ∃ K : ℝ, 0 < K ∧
    ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < ρ.im ∧
      ∀ ε : ℝ, 0 < ε → ε < ε0 →
        |((q.derivative.eval (ρ - (ε : ℂ) * Complex.I)) /
           (q.eval (ρ - (ε : ℂ) * Complex.I))).im| ≤ K :=
  continuousAt_implies_probe_bounded
    (polynomial_logDeriv_background_continuousAt hqρ) hupper

/-- **CXXXII-D — polynomial factorization at a root (Mathlib reduction).**
For `p ≠ 0` with `p.eval ρ = 0`, there exist `m > 0` and `q` such that
`p = (X − C ρ)^m · q` with `q.eval ρ ≠ 0`. Set `m := rootMultiplicity ρ p`;
positivity via `rootMultiplicity_pos`; factorization via
`pow_rootMultiplicity_dvd`; nonzero remainder by contradiction using
`dvd_iff_isRoot` + `mul_dvd_mul_left` + `pow_succ` +
`le_rootMultiplicity_iff`. -/
theorem polynomial_factor_at_root_with_nonzero_remainder
    {p : Polynomial ℂ} {ρ : ℂ}
    (hp : p ≠ 0)
    (hroot : p.eval ρ = 0) :
    ∃ m : ℕ, 0 < m ∧
    ∃ q : Polynomial ℂ,
      p = (Polynomial.X - Polynomial.C ρ)^m * q ∧
      q.eval ρ ≠ 0 := by
  set m := p.rootMultiplicity ρ with hm_def
  have hm_pos : 0 < m := by
    rw [hm_def]
    exact (Polynomial.rootMultiplicity_pos hp).mpr hroot
  obtain ⟨q, hq_eq⟩ : (Polynomial.X - Polynomial.C ρ)^m ∣ p :=
    Polynomial.pow_rootMultiplicity_dvd p ρ
  refine ⟨m, hm_pos, q, hq_eq, ?_⟩
  -- if q.eval ρ = 0, then (X - C ρ) ∣ q, so (X - C ρ)^(m+1) ∣ p,
  -- contradicting maximality of m
  intro hq_eval
  have h_dvd_q : (Polynomial.X - Polynomial.C ρ) ∣ q :=
    Polynomial.dvd_iff_isRoot.mpr hq_eval
  have h_succ_dvd : (Polynomial.X - Polynomial.C ρ)^(m+1) ∣ p := by
    rw [hq_eq, pow_succ]
    exact mul_dvd_mul_left _ h_dvd_q
  have h_le := (Polynomial.le_rootMultiplicity_iff hp).mpr h_succ_dvd
  rw [← hm_def] at h_le
  omega

-- =====================================================================
-- §9. Value→polynomial bridge & unconditional polynomial RH  (CXXXIII)
-- =====================================================================

/-- **PROVED — THE CXXXIII BRIDGE.** Polynomial value-form pole
decomposition lifted to the log-derivative response: if
`p = (X − C ρ)^(k+1) · q` with `z ≠ ρ` and `q(z) ≠ 0`, then
`p'(z)/p(z) = (k+1)/(z−ρ) + q'(z)/q(z)`. Reduces to §5's value-form
`complex_local_pole_decomposition_general` after evaluating `eval` of
the factorization and its derivative. -/
theorem polynomial_logDeriv_local_decomposition_of_factor
    {p q : Polynomial ℂ} {ρ z : ℂ} {k : ℕ}
    (hfac : p = (Polynomial.X - Polynomial.C ρ) ^ (k + 1) * q)
    (hzρ : z ≠ ρ)
    (hqz : q.eval z ≠ 0) :
    polynomialLogDerivResponse p z =
      (((k + 1 : ℕ) : ℂ) / (z - ρ))
        + q.derivative.eval z / q.eval z := by
  unfold polynomialLogDerivResponse
  -- p.eval z = (z − ρ)^(k+1) * q.eval z
  have hp_eval : p.eval z = (z - ρ)^(k+1) * q.eval z := by
    rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  -- p'.eval z = (k+1) * (z − ρ)^k * q.eval z + (z − ρ)^(k+1) * q'.eval z
  have hp_deriv_eval : p.derivative.eval z
                    = ((k + 1 : ℕ) : ℂ) * (z - ρ)^k * q.eval z
                      + (z - ρ)^(k+1) * q.derivative.eval z := by
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_pow_succ]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C]
  rw [hp_eval, hp_deriv_eval]
  exact complex_local_pole_decomposition_general z ρ (q.eval z)
          (q.derivative.eval z) k hzρ hqz

/-- **PROVED — building `LocalLogDerivPoleDecomposition` from polynomial
factorization data.** Combines:

  • probe ≠ pole (`probe_ne_pole`),
  • polynomial background continuous (§8) & nonzero on probe (this section),
  • the value→polynomial bridge above. -/
noncomputable def localLogDerivPoleDecomposition_of_polynomial_factor
    {p q : Polynomial ℂ} {ρ : ℂ} {k : ℕ}
    (hupper : 0 < ρ.im)
    (hfac : p = (Polynomial.X - Polynomial.C ρ) ^ (k + 1) * q)
    (hqρ : q.eval ρ ≠ 0) :
    LocalLogDerivPoleDecomposition (polynomialLogDerivResponse p) ρ :=
  -- Background continuity:
  let hcontB := polynomial_logDeriv_background_continuousAt hqρ
  let hcontQ : ContinuousAt (fun z => q.eval z) ρ :=
    (Polynomial.continuous q).continuousAt
  -- From continuity helpers, get bounded background and nonzero q on probe:
  let hboundedB : ∃ K : ℝ, 0 < K ∧
      ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < ρ.im ∧
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          |((q.derivative.eval (ρ - (ε : ℂ) * Complex.I)) /
             (q.eval (ρ - (ε : ℂ) * Complex.I))).im| ≤ K :=
    continuousAt_implies_probe_bounded hcontB hupper
  let hnzQ : ∃ ε0' : ℝ, 0 < ε0' ∧ ε0' < ρ.im ∧
      ∀ ε : ℝ, 0 < ε → ε < ε0' →
        q.eval (ρ - (ε : ℂ) * Complex.I) ≠ 0 :=
    continuousAt_implies_probe_nonzero hcontQ hqρ hupper
  -- Extract and combine
  let K := hboundedB.choose
  let hK := hboundedB.choose_spec
  let ε0B := hK.2.choose
  let hε0B := hK.2.choose_spec
  let ε0Q := hnzQ.choose
  let hε0Q := hnzQ.choose_spec
  let ε0 := min ε0B ε0Q
  { m := k + 1
    hm_pos := Nat.succ_pos k
    background := fun z => q.derivative.eval z / q.eval z
    ε0 := ε0
    hε0 := lt_min hε0B.1 hε0Q.1
    hε0_lt := lt_of_le_of_lt (min_le_left _ _) hε0B.2.1
    K := K
    hK_pos := hK.1
    decomp_at_probe := fun ε hε_pos hε_lt => by
      have hε_lt_B : ε < ε0B :=
        lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_lt_Q : ε < ε0Q :=
        lt_of_lt_of_le hε_lt (min_le_right _ _)
      have hzρ : ρ - (ε : ℂ) * Complex.I ≠ ρ := probe_ne_pole ρ ε hε_pos
      have hqz : q.eval (ρ - (ε : ℂ) * Complex.I) ≠ 0 :=
        hε0Q.2.2 ε hε_pos hε_lt_Q
      have h := polynomial_logDeriv_local_decomposition_of_factor
        hfac hzρ hqz
      convert h using 2
    background_bounded := fun ε hε_pos hε_lt => by
      have hε_lt_B : ε < ε0B :=
        lt_of_lt_of_le hε_lt (min_le_left _ _)
      exact hε0B.2.2 ε hε_pos hε_lt_B }

/-- **PROVED — THE DISCHARGE.** For any nonzero polynomial `p`, the
hypothesis package `PolynomialPoleWitnessHypothesis p` follows from
§8's root-multiplicity factorization combined with this section's
local pole decomposition. The abstract engine is no longer load-bearing
on this hypothesis. -/
theorem polynomialPoleWitnessHypothesis_of_nonzero_polynomial
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    PolynomialPoleWitnessHypothesis p := by
  constructor
  intro ρ hroot hupper
  obtain ⟨m, hm, q, hfac, hqρ⟩ :=
    polynomial_factor_at_root_with_nonzero_remainder hp hroot
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
    ⟨m - 1, by omega⟩
  exact ⟨localLogDerivPoleDecomposition_of_polynomial_factor
    hupper hfac hqρ⟩

/-- ⭐ **PROVED — FINITE RH-EQUIVALENCE FOR POLYNOMIALS (no hypothesis).**
For any nonzero polynomial `p`, anti-Herglotz log-derivative response
plus conjugation symmetry ⟹ all roots real. The hypothesis-free form of
§7's `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm`. -/
theorem polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'
    (p : Polynomial ℂ) (hp : p ≠ 0)
    (hanti : AntiHerglotzUHP (polynomialLogDerivResponse p))
    (hsym : ∀ z : ℂ, p.eval (star z) = star (p.eval z)) :
    ∀ ρ : ℂ, p.eval ρ = 0 → ρ.im = 0 :=
  polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm
    p (polynomialPoleWitnessHypothesis_of_nonzero_polynomial p hp)
    hanti hsym

-- =====================================================================
-- §9-bis. Polynomial converse from a real linear factorization
-- =====================================================================

/-- **Real linear factorization data for a polynomial.** Witnesses that
`p` factors over ℂ as `C c · ∏_i (X − C r_i)` with `c ≠ 0` and real
roots `r_i` (counted with multiplicity by repetition in the list). -/
structure PolynomialRealLinearFactorization (p : Polynomial ℂ) where
  c : ℂ
  hc : c ≠ 0
  roots : List ℝ
  factorization :
    p =
      Polynomial.C c *
        (roots.map fun r : ℝ =>
          Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod

/-- **PROVED — evaluation of a real linear product.** -/
private theorem prodLinearReal_eval
    (roots : List ℝ) (z : ℂ) :
    (roots.map fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod.eval z
      = (roots.map fun r : ℝ => z - (r : ℂ)).prod := by
  induction roots with
  | nil => simp
  | cons r rs ih =>
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, ih]

/-- **PROVED — real linear product is nonzero at a point distinct from
all roots.** -/
private theorem prodLinearReal_eval_ne_zero
    (roots : List ℝ) {z : ℂ} (hz : ∀ r ∈ roots, z ≠ (r : ℂ)) :
    (roots.map fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod.eval z
      ≠ 0 := by
  rw [prodLinearReal_eval]
  induction roots with
  | nil => simp
  | cons r rs ih =>
    have h_head : z ≠ (r : ℂ) := hz r (List.mem_cons_self ..)
    have h_tail : ∀ s ∈ rs, z ≠ (s : ℂ) :=
      fun s hs => hz s (List.mem_cons_of_mem _ hs)
    have h_rest := ih h_tail
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr h_head) h_rest

/-- **PROVED — log-derivative of a real linear product equals the cloud
sum.** Induction on the list of roots, using the product rule
  `(p · q)' = p' · q + p · q'`
to split each factor.

At each step we have `((X − C r) · q)' / ((X − C r) · q) = 1/(z − r) +
q'/q` (this is `complex_local_pole_decomposition_simple_root` instantiated
on values). Iterating gives the residue cloud. -/
theorem polynomialLogDeriv_of_linearProd_eq_cloud
    (roots : List ℝ) (z : ℂ)
    (hz : ∀ r ∈ roots, z ≠ (r : ℂ)) :
    polynomialLogDerivResponse
        (roots.map fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod z
      = (roots.map fun r : ℝ => (1 : ℂ) / (z - (r : ℂ))).sum := by
  induction roots with
  | nil =>
    -- empty product = 1; derivative = 0; cloud = 0
    simp [polynomialLogDerivResponse]
  | cons r rs ih =>
    have h_head : z ≠ (r : ℂ) := hz r (List.mem_cons_self ..)
    have h_tail : ∀ s ∈ rs, z ≠ (s : ℂ) :=
      fun s hs => hz s (List.mem_cons_of_mem _ hs)
    have h_rest := ih h_tail
    -- Names for the factors.
    set q : Polynomial ℂ :=
      (rs.map fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod
      with hq_def
    have hq_eval : q.eval z ≠ 0 :=
      prodLinearReal_eval_ne_zero rs h_tail
    -- p = (X - C r) * q.  Compute p.eval and p'.eval.
    have h_p_eval :
        ((List.map (fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ))
              (r :: rs)).prod).eval z
          = (z - (r : ℂ)) * q.eval z := by
      simp [hq_def, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
    have h_p_deriv_eval :
        (((List.map (fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ))
              (r :: rs)).prod).derivative).eval z
          = q.eval z + (z - (r : ℂ)) * q.derivative.eval z := by
      simp [hq_def, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C,
            Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
    have hr_ne : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr h_head
    -- Compute the cloud equality directly.
    change polynomialLogDerivResponse
            (List.map (fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ))
              (r :: rs)).prod z
          = (List.map (fun r : ℝ => (1 : ℂ) / (z - (r : ℂ))) (r :: rs)).sum
    unfold polynomialLogDerivResponse
    rw [h_p_eval, h_p_deriv_eval]
    have h_alg :
        (q.eval z + (z - (r : ℂ)) * q.derivative.eval z) /
          ((z - (r : ℂ)) * q.eval z)
          = 1 / (z - (r : ℂ)) + q.derivative.eval z / q.eval z := by
      field_simp
    rw [h_alg, List.map_cons, List.sum_cons]
    -- Cancel matching first term, leaving `q'/q = (rs.map …).sum`, which
    -- is `h_rest` (defeq through `polynomialLogDerivResponse`).
    have h_rest' : q.derivative.eval z / q.eval z
                  = (List.map (fun r : ℝ => (1 : ℂ) / (z - (r : ℂ))) rs).sum :=
      h_rest
    rw [h_rest']

/-- **PROVED — log-derivative is invariant under nonzero constant
multiplication.** `Λ[C c · q](z) = Λ[q](z)` when `q.eval z ≠ 0` and
`c ≠ 0`. -/
private theorem polynomialLogDeriv_C_mul
    (c : ℂ) (hc : c ≠ 0) (q : Polynomial ℂ) (z : ℂ) (hq : q.eval z ≠ 0) :
    polynomialLogDerivResponse (Polynomial.C c * q) z
      = polynomialLogDerivResponse q z := by
  unfold polynomialLogDerivResponse
  have h_eval : (Polynomial.C c * q).eval z = c * q.eval z := by
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have h_deriv :
      ((Polynomial.C c * q).derivative).eval z = c * q.derivative.eval z := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.eval_mul, Polynomial.eval_C]
  rw [h_eval, h_deriv]
  field_simp

/-- **PROVED — real linear product evaluates to zero at any root.** -/
private theorem prodLinearReal_eval_zero_of_mem
    (roots : List ℝ) {z : ℂ} {r : ℝ}
    (hr : r ∈ roots) (hz : z = (r : ℂ)) :
    (roots.map fun s : ℝ => Polynomial.X - Polynomial.C ((s : ℝ) : ℂ)).prod.eval z
      = 0 := by
  rw [prodLinearReal_eval]
  induction roots with
  | nil => exact absurd hr (List.not_mem_nil)
  | cons s rs ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hr with rfl | hr_tail
    · simp [hz]
    · rw [ih hr_tail]; ring

/-- ⭐ **PROVED — log-derivative of a real-linearly-factorized polynomial
equals the real residue cloud at any non-root.** -/
theorem polynomialLogDeriv_eq_real_residue_cloud_of_factorization
    {p : Polynomial ℂ}
    (F : PolynomialRealLinearFactorization p)
    (z : ℂ) (hz : p.eval z ≠ 0) :
    polynomialLogDerivResponse p z =
      (F.roots.map fun r : ℝ => (1 : ℂ) / (z - (r : ℂ))).sum := by
  -- Use an isolated `congrArg` for the rewrite to dodge motive issues
  -- (the goal contains `F.roots`, and naive `rw [F.factorization]` tries
  -- to rewrite `p` in `F`'s implicit type as well).
  set q : Polynomial ℂ :=
    (F.roots.map fun r : ℝ => Polynomial.X - Polynomial.C ((r : ℝ) : ℂ)).prod
    with hq_def
  -- 1. Recover `∀ r ∈ F.roots, z ≠ (r : ℂ)` from `hz`.
  have h_z_ne : ∀ r ∈ F.roots, z ≠ (r : ℂ) := by
    intro r hr hz_eq
    apply hz
    have hp_eval : p.eval z = F.c * q.eval z := by
      have h := congrArg (Polynomial.eval z) F.factorization
      rw [h, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hp_eval, prodLinearReal_eval_zero_of_mem F.roots hr hz_eq, mul_zero]
  -- 2. Express LHS via the factorization, isolated as a single congrArg.
  have h_q_eval : q.eval z ≠ 0 :=
    prodLinearReal_eval_ne_zero F.roots h_z_ne
  have hp_lhs :
      polynomialLogDerivResponse p z
        = polynomialLogDerivResponse (Polynomial.C F.c * q) z :=
    congrArg (fun r => polynomialLogDerivResponse r z) F.factorization
  rw [hp_lhs, polynomialLogDeriv_C_mul F.c F.hc q z h_q_eval]
  -- 3. Apply the linear-product cloud identity.
  exact polynomialLogDeriv_of_linearProd_eq_cloud F.roots z h_z_ne

/-- ⭐ **PROVED — real-linearly-factorized polynomial ⟹ anti-Herglotz.**
The converse of `polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'`
in the factorized form. At a non-root we reduce `Λ[p]` to the real
residue cloud and apply §2's `real_residue_cloud_antiHerglotz_list`. At
zeros, Lean's totalized `0 / 0 = 0` makes the inequality vacuous
(§6-bis `antiHerglotz_at_zero_is_vacuous`). -/
theorem polynomial_antiHerglotz_of_realLinearFactorization
    {p : Polynomial ℂ}
    (F : PolynomialRealLinearFactorization p) :
    AntiHerglotzUHP (polynomialLogDerivResponse p) := by
  intro z hz
  by_cases hpz : p.eval z = 0
  · -- vacuous at a zero: totalized response is 0, so Im is 0 ≤ 0.
    unfold polynomialLogDerivResponse
    rw [hpz, div_zero, Complex.zero_im]
  · rw [polynomialLogDeriv_eq_real_residue_cloud_of_factorization F z hpz]
    exact real_residue_cloud_antiHerglotz_list F.roots z hz

/-- ⭐ **PROVED — finite-factorized polynomial iff.** Combining the §7-§9
forward direction with the §9-bis converse: for a real-linearly-factorized
polynomial, the anti-Herglotz target *is* equivalent to "all roots are
real". The reverse direction goes directly through the factorization
data `F`, not through "all roots real" — so the `∀ ρ, real` premise is
not used to prove the implication, just to give the iff its honest shape
against the forward theorem. -/
theorem polynomial_realLinearFactorized_antiHerglotz_iff
    {p : Polynomial ℂ}
    (F : PolynomialRealLinearFactorization p)
    (hp : p ≠ 0)
    (hsym : ∀ z : ℂ, p.eval (star z) = star (p.eval z)) :
    AntiHerglotzUHP (polynomialLogDerivResponse p)
      ↔ ∀ ρ : ℂ, p.eval ρ = 0 → ρ.im = 0 := by
  constructor
  · intro hanti
    exact polynomial_roots_real_of_logDeriv_antiHerglotz_and_conjSymm'
      p hp hanti hsym
  · intro _
    exact polynomial_antiHerglotz_of_realLinearFactorization F

end OverflowResidueRH
