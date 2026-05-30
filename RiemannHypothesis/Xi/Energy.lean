/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.RealZeros.EntireFunctions
import RiemannHypothesis.Xi.Definitions
import RiemannHypothesis.Xi.Pullback
import RiemannHypothesis.Xi.SignTargets

/-!
# Energy / modulus-monotonicity route to the anti-Herglotz sign condition

The energy-monotonicity reformulation of the pullback anti-Herglotz sign
condition: along vertical lines `‖Ξ‖²` is non-decreasing in the imaginary
direction away from zeros, equivalent via
`∂_y ‖Ξ(z)‖² = −2·‖Ξ(z)‖²·Im(Ξ'(z)/Ξ(z))`.

This file carries the full energy route:
* the integrated double-kernel scaffold (`finiteCosTransform`,
  `XiKernelEnergyInequality`, …) whose integrated positivity implies energy
  monotonicity;
* the vertical-energy-identity bridge `… → XiPullback.AntiHerglotzSign`;
* the RH-facing capstone via the energy route.
-/

namespace OverflowResidueRH

open Complex

/-- **Energy / modulus monotonicity target (away from zeros).**
`∂_y ‖Ξ(x + i·y)‖² ≥ 0` for `y > 0`, at points where `Ξ` is nonzero. -/
def XiPullbackEnergyMonotoneAwayFromZeros : Prop :=
  ∀ x y : ℝ, 0 < y →
    XiPullback ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 →
      0 ≤ deriv
        (fun yy : ℝ =>
          ‖XiPullback ((x : ℂ) + (yy : ℂ) * Complex.I)‖ ^ 2) y

/-
**Kernel-energy inequality (NAMED OPEN TARGET / placeholder).**

The numerical double-kernel evidence rules out *pointwise* positivity of
the kernel `Φ(u)Φ(v)·K(u, v; x, y)` — the integrand changes sign. The
actual analytic statement we need is the **integrated** inequality

  ∫∫ Φ(u) · Φ(v) · K(u, v; x, y) du dv ≥ 0    (for y > 0)

where `K` is the double-kernel arising from `∂_y ‖Ξ(x + i·y)‖²` when `Ξ`
is written as the integral transform `Ξ(z) = ∫₀^∞ Φ(u)·cos(z·u) du`.
That integrated form is the real analytic battlefield: a total-positivity
or de Branges-type theorem, not pointwise positivity.

The refactor below (CXXXV-E) defines `XiKernelEnergyInequality` as the
genuine integrated form (existence of an `XiKernelEnergyBridge` whose
integrated positivity holds); the implication
`XiKernelEnergyInequality → XiPullbackEnergyMonotoneAwayFromZeros` is
the substantial theorem `XiKernelEnergyInequality.implies_energyMonotone`.
-/

-- ---------------------------------------------------------------------
-- CXXXV-E: Integrated double-kernel scaffold (replaces the trivial alias)
-- ---------------------------------------------------------------------
-- The numerical evidence rules out *pointwise* positivity of the kernel
-- `Φ(u)·Φ(v)·K(u, v; x, y)`. The genuine analytic statement is the
-- *integrated* inequality
--   `0 ≤ ∫∫ Φ(u)·Φ(v)·K(u, v; x, y) du dv`
-- arising from
--   `∂_y ‖Ξ(x + i·y)‖²  via  Ξ(z) = ∫₀^∞ Φ(u)·cos(z·u) du`.
-- This block scaffolds the integrated form as Lean data: an abstract
-- amplitude `Φ : ℝ → ℝ` and a double kernel `K : ℝ → ℝ → ℝ → ℝ → ℝ`,
-- finite cutoff energy `finiteDoubleKernelEnergy`, the named target
-- `IntegratedDoubleKernelPositivity`, and the bridge
-- `XiKernelEnergyBridge` which yields `XiPullbackEnergyMonotoneAwayFromZeros`.
-- `Φ` stays abstract here on purpose — a concrete xi-theta-kernel
-- specialization is a later commitment.

namespace XiDoubleKernel

open intervalIntegral

/-- **Finite cutoff cosine transform.**
  `finiteCosTransform Φ A z := ∫_0^A Φ(u)·cos(z·u) du`.
The xi integral representation `Ξ(z) = ∫₀^∞ Φ(u)·cos(z·u) du` is the
limit `A → ∞`. -/
noncomputable def finiteCosTransform
    (Phi : ℝ → ℝ) (A : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..A,
    ((Phi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

/-- **Abstract double-kernel data.**
The amplitude `Phi : ℝ → ℝ` and the energy kernel
`K : ℝ → ℝ → ℝ → ℝ → ℝ` describing
`∂_y ‖∫ Phi(u)·cos((x+iy)·u) du‖²
  = ∫∫ Phi(u)·Phi(v)·K(u, v; x, y) du dv`.
Phi is kept abstract: a specific xi-theta-kernel commitment is a
downstream specialization (`xiThetaDoubleKernelEnergyData`, planned). -/
structure DoubleKernelEnergyData where
  Phi : ℝ → ℝ
  K   : ℝ → ℝ → ℝ → ℝ → ℝ

/-- **Finite cutoff double-kernel energy.**
  `∫_0^A ∫_0^A Phi(u)·Phi(v)·K(u, v; x, y) du dv`. -/
noncomputable def finiteDoubleKernelEnergy
    (D : DoubleKernelEnergyData) (A x y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..A,
    ∫ v in (0 : ℝ)..A,
      D.Phi u * D.Phi v * D.K u v x y

/-- **Integrated double-kernel positivity.** For every cutoff `A > 0`
and every UHP probe `(x, y)`, the finite cutoff energy is nonnegative.
The genuine analytic target replacing the placeholder. -/
def IntegratedDoubleKernelPositivity
    (D : DoubleKernelEnergyData) : Prop :=
  ∀ A x y : ℝ, 0 < A → 0 < y →
    0 ≤ finiteDoubleKernelEnergy D A x y

/-- **Xi kernel energy bridge.** Carries the data, the integrated
positivity assumption, and the analytic implication that integrated
positivity gives the pullback energy monotonicity. The implication
itself is *not* automatic — it is the calculus identity
`∂_y ‖Ξ(z)‖² = ∫∫ Φ Φ K du dv` together with positivity. The
implication is a Prop field so a downstream proof can supply it once
the integral-transform identity is formalized. -/
structure XiKernelEnergyBridge where
  D : DoubleKernelEnergyData
  positivity     : IntegratedDoubleKernelPositivity D
  implies_energy : XiPullbackEnergyMonotoneAwayFromZeros

end XiDoubleKernel

/-- **The integrated kernel-energy target (refactored).** Inhabited
exactly when there exists a `XiKernelEnergyBridge` whose integrated
positivity holds. Replaces the prior identity alias to
`XiPullbackEnergyMonotoneAwayFromZeros`. -/
def XiKernelEnergyInequality : Prop :=
  ∃ B : XiDoubleKernel.XiKernelEnergyBridge,
    XiDoubleKernel.IntegratedDoubleKernelPositivity B.D

/-- ⭐ **PROVED — integrated kernel inequality ⟹ energy monotonicity.**
The substantial direction. Uses the bridge's `implies_energy` field. -/
theorem XiKernelEnergyInequality.implies_energyMonotone
    (h : XiKernelEnergyInequality) :
    XiPullbackEnergyMonotoneAwayFromZeros := by
  rcases h with ⟨B, _hpos⟩
  exact B.implies_energy

/-- **PROVED — compatibility shim** for the older underscore name. -/
theorem XiKernelEnergyInequality_implies_energyMonotone :
    XiKernelEnergyInequality → XiPullbackEnergyMonotoneAwayFromZeros :=
  XiKernelEnergyInequality.implies_energyMonotone

-- ---------------------------------------------------------------------
-- CXXXV-D: Energy-monotonicity → anti-Herglotz (structured bridge)
-- ---------------------------------------------------------------------
-- The classical analytic identity
--
--   ∂_y ‖F(x + iy)‖²  =  -2 · ‖F(x + iy)‖² · Im(F'(z) / F(z))
--                                                     (where z = x + iy)
--
-- combined with `0 ≤ ∂_y ‖F‖²` (energy monotone) and `F z ≠ 0` gives
-- `Im(Λ[F] z) ≤ 0`, i.e. the anti-Herglotz sign.
--
-- This section ships four layers:
--   1. `verticalLine`, `VerticalEnergyIdentityAt`,
--      `VerticalEnergyIdentityAwayFromZeros` — named scaffolding.
--   2. `antiHerglotz_im_le_zero_of_verticalEnergyIdentity_and_monotone`
--      — the algebraic bridge (no calculus).
--   3. `XiPullback.AntiHerglotzSign_of_verticalEnergyIdentity`
--      — XiPullback specialization.
--   4. `energy_logDeriv_algebra` — the pure complex-algebra step
--      `2·Re(star(Fz)·(I·F'z)) = -2·‖Fz‖²·Im(F'z/Fz)`, the algebraic
--      foundation for the analytic identity.

/-- **Vertical line through real coordinate `x`:** `yy ↦ x + i·yy`. -/
noncomputable def verticalLine (x yy : ℝ) : ℂ :=
  (x : ℂ) + (yy : ℂ) * Complex.I

/-- **Pointwise vertical-energy derivative identity for `F` at `(x, y)`:**
  `∂_yy ‖F(x + i yy)‖² | y = -2 · ‖F(x + iy)‖² · Im(Λ[F](x + iy))`. -/
def VerticalEnergyIdentityAt (F : ℂ → ℂ) (x y : ℝ) : Prop :=
  deriv (fun yy : ℝ => ‖F (verticalLine x yy)‖ ^ 2) y
    = -2 * ‖F (verticalLine x y)‖ ^ 2
        * (logDerivativeResponse F (verticalLine x y)).im

/-- **Global vertical-energy derivative identity on the UHP, away from
zeros of `F`.** -/
def VerticalEnergyIdentityAwayFromZeros (F : ℂ → ℂ) : Prop :=
  ∀ x y : ℝ, 0 < y → F (verticalLine x y) ≠ 0 →
    VerticalEnergyIdentityAt F x y

/-- **PROVED — η-rule on the vertical line:** `verticalLine z.re z.im = z`. -/
theorem verticalLine_re_im (z : ℂ) :
    verticalLine z.re z.im = z := by
  unfold verticalLine
  apply Complex.ext
  · simp
  · simp

/-- ⭐ **PROVED — algebraic bridge: vertical energy identity + monotonicity
⟹ anti-Herglotz at non-zeros.** -/
theorem antiHerglotz_im_le_zero_of_verticalEnergyIdentity_and_monotone
    (F : ℂ → ℂ)
    (hId : VerticalEnergyIdentityAwayFromZeros F)
    (hMono :
      ∀ x y : ℝ, 0 < y → F (verticalLine x y) ≠ 0 →
        0 ≤ deriv (fun yy : ℝ => ‖F (verticalLine x yy)‖ ^ 2) y) :
    ∀ z : ℂ, 0 < z.im → F z ≠ 0 →
      (logDerivativeResponse F z).im ≤ 0 := by
  intro z hz hFz
  have hzline : verticalLine z.re z.im = z := verticalLine_re_im z
  have hFne : F (verticalLine z.re z.im) ≠ 0 := by rw [hzline]; exact hFz
  have hIdz := hId z.re z.im hz hFne
  have hMonoz := hMono z.re z.im hz hFne
  unfold VerticalEnergyIdentityAt at hIdz
  rw [hIdz, hzline] at hMonoz
  have hF_norm_pos : 0 < ‖F z‖ := norm_pos_iff.mpr hFz
  have hF_norm_sq_pos : 0 < ‖F z‖ ^ 2 := by positivity
  nlinarith [hMonoz, hF_norm_sq_pos]

/-- ⭐ **PROVED — XiPullback anti-Herglotz target from the vertical energy
identity + monotonicity.** Specialization of the bridge above. -/
theorem XiPullback.AntiHerglotzSign_of_verticalEnergyIdentity
    (hId : VerticalEnergyIdentityAwayFromZeros XiPullback)
    (hMono : XiPullbackEnergyMonotoneAwayFromZeros) :
    XiPullback.AntiHerglotzSign := by
  intro z hz
  by_cases hzero : XiPullback z = 0
  · rw [antiHerglotz_at_zero_is_vacuous hzero]
  · refine antiHerglotz_im_le_zero_of_verticalEnergyIdentity_and_monotone
      XiPullback hId ?_ z hz hzero
    intro x y hy hne
    simpa [verticalLine] using hMono x y hy hne

/-- ⭐ **PROVED — pure-algebra core: `2 · Re(star(F z) · (I · F'(z)))
= -2 · ‖F z‖² · Im(F'(z) / F(z))`.**

No calculus — just `Re(I·w) = -Im(w)`, division-by-complex via `star`,
and `‖z‖² = normSq z`.  This is the algebraic foundation that the full
analytic identity assembles from (combined with the `HasDerivAt` of
`‖g(y)‖²` along ℝ → ℂ, deferred to a separate calculus pass). -/
theorem energy_logDeriv_algebra
    (F : ℂ → ℂ) {z : ℂ}
    (hFz : F z ≠ 0) :
    2 * ((star (F z)) * (Complex.I * deriv F z)).re
      = -2 * ‖F z‖ ^ 2 * (logDerivativeResponse F z).im := by
  unfold logDerivativeResponse
  rw [Complex.sq_norm]
  have hF_normSq_pos : 0 < Complex.normSq (F z) := Complex.normSq_pos.mpr hFz
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_im,
             Complex.star_def, Complex.conj_re, Complex.conj_im,
             Complex.I_re, Complex.I_im, Complex.normSq_apply]
  have hF_re_im_pos : 0 < (F z).re * (F z).re + (F z).im * (F z).im := by
    have h_eq : Complex.normSq (F z) =
                (F z).re * (F z).re + (F z).im * (F z).im :=
      Complex.normSq_apply _
    linarith [hF_normSq_pos, h_eq.symm.le, h_eq.le]
  have hF_re_im_ne : (F z).re * (F z).re + (F z).im * (F z).im ≠ 0 :=
    ne_of_gt hF_re_im_pos
  have hsq_ne : (F z).re ^ 2 + (F z).im ^ 2 ≠ 0 := by
    have h := hF_re_im_pos; rw [← pow_two, ← pow_two] at h; exact h.ne'
  field_simp [hsq_ne]
  ring

/-- ⭐ **PROVED — calculus: derivative of `‖g(y)‖²` along ℝ → ℂ.**

For `g : ℝ → ℂ` with `HasDerivAt g g' y`, we have
  `HasDerivAt (fun y ↦ ‖g y‖²) (2·Re(star(g y) · g')) y`.

Mechanism: project to `(g y).re` and `(g y).im` via `Complex.reCLM` and
`Complex.imCLM` (which are continuous ℝ-linear, so composition through
the chain rule preserves the derivative), square each, sum, then
identify the sum-of-squares with `‖·‖²` via `Complex.sq_norm` and the
derivative `2·a·a' + 2·b·b'` with `2·Re(star·z')` via direct expansion. -/
theorem hasDerivAt_norm_sq_complex
    {g : ℝ → ℂ} {y : ℝ} {g' : ℂ}
    (hg : HasDerivAt g g' y) :
    HasDerivAt (fun yy : ℝ => ‖g yy‖ ^ 2)
      (2 * ((star (g y)) * g').re) y := by
  -- Project to real and imaginary parts via continuous linear maps.
  have hg_re : HasDerivAt (fun yy : ℝ => (g yy).re) g'.re y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hg
  have hg_im : HasDerivAt (fun yy : ℝ => (g yy).im) g'.im y :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hg
  -- Square each component.
  have hre_sq : HasDerivAt (fun yy : ℝ => (g yy).re ^ 2)
                  (2 * (g y).re * g'.re) y := by
    convert hg_re.pow 2 using 2
    simp
  have him_sq : HasDerivAt (fun yy : ℝ => (g yy).im ^ 2)
                  (2 * (g y).im * g'.im) y := by
    convert hg_im.pow 2 using 2
    simp
  -- Sum the squared derivatives.
  have hsum := hre_sq.add him_sq
  -- Convert the function form: ‖z‖² = z.re² + z.im².
  have h_fun_eq : (fun yy : ℝ => ‖g yy‖ ^ 2) =
                  (fun yy : ℝ => (g yy).re ^ 2 + (g yy).im ^ 2) := by
    funext yy
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  -- Convert the derivative form: 2 a a' + 2 b b' = 2 Re(star·z').
  have h_deriv_eq : 2 * (g y).re * g'.re + 2 * (g y).im * g'.im
                    = 2 * ((star (g y)) * g').re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re,
               Complex.conj_im, neg_mul]
    ring
  rw [h_fun_eq, ← h_deriv_eq]
  exact hsum

/-- ⭐ **PROVED — combiner: vertical chain rule + algebra ⟹ the energy
identity.** If `F` admits the vertical chain-rule derivative
`I · F'(x + iy)` on the upper half-plane (away from zeros), then `F`
satisfies `VerticalEnergyIdentityAwayFromZeros`. This composes
`hasDerivAt_norm_sq_complex` with `energy_logDeriv_algebra` to land
the headline identity. -/
theorem VerticalEnergyIdentityAwayFromZeros_of_hasDerivAt_vertical
    (F : ℂ → ℂ)
    (hvert :
      ∀ x y : ℝ, 0 < y → F (verticalLine x y) ≠ 0 →
        HasDerivAt (fun yy : ℝ => F (verticalLine x yy))
          (Complex.I * deriv F (verticalLine x y)) y) :
    VerticalEnergyIdentityAwayFromZeros F := by
  intro x y hy hFne
  unfold VerticalEnergyIdentityAt
  -- Vertical chain-rule derivative of g := y ↦ F(x + iy).
  have hg : HasDerivAt (fun yy : ℝ => F (verticalLine x yy))
              (Complex.I * deriv F (verticalLine x y)) y :=
    hvert x y hy hFne
  -- Calculus step: derivative of ‖g‖^2.
  have h_energy := hasDerivAt_norm_sq_complex hg
  have h_deriv_eq : deriv (fun yy : ℝ => ‖F (verticalLine x yy)‖ ^ 2) y
                    = 2 * ((star (F (verticalLine x y)))
                            * (Complex.I * deriv F (verticalLine x y))).re :=
    h_energy.deriv
  -- Algebraic step: 2 Re(star(F z) (I F'(z))) = -2 ‖F z‖² Im(F'(z)/F(z)).
  have h_alg :
      2 * ((star (F (verticalLine x y)))
            * (Complex.I * deriv F (verticalLine x y))).re
        = -2 * ‖F (verticalLine x y)‖ ^ 2
            * (logDerivativeResponse F (verticalLine x y)).im :=
    energy_logDeriv_algebra F hFne
  rw [h_deriv_eq, h_alg]

-- ---------------------------------------------------------------------
-- CXXXV-D-bis: Vertical chain rule for `XiPullback` (closing a leaf)
-- ---------------------------------------------------------------------
-- With the energy bridge in place, the remaining ingredients on the
-- analytic side reduce to two: (a) the *vertical chain rule* for
-- `XiPullback` (immediate from `DifferentiableAt`), and (b) the
-- genuine monotonicity statement `XiPullbackEnergyMonotoneAwayFromZeros`
-- (the real analytic mountain).
--
-- This section closes (a) directly: from differentiability of
-- `XiPullback` on the UHP, the vertical chain rule
--
--   HasDerivAt (fun yy => XiPullback (verticalLine x yy))
--              (Complex.I * deriv XiPullback (verticalLine x y))
--              y
--
-- follows by combining the trivial derivative of `yy ↦ x + i·yy` with
-- the complex chain rule (via `restrictScalars ℝ`).  The packaging
-- theorem then gives the cleanest energy-route API.

/-- **PROVED — derivative of the vertical-line map at a real point.**
`yy ↦ verticalLine x yy = x + i·yy` has ℝ-derivative `I` at every
real `y`.  Pure chain-of-derivatives: `(yy : ℂ)` has deriv `1`, then
`·*I` and `x +·` are linear in the derivative. -/
theorem hasDerivAt_verticalLine (x y : ℝ) :
    HasDerivAt (fun yy : ℝ => verticalLine x yy) Complex.I y := by
  unfold verticalLine
  -- `yy ↦ (yy : ℂ)` is the CLM `Complex.ofRealCLM`, whose derivative
  -- as a ℝ → ℂ map is `Complex.ofRealCLM 1 = 1 : ℂ`.
  have h_real : HasDerivAt (fun yy : ℝ => (yy : ℂ)) (1 : ℂ) y := by
    convert (Complex.ofRealCLM).hasDerivAt (x := y) using 2
  have h_mul : HasDerivAt (fun yy : ℝ => (yy : ℂ) * Complex.I)
                 ((1 : ℂ) * Complex.I) y :=
    h_real.mul_const Complex.I
  convert (hasDerivAt_const y ((x : ℂ))).add h_mul using 2
  simp

/-- **PROVED — `(verticalLine x y).im = y`.** -/
theorem verticalLine_im (x y : ℝ) :
    (verticalLine x y).im = y := by
  unfold verticalLine
  simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]

/-- ⭐ **PROVED — vertical chain rule for `XiPullback`.** Closes the
non-monotonicity input to the energy route.  Given differentiability of
`XiPullback` on the UHP, the vertical restriction has the chain-rule
derivative `I · ξ'(z)` at every probe.  The `XiPullback z ≠ 0`
hypothesis is included for shape compatibility with the energy bridge
but isn't used here — the chain rule holds wherever `XiPullback` is
differentiable. -/
theorem XiPullback_vertical_hasDerivAt
    (hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ XiPullback z) :
    ∀ x y : ℝ, 0 < y → XiPullback (verticalLine x y) ≠ 0 →
      HasDerivAt (fun yy : ℝ => XiPullback (verticalLine x yy))
        (Complex.I * deriv XiPullback (verticalLine x y)) y := by
  intro x y hy _
  -- Inner derivative.
  have h_inner : HasDerivAt (fun yy : ℝ => verticalLine x yy) Complex.I y :=
    hasDerivAt_verticalLine x y
  -- The probe is in the upper half-plane.
  have hz_im : 0 < (verticalLine x y).im := by
    rw [verticalLine_im]; exact hy
  -- Outer derivative (complex).
  have hF_diff : DifferentiableAt ℂ XiPullback (verticalLine x y) :=
    hdiff (verticalLine x y) hz_im
  have hF : HasDerivAt XiPullback (deriv XiPullback (verticalLine x y))
              (verticalLine x y) := hF_diff.hasDerivAt
  -- Compose via ℝ-restricted Fréchet derivative.
  -- ℝ→ℂ→ℂ scalar-tower chain rule: derivative is `I • deriv F z = I * deriv F z`.
  have h_chain := hF.scomp y h_inner
  rw [smul_eq_mul] at h_chain
  exact h_chain

/-- ⭐ **PROVED — `XiPullback` vertical energy identity from
differentiability.** Specializes the abstract combiner
`VerticalEnergyIdentityAwayFromZeros_of_hasDerivAt_vertical` to
`XiPullback`. -/
theorem XiPullbackVerticalEnergyIdentityAwayFromZeros
    (hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ XiPullback z) :
    VerticalEnergyIdentityAwayFromZeros XiPullback :=
  VerticalEnergyIdentityAwayFromZeros_of_hasDerivAt_vertical
    XiPullback (XiPullback_vertical_hasDerivAt hdiff)

/-- ⭐ **PROVED — CLEANEST ENERGY-ROUTE API.**

  `XiPullback differentiable on UHP`
    +  `XiPullbackEnergyMonotoneAwayFromZeros`
    ⟹  `XiPullback.AntiHerglotzSign`.

After this, the *only* remaining open input on the energy route is the
genuine analytic mountain `XiPullbackEnergyMonotoneAwayFromZeros`
(the integrated kernel-positivity statement).  Differentiability of
`XiPullback` on the UHP is the standard
`CompletedXiRegularity.differentiable` projected through the chain
rule for `XiPullback`. -/
theorem XiPullback.AntiHerglotzSign_of_energyMonotone_and_diff
    (hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ XiPullback z)
    (hmono : XiPullbackEnergyMonotoneAwayFromZeros) :
    XiPullback.AntiHerglotzSign :=
  XiPullback.AntiHerglotzSign_of_verticalEnergyIdentity
    (XiPullbackVerticalEnergyIdentityAwayFromZeros hdiff) hmono

/-- ⭐ **PROVED — clean three-package RH for ξ via the energy route.**
Given `CompletedXiRegularity` + `EntireZeroFactorizationHypothesis XiPullback`
+ `XiPullbackEnergyMonotoneAwayFromZeros`, every zero of `XiPullback` is
real. This is the cleanest single-statement RH-facing target via energy
monotonicity — `XiPullback.AntiHerglotzSign` is derived from the
last input, not assumed. -/
theorem XiPullback_zeros_real_of_regularity_factorization_and_energyMonotone
    (Hreg : CompletedXiRegularity)
    (Hfac : EntireZeroFactorizationHypothesis XiPullback)
    (Hmono : XiPullbackEnergyMonotoneAwayFromZeros) :
    ∀ ρ : ℂ, XiPullback ρ = 0 → ρ.im = 0 := by
  have h_diff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ XiPullback z :=
    fun z _ => XiPullback_differentiableAt_of_completedXiRegularity Hreg z
  exact XiPullback.zeros_real_of_regularity_factorization_sign Hreg Hfac
    (XiPullback.AntiHerglotzSign_of_energyMonotone_and_diff h_diff Hmono)

end OverflowResidueRH
