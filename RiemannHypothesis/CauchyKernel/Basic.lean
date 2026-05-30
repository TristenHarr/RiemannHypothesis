/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.Xi.Definitions
import RiemannHypothesis.Xi.SignTargets

/-!
# Paired Cauchy kernel and the cloud–tail decomposition

The atomic positive-real-charge building block
`K_u(z) := 1/(z − u) + 1/(z + u) = 2z/(z² − u²)`, whose imaginary part is
automatically nonpositive on the upper half-plane, and the cloud–tail
machinery built on top: any positive-weighted sum of paired kernels is
anti-Herglotz, and a `model = cloud + tail` split with both pieces
anti-Herglotz yields the anti-Herglotz sign condition.

## Main results

* `pairedCauchyKernel`, `pairedCauchyKernel_im_nonpos_at` — the kernel and its
  upper-half-plane sign.
* `finitePositivePairedTail_antiHerglotz` — positive-weighted paired sums are
  anti-Herglotz.
* `CloudTailDecomposition` / `.antiHerglotz` — the abstract split.
* `XiRealCloudTailPackage` / `XiPositiveCloudTailPackage` — the Ξ-facing
  packages and their bridge to `XiPullback.AntiHerglotzSign`.
-/

namespace OverflowResidueRH

open Complex

-- =====================================================================
-- Paired Cauchy kernel: imaginary-part sign on the upper half-plane
-- =====================================================================

/-- **PROVED — exact identity for the paired Cauchy kernel.**
For `z = x + i·y` and real `u`,
  `Im(1/(z − u) + 1/(z + u)) = −y · (1/((x−u)² + y²) + 1/((x+u)² + y²))`. -/
theorem paired_cauchy_kernel_im_eq (x y u : ℝ) :
    (((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - (u : ℂ)))
     + ((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) + (u : ℂ)))).im
    = -y * (1 / ((x - u)^2 + y^2) + 1 / ((x + u)^2 + y^2)) := by
  have him1 : (((x : ℂ) + (y : ℂ) * Complex.I) - (u : ℂ)).im = y := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
  have him2 : (((x : ℂ) + (y : ℂ) * Complex.I) + (u : ℂ)).im = y := by
    simp [Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
  have hns1 : Complex.normSq (((x : ℂ) + (y : ℂ) * Complex.I) - (u : ℂ))
            = (x - u)^2 + y^2 := by
    rw [Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hns2 : Complex.normSq (((x : ℂ) + (y : ℂ) * Complex.I) + (u : ℂ))
            = (x + u)^2 + y^2 := by
    rw [Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.add_im, one_div, one_div, Complex.inv_im, Complex.inv_im,
      him1, him2, hns1, hns2]
  ring

/-- **PROVED — paired Cauchy kernel is anti-Herglotz at `(x, y)`.** -/
theorem paired_cauchy_kernel_im_nonpos
    (x y u : ℝ) (hy : 0 < y) :
    (((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - (u : ℂ)))
     + ((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) + (u : ℂ)))).im ≤ 0 := by
  rw [paired_cauchy_kernel_im_eq]
  have h1 : (0 : ℝ) < (x - u)^2 + y^2 := by positivity
  have h2 : (0 : ℝ) < (x + u)^2 + y^2 := by positivity
  have h1' : (0 : ℝ) ≤ 1 / ((x - u)^2 + y^2) := le_of_lt (one_div_pos.mpr h1)
  have h2' : (0 : ℝ) ≤ 1 / ((x + u)^2 + y^2) := le_of_lt (one_div_pos.mpr h2)
  nlinarith

/-- **PROVED — paired Cauchy kernel is anti-Herglotz at arbitrary
upper-half-plane `z`.** -/
theorem paired_cauchy_kernel_im_nonpos_at
    (z : ℂ) (u : ℝ) (hz : 0 < z.im) :
    ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))).im ≤ 0 := by
  have h_eq : ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))).im
            = ((1 : ℂ) / (((z.re : ℂ) + (z.im : ℂ) * Complex.I) - (u : ℂ))
               + (1 : ℂ) / (((z.re : ℂ) + (z.im : ℂ) * Complex.I) + (u : ℂ))).im := by
    rw [Complex.re_add_im z]
  rw [h_eq]
  exact paired_cauchy_kernel_im_nonpos z.re z.im u hz

/-- **PROVED — finite positive paired real-zero cloud is anti-Herglotz.**
For any finite list `us` of real nodes (paired as `±u`), the cloud
`z ↦ Σ_u (1/(z − u) + 1/(z + u))` satisfies the anti-Herglotz sign law. -/
theorem positive_paired_cloud_antiHerglotz (us : List ℝ) :
    AntiHerglotzUHP
      (fun z : ℂ =>
        (us.map (fun u : ℝ =>
          (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).sum) := by
  intro z hz
  change ((us.map (fun u : ℝ =>
          (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).sum).im ≤ 0
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Complex.add_im]
    have h1 : ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))).im ≤ 0 :=
      paired_cauchy_kernel_im_nonpos_at z u hz
    linarith

-- =====================================================================
-- Abstract cloud–tail decomposition
-- =====================================================================

/-- **Cloud-tail decomposition.** Records that the response `R` splits as
`R z = cloud z + tail z` with both pieces individually anti-Herglotz on the
upper half-plane. -/
structure CloudTailDecomposition (R : ℂ → ℂ) where
  cloud : ℂ → ℂ
  tail : ℂ → ℂ
  decomp : ∀ z : ℂ, R z = cloud z + tail z
  cloudAnti : AntiHerglotzUHP cloud
  tailAnti : AntiHerglotzUHP tail

/-- ⭐ **PROVED — cloud + anti-Herglotz tail ⟹ full anti-Herglotz.** -/
theorem CloudTailDecomposition.antiHerglotz
    {R : ℂ → ℂ} (D : CloudTailDecomposition R) :
    AntiHerglotzUHP R := by
  intro z hz
  rw [D.decomp z, Complex.add_im]
  linarith [D.cloudAnti z hz, D.tailAnti z hz]

/-- **Xi cloud-tail package.** The Ξ-facing instance of
`CloudTailDecomposition`: a split of `Λ[Ξ]` into a real-zero cloud piece and
a tail piece, with both pieces anti-Herglotz. -/
structure XiRealCloudTailPackage where
  cloud : ℂ → ℂ
  tail : ℂ → ℂ
  decomp : ∀ z : ℂ, logDerivativeResponse XiPullback z = cloud z + tail z
  cloudAnti : AntiHerglotzUHP cloud
  tailAnti : AntiHerglotzUHP tail

/-- Project a `XiRealCloudTailPackage` to a `CloudTailDecomposition`. -/
noncomputable def XiRealCloudTailPackage.toCloudTailDecomposition
    (P : XiRealCloudTailPackage) :
    CloudTailDecomposition (logDerivativeResponse XiPullback) where
  cloud := P.cloud
  tail := P.tail
  decomp := P.decomp
  cloudAnti := P.cloudAnti
  tailAnti := P.tailAnti

/-- ⭐ **PROVED — Xi cloud-tail package ⟹ the Ξ anti-Herglotz sign
condition.** -/
theorem XiRealCloudTailPackage.implies_xiAntiHerglotzSign
    (P : XiRealCloudTailPackage) :
    XiPullback.AntiHerglotzSign :=
  P.toCloudTailDecomposition.antiHerglotz

-- =====================================================================
-- Named paired Cauchy kernel and positive-tail machinery
-- =====================================================================

/-- The **paired Cauchy kernel**
  `K_u(z) := 1/(z − u) + 1/(z + u) = 2z / (z² − u²)`. -/
noncomputable def pairedCauchyKernel (u : ℝ) (z : ℂ) : ℂ :=
  (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))

/-- **PROVED — closed form** `K_u(z) = 2z / (z² − u²)` away from `z² = u²`. -/
theorem pairedCauchyKernel_eq_two_mul
    (u : ℝ) (z : ℂ) (h : z ^ 2 ≠ (u : ℂ) ^ 2) :
    pairedCauchyKernel u z = 2 * z / (z ^ 2 - (u : ℂ) ^ 2) := by
  unfold pairedCauchyKernel
  have hz_minus_u : z - (u : ℂ) ≠ 0 := by
    intro heq
    apply h
    have : z = (u : ℂ) := sub_eq_zero.mp heq
    rw [this]
  have hz_plus_u : z + (u : ℂ) ≠ 0 := by
    intro heq
    apply h
    have hzu : z = -(u : ℂ) := add_eq_zero_iff_eq_neg.mp heq
    rw [hzu]; ring
  have hsub : z^2 - (u : ℂ)^2 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- **PROVED — exact imaginary-part identity** for the named kernel. -/
theorem pairedCauchyKernel_im_eq (x y u : ℝ) :
    (pairedCauchyKernel u ((x : ℂ) + (y : ℂ) * Complex.I)).im
      = -y * (1 / ((x - u)^2 + y^2) + 1 / ((x + u)^2 + y^2)) :=
  paired_cauchy_kernel_im_eq x y u

/-- **PROVED — named-kernel anti-Herglotz at `(x, y)`.** -/
theorem pairedCauchyKernel_im_nonpos
    (x y u : ℝ) (hy : 0 < y) :
    (pairedCauchyKernel u ((x : ℂ) + (y : ℂ) * Complex.I)).im ≤ 0 :=
  paired_cauchy_kernel_im_nonpos x y u hy

/-- **PROVED — named-kernel anti-Herglotz at arbitrary UHP `z`.** -/
theorem pairedCauchyKernel_im_nonpos_at
    (z : ℂ) (u : ℝ) (hz : 0 < z.im) :
    (pairedCauchyKernel u z).im ≤ 0 :=
  paired_cauchy_kernel_im_nonpos_at z u hz

/-- **Finite positive-weighted paired tail.** A weighted sum of paired
Cauchy kernels at real nodes (zipped position-wise). -/
noncomputable def finitePositivePairedTail (nodes weights : List ℝ) : ℂ → ℂ :=
  fun z =>
    ((nodes.zip weights).map (fun uw : ℝ × ℝ =>
      (uw.2 : ℂ) * pairedCauchyKernel uw.1 z)).sum

/-- ⭐ **PROVED — finite positive-weighted paired tail is anti-Herglotz.** -/
theorem finitePositivePairedTail_antiHerglotz
    (nodes weights : List ℝ)
    (hweights : ∀ w ∈ weights, 0 ≤ w) :
    AntiHerglotzUHP (finitePositivePairedTail nodes weights) := by
  intro z hz
  revert weights hweights
  induction nodes with
  | nil =>
    intro weights _
    simp [finitePositivePairedTail]
  | cons u nodes' ih =>
    intro weights hweights
    cases weights with
    | nil => simp [finitePositivePairedTail]
    | cons w weights' =>
      unfold finitePositivePairedTail
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [Complex.add_im]
      have hw_nn : 0 ≤ w := hweights w (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ w' ∈ weights', 0 ≤ w' := fun w' hw' =>
        hweights w' (List.mem_cons.mpr (Or.inr hw'))
      have ih_applied := ih weights' hrest
      have hker : ((w : ℂ) * pairedCauchyKernel u z).im ≤ 0 := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hw_nn
          (pairedCauchyKernel_im_nonpos_at z u hz)
      unfold finitePositivePairedTail at ih_applied
      linarith

/-- **Positive paired Cauchy tail.** Wraps `T : ℂ → ℂ` with data witnessing
it as a finite positive-weighted sum of paired Cauchy kernels — stronger
than "anti-Herglotz", exhibiting an explicit positive real-axis measure. -/
structure PositivePairedCauchyTail (T : ℂ → ℂ) where
  nodes : List ℝ
  weights : List ℝ
  weights_nonneg : ∀ w ∈ weights, 0 ≤ w
  representation : T = finitePositivePairedTail nodes weights

/-- ⭐ **PROVED — a positive paired Cauchy tail is anti-Herglotz.** -/
theorem PositivePairedCauchyTail.antiHerglotz
    {T : ℂ → ℂ} (P : PositivePairedCauchyTail T) :
    AntiHerglotzUHP T := by
  rw [P.representation]
  exact finitePositivePairedTail_antiHerglotz P.nodes P.weights P.weights_nonneg

/-- **Xi positive-cloud-tail package.** Strengthens `XiRealCloudTailPackage`:
the tail is exhibited as a positive real-axis Cauchy transform. -/
structure XiPositiveCloudTailPackage where
  cloud : ℂ → ℂ
  tail : ℂ → ℂ
  decomp : ∀ z : ℂ, logDerivativeResponse XiPullback z = cloud z + tail z
  cloudAnti : AntiHerglotzUHP cloud
  tailPositive : PositivePairedCauchyTail tail

/-- Project the positive package to the weaker `XiRealCloudTailPackage`. -/
noncomputable def XiPositiveCloudTailPackage.toXiRealCloudTailPackage
    (P : XiPositiveCloudTailPackage) :
    XiRealCloudTailPackage where
  cloud := P.cloud
  tail := P.tail
  decomp := P.decomp
  cloudAnti := P.cloudAnti
  tailAnti := P.tailPositive.antiHerglotz

/-- ⭐ **PROVED — Xi positive-cloud-tail package ⟹ the Ξ anti-Herglotz
sign condition.** -/
theorem XiPositiveCloudTailPackage.implies_xiAntiHerglotzSign
    (P : XiPositiveCloudTailPackage) :
    XiPullback.AntiHerglotzSign :=
  P.toXiRealCloudTailPackage.implies_xiAntiHerglotzSign

-- =====================================================================
-- Imaginary paired-Cauchy kernel and its derivative bounds
-- =====================================================================

/-- **Imaginary part of the paired Cauchy kernel** at `(x, y)`.
  `k_z(u) := Im K_u(x + i·y) = −y · (1/((x−u)² + y²) + 1/((x+u)² + y²))`.
This is the function appearing in the integrand
`∫ k_z(u) dS(u) = Im ∫ K_u(z) dS(u)`. -/
noncomputable def pairedCauchyImKernel (x y u : ℝ) : ℝ :=
  -y * (1 / ((x - u)^2 + y^2) + 1 / ((x + u)^2 + y^2))

/-- **PROVED — connector**: the imaginary part of the complex paired
Cauchy kernel agrees with the named imaginary kernel. -/
theorem pairedCauchyKernel_im_eq_imKernel (x y u : ℝ) :
    (pairedCauchyKernel u ((x : ℂ) + (y : ℂ) * Complex.I)).im
      = pairedCauchyImKernel x y u := by
  unfold pairedCauchyImKernel
  exact pairedCauchyKernel_im_eq x y u

/-- **PROVED — `k_z(u) ≤ 0` for `y > 0`.** Direct from positivity of
the denominators and the `−y` factor. -/
theorem pairedCauchyImKernel_nonpos
    (x y u : ℝ) (hy : 0 < y) :
    pairedCauchyImKernel x y u ≤ 0 := by
  unfold pairedCauchyImKernel
  have h1 : (0 : ℝ) < (x - u)^2 + y^2 := by positivity
  have h2 : (0 : ℝ) < (x + u)^2 + y^2 := by positivity
  have h1' : (0 : ℝ) ≤ 1 / ((x - u)^2 + y^2) := le_of_lt (one_div_pos.mpr h1)
  have h2' : (0 : ℝ) ≤ 1 / ((x + u)^2 + y^2) := le_of_lt (one_div_pos.mpr h2)
  nlinarith

/-- **Explicit derivative of the imaginary kernel in `u`**:
  `k_z'(u) = 2y · ((x+u)/((x+u)² + y²)² − (x−u)/((x−u)² + y²)²)`.
The identity `deriv (fun v => pairedCauchyImKernel x y v) u
              = pairedCauchyImKernelDeriv x y u`
follows from product/quotient rules; the explicit `HasDerivAt` chase is
left as a downstream Mathlib exercise. -/
noncomputable def pairedCauchyImKernelDeriv (x y u : ℝ) : ℝ :=
  2 * y *
    ((x + u) / ((x + u)^2 + y^2)^2 - (x - u) / ((x - u)^2 + y^2)^2)

/-- **Imaginary Stieltjes tail IBP bound.** The IBP-friendly form of the
error margin:

  `|k_z(T)| · B(T)  +  ∫_T^∞ B(u) · |k_z'(u)| du  ≤  modelMargin`.

Fields:

* `S` — the zero-counting fluctuation;
* `B` — the chosen explicit bound (typically `B(u) = C · log u`);
* `hS_bound` — `|S(u)| ≤ B(u)` on `[T, ∞)`;
* `T`, `x`, `y` — IBP basepoint and probe coordinates;
* `integralBound` — placeholder for the integral
  `∫_T^∞ B(u) · |pairedCauchyImKernelDeriv x y u| du` (kept abstract
  until Mathlib improper-integral machinery is wired in);
* `modelMargin` — placeholder for `−Im M_{N,M}(z)`;
* `ibpMargin` — the headline inequality:
  `|k_z(T)| · B(T) + integralBound ≤ modelMargin`.

Python evidence: even with crude `|S(u)| ≤ 0.5 · log u`, the ratio
`(boundaryTerm + integralBound) / modelMargin` stays comfortably below
1 on the adaptive `A = 2` region. -/
structure ImaginaryStieltjesTailIBPBound where
  S : ℝ → ℝ
  B : ℝ → ℝ
  T : ℝ
  x : ℝ
  y : ℝ
  hS_bound : ∀ u : ℝ, T ≤ u → |S u| ≤ B u
  integralBound : ℝ
  modelMargin : ℝ
  ibpMargin :
    |pairedCauchyImKernel x y T| * B T + integralBound ≤ modelMargin

-- ---------------------------------------------------------------------
-- CXLV: Derivative identity for the imaginary kernel
-- ---------------------------------------------------------------------
-- Connects the named `pairedCauchyImKernelDeriv` formula to the actual
-- `deriv` of `pairedCauchyImKernel`. Required for genuine
-- integration-by-parts arguments; this is the deferred theorem from CXLIV.

/-- ⭐ **PROVED — derivative of the imaginary paired Cauchy kernel in `u`**:
  `deriv (fun v => k_z(v)) u  =  k_z'(u)`
  with the explicit formula
  `2y · ((x+u)/((x+u)² + y²)² − (x−u)/((x−u)² + y²)²)`.

Proof: full `HasDerivAt` chain
- inner: `x − v ↦ −1`, `x + v ↦ 1`;
- squares: `(x − v)² ↦ 2(x−u)(−1)`, `(x + v)² ↦ 2(x+u)`;
- + `y²` (constant): same derivatives;
- `1/(·)` via `HasDerivAt.div` against const 1: derivatives become
  `2(x−u)/((x−u)²+y²)²` and `−2(x+u)/((x+u)²+y²)²`;
- sum and multiplication by `−y`.
Final `field_simp [hd1_pos.ne', hd2_pos.ne']; ring` closes the algebra. -/
theorem deriv_pairedCauchyImKernel
    (x y u : ℝ) (hy : 0 < y) :
    deriv (fun v : ℝ => pairedCauchyImKernel x y v) u
      = pairedCauchyImKernelDeriv x y u := by
  unfold pairedCauchyImKernel pairedCauchyImKernelDeriv
  have hd1_pos : (0 : ℝ) < (x - u)^2 + y^2 := by positivity
  have hd2_pos : (0 : ℝ) < (x + u)^2 + y^2 := by positivity
  have hd1 : (x - u)^2 + y^2 ≠ 0 := ne_of_gt hd1_pos
  have hd2 : (x + u)^2 + y^2 ≠ 0 := ne_of_gt hd2_pos
  -- Linear inner pieces
  have hxsub : HasDerivAt (fun v : ℝ => x - v) (-1 : ℝ) u := by
    have h := (hasDerivAt_const u x).sub (hasDerivAt_id u)
    rwa [zero_sub] at h
  have hxadd : HasDerivAt (fun v : ℝ => x + v) (1 : ℝ) u := by
    have h := (hasDerivAt_const u x).add (hasDerivAt_id u)
    rwa [zero_add] at h
  -- Squared pieces
  have hxsub_sq : HasDerivAt (fun v : ℝ => (x - v)^2) (2 * (x - u) * (-1)) u := by
    have h := hxsub.pow 2; convert h using 1; norm_num
  have hxadd_sq : HasDerivAt (fun v : ℝ => (x + v)^2) (2 * (x + u) * 1) u := by
    have h := hxadd.pow 2; convert h using 1; norm_num
  -- Add y^2 constant
  have hxsub_denom : HasDerivAt (fun v : ℝ => (x - v)^2 + y^2)
                                (2 * (x - u) * (-1)) u :=
    hxsub_sq.add_const (y^2)
  have hxadd_denom : HasDerivAt (fun v : ℝ => (x + v)^2 + y^2)
                                (2 * (x + u) * 1) u :=
    hxadd_sq.add_const (y^2)
  -- Reciprocals via .div against constant 1
  have h_inv1 :
      HasDerivAt (fun v : ℝ => 1 / ((x - v)^2 + y^2))
        ((0 * ((x - u)^2 + y^2) - 1 * (2 * (x - u) * (-1))) /
          ((x - u)^2 + y^2)^2) u :=
    (hasDerivAt_const u (1 : ℝ)).div hxsub_denom hd1
  have h_inv2 :
      HasDerivAt (fun v : ℝ => 1 / ((x + v)^2 + y^2))
        ((0 * ((x + u)^2 + y^2) - 1 * (2 * (x + u) * 1)) /
          ((x + u)^2 + y^2)^2) u :=
    (hasDerivAt_const u (1 : ℝ)).div hxadd_denom hd2
  -- Sum the two reciprocals
  have h_sum := h_inv1.add h_inv2
  -- Multiply by the constant -y
  have h_final := HasDerivAt.const_mul (-y) h_sum
  -- Extract deriv and close by field arithmetic
  simp only [Pi.add_apply] at h_final
  rw [h_final.deriv]
  field_simp
  ring

-- ---------------------------------------------------------------------
-- CXLVI: Triangle-inequality bound on the derivative kernel
-- ---------------------------------------------------------------------
-- Direct from `|a − b| ≤ |a| + |b|` and `|c · v| = |c| · |v|`. Sets up
-- the next phase's separation envelope (CXLVII).

/-- ⭐ **PROVED — triangle bound on the imaginary-kernel derivative:**
  `|k_z'(u)| ≤ 2|y| · (|x + u|/((x+u)² + y²)² + |x − u|/((x−u)² + y²)²)`. -/
theorem abs_pairedCauchyImKernelDeriv_le_triangle (x y u : ℝ) :
    |pairedCauchyImKernelDeriv x y u|
      ≤ 2 * |y| *
        (|x + u| / ((x + u)^2 + y^2)^2
          + |x - u| / ((x - u)^2 + y^2)^2) := by
  unfold pairedCauchyImKernelDeriv
  have h2y_eq : |(2 : ℝ) * y| = 2 * |y| := by
    rw [abs_mul]; simp
  have hd1_nn : (0 : ℝ) ≤ ((x + u)^2 + y^2)^2 := by positivity
  have hd2_nn : (0 : ℝ) ≤ ((x - u)^2 + y^2)^2 := by positivity
  have h_tri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    have := abs_add_le a (-b)
    rwa [← sub_eq_add_neg, abs_neg] at this
  calc |2 * y * ((x + u) / ((x + u)^2 + y^2)^2
                  - (x - u) / ((x - u)^2 + y^2)^2)|
      = |2 * y| * |(x + u) / ((x + u)^2 + y^2)^2
                    - (x - u) / ((x - u)^2 + y^2)^2| := abs_mul _ _
    _ ≤ |2 * y| * (|(x + u) / ((x + u)^2 + y^2)^2|
                    + |(x - u) / ((x - u)^2 + y^2)^2|) := by
        exact mul_le_mul_of_nonneg_left (h_tri _ _) (abs_nonneg _)
    _ = 2 * |y| * (|x + u| / ((x + u)^2 + y^2)^2
                    + |x - u| / ((x - u)^2 + y^2)^2) := by
        rw [h2y_eq, abs_div, abs_div, abs_of_nonneg hd1_nn,
            abs_of_nonneg hd2_nn]

-- ---------------------------------------------------------------------
-- CXLVII-A: Separation envelope on the derivative kernel
-- ---------------------------------------------------------------------
-- For `|x| < u`, the denominators `(x ± u)² + y² ≥ (u − |x|)²` give
-- `|k_z'(u)| ≤ 4y(u + |x|)/(u − |x|)^4`. This is the sharp envelope
-- that subsumes the cruder `D y/u³` family on the adaptive
-- `2(1 + |x| + y) ≤ T` region.

/-- ⭐ **PROVED — separation envelope on the derivative kernel:**
  `|k_z'(u)| ≤ 4y · (u + |x|) / (u − |x|)^4`   for `y ≥ 0` and `|x| < u`.

Reverse triangle inequality `u − |x| ≤ |x ± u|` upgrades the denominators
to `(u − |x|)²`, and the triangle inequality `|x ± u| ≤ u + |x|` caps
the numerators. -/
theorem abs_pairedCauchyImKernelDeriv_le_sep
    {x y u : ℝ} (hy : 0 ≤ y) (hu : |x| < u) :
    |pairedCauchyImKernelDeriv x y u|
      ≤ 4 * y * (u + |x|) / (u - |x|)^4 := by
  have hu_pos : 0 < u := lt_of_le_of_lt (abs_nonneg x) hu
  have hu_nn : 0 ≤ u := le_of_lt hu_pos
  have hsep_pos : 0 < u - |x| := by linarith
  have hsep_nn : 0 ≤ u - |x| := le_of_lt hsep_pos
  have hux_nn : 0 ≤ u + |x| := by linarith [abs_nonneg x]
  -- Numerator bounds via triangle inequality
  have h_xpu_le : |x + u| ≤ u + |x| := by
    calc |x + u| ≤ |x| + |u| := abs_add_le x u
      _ = |x| + u := by rw [abs_of_nonneg hu_nn]
      _ = u + |x| := by ring
  have h_xmu_le : |x - u| ≤ u + |x| := by
    rw [show x - u = -(u - x) from by ring, abs_neg]
    calc |u - x| = |u + -x| := by ring_nf
      _ ≤ |u| + |-x| := abs_add_le _ _
      _ = u + |x| := by rw [abs_of_nonneg hu_nn, abs_neg]
  -- Reverse-triangle bounds: u − |x| ≤ |x ± u|
  have h_xpu_abs_ge : u - |x| ≤ |x + u| := by
    have h := abs_sub_abs_le_abs_sub u (-x)
    rw [abs_neg, show u - -x = x + u from by ring, abs_of_nonneg hu_nn] at h
    exact h
  have h_xmu_abs_ge : u - |x| ≤ |x - u| := by
    have h := abs_sub_abs_le_abs_sub u x
    rw [abs_of_nonneg hu_nn, abs_sub_comm] at h
    exact h
  -- Squared denominator lower bounds
  have h_d1_ge : (u - |x|)^2 ≤ (x + u)^2 := by
    calc (u - |x|)^2 ≤ |x + u|^2 := pow_le_pow_left₀ hsep_nn h_xpu_abs_ge 2
      _ = (x + u)^2 := sq_abs (x + u)
  have h_d2_ge : (u - |x|)^2 ≤ (x - u)^2 := by
    calc (u - |x|)^2 ≤ |x - u|^2 := pow_le_pow_left₀ hsep_nn h_xmu_abs_ge 2
      _ = (x - u)^2 := sq_abs (x - u)
  have h_D1_ge : (u - |x|)^2 ≤ (x + u)^2 + y^2 := by
    have : (0 : ℝ) ≤ y^2 := sq_nonneg y
    linarith
  have h_D2_ge : (u - |x|)^2 ≤ (x - u)^2 + y^2 := by
    have : (0 : ℝ) ≤ y^2 := sq_nonneg y
    linarith
  have h_sep_sq_nn : 0 ≤ (u - |x|)^2 := sq_nonneg _
  have h_D1sq_ge : (u - |x|)^4 ≤ ((x + u)^2 + y^2)^2 := by
    calc (u - |x|)^4 = ((u - |x|)^2)^2 := by ring
      _ ≤ ((x + u)^2 + y^2)^2 := pow_le_pow_left₀ h_sep_sq_nn h_D1_ge 2
  have h_D2sq_ge : (u - |x|)^4 ≤ ((x - u)^2 + y^2)^2 := by
    calc (u - |x|)^4 = ((u - |x|)^2)^2 := by ring
      _ ≤ ((x - u)^2 + y^2)^2 := pow_le_pow_left₀ h_sep_sq_nn h_D2_ge 2
  have h_sep_pow_pos : (0 : ℝ) < (u - |x|)^4 := by positivity
  -- Apply div_le_div per term
  have h_term1 : |x + u| / ((x + u)^2 + y^2)^2 ≤ (u + |x|) / (u - |x|)^4 :=
    div_le_div₀ hux_nn h_xpu_le h_sep_pow_pos h_D1sq_ge
  have h_term2 : |x - u| / ((x - u)^2 + y^2)^2 ≤ (u + |x|) / (u - |x|)^4 :=
    div_le_div₀ hux_nn h_xmu_le h_sep_pow_pos h_D2sq_ge
  -- Combine via CXLVI triangle bound
  have h_triangle := abs_pairedCauchyImKernelDeriv_le_triangle x y u
  have h_y_abs : |y| = y := abs_of_nonneg hy
  rw [h_y_abs] at h_triangle
  have h_2y_nn : 0 ≤ 2 * y := by linarith
  calc |pairedCauchyImKernelDeriv x y u|
      ≤ 2 * y *
          (|x + u| / ((x + u)^2 + y^2)^2
            + |x - u| / ((x - u)^2 + y^2)^2) := h_triangle
    _ ≤ 2 * y *
          ((u + |x|) / (u - |x|)^4 + (u + |x|) / (u - |x|)^4) := by
        exact mul_le_mul_of_nonneg_left (add_le_add h_term1 h_term2) h_2y_nn
    _ = 4 * y * (u + |x|) / (u - |x|)^4 := by ring

-- ---------------------------------------------------------------------
-- CXLVII-B: Split envelope (case split on sign of x)
-- ---------------------------------------------------------------------
-- Sharper than CXLVII-A: bounds via 1/(u−|x|)³ + 1/(u+|x|)³ rather than
-- a single (u+|x|)/(u−|x|)⁴ term. Uses the helper `a/(a²+b²)² ≤ 1/a³`
-- per-term, then a case split on the sign of `x` pairs the near/far
-- terms with the right denominators.

/-- ⭐ **PROVED — split envelope on the derivative kernel:**
  `|k_z'(u)| ≤ 2y · (1/(u − |x|)³ + 1/(u + |x|)³)`  for `y ≥ 0`, `|x| < u`.

This is sharper than CXLVII-A and yields the `18y/u³` adaptive
corollary cleanly. Proof: combine the triangle bound (CXLVI) with the
helper `a/(a² + b²)² ≤ 1/a³` for `a > 0`, then case-split on whether
`x ≥ 0` (so `u − |x| = u − x`, `u + |x| = u + x`) or `x < 0` (the
labels swap). -/
theorem abs_pairedCauchyImKernelDeriv_le_split
    {x y u : ℝ} (hy : 0 ≤ y) (hu : |x| < u) :
    |pairedCauchyImKernelDeriv x y u|
      ≤ 2 * y * (1 / (u - |x|)^3 + 1 / (u + |x|)^3) := by
  have hu_pos : 0 < u := lt_of_le_of_lt (abs_nonneg x) hu
  have hu_nn : 0 ≤ u := le_of_lt hu_pos
  -- Helper: for a > 0, a/(a² + b²)² ≤ 1/a³
  have h_inv_bound : ∀ a b : ℝ, 0 < a → a / (a^2 + b^2)^2 ≤ 1 / a^3 := by
    intro a b ha
    have ha3 : (0 : ℝ) < a^3 := by positivity
    have hd : (0 : ℝ) < (a^2 + b^2)^2 := by positivity
    rw [div_le_div_iff₀ hd ha3]
    have h_a_sq_nn : (0 : ℝ) ≤ a^2 := sq_nonneg _
    have h_a_sq_le : a^2 ≤ a^2 + b^2 := by nlinarith [sq_nonneg b]
    have h_pow : (a^2)^2 ≤ (a^2 + b^2)^2 :=
      pow_le_pow_left₀ h_a_sq_nn h_a_sq_le 2
    nlinarith
  -- Triangle bound (CXLVI) with |y| = y
  have h_triangle := abs_pairedCauchyImKernelDeriv_le_triangle x y u
  rw [abs_of_nonneg hy] at h_triangle
  have h_2y_nn : (0 : ℝ) ≤ 2 * y := by linarith
  -- Case split on sign of x
  rcases le_or_gt 0 x with hx | hx
  · -- x ≥ 0: |x| = x, so u − |x| = u − x, u + |x| = u + x
    have h_abs : |x| = x := abs_of_nonneg hx
    have hxpu_pos : 0 < x + u := by linarith
    have humx_pos : 0 < u - x := by
      have := hu; rw [h_abs] at this; linarith
    have hxpu_abs : |x + u| = x + u := abs_of_pos hxpu_pos
    have hxmu_abs : |x - u| = u - x := by
      rw [show x - u = -(u - x) from by ring, abs_neg, abs_of_pos humx_pos]
    rw [hxpu_abs, hxmu_abs,
        show (x - u)^2 = (u - x)^2 from by ring] at h_triangle
    have h1 := h_inv_bound (x + u) y hxpu_pos
    have h2 := h_inv_bound (u - x) y humx_pos
    calc |pairedCauchyImKernelDeriv x y u|
        ≤ 2 * y * ((x + u) / ((x + u)^2 + y^2)^2
                    + (u - x) / ((u - x)^2 + y^2)^2) := h_triangle
      _ ≤ 2 * y * (1 / (x + u)^3 + 1 / (u - x)^3) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) h_2y_nn
      _ = 2 * y * (1 / (u - |x|)^3 + 1 / (u + |x|)^3) := by
          rw [h_abs]; ring
  · -- x < 0: |x| = -x, so u − |x| = u + x, u + |x| = u − x (labels swap)
    have h_abs : |x| = -x := abs_of_neg hx
    have hxpu_pos : 0 < x + u := by
      have := hu; rw [h_abs] at this; linarith
    have humx_pos : 0 < u - x := by linarith
    have hxpu_abs : |x + u| = x + u := abs_of_pos hxpu_pos
    have hxmu_abs : |x - u| = u - x := by
      rw [show x - u = -(u - x) from by ring, abs_neg, abs_of_pos humx_pos]
    rw [hxpu_abs, hxmu_abs,
        show (x - u)^2 = (u - x)^2 from by ring] at h_triangle
    have h1 := h_inv_bound (x + u) y hxpu_pos
    have h2 := h_inv_bound (u - x) y humx_pos
    calc |pairedCauchyImKernelDeriv x y u|
        ≤ 2 * y * ((x + u) / ((x + u)^2 + y^2)^2
                    + (u - x) / ((u - x)^2 + y^2)^2) := h_triangle
      _ ≤ 2 * y * (1 / (x + u)^3 + 1 / (u - x)^3) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) h_2y_nn
      _ = 2 * y * (1 / (u - |x|)^3 + 1 / (u + |x|)^3) := by
          rw [h_abs]; ring

-- =====================================================================
-- Adaptive `18y/u³` envelope, continuity, and complex kernel wrapper
-- =====================================================================

/-- **Complex paired-Cauchy kernel derivative (wrapper).**
The lift `pairedCauchyImKernelDeriv z.re z.im u · I`. Its imaginary part
at the upper-half-plane probe point recovers `pairedCauchyImKernelDeriv`,
which is what the Stieltjes bridge requires. -/
noncomputable def pairedCauchyComplexKernelDeriv (u : ℝ) (z : ℂ) : ℂ :=
  (pairedCauchyImKernelDeriv z.re z.im u : ℂ) * Complex.I

/-- ⭐ **PROVED — `pairedCauchyImKernelDeriv x y` is continuous on `ℝ`
for `y > 0`.** Used to discharge the integrability hypothesis of IBP. -/
lemma pairedCauchyImKernelDeriv_continuous
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Continuous (fun u : ℝ => pairedCauchyImKernelDeriv x y u) := by
  unfold pairedCauchyImKernelDeriv
  have h_plus_sq : Continuous (fun u : ℝ => ((x + u)^2 + y^2)^2) := by
    have h : Continuous (fun u : ℝ => (x + u)^2 + y^2) :=
      ((continuous_const.add continuous_id).pow 2).add continuous_const
    exact h.pow 2
  have h_minus_sq : Continuous (fun u : ℝ => ((x - u)^2 + y^2)^2) := by
    have h : Continuous (fun u : ℝ => (x - u)^2 + y^2) :=
      ((continuous_const.sub continuous_id).pow 2).add continuous_const
    exact h.pow 2
  have hne_plus : ∀ u : ℝ, ((x + u)^2 + y^2)^2 ≠ 0 := fun u => by
    have : 0 < ((x + u)^2 + y^2)^2 := by positivity
    exact ne_of_gt this
  have hne_minus : ∀ u : ℝ, ((x - u)^2 + y^2)^2 ≠ 0 := fun u => by
    have : 0 < ((x - u)^2 + y^2)^2 := by positivity
    exact ne_of_gt this
  have h_div_plus : Continuous (fun u : ℝ => (x + u) / ((x + u)^2 + y^2)^2) :=
    (continuous_const.add continuous_id).div h_plus_sq hne_plus
  have h_div_minus : Continuous (fun u : ℝ => (x - u) / ((x - u)^2 + y^2)^2) :=
    (continuous_const.sub continuous_id).div h_minus_sq hne_minus
  exact continuous_const.mul (h_div_plus.sub h_div_minus)

/-- ⭐ **PROVED — adaptive `18y/u³` bound on the derivative kernel.**
On the canonical adaptive region `2(1+|x|+y) ≤ T ≤ u`,
  `|k_z'(u)| ≤ 18 · y / u³`. -/
theorem abs_pairedCauchyImKernelDeriv_le_adaptive_18
    {x y T u : ℝ}
    (hy : 0 ≤ y)
    (hT : 2 * (1 + |x| + y) ≤ T)
    (hu : T ≤ u) :
    |pairedCauchyImKernelDeriv x y u| ≤ 18 * y / u^3 := by
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  -- u is large
  have hu_pos : 0 < u := by linarith
  have hu_pow_pos : (0 : ℝ) < u^3 := by positivity
  -- |x| ≤ u/2 (with strict slack)
  have h_x_le : |x| ≤ u / 2 := by linarith
  have h_x_lt_u : |x| < u := by linarith
  have h_sep_ge : u / 2 ≤ u - |x| := by linarith
  have h_add_ge : u ≤ u + |x| := by linarith
  have h_sep_pos : 0 < u - |x| := by linarith
  have h_add_pos : 0 < u + |x| := by linarith
  -- 1/(u − |x|)³ ≤ 8/u³
  have h_inv1 : 1 / (u - |x|)^3 ≤ 8 / u^3 := by
    have h_sep_pow_pos : (0 : ℝ) < (u - |x|)^3 := by positivity
    rw [div_le_div_iff₀ h_sep_pow_pos hu_pow_pos]
    have h_half_pos : (0 : ℝ) ≤ u / 2 := by linarith
    have h_pow_ge : (u / 2)^3 ≤ (u - |x|)^3 :=
      pow_le_pow_left₀ h_half_pos h_sep_ge 3
    nlinarith [h_pow_ge]
  -- 1/(u + |x|)³ ≤ 1/u³
  have h_inv2 : 1 / (u + |x|)^3 ≤ 1 / u^3 := by
    have h_add_pow_pos : (0 : ℝ) < (u + |x|)^3 := by positivity
    rw [div_le_div_iff₀ h_add_pow_pos hu_pow_pos]
    have h_pow_ge : u^3 ≤ (u + |x|)^3 :=
      pow_le_pow_left₀ (le_of_lt hu_pos) h_add_ge 3
    linarith
  -- Combine via the split envelope
  have h_split := abs_pairedCauchyImKernelDeriv_le_split hy h_x_lt_u
  have h_2y_nn : (0 : ℝ) ≤ 2 * y := by linarith
  calc |pairedCauchyImKernelDeriv x y u|
      ≤ 2 * y * (1 / (u - |x|)^3 + 1 / (u + |x|)^3) := h_split
    _ ≤ 2 * y * (8 / u^3 + 1 / u^3) :=
        mul_le_mul_of_nonneg_left (add_le_add h_inv1 h_inv2) h_2y_nn
    _ = 18 * y / u^3 := by
        have hu_pow_ne : u^3 ≠ 0 := ne_of_gt hu_pow_pos
        field_simp
        ring

/-- ⭐ **PROVED — pointwise identity for `-pairedCauchyImKernel`.**
Writes `-pairedCauchyImKernel x y u` as the explicit positive
combination `y · (1/((x-u)²+y²) + 1/((x+u)²+y²))`. -/
lemma neg_pairedCauchyImKernel_eq (x y u : ℝ) :
    -pairedCauchyImKernel x y u
      = y * (1 / ((x - u)^2 + y^2) + 1 / ((x + u)^2 + y^2)) := by
  unfold pairedCauchyImKernel
  ring

/-- 🌟🌟 **PROVED — paired Cauchy kernel continuous in `u` for UHP `z`.**
For `0 < z.im`, the map `u ↦ 1/(z - u) + 1/(z + u)` is continuous on ℝ,
since both denominators are non-vanishing. -/
lemma continuous_pairedCauchyKernel_u_of_im_pos
    {z : ℂ} (hz : 0 < z.im) :
    Continuous fun u : ℝ =>
      (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)) := by
  refine Continuous.add ?_ ?_
  · apply Continuous.div₀ continuous_const
    · exact continuous_const.sub Complex.continuous_ofReal
    · intro u
      exact complex_sub_real_ne_zero_of_im_pos hz u
  · apply Continuous.div₀ continuous_const
    · exact continuous_const.add Complex.continuous_ofReal
    · intro u
      exact complex_add_real_ne_zero_of_im_pos hz u

/-- 🌟🌟 **PROVED — paired Cauchy kernel norm `1/u²` decay.** For each
fixed `z`, eventually `‖1/(z-u) + 1/(z+u)‖ ≤ 4(‖z‖+1)/u²`. Proof: use
the cancellation identity `1/(z-u) + 1/(z+u) = 2z/(z²-u²)`
(`pairedCauchyKernel_eq_two_mul`), bound `‖z² - u²‖ ≥ u²/2` for `u`
large via reverse triangle, and conclude. -/
lemma norm_pairedCauchyKernel_le_const_div_sq_eventually
    (z : ℂ) :
    ∀ᶠ u : ℝ in Filter.atTop,
      ‖(1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))‖
        ≤ 4 * (‖z‖ + 1) / u^2 := by
  filter_upwards
    [Filter.eventually_ge_atTop (2 * (‖z‖ + 1)),
     Filter.eventually_gt_atTop (0 : ℝ)]
    with u hu_large hu_pos
  have h_z_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have h_u_pos_sq : 0 < u^2 := by positivity
  have h_2_zp1_nn : (0 : ℝ) ≤ 2 * (‖z‖ + 1) := by linarith
  have h_u_sq_ge : (2 * (‖z‖ + 1))^2 ≤ u^2 := by
    have := mul_self_le_mul_self h_2_zp1_nn hu_large
    nlinarith [this]
  have h_diff_bound : u^2 / 2 ≤ u^2 - ‖z‖^2 := by
    nlinarith [h_u_sq_ge, h_z_nn]
  have h_norm_u_sq : ‖((u : ℂ))^2‖ = u^2 := by
    have h_pow : ((u : ℂ))^2 = ((u^2 : ℝ) : ℂ) := by push_cast; ring
    rw [h_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg u)]
  have h_norm_z_sq : ‖z^2‖ = ‖z‖^2 := by
    rw [pow_two, pow_two, norm_mul]
  have h_rev_tri : u^2 - ‖z‖^2 ≤ ‖z^2 - (u : ℂ)^2‖ := by
    have h := norm_sub_norm_le ((u : ℂ)^2) (z^2)
    rw [h_norm_u_sq, h_norm_z_sq, ← norm_sub_rev] at h
    exact h
  have h_diff_lower : u^2 / 2 ≤ ‖z^2 - (u : ℂ)^2‖ :=
    le_trans h_diff_bound h_rev_tri
  have h_u_half_pos : 0 < u^2 / 2 := by linarith
  have h_diff_norm_pos : 0 < ‖z^2 - (u : ℂ)^2‖ :=
    lt_of_lt_of_le h_u_half_pos h_diff_lower
  have h_diff_ne : z^2 - (u : ℂ)^2 ≠ 0 := norm_pos_iff.mp h_diff_norm_pos
  have h_z_sq_ne : z^2 ≠ (u : ℂ)^2 := sub_ne_zero.mp h_diff_ne
  have h_kernel_eq :
      (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))
        = 2 * z / (z^2 - (u : ℂ)^2) := by
    have := pairedCauchyKernel_eq_two_mul u z h_z_sq_ne
    unfold pairedCauchyKernel at this
    exact this
  rw [h_kernel_eq, norm_div]
  have h_num_norm : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by
    rw [norm_mul]; simp
  rw [h_num_norm]
  have h_2z_nn : 0 ≤ 2 * ‖z‖ := by linarith
  calc 2 * ‖z‖ / ‖z^2 - (u : ℂ)^2‖
      ≤ 2 * ‖z‖ / (u^2 / 2) :=
        div_le_div_of_nonneg_left h_2z_nn h_u_half_pos h_diff_lower
    _ = 4 * ‖z‖ / u^2 := by field_simp; ring
    _ ≤ 4 * (‖z‖ + 1) / u^2 := by
        gcongr
        linarith

end OverflowResidueRH
