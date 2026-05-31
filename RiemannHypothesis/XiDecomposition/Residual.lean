/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.CauchyKernel.Basic
import RiemannHypothesis.CauchyKernel.FiniteCloud
import RiemannHypothesis.CauchyKernel.SmoothTail
import RiemannHypothesis.ZeroCounting.SmoothMainTerm

/-!
# XiDecomposition.Residual

The smooth density-tail model data and the finite-cloud / paired-kernel building blocks
that feed the residual side of the `Λ[Ξ] = model + error` decomposition. A smooth tail model
is an integral of a paired Cauchy kernel against a density; the bundles here carry the
anti-Herglotz property of the tail and the convergence / majorant data of its finite
partials. Identity content only.

## Main declarations

* `cloudModel` — finite cloud sum `∑ 1/(z−γ) + 1/(z+γ)`.
* `pairedCauchyComplexKernelTrue` — the derivative kernel `1/(z−u)² − 1/(z+u)²`.
* `complexDensityTailPartial` — finite complex tail integral `∫ K_u(z)·S(u) du`.
* `smoothDensityTailModelPartial` — finite smooth-density tail partial.
* `SmoothDensityTailModelData` — anti-Herglotz tail model bundle.
* `SmoothDensityTailFiniteAntiData` — finite-window anti-Herglotz data.
* `SmoothDensityTailModelConvergesUHP` — UHP-restricted convergence package.
* `SmoothDensityTailMajorantDataUHP` — UHP-restricted majorant data.
-/

open Filter Topology

namespace OverflowResidueRH

/-- **Finite cloud model** at `z`: `∑_γ (1/(z−γ) + 1/(z+γ))` over a real zero list. -/
noncomputable def cloudModel (zeros : List ℝ) (z : ℂ) : ℂ :=
  (zeros.map fun (g : ℝ) => 1 / (z - (g : ℂ)) + 1 / (z + (g : ℂ))).sum

/-- **True paired-Cauchy derivative kernel** `1/(z−u)² − 1/(z+u)²`. -/
noncomputable def pairedCauchyComplexKernelTrue (u : ℝ) (z : ℂ) : ℂ :=
  1 / (z - (u : ℂ))^2 - 1 / (z + (u : ℂ))^2

/-- **Finite complex tail partial** `∫_T^X kernel u z · S(u) du`. -/
noncomputable def complexDensityTailPartial
    (kernel : ℝ → ℂ → ℂ) (S : ℝ → ℝ) (T X : ℝ) (z : ℂ) : ℂ :=
  ∫ u in T..X, kernel u z * (S u : ℂ)

/-- **Finite smooth-density tail partial** `∫_T^X ρ(u)·(1/(z−u) + 1/(z+u)) du`. -/
noncomputable def smoothDensityTailModelPartial
    (ρ : ℝ → ℝ) (T X : ℝ) : ℂ → ℂ :=
  fun z : ℂ =>
    ∫ u in T..X,
      ((ρ u : ℂ) *
        ((1 : ℂ) / (z - (u : ℂ)) +
         (1 : ℂ) / (z + (u : ℂ))))

/-- 📦 **`SmoothDensityTailModelData`** — a candidate smooth tail model together with its
anti-Herglotz property on the UHP. -/
structure SmoothDensityTailModelData where
  tailModel : ℂ → ℂ
  tailAnti  : AntiHerglotzUHP tailModel

/-- 📦 **`SmoothDensityTailFiniteAntiData ρ T`** — each finite partial
`smoothDensityTailModelPartial ρ T X` is anti-Herglotz for `X ≥ T`. -/
structure SmoothDensityTailFiniteAntiData
    (ρ : ℝ → ℝ) (T : ℝ) : Prop where
  finiteAnti :
    ∀ X, T ≤ X → AntiHerglotzUHP (smoothDensityTailModelPartial ρ T X)

/-- 📦 **`SmoothDensityTailModelConvergesUHP ρ T`** — UHP-restricted convergence package.
Like `SmoothDensityTailModelConverges` but with convergence required only for `z` with
`0 < z.im`. Outside UHP, `tailModel` is free (typically 0). -/
structure SmoothDensityTailModelConvergesUHP
    (ρ : ℝ → ℝ) (T : ℝ) where
  tailModel : ℂ → ℂ
  tendsto   : ∀ z : ℂ, 0 < z.im →
    Tendsto
      (fun X : ℝ => smoothDensityTailModelPartial ρ T X z)
      Filter.atTop (𝓝 (tailModel z))

/-- 📦 **`SmoothDensityTailMajorantDataUHP ρ T`** — UHP-restricted sibling of
`SmoothDensityTailMajorantData`. All four fields are quantified over `0 < z.im` to avoid the
real-`z` pole non-integrability. -/
structure SmoothDensityTailMajorantDataUHP
    (ρ : ℝ → ℝ) (T : ℝ) where
  majorant : ℂ → ℝ → ℝ
  majorant_intervalIntegrable :
    ∀ z X, 0 < z.im → T ≤ X →
      IntervalIntegrable (majorant z) MeasureTheory.volume T X
  majorant_converges :
    ∀ z, 0 < z.im → ∃ L : ℝ,
      Tendsto (fun X : ℝ => ∫ u in T..X, majorant z u)
        Filter.atTop (𝓝 L)
  integrand_intervalIntegrable :
    ∀ z X, 0 < z.im → T ≤ X →
      IntervalIntegrable
        (fun u =>
          (ρ u : ℂ) *
            ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
        MeasureTheory.volume T X
  norm_bound_eventually :
    ∀ z, 0 < z.im → ∀ᶠ u in Filter.atTop,
      ‖(ρ u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))‖
        ≤ majorant z u

/-- **Finite paired cloud from a real zero list** `z ↦ ∑_u (1/(z−u) + 1/(z+u))`. -/
noncomputable def pairedFiniteCloudFromZeros
    (us : List ℝ) : ℂ → ℂ :=
  fun z : ℂ =>
    (us.map (fun u : ℝ =>
      (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).sum

/-- **Cloud + density-tail model decomposition.** Pairs a concrete
finite cloud (`zeros` list) with an abstract `densityTail : ℂ → ℂ`
whose `-Im` is dominated by the CLV rational lower bound on the
canonical adaptive `A = 2` region.

The combined model `model z = cloudModel zeros z + densityTail z` has
`-Im(model z) ≥ cloudImNegSum zeros z.re z.im + smoothTailRationalLowerBoundAbs z.re z.im T`,
which is the SDP target for each slab. -/
structure CloudDensityTailModelDecomposition where
  zeros : List ℝ
  densityTail : ℂ → ℂ
  /-- The density tail's `-Im` is bounded below by the CLV rational
  expression on the adaptive region. Discharged in Lean by CLV's
  `smoothTailRationalLowerBoundAbs_ge_22_15` chain once a concrete
  `densityTail` is plugged in (or assumed for the SDP step). -/
  densityTailRationalLB :
    ∀ z : ℂ, ∀ T : ℝ, 2 * Real.pi ≤ T → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        smoothTailRationalLowerBoundAbs z.re z.im T ≤ -(densityTail z).im

/-- The concrete `model` of a `CloudDensityTailModelDecomposition`. -/
noncomputable def CloudDensityTailModelDecomposition.model
    (M : CloudDensityTailModelDecomposition) : ℂ → ℂ :=
  fun z => cloudModel M.zeros z + M.densityTail z

/-- ⭐ **PROVED — `cloudModel` is anti-Herglotz on the upper half-plane.**
Direct list induction over `zeros` using `paired_cauchy_kernel_im_nonpos_at`
per element. -/
theorem cloudModel_im_nonpos (zeros : List ℝ) {z : ℂ} (hz : 0 < z.im) :
    (cloudModel zeros z).im ≤ 0 := by
  unfold cloudModel
  induction zeros with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Complex.add_im]
    have h1 : ((1 : ℂ) / (z - (g : ℂ)) + (1 : ℂ) / (z + (g : ℂ))).im ≤ 0 :=
      paired_cauchy_kernel_im_nonpos_at z g hz
    linarith

/-- ⭐ **PROVED — smooth density integrand has Im ≤ 0 on UHP.**
For `ρ u ≥ 0` and `z.im > 0`:
  `Im[(ρ u : ℂ) · (1/(z-u) + 1/(z+u))] = ρ u · Im[…] ≤ 0`. -/
lemma smoothDensityTail_integrand_im_nonpos
    (ρ : ℝ → ℝ) (T u : ℝ) {z : ℂ}
    (hTu : T ≤ u)
    (hρ : ∀ v, T ≤ v → 0 ≤ ρ v)
    (hz : 0 < z.im) :
    (((ρ u : ℂ) *
        ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im) ≤ 0 := by
  have hρu : 0 ≤ ρ u := hρ u hTu
  -- The paired kernel at z is exactly `pairedCauchyKernel u z`.
  have hk_eq : (1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))
             = pairedCauchyKernel u z := rfl
  have hk : ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))).im ≤ 0 := by
    rw [hk_eq]
    exact pairedCauchyKernel_im_nonpos_at z u hz
  -- Im of (real : ℂ) · w = real · w.im
  have him_eq :
      (((ρ u : ℂ) *
        ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im)
        = ρ u * ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))).im := by
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [him_eq]
  exact mul_nonpos_of_nonneg_of_nonpos hρu hk

/-- **Trivial massive-margin density tail.** `-i · 100·z.im` so its
`-Im` is `100·z.im`, which trivially dominates any reasonable
`smoothTailRationalLowerBoundAbs` on the admissible region. -/
noncomputable def linearDensityTail100 : ℂ → ℂ :=
  fun z => -Complex.I * ((100 * z.im : ℝ) : ℂ)

/-- ⭐ **PROVED — finite cloud anti-Herglotz.** Direct wrapper around
`positive_paired_cloud_antiHerglotz`. -/
theorem pairedFiniteCloudFromZeros_antiHerglotz (us : List ℝ) :
    AntiHerglotzUHP (pairedFiniteCloudFromZeros us) :=
  positive_paired_cloud_antiHerglotz us

/-- 🌟🌟 **PROVED — `(smoothDensityTailModelPartial ρ T X z).im ≤ 0`**
for `T ≤ X`, `0 < z.im`, and `ρ ≥ 0` on `[T, ∞)`. Routes Im through
the integral via `Complex.imCLM.intervalIntegral_comp_comm`, then
applies `intervalIntegral.integral_nonneg` to the negation. -/
lemma smoothDensityTailModelPartial_im_nonpos
    (ρ : ℝ → ℝ) (T X : ℝ) {z : ℂ}
    (hTX : T ≤ X) (hz : 0 < z.im)
    (hρ_nonneg : ∀ u, T ≤ u → 0 ≤ ρ u)
    (hInt :
      IntervalIntegrable
        (fun u =>
          (ρ u : ℂ) *
            ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
        MeasureTheory.volume T X) :
    (smoothDensityTailModelPartial ρ T X z).im ≤ 0 := by
  unfold smoothDensityTailModelPartial
  -- Pull `.im` inside the integral via Complex.imCLM commutation
  have h_imCLM_comm := Complex.imCLM.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) (a := T) (b := X) hInt
  -- Both sides written with Complex.imCLM, then simp to .im
  have him_eq :
      (∫ u in T..X,
        (ρ u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im
        =
      ∫ u in T..X,
        ((ρ u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im := by
    simpa [Complex.imCLM_apply] using h_imCLM_comm.symm
  rw [him_eq]
  -- Apply nonnegativity to the negation
  have h_neg_nonneg :
      0 ≤ ∫ u in T..X,
        -(((ρ u : ℂ) *
            ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im) := by
    apply intervalIntegral.integral_nonneg hTX
    intro u hu
    have hTu : T ≤ u := hu.1
    have hpt := smoothDensityTail_integrand_im_nonpos ρ T u hTu hρ_nonneg hz
    linarith
  have h_int_neg :
      (∫ u in T..X,
        -(((ρ u : ℂ) *
            ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im))
        =
      -(∫ u in T..X,
        ((ρ u : ℂ) *
          ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im) :=
    intervalIntegral.integral_neg
  linarith

/-- 🌟🌟 **PROVED — UHP pointwise smooth tail convergence from
majorant.** Sibling of §CCXXXVII's `smoothDensityTailModel_converges_at`
restricted to UHP `z`. -/
theorem smoothDensityTailModel_converges_at_UHP
    (ρ : ℝ → ℝ) (T : ℝ)
    (H : SmoothDensityTailMajorantDataUHP ρ T)
    (z : ℂ) (hz : 0 < z.im) :
    ∃ L : ℂ,
      Tendsto
        (fun X : ℝ => smoothDensityTailModelPartial ρ T X z)
        Filter.atTop (𝓝 L) := by
  rcases H.majorant_converges z hz with ⟨LM, hLM⟩
  exact improperComplexIntegralConverges_of_normMajorant
    (f := fun u =>
      (ρ u : ℂ) *
        ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
    (M := H.majorant z) (T := T) (LM := LM)
    (fun X hTX => H.integrand_intervalIntegrable z X hz hTX)
    (fun X hTX => H.majorant_intervalIntegrable z X hz hTX)
    hLM
    (H.norm_bound_eventually z hz)

/-- ⭐ **PROVED — `-Im(linearDensityTail100 z) = 100·z.im`.** -/
lemma linearDensityTail100_neg_im (z : ℂ) :
    -(linearDensityTail100 z).im = 100 * z.im := by
  unfold linearDensityTail100
  simp [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]

/-- ⭐ **PROVED — `-(cloudModel zeros z).im = cloudImNegSum zeros x y`**
at `z = x + i·y`. List induction over `zeros` reducing to the paired
single-pole identity `paired_cauchy_kernel_im_eq`. -/
theorem cloudModel_neg_im (zeros : List ℝ) (x y : ℝ) :
    -(cloudModel zeros ((x : ℂ) + (y : ℂ) * Complex.I)).im
      = cloudImNegSum zeros x y := by
  induction zeros with
  | nil =>
    simp [cloudModel, cloudImNegSum]
  | cons g rest ih =>
    have hL :
        cloudModel (g :: rest) ((x : ℂ) + (y : ℂ) * Complex.I)
          = (1 / (((x : ℂ) + (y : ℂ) * Complex.I) - (g : ℂ))
             + 1 / (((x : ℂ) + (y : ℂ) * Complex.I) + (g : ℂ)))
            + cloudModel rest ((x : ℂ) + (y : ℂ) * Complex.I) := by
      simp [cloudModel, List.map_cons, List.sum_cons]
    have hR :
        cloudImNegSum (g :: rest) x y
          = (y / ((x - g)^2 + y^2) + y / ((x + g)^2 + y^2))
            + cloudImNegSum rest x y := by
      simp [cloudImNegSum, List.map_cons, List.sum_cons]
    rw [hL, hR, Complex.add_im]
    have h_single := paired_cauchy_kernel_im_eq x y g
    have h_dist :
        -y * (1 / ((x - g)^2 + y^2) + 1 / ((x + g)^2 + y^2))
          = -(y / ((x - g)^2 + y^2) + y / ((x + g)^2 + y^2)) := by ring
    linarith [h_single, h_dist, ih]

/-- ⭐ **PROVED — `linearDensityTail100` discharges the rational LB obligation.** -/
theorem linearDensityTail100_rationalLB :
    ∀ z : ℂ, ∀ T : ℝ, 2 * Real.pi ≤ T → 0 < z.im →
      2 * (1 + |z.re| + z.im) ≤ T →
        smoothTailRationalLowerBoundAbs z.re z.im T
          ≤ -(linearDensityTail100 z).im := by
  intro z T hT2pi hy hreg
  rw [linearDensityTail100_neg_im]
  exact smoothTailRationalLowerBoundAbs_le_100y hT2pi hy hreg

/-- 🌟🌟🌟 **PROVED — `SmoothDensityTailFiniteAntiData` from
nonnegative ρ + finite-window integrability.** Each finite partial
`smoothDensityTailModelPartial ρ T X` is anti-Herglotz on UHP. -/
theorem smoothDensityTailFiniteAntiData_of_nonneg
    (ρ : ℝ → ℝ) (T : ℝ)
    (hρ_nonneg : ∀ u, T ≤ u → 0 ≤ ρ u)
    (hInt :
      ∀ X z, T ≤ X → 0 < z.im →
        IntervalIntegrable
          (fun u =>
            (ρ u : ℂ) *
              ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ))))
          MeasureTheory.volume T X) :
    SmoothDensityTailFiniteAntiData ρ T where
  finiteAnti := by
    intro X hTX z hz
    exact smoothDensityTailModelPartial_im_nonpos
      ρ T X hTX hz hρ_nonneg (hInt X z hTX hz)

/-- 🌟🌟🌟 **PROVED — `SmoothDensityTailModelConvergesUHP` from
majorant data.** Uses `Classical.choose` on the UHP pointwise
existence theorem, with `tailModel z := 0` outside UHP. -/
noncomputable def smoothDensityTailModelConvergesUHP_of_majorant
    (ρ : ℝ → ℝ) (T : ℝ)
    (H : SmoothDensityTailMajorantDataUHP ρ T) :
    SmoothDensityTailModelConvergesUHP ρ T where
  tailModel := fun z =>
    if hz : 0 < z.im then
      Classical.choose (smoothDensityTailModel_converges_at_UHP ρ T H z hz)
    else 0
  tendsto := by
    intro z hz
    have hExists := smoothDensityTailModel_converges_at_UHP ρ T H z hz
    have htail_val :
        (if hz' : 0 < z.im then
            Classical.choose
              (smoothDensityTailModel_converges_at_UHP ρ T H z hz')
          else 0)
          = Classical.choose hExists := by
      rw [dif_pos hz]
    rw [htail_val]
    exact Classical.choose_spec hExists

/-- 🌟🌟🌟 **PROVED — `SmoothDensityTailModelData` from UHP convergence
+ finite anti.** UHP-friendly sibling of §CCXXXV's
`smoothDensityTailModelData_of_converges`. -/
noncomputable def smoothDensityTailModelData_of_converges_UHP
    (ρ : ℝ → ℝ) (T : ℝ)
    (C : SmoothDensityTailModelConvergesUHP ρ T)
    (Hfinite : SmoothDensityTailFiniteAntiData ρ T) :
    SmoothDensityTailModelData where
  tailModel := C.tailModel
  tailAnti  := by
    apply AntiHerglotzUHP.of_eventual_pointwise_tendsto_UHP
      (F := fun X => smoothDensityTailModelPartial ρ T X)
    · filter_upwards [Filter.eventually_ge_atTop T] with X hTX
      exact Hfinite.finiteAnti X hTX
    · exact C.tendsto

end OverflowResidueRH
