/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiOrderOneGrowth

/-!
# The unconditional logarithmic upper indicator supplied by the xi estimate

The proved theta--Mellin boundary estimate gives more than an unspecified
`O(r log r)` constant.  Retaining the final dyadic interpolation shows

`log ‖Xi(z)‖ ≤ (A / log 2) r log r + A r + A₀`.

Consequently the normalized upper indicator on the `r log r` scale is at
most the constant `A / log 2` in every direction.  This is an *upper*
indicator only.  No matching lower asymptotic, angular formula, ordinary
finite exponential type, or exact classical indicator is claimed here.
-/

open Metric Real Set Complex Filter
open scoped ComplexConjugate

namespace OverflowResidueRH

/-- The leading coefficient in the sharpened `r log r` envelope. -/
noncomputable def EntireXiPullbackDyadicBoundaryGrowthData.rLogRRate
    (H : EntireXiPullbackDyadicBoundaryGrowthData) : ℝ :=
  H.A / Real.log 2

/-- The direct dyadic interpolation, before absorbing lower-order terms,
has leading coefficient exactly `A / log 2`. -/
theorem EntireXiPullbackDyadicBoundaryGrowthData.log_norm_le_rLogREnvelope
    (H : EntireXiPullbackDyadicBoundaryGrowthData) (z : ℂ)
    (hz : (2 : ℝ) ^ H.lower ≤ ‖z‖) :
    Real.log ‖EntireXiPullback z‖ ≤
      H.rLogRRate * ‖z‖ * Real.log ‖z‖ + H.A * ‖z‖ + H.A₀ := by
  let r : ℝ := ‖z‖
  have hr1 : 1 ≤ r := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ H.lower :=
      one_le_pow₀ (by norm_num)
    exact hp.trans hz
  obtain ⟨n, hnlow, hnup⟩ := exists_nat_pow_near hr1
    (by norm_num : (1 : ℝ) < 2)
  have hlower_n : H.lower ≤ n := by
    by_contra hnot
    have hnH : n + 1 ≤ H.lower :=
      Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hnot)
    have hpows : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ H.lower :=
      pow_le_pow_right₀ (by norm_num) hnH
    linarith
  let q : ℝ := H.A * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n + H.A₀
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact add_nonneg
      (mul_nonneg (mul_nonneg H.A_nonneg (by positivity)) (by positivity))
      H.A₀_nonneg
  have houter_pos : 0 < entireXiPullbackJensenOuterRadius n := by
    dsimp [entireXiPullbackJensenOuterRadius,
      entireXiPullbackJensenInnerRadius]
    positivity
  have hzclosed : z ∈ closedBall entireXiPullbackJensenCenter
      (entireXiPullbackJensenOuterRadius n) := by
    rw [mem_closedBall]
    calc
      dist z entireXiPullbackJensenCenter ≤ dist z 0 +
          dist 0 entireXiPullbackJensenCenter := dist_triangle _ _ _
      _ = r + 1 / 2 := by
        simp [r, entireXiPullbackJensenCenter, dist_zero_right]
      _ ≤ entireXiPullbackJensenOuterRadius n := by
        dsimp [entireXiPullbackJensenOuterRadius,
          entireXiPullbackJensenInnerRadius]
        rw [pow_succ] at hnup
        nlinarith
  have hmax : ‖EntireXiPullback z‖ ≤ Real.exp q := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball EntireXiPullback_differentiable.diffContOnCl
    · intro w hw
      apply H.boundary_norm_le n hlower_n w
      rw [frontier_ball _ houter_pos.ne'] at hw
      exact hw
    · rwa [closure_ball _ houter_pos.ne']
  have hlog : Real.log ‖EntireXiPullback z‖ ≤ q := by
    by_cases hzero : EntireXiPullback z = 0
    · simpa [hzero] using hq_nonneg
    · have hnormpos : 0 < ‖EntireXiPullback z‖ := norm_pos_iff.mpr hzero
      have := Real.log_le_log hnormpos hmax
      simpa using this
  have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((2 : ℝ) ^ n) ≤ Real.log r :=
    Real.log_le_log (by positivity) hnlow
  have hn_log : (n : ℝ) ≤ Real.log r / Real.log 2 := by
    apply (le_div_iff₀ hlog_two).2
    simpa [Real.log_pow] using hlog_pow
  have hindex : ((n + 1 : ℕ) : ℝ) ≤ Real.log r / Real.log 2 + 1 := by
    push_cast
    linarith
  have hindex_nonneg : 0 ≤ Real.log r / Real.log 2 + 1 := by
    have : 0 ≤ Real.log r := Real.log_nonneg hr1
    positivity
  have hscale : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (Real.log r / Real.log 2 + 1) * r :=
    mul_le_mul hindex hnlow (by positivity) hindex_nonneg
  have hmain : H.A * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      H.rLogRRate * r * Real.log r + H.A * r := by
    calc
      H.A * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n =
          H.A * (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) := by ring
      _ ≤ H.A * ((Real.log r / Real.log 2 + 1) * r) :=
        mul_le_mul_of_nonneg_left hscale H.A_nonneg
      _ = H.rLogRRate * r * Real.log r + H.A * r := by
        dsimp [EntireXiPullbackDyadicBoundaryGrowthData.rLogRRate]
        ring
  change Real.log ‖EntireXiPullback z‖ ≤
    H.rLogRRate * r * Real.log r + H.A * r + H.A₀
  exact hlog.trans (by dsimp [q]; linarith)

/-! ## The genuine ray-limsup indicator and its exact symmetries -/

/-- The complex ray used by the indicator definitions. -/
noncomputable def complexRay (θ r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

theorem complexRay_add_pi (θ r : ℝ) :
    complexRay (θ + Real.pi) r = -complexRay θ r := by
  unfold complexRay
  rw [show (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem star_complexRay (θ r : ℝ) :
    star (complexRay θ r) = complexRay (-θ) r := by
  unfold complexRay
  change conj ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · simp
  · apply congrArg Complex.exp
    simp

/-- The normalized logarithmic modulus on one ray. -/
noncomputable def rLogRRayQuotient (f : ℂ → ℂ) (θ r : ℝ) : ℝ :=
  Real.log ‖f (complexRay θ r)‖ / (r * Real.log r)

/-- The literal `r log r` ray indicator as an `EReal` limsup.  Using an
extended-real codomain records the true limsup object without silently
assuming finiteness. -/
noncomputable def rLogRRayIndicator (f : ℂ → ℂ) (θ : ℝ) : EReal :=
  limsup (fun r : ℝ ↦ (rLogRRayQuotient f θ r : EReal)) atTop

theorem entireXiPullback_ray_norm_add_pi (θ r : ℝ) :
    ‖EntireXiPullback (complexRay (θ + Real.pi) r)‖ =
      ‖EntireXiPullback (complexRay θ r)‖ := by
  rw [complexRay_add_pi, entireXiPullback_neg]

theorem entireXiPullback_ray_norm_neg (θ r : ℝ) :
    ‖EntireXiPullback (complexRay (-θ) r)‖ =
      ‖EntireXiPullback (complexRay θ r)‖ := by
  have h := EntireXiPullback_schwarz
    (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds)
    (complexRay θ r)
  rw [star_complexRay] at h
  rw [h, norm_star]

theorem entireXiPullback_rLogRRayQuotient_add_pi (θ r : ℝ) :
    rLogRRayQuotient EntireXiPullback (θ + Real.pi) r =
      rLogRRayQuotient EntireXiPullback θ r := by
  simp only [rLogRRayQuotient, entireXiPullback_ray_norm_add_pi]

theorem entireXiPullback_rLogRRayQuotient_neg (θ r : ℝ) :
    rLogRRayQuotient EntireXiPullback (-θ) r =
      rLogRRayQuotient EntireXiPullback θ r := by
  simp only [rLogRRayQuotient, entireXiPullback_ray_norm_neg]

/-- Evenness gives exact pi-periodicity of the xi ray indicator. -/
theorem entireXiPullback_rLogRRayIndicator_add_pi (θ : ℝ) :
    rLogRRayIndicator EntireXiPullback (θ + Real.pi) =
      rLogRRayIndicator EntireXiPullback θ := by
  apply Filter.limsup_congr
  exact Filter.Eventually.of_forall fun r ↦ by
    rw [entireXiPullback_rLogRRayQuotient_add_pi]

/-- Schwarz symmetry gives exact reflection symmetry of the xi ray
indicator. -/
theorem entireXiPullback_rLogRRayIndicator_neg (θ : ℝ) :
    rLogRRayIndicator EntireXiPullback (-θ) =
      rLogRRayIndicator EntireXiPullback θ := by
  apply Filter.limsup_congr
  exact Filter.Eventually.of_forall fun r ↦ by
    rw [entireXiPullback_rLogRRayQuotient_neg]

/-- A rigorous upper-indicator package on the natural `r log r` scale.
The angle is exposed even when the proved profile is constant, so stronger
future angular estimates can use the same interface. -/
structure RLogRUpperIndicatorData (f : ℂ → ℂ) : Type where
  upper : ℝ → ℝ
  upper_nonneg : ∀ θ, 0 ≤ upper θ
  bound : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
    ∀ r : ℝ, R ≤ r →
      Real.log ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (upper θ + ε) * r * Real.log r

/-- An upper profile remains valid after any pointwise nonnegative
enlargement.  In particular, upper-indicator data alone cannot identify an
exact indicator: it deliberately contains no matching lower estimate. -/
def RLogRUpperIndicatorData.mono
    {f : ℂ → ℂ} (H : RLogRUpperIndicatorData f) (g : ℝ → ℝ)
    (hg : ∀ θ, H.upper θ ≤ g θ) : RLogRUpperIndicatorData f where
  upper := g
  upper_nonneg θ := (H.upper_nonneg θ).trans (hg θ)
  bound θ ε hε := by
    obtain ⟨R, hR, hbound⟩ := H.bound θ ε hε
    refine ⟨R, hR, fun r hr ↦ (hbound r hr).trans ?_⟩
    have hr0 : 0 ≤ r := zero_le_one.trans (hR.trans hr)
    have hlog0 : 0 ≤ Real.log r := Real.log_nonneg (hR.trans hr)
    have hcoef : H.upper θ + ε ≤ g θ + ε := by
      simpa [add_comm] using add_le_add_right (hg θ) ε
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hr0) hlog0

/-- An eventual epsilon-upper profile bounds the literal extended-real
ray limsup by the epsilon-enlarged coefficient. -/
theorem RLogRUpperIndicatorData.rLogRRayIndicator_le_add
    {f : ℂ → ℂ} (H : RLogRUpperIndicatorData f)
    (θ ε : ℝ) (hε : 0 < ε) :
    rLogRRayIndicator f θ ≤ (H.upper θ + ε : ℝ) := by
  obtain ⟨R, hR, hbound⟩ := H.bound θ ε hε
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (max R (Real.exp 1))] with r hr
  have hrR : R ≤ r := (le_max_left R (Real.exp 1)).trans hr
  have hexp : Real.exp 1 ≤ r := (le_max_right R (Real.exp 1)).trans hr
  have hrpos : 0 < r := (Real.exp_pos 1).trans_le hexp
  have hlogpos : 0 < Real.log r := by
    have hrone : 1 < r :=
      (lt_trans (by norm_num : (1 : ℝ) < 2) Real.exp_one_gt_two).trans_le hexp
    exact Real.log_pos hrone
  have hdenpos : 0 < r * Real.log r := mul_pos hrpos hlogpos
  have hb := hbound r hrR
  have hq : rLogRRayQuotient f θ r ≤ H.upper θ + ε := by
    apply (div_le_iff₀ hdenpos).2
    simpa [rLogRRayQuotient, complexRay, mul_assoc] using hb
  exact_mod_cast hq

/-- Removing epsilon after first proving finiteness gives the precise
one-sided limsup inequality. -/
theorem RLogRUpperIndicatorData.rLogRRayIndicator_le
    {f : ℂ → ℂ} (H : RLogRUpperIndicatorData f) (θ : ℝ) :
    rLogRRayIndicator f θ ≤ (H.upper θ : ℝ) := by
  let x := rLogRRayIndicator f θ
  have hfinite : x ≠ ⊤ := by
    have h : x ≤ (H.upper θ + 1 : ℝ) :=
      H.rLogRRayIndicator_le_add θ 1 (by norm_num)
    intro hx
    rw [hx] at h
    exact EReal.coe_ne_top (H.upper θ + 1) (top_le_iff.mp h)
  change x ≤ (H.upper θ : ℝ)
  by_cases hbot : x = ⊥
  · simp [hbot]
  · rw [← EReal.coe_toReal hfinite hbot]
    apply EReal.coe_le_coe_iff.mpr
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := H.rLogRRayIndicator_le_add θ ε hε
    have hreal := EReal.toReal_le_toReal h hbot (EReal.coe_ne_top _)
    simpa only [← EReal.coe_add, EReal.toReal_coe] using hreal

/-- The actual theta--Mellin data gives a constant upper indicator with
leading coefficient `A / log 2`. -/
noncomputable def
    EntireXiPullbackDyadicBoundaryGrowthData.toRLogRUpperIndicatorData
    (H : EntireXiPullbackDyadicBoundaryGrowthData) :
    RLogRUpperIndicatorData EntireXiPullback where
  upper := fun _ ↦ H.rLogRRate
  upper_nonneg := fun _ ↦ div_nonneg H.A_nonneg
    (Real.log_pos (by norm_num)).le
  bound θ ε hε := by
    let T : ℝ := (H.A + H.A₀) / ε
    let R : ℝ := max ((2 : ℝ) ^ H.lower) (Real.exp (max 1 T))
    refine ⟨R, ?_, ?_⟩
    · exact le_trans (Real.one_le_exp (zero_le_one.trans (le_max_left 1 T)))
        (le_max_right _ _)
    · intro r hr
      have hbase : (2 : ℝ) ^ H.lower ≤ r :=
        (le_max_left _ _).trans hr
      have hexp : Real.exp (max 1 T) ≤ r :=
        (le_max_right _ _).trans hr
      have hr1 : 1 ≤ r := by
        exact (Real.one_le_exp (zero_le_one.trans (le_max_left 1 T))).trans hexp
      have hr0 : 0 ≤ r := zero_le_one.trans hr1
      have hlog : max 1 T ≤ Real.log r := by
        have := Real.log_le_log (Real.exp_pos _) hexp
        simpa using this
      have hT : T ≤ Real.log r := (le_max_right 1 T).trans hlog
      have hcoeff : H.A + H.A₀ ≤ ε * Real.log r := by
        simpa [mul_comm] using (div_le_iff₀ hε).mp hT
      have hA₀ : H.A₀ ≤ H.A₀ * r := by
        nlinarith [H.A₀_nonneg]
      have hlower : H.A * r + H.A₀ ≤ ε * r * Real.log r := by
        have hmul := mul_le_mul_of_nonneg_right hcoeff hr0
        nlinarith
      have hpoint := H.log_norm_le_rLogREnvelope
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp]
        simp [abs_of_nonneg hr0]
      rw [hnorm] at hpoint
      have henv := hpoint hbase
      exact henv.trans (by nlinarith)

/-- Unconditional `r log r` upper-indicator data for the centered xi
pullback.  This is the sharpest indicator statement supplied by the current
proved estimates; it is not an exact angular indicator asymptotic. -/
noncomputable def entireXiPullback_rLogRUpperIndicatorData :
    RLogRUpperIndicatorData EntireXiPullback :=
  entireXiPullbackThetaDyadicBoundaryGrowthData
    |>.toRLogRUpperIndicatorData

/-- The unconditional theta--Mellin estimate bounds the actual ray limsup,
not just a separately packaged eventual inequality. -/
theorem entireXiPullback_rLogRRayIndicator_le_rLogRRate (θ : ℝ) :
    rLogRRayIndicator EntireXiPullback θ ≤
      (entireXiPullbackThetaDyadicBoundaryGrowthData.rLogRRate : ℝ) :=
  entireXiPullback_rLogRUpperIndicatorData.rLogRRayIndicator_le θ

/-- The exact leading profile predicted by complex Stirling plus the
completed-zeta functional equation in the pullback coordinate
`s = 1/2 + I z`. -/
noncomputable def entireXiPullbackExpectedRLogRProfile (θ : ℝ) : ℝ :=
  |Real.sin θ| / 2

theorem entireXiPullbackExpectedRLogRProfile_neg (θ : ℝ) :
    entireXiPullbackExpectedRLogRProfile (-θ) =
      entireXiPullbackExpectedRLogRProfile θ := by
  simp [entireXiPullbackExpectedRLogRProfile]

theorem entireXiPullbackExpectedRLogRProfile_add_pi (θ : ℝ) :
    entireXiPullbackExpectedRLogRProfile (θ + Real.pi) =
      entireXiPullbackExpectedRLogRProfile θ := by
  simp [entireXiPullbackExpectedRLogRProfile, Real.sin_add_pi]

/-- Exact `r log r` indicator data means equality with a finite real profile,
not merely an eventual one-sided estimate. -/
structure RLogRExactIndicatorData (f : ℂ → ℂ) : Type where
  profile : ℝ → ℝ
  indicator_eq : ∀ θ,
    rLogRRayIndicator f θ = (profile θ : EReal)

/-- The exact directional xi target.  This proposition is deliberately not
asserted: proving it requires complex Stirling estimates and matching zeta
bounds that are not in the imported Mathlib API. -/
def EntireXiPullbackExactRLogRIndicator : Prop :=
  ∀ θ : ℝ, rLogRRayIndicator EntireXiPullback θ =
    (entireXiPullbackExpectedRLogRProfile θ : EReal)

end OverflowResidueRH
