/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.EntireXiLogNormGrowth

/-!
# An explicit order-one logarithmic growth bound for xi

The unconditional theta--Mellin estimate first produces a dyadic boundary
bound of size `exp (A (n + 1) 2^n + A₀)`.  The earlier maximum-modulus bridge
only retained the consequence that the logarithmic norm is `o(‖z‖²)` from
above.  This file keeps the sharper radial information.

If `2^n ≤ r < 2^(n+1)`, then

`n + 1 ≤ log r / log 2 + 1`.

Maximum modulus therefore gives an explicit `O(r log r)` upper bound, with
constants read directly from the dyadic data.  This is the standard
order-at-most-one scale for the Riemann xi function; no claim of finite
exponential type is made.
-/

open Metric Real Set

namespace OverflowResidueRH

/-- Concrete data for a one-sided order-one logarithmic norm bound.  The
predicate is written with exposed constants so it can be reused by Jensen,
Nevanlinna, or finite-order interfaces without unpacking asymptotic notation.
-/
structure OrderOneLogNormUpperGrowthData (f : ℂ → ℂ) : Type where
  C : ℝ
  C₀ : ℝ
  R : ℝ
  C_nonneg : 0 ≤ C
  C₀_nonneg : 0 ≤ C₀
  one_le_R : 1 ≤ R
  bound : ∀ z : ℂ, R ≤ ‖z‖ →
    Real.log ‖f z‖ ≤ C * ‖z‖ * (Real.log ‖z‖ + 1) + C₀

/-- The explicit radial rate obtained from dyadic boundary-growth data. -/
noncomputable def EntireXiPullbackDyadicBoundaryGrowthData.orderOneRate
    (H : EntireXiPullbackDyadicBoundaryGrowthData) : ℝ :=
  H.A * (1 / Real.log 2 + 1)

/-- Maximum modulus converts the dyadic xi boundary estimate into an explicit
radial `O(r log r)` logarithmic norm bound. -/
theorem EntireXiPullbackDyadicBoundaryGrowthData.log_norm_le_orderOne
    (H : EntireXiPullbackDyadicBoundaryGrowthData) (z : ℂ)
    (hz : (2 : ℝ) ^ H.lower ≤ ‖z‖) :
    Real.log ‖EntireXiPullback z‖ ≤
      H.orderOneRate * ‖z‖ * (Real.log ‖z‖ + 1) + H.A₀ := by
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
  have hlog_r_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlog_pow : Real.log ((2 : ℝ) ^ n) ≤ Real.log r :=
    Real.log_le_log (by positivity) hnlow
  have hn_log : (n : ℝ) ≤ Real.log r / Real.log 2 := by
    apply (le_div_iff₀ hlog_two).2
    simpa [Real.log_pow] using hlog_pow
  have hindex : ((n + 1 : ℕ) : ℝ) ≤ Real.log r / Real.log 2 + 1 := by
    push_cast
    linarith
  have hinv_nonneg : 0 ≤ 1 / Real.log (2 : ℝ) := by positivity
  have hshape : Real.log r / Real.log 2 + 1 ≤
      (1 / Real.log 2 + 1) * (Real.log r + 1) := by
    calc
      Real.log r / Real.log 2 + 1 =
          (1 / Real.log 2) * Real.log r + 1 := by ring
      _ ≤ (1 / Real.log 2) * Real.log r + 1 +
          (1 / Real.log 2 + Real.log r) :=
        le_add_of_nonneg_right (add_nonneg hinv_nonneg hlog_r_nonneg)
      _ = (1 / Real.log 2 + 1) * (Real.log r + 1) := by ring
  have hindex_nonneg : 0 ≤ Real.log r / Real.log 2 + 1 :=
    add_nonneg (div_nonneg hlog_r_nonneg hlog_two.le) zero_le_one
  have hscale : ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (1 / Real.log 2 + 1) * (Real.log r + 1) * r := by
    calc
      ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
          (Real.log r / Real.log 2 + 1) * r :=
        mul_le_mul hindex hnlow (by positivity) hindex_nonneg
      _ ≤ ((1 / Real.log 2 + 1) * (Real.log r + 1)) * r :=
        mul_le_mul_of_nonneg_right hshape (by positivity)
  have hmain : H.A * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      H.orderOneRate * r * (Real.log r + 1) := by
    calc
      H.A * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n =
          H.A * (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) := by ring
      _ ≤ H.A * ((1 / Real.log 2 + 1) * (Real.log r + 1) * r) :=
        mul_le_mul_of_nonneg_left hscale H.A_nonneg
      _ = H.orderOneRate * r * (Real.log r + 1) := by
        dsimp [EntireXiPullbackDyadicBoundaryGrowthData.orderOneRate]
        ring
  change Real.log ‖EntireXiPullback z‖ ≤
    H.orderOneRate * r * (Real.log r + 1) + H.A₀
  apply hlog.trans
  dsimp [q]
  linarith

/-- Package the explicit pointwise theorem as reusable order-one growth data.
-/
noncomputable def
    EntireXiPullbackDyadicBoundaryGrowthData.toOrderOneLogNormUpperGrowthData
    (H : EntireXiPullbackDyadicBoundaryGrowthData) :
    OrderOneLogNormUpperGrowthData EntireXiPullback where
  C := H.orderOneRate
  C₀ := H.A₀
  R := (2 : ℝ) ^ H.lower
  C_nonneg := mul_nonneg H.A_nonneg (by
    have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    positivity)
  C₀_nonneg := H.A₀_nonneg
  one_le_R := one_le_pow₀ (by norm_num)
  bound := H.log_norm_le_orderOne

/-- The actual centered Riemann xi pullback has an unconditional explicit
one-sided `O(r log r)` logarithmic norm bound. -/
noncomputable def entireXiPullback_orderOneLogNormUpperGrowthData :
    OrderOneLogNormUpperGrowthData EntireXiPullback :=
  entireXiPullbackThetaDyadicBoundaryGrowthData
    |>.toOrderOneLogNormUpperGrowthData

end OverflowResidueRH
