/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ArgumentPrinciple.ZetaCounts
import RiemannHypothesis.Reduction.BacklundCanonicalDivisor
import RiemannHypothesis.Xi.EntireXiMellinGrowth

/-!
# Direct argument-principle/Backlund route and comparison with Jensen

This file is the exact adapter from the direct classical route to the
canonical xi divisor.  The analytic work is split into a supplied
Riemann--von Mangoldt formula and a Backlund bound for the same term.  A
stronger interface fixes that term to the four-edge integral on the standard
rectangles.  Their combination yields the concrete
`ZetaBacklundTuringRemainderBound` used by the existing divisor bridge.

The last theorems compare the output with the unconditional theta--Mellin /
Jensen route.  The comparison is at the actual multiplicity-bearing divisor,
not merely at an abstract count: both routes construct the same proposition
`EntireXiPullbackCanonicalZeroDistribution` for the already fixed xi
occurrence type.

This module proves the safe-height-to-all-height transfer but does not
construct the residue identities or the explicit Backlund estimate.  No claim
about RH is made.
-/

namespace OverflowResidueRH

/-- The exact zeta slab increment is the canonical positive-height xi
occurrence slab cardinality.  This combines the multiplicity-preserving
xi--zeta equivalence with the half-open endpoint convention on both sides. -/
theorem canonicalPositiveHeightOccurrenceSlabCard_eq_zetaWeightedZeroCountInHeightSlab
    {A B : Real} (hAB : A <= B) :
    canonicalPositiveHeightOccurrenceSlabCard A B =
      ZetaRectangle.zetaWeightedZeroCountInHeightSlab A B := by
  rw [canonicalPositiveHeightOccurrenceSlabCard_eq_sub hAB]
  unfold ZetaRectangle.zetaWeightedZeroCountInHeightSlab
  rw [canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount,
    canonicalPositiveHeightOccurrenceCount_eq_zetaWeightedZeroCount]

/-- A rectangle argument-principle formula computes the exact canonical xi
slab cardinality, including analytic multiplicity. -/
theorem ZetaRectangle.ArgumentPrincipleFormula.argumentIndex_eq_canonicalSlabCard
    {R : ZetaRectangle} (F : R.ArgumentPrincipleFormula) :
    F.argumentIndex =
      (canonicalPositiveHeightOccurrenceSlabCard R.bottom R.top : Int) := by
  rw [F.formula]
  congr 1
  exact
    (canonicalPositiveHeightOccurrenceSlabCard_eq_zetaWeightedZeroCountInHeightSlab
      R.bottom_lt_top.le).symm

/-- The explicit boundary integral is therefore `2*pi*I` times the exact
canonical multiplicity-bearing xi slab count.  Unlike a bare integer field,
the left side is the fixed four-edge interval integral of `zeta' / zeta`. -/
theorem
    ZetaRectangle.ArgumentPrincipleFormula.rectangleLogDerivIntegral_eq_canonicalSlabCard
    {R : ZetaRectangle} (F : R.ArgumentPrincipleFormula) :
    R.rectangleLogDerivIntegral =
      twoPiI * (canonicalPositiveHeightOccurrenceSlabCard
        R.bottom R.top : Complex) := by
  calc
    R.rectangleLogDerivIntegral =
        twoPiI * (F.argumentIndex : Complex) := F.realizesBoundaryIndex
    _ = twoPiI * (canonicalPositiveHeightOccurrenceSlabCard
          R.bottom R.top : Complex) := by
      rw [F.argumentIndex_eq_canonicalSlabCard]
      norm_cast

/-- The exact residue identity itself, without the legacy integer-index
wrapper, evaluates the rectangle integral against the canonical xi slab
cardinality. -/
theorem ZetaRectangle.ResidueIdentity.rectangleLogDerivIntegral_eq_canonicalSlabCard
    {R : ZetaRectangle} (H : R.ResidueIdentity) :
    R.rectangleLogDerivIntegral =
      twoPiI * (canonicalPositiveHeightOccurrenceSlabCard
        R.bottom R.top : Complex) := by
  rw [H.rectangleLogDerivIntegral_eq]
  congr 1
  norm_cast
  exact
    (canonicalPositiveHeightOccurrenceSlabCard_eq_zetaWeightedZeroCountInHeightSlab
      R.bottom_lt_top.le).symm

/-- A proved argument-principle/Riemann--von Mangoldt formula together with a
Backlund estimate for its explicit argument term gives the concrete
`O(log T)` bound for the actual zeta-counting remainder.

The maximum of the two thresholds is used, so neither input is silently
strengthened. -/
noncomputable def
    ZetaRiemannVonMangoldtArgumentFormula.toBacklundTuringRemainderBound
    (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    ZetaBacklundTuringRemainderBound where
  threshold := max F.threshold B.threshold
  threshold_ge_two_pi := by
    exact le_trans F.threshold_ge_two_pi (by
      exact_mod_cast Nat.le_max_left F.threshold B.threshold)
  C := B.C
  D := B.D
  C_nonneg := B.C_nonneg
  D_nonneg := B.D_nonneg
  remainder_bound := by
    intro T hT
    unfold zetaZeroCountingRemainder
    exact B.count_sub_smooth_bound hT

/-- The fixed standard-rectangle residue formula and a Backlund estimate on
that same explicit boundary term extend from safe heights to every large
height.  Safe heights immediately below and above `T` bracket the monotone
weighted count; the smooth-main-term increments across the two unit windows
are `O(log T)` by the proved density estimate.

This adapter closes the endpoint issue at zero ordinates.  Its two arguments
remain exactly the genuinely missing analytic theorems: the standard
rectangle residue identities and the Backlund bound for their explicit
four-edge term. -/
noncomputable def
    ZetaRectangle.ZetaStandardRectangleResidueFormula.toBacklundTuringRemainderBound
    {A : Real} (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    ZetaBacklundTuringRemainderBound where
  threshold := F.threshold + 2
  threshold_ge_two_pi := by
    have hnat : F.threshold <= F.threshold + 2 := by omega
    exact le_trans F.threshold_ge_two_pi (by exact_mod_cast hnat)
  C := B.C + 1
  D := B.D + B.C + 1
  C_nonneg := by linarith [B.C_nonneg]
  D_nonneg := by linarith [B.C_nonneg, B.D_nonneg]
  remainder_bound := by
    intro T hT
    unfold zetaZeroCountingRemainder
    have hT' : (F.threshold : Real) + 2 <= T := by
      exact_mod_cast hT
    have hT_two_pi : 2 * Real.pi <= T := by
      linarith [F.threshold_ge_two_pi]
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_two_pi
    have hT_one : 1 <= T := by
      have hpi := Real.pi_gt_three
      linarith
    obtain ⟨L, hTsubL, hLT, hLgood⟩ :=
      ZetaRectangle.exists_zetaGoodHeight_between
        (A := T - 1) (B := T)
          (by linarith [Real.pi_gt_three]) (by linarith)
    obtain ⟨U, hTU, hUTadd, hUgood⟩ :=
      ZetaRectangle.exists_zetaGoodHeight_between
        (A := T) (B := T + 1) hT_pos (by linarith)
    have hLF : (F.threshold : Real) <= L := by linarith
    have hUF : (F.threshold : Real) <= U := by linarith
    have hL_two_pi : 2 * Real.pi <= L :=
      le_trans F.threshold_ge_two_pi hLF
    have hU_two_pi : 2 * Real.pi <= U :=
      le_trans F.threshold_ge_two_pi hUF
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_two_pi
    have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_two_pi
    have hcountLTNat :=
      zetaWeightedZeroCountUpToHeight_mono (le_of_lt hLT)
    have hcountTUNat :=
      zetaWeightedZeroCountUpToHeight_mono (le_of_lt hTU)
    have hcountLT :
        (zetaWeightedZeroCountUpToHeight L : Real) <=
          (zetaWeightedZeroCountUpToHeight T : Real) := by
      exact_mod_cast hcountLTNat
    have hcountTU :
        (zetaWeightedZeroCountUpToHeight T : Real) <=
          (zetaWeightedZeroCountUpToHeight U : Real) := by
      exact_mod_cast hcountTUNat
    have hremL :=
      B.count_sub_smooth_bound_at_good_height hLF hLgood
    have hremU :=
      B.count_sub_smooth_bound_at_good_height hUF hUgood
    have hmainLT :=
      smoothZeroCountingN0_sub_le_width_mul_density
        hL_two_pi (le_of_lt hLT)
    have hmainTU :=
      smoothZeroCountingN0_sub_le_width_mul_density
        hT_two_pi (le_of_lt hTU)
    have hcoef : (1 / (2 * Real.pi) : Real) <= 1 := by
      rw [div_le_iff₀ (by positivity : (0 : Real) < 2 * Real.pi)]
      linarith [Real.pi_gt_three]
    have hlogT_nonneg : 0 <= Real.log T :=
      Real.log_nonneg hT_one
    have hlogU_nonneg : 0 <= Real.log U := by
      apply Real.log_nonneg
      linarith [hU_two_pi, Real.pi_gt_three]
    have hrhoT : zeroDensityRho T <= Real.log T := by
      calc
        zeroDensityRho T <= |zeroDensityRho T| := le_abs_self _
        _ <= (1 / (2 * Real.pi)) * Real.log T :=
          zeroDensityRho_abs_le_log_div_two_pi_of_ge_two_pi hT_two_pi
        _ <= 1 * Real.log T :=
          mul_le_mul_of_nonneg_right hcoef hlogT_nonneg
        _ = Real.log T := one_mul _
    have hrhoU : zeroDensityRho U <= Real.log U := by
      calc
        zeroDensityRho U <= |zeroDensityRho U| := le_abs_self _
        _ <= (1 / (2 * Real.pi)) * Real.log U :=
          zeroDensityRho_abs_le_log_div_two_pi_of_ge_two_pi hU_two_pi
        _ <= 1 * Real.log U :=
          mul_le_mul_of_nonneg_right hcoef hlogU_nonneg
        _ = Real.log U := one_mul _
    have hwidthLT_nonneg : 0 <= T - L := by linarith
    have hwidthLT_le_one : T - L <= 1 := by linarith
    have hwidthTU_nonneg : 0 <= U - T := by linarith
    have hwidthTU_le_one : U - T <= 1 := by linarith
    have hrhoT_nonneg : 0 <= zeroDensityRho T :=
      zeroDensityRho_nonneg_of_ge_two_pi hT_two_pi
    have hrhoU_nonneg : 0 <= zeroDensityRho U :=
      zeroDensityRho_nonneg_of_ge_two_pi hU_two_pi
    have hmainLTlog :
        smoothZeroCountingN0 T - smoothZeroCountingN0 L <=
          Real.log T := by
      calc
        smoothZeroCountingN0 T - smoothZeroCountingN0 L <=
            (T - L) * zeroDensityRho T := hmainLT
        _ <= 1 * zeroDensityRho T :=
          mul_le_mul_of_nonneg_right hwidthLT_le_one hrhoT_nonneg
        _ <= Real.log T := by simpa using hrhoT
    have hmainTUlog :
        smoothZeroCountingN0 U - smoothZeroCountingN0 T <=
          Real.log U := by
      calc
        smoothZeroCountingN0 U - smoothZeroCountingN0 T <=
            (U - T) * zeroDensityRho U := hmainTU
        _ <= 1 * zeroDensityRho U :=
          mul_le_mul_of_nonneg_right hwidthTU_le_one hrhoU_nonneg
        _ <= Real.log U := by simpa using hrhoU
    have hU_le_twoT : U <= 2 * T := by linarith
    have hlogU_le : Real.log U <= Real.log T + 1 := by
      have hlog_mono : Real.log U <= Real.log (2 * T) :=
        Real.log_le_log hU_pos hU_le_twoT
      have hlog_mul : Real.log (2 * T) = Real.log 2 + Real.log T := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hT_pos)]
      have hlog2 : Real.log 2 <= 1 := by
        linarith [Real.log_two_lt_d9]
      rw [hlog_mul] at hlog_mono
      linarith
    have hlogL_le : Real.log L <= Real.log T :=
      Real.log_le_log hL_pos (le_of_lt hLT)
    have hremL' :
        |(zetaWeightedZeroCountUpToHeight L : Real) -
            smoothZeroCountingN0 L| <=
          B.C * Real.log T + B.D := by
      exact le_trans hremL (by
        have := mul_le_mul_of_nonneg_left hlogL_le B.C_nonneg
        linarith)
    have hremU' :
        |(zetaWeightedZeroCountUpToHeight U : Real) -
            smoothZeroCountingN0 U| <=
          B.C * Real.log T + (B.D + B.C) := by
      exact le_trans hremU (by
        have := mul_le_mul_of_nonneg_left hlogU_le B.C_nonneg
        linarith)
    rw [abs_le]
    constructor
    · have hnegL := neg_le_abs
          ((zetaWeightedZeroCountUpToHeight L : Real) -
            smoothZeroCountingN0 L)
      have hLlower :
          smoothZeroCountingN0 L -
              (zetaWeightedZeroCountUpToHeight L : Real) <=
            B.C * Real.log T + B.D := by
        linarith
      have hlowerCore :
          smoothZeroCountingN0 T -
              (zetaWeightedZeroCountUpToHeight T : Real) <=
            (B.C + 1) * Real.log T + B.D := by
        linarith [hcountLT, hmainLTlog]
      linarith [B.C_nonneg]
    · have hUupper := le_abs_self
          ((zetaWeightedZeroCountUpToHeight U : Real) -
            smoothZeroCountingN0 U)
      have hUbound :
          (zetaWeightedZeroCountUpToHeight U : Real) -
              smoothZeroCountingN0 U <=
            B.C * Real.log T + (B.D + B.C) := by
        linarith
      linarith [hcountTU, hmainTUlog, hlogU_le]

/-- The completed explicit standard-rectangle/Backlund input supplies the
same canonical xi zero-distribution package as the abstract remainder route. -/
theorem
    ZetaRectangle.ZetaStandardRectangleResidueFormula.toCanonicalZeroDistribution
    {A : Real} (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    EntireXiPullbackCanonicalZeroDistribution :=
  (F.toBacklundTuringRemainderBound B).toCanonicalZeroDistribution

/-- The explicit standard-rectangle/Backlund construction and the
unconditional theta--Mellin/Jensen construction land in the same canonical
divisor proposition. -/
theorem
    standardRectangleBacklund_zeroDistribution_eq_thetaJensen
    {A : Real} (F : ZetaRectangle.ZetaStandardRectangleResidueFormula A)
    (B : ZetaRectangle.ZetaStandardRectangleBacklundBound F) :
    F.toCanonicalZeroDistribution B =
      entireXiPullbackCanonicalZeroDistributionFromTheta := by
  apply Subsingleton.elim

/-- The direct argument-principle plus Backlund route supplies the exact
canonical xi zero-distribution package. -/
theorem
    ZetaRiemannVonMangoldtArgumentFormula.toCanonicalZeroDistribution
    (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    EntireXiPullbackCanonicalZeroDistribution :=
  (F.toBacklundTuringRemainderBound B).toCanonicalZeroDistribution

/-- Precise route comparison: the conditional direct contour/Backlund route
and the unconditional theta--Mellin/Jensen route land in the same canonical
xi-divisor proposition.  Equality is proof irrelevance; the substantive
comparison is that both sides refer to the same fixed occurrence divisor and
analytic multiplicities, established by the slab theorem above. -/
theorem
    argumentPrincipleBacklund_zeroDistribution_eq_thetaJensen
    (F : ZetaRiemannVonMangoldtArgumentFormula)
    (B : ZetaBacklundArgumentBound F) :
    F.toCanonicalZeroDistribution B =
      entireXiPullbackCanonicalZeroDistributionFromTheta := by
  apply Subsingleton.elim

end OverflowResidueRH
