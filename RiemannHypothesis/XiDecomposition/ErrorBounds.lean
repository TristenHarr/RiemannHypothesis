/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.XiDecomposition.Residual
import RiemannHypothesis.XiDecomposition.Model

/-!
# XiDecomposition.ErrorBounds

The residual-error side of the `Λ[Ξ] = model + error` decomposition. Defines the residual
`xiResidualError M z := logDerivativeResponse XiPullback z − M.model z` of a
`CloudDensityTailModelDecomposition`, and proves the per-point margin inequality the
reduction consumes: at any point where the model is anti-Herglotz and the error's imaginary
part is dominated by the model's negative margin, `Im(error) ≤ −Im(model)`. Identity content
only.

## Main declarations

* `xiResidualError` — the canonical residual `Λ[Ξ] − model`.
* `errorMargin_at_XiPullback_zero_of_decomp` — the per-point error-margin inequality.
-/

namespace OverflowResidueRH

/-- **Canonical residual error.** The unique `error` for which
`Λ[Ξ] z = M.model z + error z` holds globally and definitionally. -/
noncomputable def xiResidualError
    (M : CloudDensityTailModelDecomposition) : ℂ → ℂ :=
  fun z => logDerivativeResponse XiPullback z - M.model z

/-- **Algebra at a zero of `XiPullback`.** If `Λ[Ξ] z = M.model z + error z`
holds and `M.model` is anti-Herglotz on the UHP, then at any UHP zero of
`XiPullback` the totalization `Λ[Ξ] ρ = 0` forces
`|Im(error ρ)| = −Im(M.model ρ)`, hence the margin inequality holds with
equality. This is the structural lemma that lets the analytic
hypotheses skip the zero case without going through the totalization. -/
theorem errorMargin_at_XiPullback_zero_of_decomp
    {M : CloudDensityTailModelDecomposition}
    {error : ℂ → ℂ}
    (hmodelAnti : AntiHerglotzUHP M.model)
    (hdecomp : ∀ z : ℂ,
      logDerivativeResponse XiPullback z = M.model z + error z)
    {z : ℂ}
    (hz : 0 < z.im)
    (hzero : XiPullback z = 0) :
    |(error z).im| ≤ -(M.model z).im := by
  have hΛ0 : logDerivativeResponse XiPullback z = 0 :=
    logDerivativeResponse_eq_zero_at_zero hzero
  have hsum : M.model z + error z = 0 := by
    calc
      M.model z + error z = logDerivativeResponse XiPullback z := by
        rw [hdecomp z]
      _ = 0 := hΛ0
  have him : (error z).im = -(M.model z).im := by
    have h := congrArg Complex.im hsum
    simp [Complex.add_im] at h
    linarith
  have hnonneg : 0 ≤ -(M.model z).im := by
    have hm := hmodelAnti z hz
    linarith
  rw [him]
  exact le_of_eq (abs_of_nonneg hnonneg)

/-- ⭐ **PROVED — decomposition is definitional for the canonical
residual.** -/
theorem xiResidualError_decomp
    (M : CloudDensityTailModelDecomposition) (z : ℂ) :
    logDerivativeResponse XiPullback z =
      M.model z + xiResidualError M z := by
  unfold xiResidualError
  ring

end OverflowResidueRH
