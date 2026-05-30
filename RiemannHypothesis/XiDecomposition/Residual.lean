/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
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

end OverflowResidueRH
