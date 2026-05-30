/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import RiemannHypothesis.XiDecomposition.Model
import RiemannHypothesis.ZeroCounting.SmoothMainTerm

/-!
# ExplicitFormula.Stieltjes

The Stieltjes / fluctuation-measure data behind the explicit-formula decomposition
`Λ[Ξ] = model + error`. The fluctuation `S = N − N₀` is built from a discrete zero count and
a smooth model; bundling it with an anti-Herglotz model and a tail identity gives the
per-window `ZeroCountingFluctuationBound`, assembled adaptively into the
`XiZeroCountingFluctuationFamily`. Identity content only.

## Main declarations

* `discreteZeroCounting` — finite weighted zero count `∑ mult_j · [Z_j ≤ u]`.
* `FluctuationMeasureData` — the `dS = dN − dN₀` input bundle.
* `OrderedFluctuationMeasureData` — `FluctuationMeasureData` with monotone `Z`
  (was `Phase1IBP.OrderedFluctuationMeasureData`).
* `smoothCountingPrimitive` — `S(T,X) = ∫_T^X ρ` (was `Phase1IBP.smoothCountingPrimitive`).
* `StieltjesTailIdentity` — abstract `error = tail` on a region.
* `ZeroCountingFluctuationBound` — atomic per-window error/model margin data.
* `XiZeroCountingFluctuationFamily` — adaptive family of per-window bounds.
* `firstTenRiemannZeroOrdinates`, `unitMultiplicity` — concrete numerical inputs.
* `canonicalXiPullbackZeroContribution` — `Λ[Ξ]` as a named zero contribution.
-/

namespace OverflowResidueRH

open Filter Topology

/-- 📦 **`StieltjesTailIdentity`** — the `error` contribution equals a named `tail`
on a region. -/
structure StieltjesTailIdentity
    (error : ℂ → ℂ) (region : ℂ → Prop) where
  tail : ℂ → ℂ
  eq_error : ∀ z : ℂ, region z → error z = tail z

/-- **Zero-counting fluctuation bound.** Atomic per-window data:

* `S` — the zero-counting fluctuation `N(u) − N₀(u)` (carried for
  documentation; not used in the proof);
* `model`, `error` — the per-window decomposition `Λ[Ξ] = model + error`
  contributions;
* `region` — the (typically adaptive) UHP subregion;
* `modelAnti` — the model is globally anti-Herglotz;
* `error_eq_S_tail` — an abstract `StieltjesTailIdentity`: the `error`
  contribution equals some named `tail` on the region.
* `margin` — the empirical-ratio inequality `|Im error z| ≤ −Im model z`
  on the region.
-/
structure ZeroCountingFluctuationBound where
  S : ℝ → ℝ
  model : ℂ → ℂ
  error : ℂ → ℂ
  region : ℂ → Prop
  modelAnti : AntiHerglotzUHP model
  error_eq_S_tail : StieltjesTailIdentity error region
  margin :
    ∀ z : ℂ, region z → 0 < z.im →
      |(error z).im| ≤ -(model z).im

/-- **Xi zero-counting fluctuation family.** A sequence of
`ZeroCountingFluctuationBound`s indexed by an adaptive window, with the
regions matching `gammaCutoffRegion (γ_{M(n)}) 2` and per-window
decompositions of `Λ[Ξ]`. -/
structure XiZeroCountingFluctuationFamily where
  bound : ℕ → ZeroCountingFluctuationBound
  gamma : ℕ → ℝ
  N : ℕ → ℕ
  M : ℕ → ℕ
  gamma_tendsto : Tendsto (fun n => gamma (M n)) atTop atTop
  bound_region :
    ∀ n : ℕ, (bound n).region = gammaCutoffRegion (gamma (M n)) 2
  bound_decomp :
    ∀ n : ℕ, ∀ z : ℂ,
      gammaCutoffRegion (gamma (M n)) 2 z →
        logDerivativeResponse XiPullback z =
          (bound n).model z + (bound n).error z

/-- **Discrete weighted zero count** `∑_{j<n} mult_j · [Z_j ≤ u]`. -/
noncomputable def discreteZeroCounting
    (Z : ℕ → ℝ) (mult : ℕ → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  (Finset.range n).sum
    (fun j => if Z j ≤ u then (mult j : ℝ) else 0)

/-- **Concrete fluctuation function** `S = N − N₀` from a zero list
and the smooth model. -/
noncomputable def concreteFluctuation
    (Z : ℕ → ℝ) (mult : ℕ → ℕ) (n : ℕ) (N₀ : ℝ → ℝ) (u : ℝ) : ℝ :=
  discreteZeroCounting Z mult n u - N₀ u

/-- **Fluctuation measure data.** Packages the inputs to the signed-measure construction
`dS = dN − dN₀` together with the function-level fluctuation `S : ℝ → ℝ`. -/
structure FluctuationMeasureData where
  Z : ℕ → ℝ
  mult : ℕ → ℕ
  n : ℕ
  N₀ : ℝ → ℝ
  S : ℝ → ℝ
  S_eq : ∀ u : ℝ, S u = concreteFluctuation Z mult n N₀ u

/-- **First ten Riemann zero ordinates** (the positive imaginary parts of the first ten
nontrivial zeros of ζ), used as concrete numerical inputs. -/
noncomputable def firstTenRiemannZeroOrdinates : Fin 10 → ℝ
  | ⟨0, _⟩ => 14.1347251417346937904572519836
  | ⟨1, _⟩ => 21.0220396387715549926284795939
  | ⟨2, _⟩ => 25.0108575801456887632137909926
  | ⟨3, _⟩ => 30.4248761258595132103118975306
  | ⟨4, _⟩ => 32.9350615877391896906623689641
  | ⟨5, _⟩ => 37.5861781588256712572177634807
  | ⟨6, _⟩ => 40.9187190121474951873981269146
  | ⟨7, _⟩ => 43.3270732809149995194961221654
  | ⟨8, _⟩ => 48.0051508811671597279424727494
  | ⟨9, _⟩ => 49.7738324776723021819167846786

/-- All-ones multiplicity: simple zeros, as verified for the first
10⁶⁺ Riemann zeros. -/
def unitMultiplicity : ℕ → ℕ := fun _ => 1

/-- **Canonical `Λ[Ξ]` zero contribution** — the critical-line pullback log derivative
exposed as a named zero contribution. -/
noncomputable def canonicalXiPullbackZeroContribution : ℂ → ℂ :=
  logDerivativeResponse XiPullback

/-- **Smooth counting primitive** `S(T,X) = ∫_T^X ρ`. -/
noncomputable def smoothCountingPrimitive (T X : ℝ) : ℝ :=
  ∫ u in T..X, zeroDensityRho u

/-- 📦 **`OrderedFluctuationMeasureData`** — a `FluctuationMeasureData` whose zero
ordinates `Z` are monotone. -/
structure OrderedFluctuationMeasureData extends FluctuationMeasureData where
  mono_Z : Monotone Z

/-- **Discrete counting primitive** for the zero list, clipped to `[T, X]`:
  `N_{T,X}(D) = Σ_{j < n : T ≤ Z_j ≤ X} mult_j`. -/
noncomputable def discreteCountingPrimitive
    (D : FluctuationMeasureData) (T X : ℝ) : ℝ :=
  ∑ j ∈ Finset.range D.n,
    if T ≤ D.Z j ∧ D.Z j ≤ X then (D.mult j : ℝ) else 0

/-- **PROVED — concrete xi-facing `FluctuationMeasureData`** from a zero list,
multiplicity, and count against the smooth model `smoothZeroCountingN0`. -/
noncomputable def FluctuationMeasureData.ofXiSmooth
    (Z : ℕ → ℝ) (mult : ℕ → ℕ) (n : ℕ) :
    FluctuationMeasureData where
  Z := Z
  mult := mult
  n := n
  N₀ := smoothZeroCountingN0
  S := fun u => concreteFluctuation Z mult n smoothZeroCountingN0 u
  S_eq := fun _ => rfl

/-- Extension to `ℕ → ℝ` (zero for index ≥ 10), as expected by
`FluctuationMeasureData.Z`. -/
noncomputable def riemannZeroOrdinatesExt : ℕ → ℝ :=
  fun n => if h : n < 10 then firstTenRiemannZeroOrdinates ⟨n, h⟩ else 0

/-- 📦 **`DzeroStartsAfter`** — every zero ordinate of `Dzero` lies strictly above `γ`. -/
structure DzeroStartsAfter
    (Dzero : OrderedFluctuationMeasureData) (γ : ℝ) : Prop where
  z_gt_gamma : ∀ i : ℕ, γ < Dzero.toFluctuationMeasureData.Z i

/-- 📦 **`LowFirstZeroGapNoAtoms`** — no zero ordinate of `Dzero` lies in `[11, 14]`. -/
structure LowFirstZeroGapNoAtoms
    (Dzero : OrderedFluctuationMeasureData) : Prop where
  no_atoms :
    ∀ i, Dzero.toFluctuationMeasureData.Z i ∉ Set.Icc (11 : ℝ) 14

/-- ⭐ **PROVED — xi zero-counting fluctuation family ⟹ adaptive error-margin
hypothesis.** -/
def XiZeroCountingFluctuationFamily.toXiAdaptiveErrorMarginHypothesis
    (F : XiZeroCountingFluctuationFamily) :
    XiAdaptiveErrorMarginHypothesis where
  gamma := F.gamma
  N := F.N
  M := F.M
  model := fun n => (F.bound n).model
  error := fun n => (F.bound n).error
  gamma_tendsto := F.gamma_tendsto
  decomp := F.bound_decomp
  modelAnti := fun n => (F.bound n).modelAnti
  errorMargin := fun n z hreg hz =>
    (F.bound n).margin z (by rw [F.bound_region n]; exact hreg) hz

/-- **Turing-style `S`-bound.** The realistic external analytic
hypothesis on the zero-counting fluctuation:
  `|S(u)| ≤ C·log u + D`  for `u ≥ lower`. -/
structure TuringStyleSBound where
  S : ℝ → ℝ
  C : ℝ
  D : ℝ
  lower : ℝ
  bound : ∀ u : ℝ, lower ≤ u → |S u| ≤ C * Real.log u + D

/-- **Closed-form S-error bound** at `(y, T)`:
  `closedFormSErrorBound y T := (y / T²) · ((17/2)·log T + 9/4)`.

This is the `(C = 1/2, D = 18)` specialization of the integration-by-parts
estimate
  `8C·y·log T / T² + DC·y · (log T / (2T²) + 1 / (4T²))`,
collapsed to a single closed form via
  `8·C = 4`, `D·C = 9`, then collecting log and constant terms. -/
noncomputable def closedFormSErrorBound (y T : ℝ) : ℝ :=
  (y / T^2) * ((17 / 2) * Real.log T + 9 / 4)

/-- **Finite fluctuation primitive**:
  `S(T, X) := N(X) − S_smooth(X)` (discrete count minus smooth integral). -/
noncomputable def finiteFluctuationPrimitive
    (D : OrderedFluctuationMeasureData) (T X : ℝ) : ℝ :=
  discreteCountingPrimitive D.toFluctuationMeasureData T X
    - smoothCountingPrimitive T X

/-- ⭐ **PROVED — concrete xi-facing `FluctuationMeasureData`** for the
first 10 Riemann zeros (multiplicity 1) against the §13 smooth model
`smoothZeroCountingN0`. -/
noncomputable def firstTenRiemannZerosFluctuationData : FluctuationMeasureData :=
  FluctuationMeasureData.ofXiSmooth
    riemannZeroOrdinatesExt unitMultiplicity 10

/-- 🌟🌟🌟 **PROVED — finite Stieltjes decompositions pass to the
limit.**

This is the abstract limit step behind the Stieltjes explicit formula:
if finite Hadamard/zero contributions `A F` converge to `Z`, finite
tails `Tail F` converge to `L`, and each finite stage decomposes as
`A F = M + Tail F`, then the limiting contribution decomposes as
`Z = M + L`. -/
theorem stieltjes_limit_identity_of_finite_decompositions
    {ι : Type} {A Tail : Finset ι → ℂ} {Z M L : ℂ}
    (hA : Tendsto A Filter.atTop (𝓝 Z))
    (hTail : Tendsto Tail Filter.atTop (𝓝 L))
    (hEq : ∀ F : Finset ι, A F = M + Tail F) :
    Z = M + L := by
  have hA_model :
      Tendsto (fun F : Finset ι => M + Tail F) Filter.atTop (𝓝 Z) :=
    hA.congr' (Filter.Eventually.of_forall fun F => hEq F)
  have hModel :
      Tendsto (fun F : Finset ι => M + Tail F) Filter.atTop (𝓝 (M + L)) :=
    tendsto_const_nhds.add hTail
  exact tendsto_nhds_unique hA_model hModel

end OverflowResidueRH
