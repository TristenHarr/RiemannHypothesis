/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import RiemannHypothesis.XiDecomposition.Model
import RiemannHypothesis.XiDecomposition.Residual
import RiemannHypothesis.ZeroCounting.SmoothMainTerm
import RiemannHypothesis.CauchyKernel.Basic
import RiemannHypothesis.CauchyKernel.FiniteCloud
import RiemannHypothesis.CauchyKernel.SmoothTail
import RiemannHypothesis.ExplicitFormula.IntegrationByParts
import RiemannHypothesis.ExplicitFormula.MidHeightRegion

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

/-- **First-zero direct-band model-margin certificate.** A slot for a
sharper error formula on a slab `[A, B] ⊆ [2π, γ₁)`. The crucial
difference from `FiniteSlabModelMarginCertificate` is the
function-valued `errorBound : ℂ → ℝ`, which can target a concrete
integral expression against `-N₀(u)` rather than the generic
`(C·log u + D)`-envelope. -/
structure FirstZeroDirectBandCertificate where
  A : ℝ
  B : ℝ
  gamma1 : ℝ
  A_ge_two_pi : 2 * Real.pi ≤ A
  A_le_B : A ≤ B
  B_lt_gamma1 : B < gamma1
  model : ℂ → ℂ
  errorBound : ℂ → ℝ
  cert :
    ∀ z : ℂ, ∀ T : ℝ,
      A ≤ T → T ≤ B →
      0 < z.im → 2 * (1 + |z.re| + z.im) ≤ T →
        errorBound z ≤ -(model z).im

/-- **Trivial `errorBound` candidate** for `FirstZeroDirectBandCertificate`:
the model's own `-Im` value. With this choice the cert reduces to
`le_refl`, and the entire analytic content moves to
`lowTErrorControlled error (firstZeroDirectErrorBoundCandidate M)`. -/
noncomputable def firstZeroDirectErrorBoundCandidate
    (M : CloudDensityTailModelDecomposition) : ℂ → ℝ :=
  fun z => -(M.model z).im

/-- **Per-`i` indicator term for the any-window discrete primitive.**
Mirrors `discreteKernelDerivIndicatorTerm` but with the
two-condition indicator that appears in
`discreteCountingPrimitive D T0 u` for arbitrary `T0`. -/
noncomputable def discreteCountingKernelDerivTermAnyWindow
    (D : OrderedFluctuationMeasureData)
    (x y T0 : ℝ) (i : ℕ) : ℝ → ℝ :=
  fun u =>
    (if T0 ≤ D.Z i ∧ D.Z i ≤ u then (D.mult i : ℝ) else 0)
      * pairedCauchyImKernelDeriv x y u

/-- 📦 **`FirstZeroGapForDzero Dzero T0 γ`** — first-zero-gap identity
for the fluctuation primitive: on `[2π, γ]` the finite fluctuation
primitive coincides with `−smoothZeroCountingN0` (i.e., the discrete
counting part vanishes because all zeros lie strictly above `γ`). -/
structure FirstZeroGapForDzero
    (Dzero : OrderedFluctuationMeasureData) (T0 γ : ℝ) : Prop where
  fluct_eq_neg_N0 :
    ∀ u : ℝ, 2 * Real.pi ≤ u → u ≤ γ →
      finiteFluctuationPrimitive Dzero T0 u
        = -smoothZeroCountingN0 u

/-- 📦 **`FirstZeroAdjustedSBound Dzero T0 γ D`** — direct abs bound:
`|finiteFluctuationPrimitive Dzero T0 u| ≤ D` on `[11, γ]`. This is
the shape actually consumed by the IBP closure. -/
structure FirstZeroAdjustedSBound
    (Dzero : OrderedFluctuationMeasureData) (T0 γ D : ℝ) : Prop where
  fluct_abs_le :
    ∀ u : ℝ, 11 ≤ u → u ≤ γ →
      |finiteFluctuationPrimitive Dzero T0 u| ≤ D

/-- ⭐ **PROVED — `DzeroStartsAfter Dzero 14`** from the atom-level
bound `∀ i, 15 ≤ Dzero.Z i`. Trivial chain: `15 ≤ Z i` gives `14 < Z i`. -/
theorem DzeroStartsAfter_of_Z_ge_15
    (Dzero : OrderedFluctuationMeasureData)
    (h : ∀ i : ℕ, (15 : ℝ) ≤ Dzero.toFluctuationMeasureData.Z i) :
    DzeroStartsAfter Dzero 14 := by
  refine ⟨?_⟩
  intro i
  have hi := h i
  linarith

/-- ⭐ **PROVED — discrete counting primitive vanishes on `[T0, u]`** when
all atoms lie strictly above `γ ≥ u`. Each `if T0 ≤ Z_j ∧ Z_j ≤ u`
term is false because `u < Z_j`. -/
lemma discreteCountingPrimitive_eq_zero_of_startsAfter
    {Dzero : OrderedFluctuationMeasureData} {T0 γ u : ℝ}
    (H : DzeroStartsAfter Dzero γ) (hu : u ≤ γ) :
    discreteCountingPrimitive
        Dzero.toFluctuationMeasureData T0 u = 0 := by
  classical
  unfold discreteCountingPrimitive
  apply Finset.sum_eq_zero
  intro j _
  have hZj : γ < Dzero.toFluctuationMeasureData.Z j := H.z_gt_gamma j
  have hu_Zj : u < Dzero.toFluctuationMeasureData.Z j :=
    lt_of_le_of_lt hu hZj
  have hnot :
      ¬ (T0 ≤ Dzero.toFluctuationMeasureData.Z j ∧
         Dzero.toFluctuationMeasureData.Z j ≤ u) := by
    intro ⟨_, h⟩
    exact (not_lt.mpr h) hu_Zj
  simp [hnot]

/-- 📦 **`FirstZeroGapIdentityOn`** — first-zero-gap identity for the
fluctuation primitive over a sub-interval `[T, γ]`:
`S(T0, u) = N₀(T0) − N₀(u)`. The general shape (no T0-root condition);
inhabited under `DzeroStartsAfter`. -/
structure FirstZeroGapIdentityOn
    (Dzero : OrderedFluctuationMeasureData)
    (T0 T γ : ℝ) : Prop where
  fluct_eq_N0_diff :
    ∀ u : ℝ, T ≤ u → u ≤ γ →
      finiteFluctuationPrimitive Dzero T0 u
        = smoothZeroCountingN0 T0 - smoothZeroCountingN0 u

/-- **Bounded low IBP integrand**: `S(u) · k'(u)` with
`S := finiteFluctuationPrimitive Dzero T0`. -/
noncomputable def lowFirstZeroIBPIntegrand
    (Dzero : OrderedFluctuationMeasureData) (T0 x y : ℝ) :
    ℝ → ℝ :=
  fun u =>
    finiteFluctuationPrimitive Dzero T0 u *
      pairedCauchyImKernelDeriv x y u

/-- **Bounded low IBP boundary term**: `k(T) · S(T)`. -/
noncomputable def lowFirstZeroBoundaryTerm
    (Dzero : OrderedFluctuationMeasureData) (T0 x y T : ℝ) : ℝ :=
  pairedCauchyImKernel x y T *
    finiteFluctuationPrimitive Dzero T0 T

/-- **Per-`i` true-kernel term for the discrete primitive.** -/
noncomputable def discreteCountingTrueKernelTerm
    (D : OrderedFluctuationMeasureData)
    (T0 : ℝ) (z : ℂ) (i : ℕ) : ℝ → ℂ :=
  fun u =>
    pairedCauchyComplexKernelTrue u z
      * ((if T0 ≤ D.Z i ∧ D.Z i ≤ u then (D.mult i : ℝ) else 0) : ℂ)

/-- 📦 **`XiFluctuationTailValue`** — names the tail-limit value `L` of
the true-kernel partials against the fluctuation primitive starting at
cutoff `T`. Used to avoid premature `Classical.choose` while still
referring to a specific limit. -/
structure XiFluctuationTailValue
    (Dzero : OrderedFluctuationMeasureData) (T0 T : ℝ)
    (z L : ℂ) : Prop where
  tendsto_tail :
    Tendsto
      (fun X : ℝ =>
        complexDensityTailPartial pairedCauchyComplexKernelTrue
          (fun u => finiteFluctuationPrimitive Dzero T0 u)
          T X z)
      Filter.atTop
      (𝓝 L)

/-- **Low finite kernel integral (complex)**: the true-kernel complex
density tail partial on `[11, 14]`. -/
noncomputable def lowFiniteKernelIntegral
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (z : ℂ) : ℂ :=
  complexDensityTailPartial pairedCauchyComplexKernelTrue
    (fun u => finiteFluctuationPrimitive Dzero T0 u) 11 14 z

/-- ⭐ **PROVED — `LowFirstZeroGapNoAtoms` from `DzeroStartsAfter`.** -/
theorem LowFirstZeroGapNoAtoms.of_startsAfter
    {Dzero : OrderedFluctuationMeasureData}
    (H : DzeroStartsAfter Dzero 14) :
    LowFirstZeroGapNoAtoms Dzero := by
  refine ⟨fun i hmem => ?_⟩
  exact absurd hmem.2 (not_le.mpr (H.z_gt_gamma i))

/-- ⭐ **PROVED — `LowFirstZeroGapNoAtoms` directly from the standard
`Z ≥ 15` hypothesis.** -/
theorem LowFirstZeroGapNoAtoms.of_Z_ge_15
    (Dzero : OrderedFluctuationMeasureData)
    (h_Z_ge_15 : ∀ i : ℕ, (15 : ℝ) ≤ Dzero.toFluctuationMeasureData.Z i) :
    LowFirstZeroGapNoAtoms Dzero :=
  LowFirstZeroGapNoAtoms.of_startsAfter
    (DzeroStartsAfter_of_Z_ge_15 Dzero h_Z_ge_15)

/-- 🌟🌟 **PROVED — tail-limit values are unique.**

The Stieltjes fluctuation tail is represented by a `Tendsto` statement;
in the Hausdorff target `ℂ`, two such named values for the same
partials must agree. -/
theorem XiFluctuationTailValue.unique
    {Dzero : OrderedFluctuationMeasureData} {T0 T : ℝ}
    {z L₁ L₂ : ℂ}
    (H₁ : XiFluctuationTailValue Dzero T0 T z L₁)
    (H₂ : XiFluctuationTailValue Dzero T0 T z L₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique H₁.tendsto_tail H₂.tendsto_tail

/-- 🌟🌟 **PROVED — a named fluctuation tail value can be transported
across equality of limits.** -/
theorem XiFluctuationTailValue.congr
    {Dzero : OrderedFluctuationMeasureData} {T0 T : ℝ}
    {z L₁ L₂ : ℂ}
    (H : XiFluctuationTailValue Dzero T0 T z L₁)
    (hL : L₁ = L₂) :
    XiFluctuationTailValue Dzero T0 T z L₂ := by
  subst L₂
  exact H

/-- **Bounded low IBP derivative-side integral** over `[T, γ]`. -/
noncomputable def lowFirstZeroDerivativeSide
    (Dzero : OrderedFluctuationMeasureData) (T0 x y T γ : ℝ) : ℝ :=
  ∫ u in T..γ, lowFirstZeroIBPIntegrand Dzero T0 x y u

/-- **Low finite fluctuation contribution** — the RHS of B2 as a single
real-valued object. -/
noncomputable def lowFiniteFluctuationContribution
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (z : ℂ) : ℝ :=
  lowFirstZeroBoundaryTerm Dzero T0 z.re z.im 11
    + (complexDensityTailPartial pairedCauchyComplexKernelTrue
        (fun u => finiteFluctuationPrimitive Dzero T0 u)
        11 14 z).im

/-- **Low finite boundary term (complex)**: real boundary value lifted
to `ℂ` via multiplication by `I`. Its `.im` equals the real boundary. -/
noncomputable def lowFiniteBoundaryTerm
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    (z : ℂ) : ℂ :=
  ((lowFirstZeroBoundaryTerm Dzero T0 z.re z.im 11 : ℝ) : ℂ) * Complex.I

/-- ⭐ **PROVED — variant at general `z : ℂ`** via `Complex.re_add_im z`. -/
theorem cloudModel_neg_im_at (zeros : List ℝ) (z : ℂ) :
    -(cloudModel zeros z).im = cloudImNegSum zeros z.re z.im := by
  have h := cloudModel_neg_im zeros z.re z.im
  rwa [Complex.re_add_im z] at h

/-- **Closed-form error bound discharged on the finite band.**
The IBP/Stieltjes-side hypothesis: there's an `error : ℂ → ℂ` whose
imaginary part is bounded by the slab-specific closed form on all of
`[10, 140]`. -/
def closedFormErrorControlledOnFiniteBand (error : ℂ → ℂ) : Prop :=
  ∀ {z : ℂ} {T : ℝ},
    10 ≤ T → T ≤ 140 →
    0 < z.im →
    2 * (1 + |z.re| + z.im) ≤ T →
      |(error z).im|
        ≤ closedFormSErrorBoundCD (slabCD T).1 (slabCD T).2 z.im T

/-- ⭐ **PROVED — `lowFiniteBoundaryTerm.im` = real boundary value.** -/
lemma lowFiniteBoundaryTerm_im
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ) (z : ℂ) :
    (lowFiniteBoundaryTerm Dzero T0 z).im
      = lowFirstZeroBoundaryTerm Dzero T0 z.re z.im 11 := by
  unfold lowFiniteBoundaryTerm
  simp

/-- **Low Stieltjes residual model**: the sum of boundary and kernel
integral on `[11, 14]`. -/
noncomputable def lowFiniteStieltjesResidualModel
    (Dzero : OrderedFluctuationMeasureData)
    (T0 : ℝ) (z : ℂ) : ℂ :=
  lowFiniteBoundaryTerm Dzero T0 z + lowFiniteKernelIntegral Dzero T0 z

/-- ⭐ **PROVED — `rfl` bridge to `derivativeSidePartial`.** -/
lemma lowFirstZeroDerivativeSide_eq_partial
    (Dzero : OrderedFluctuationMeasureData) (T0 x y T γ : ℝ) :
    lowFirstZeroDerivativeSide Dzero T0 x y T γ =
      derivativeSidePartial
        (fun u => finiteFluctuationPrimitive Dzero T0 u) x y T γ :=
  rfl

/-- 🌟 **PROVED — derivative-side absolute bound** `≤ 9 y D / T² − 9 y D / γ²`
under pointwise `|S| ≤ D`, the adaptive regime, and integrability of
`|S · k'|`. -/
theorem lowFirstZeroDerivativeSide_abs_le_majorant
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ)
    {x y T γ D : ℝ}
    (hy : 0 < y)
    (h_reg : 2 * (1 + |x| + y) ≤ T)
    (hTγ : T ≤ γ)
    (hD : 0 ≤ D)
    (hS : ∀ u, T ≤ u → u ≤ γ →
      |finiteFluctuationPrimitive Dzero T0 u| ≤ D)
    (hSint : IntervalIntegrable
              (fun u => |lowFirstZeroIBPIntegrand Dzero T0 x y u|)
              MeasureTheory.volume T γ) :
    |lowFirstZeroDerivativeSide Dzero T0 x y T γ|
      ≤ 9 * y * D / T ^ 2 - 9 * y * D / γ ^ 2 := by
  unfold lowFirstZeroDerivativeSide
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  have hT_pos : 0 < T := by linarith
  have h_abs_int :
      |∫ u in T..γ, lowFirstZeroIBPIntegrand Dzero T0 x y u|
        ≤ ∫ u in T..γ, |lowFirstZeroIBPIntegrand Dzero T0 x y u| :=
    intervalIntegral.abs_integral_le_integral_abs hTγ
  have h_pointwise : ∀ u ∈ Set.Icc T γ,
      |lowFirstZeroIBPIntegrand Dzero T0 x y u| ≤ 18 * y * D / u ^ 3 := by
    intro u hu
    obtain ⟨huT, huγ⟩ := hu
    unfold lowFirstZeroIBPIntegrand
    rw [abs_mul]
    have hS_u : |finiteFluctuationPrimitive Dzero T0 u| ≤ D :=
      hS u huT huγ
    have h_k_bnd : |pairedCauchyImKernelDeriv x y u| ≤ 18 * y / u ^ 3 :=
      abs_pairedCauchyImKernelDeriv_le_adaptive_18 hy.le h_reg huT
    have hu_pos : 0 < u := lt_of_lt_of_le hT_pos huT
    have h_k_nn : 0 ≤ 18 * y / u ^ 3 := by positivity
    calc |finiteFluctuationPrimitive Dzero T0 u|
          * |pairedCauchyImKernelDeriv x y u|
        ≤ D * (18 * y / u ^ 3) :=
          mul_le_mul hS_u h_k_bnd (abs_nonneg _) hD
      _ = 18 * y * D / u ^ 3 := by ring
  have h_maj_cont : ContinuousOn (fun u : ℝ => 18 * y * D / u ^ 3)
                      (Set.uIcc T γ) := by
    rw [Set.uIcc_of_le hTγ]
    apply ContinuousOn.div continuousOn_const
      ((continuous_id.pow 3).continuousOn)
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hT_pos hu.1
    exact pow_ne_zero 3 (ne_of_gt hu_pos)
  have h_maj_int : IntervalIntegrable (fun u : ℝ => 18 * y * D / u ^ 3)
                    MeasureTheory.volume T γ :=
    h_maj_cont.intervalIntegrable
  have h_int_mono :
      ∫ u in T..γ, |lowFirstZeroIBPIntegrand Dzero T0 x y u|
        ≤ ∫ u in T..γ, 18 * y * D / u ^ 3 :=
    intervalIntegral.integral_mono_on hTγ hSint h_maj_int h_pointwise
  have h_maj_eval :
      ∫ u in T..γ, 18 * y * D / u ^ 3
        = 9 * y * D / T ^ 2 - 9 * y * D / γ ^ 2 :=
    integral_eighteen_y_D_over_u3 hT_pos hTγ
  linarith [h_abs_int, h_int_mono, h_maj_eval]

/-- 🌟🌟 **PROVED — closed-form combination** of boundary + derivative
absolute bounds. Direct composition with
`slabIBP_sum_le_closedFormFirstZeroErrorBound`. -/
theorem lowFirstZeroIBP_sum_le_closedForm
    {Dzero : OrderedFluctuationMeasureData} {T0 x y T γ D : ℝ}
    (hbdy :
      |lowFirstZeroBoundaryTerm Dzero T0 x y T| ≤ 8 * y * D / T ^ 2)
    (hderiv :
      |lowFirstZeroDerivativeSide Dzero T0 x y T γ|
        ≤ 9 * y * D / T ^ 2 - 9 * y * D / γ ^ 2) :
    |lowFirstZeroBoundaryTerm Dzero T0 x y T|
      + |lowFirstZeroDerivativeSide Dzero T0 x y T γ|
        ≤ closedFormFirstZeroErrorBound y T γ D :=
  slabIBP_sum_le_closedFormFirstZeroErrorBound hbdy hderiv

/-- ⭐ **PROVED — `|S(u)| ≤ 1/2` on `[11, 14]`** from `FirstZeroGapForDzero`
at `γ = 14` and `abs_smoothZeroCountingN0_le_half_on_first_band_14`. -/
theorem finiteFluctuation_abs_le_half_on_11_14
    {Dzero : OrderedFluctuationMeasureData} {T0 : ℝ}
    (Hgap : FirstZeroGapForDzero Dzero T0 14)
    {u : ℝ} (hu11 : 11 ≤ u) (hu14 : u ≤ 14) :
    |finiteFluctuationPrimitive Dzero T0 u| ≤ (1 / 2 : ℝ) := by
  have h_2pi_lt_11 : 2 * Real.pi ≤ 11 := by
    have : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hu_2pi : 2 * Real.pi ≤ u := le_trans h_2pi_lt_11 hu11
  rw [Hgap.fluct_eq_neg_N0 u hu_2pi hu14, abs_neg]
  exact abs_smoothZeroCountingN0_le_half_on_first_band_14 hu_2pi hu14

/-- ⭐ **PROVED — FTC: `smoothCountingPrimitive T` is differentiable on
`(0, ∞)` and its derivative is `zeroDensityRho`.** -/
lemma smoothCountingPrimitive_hasDerivAt
    {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X) :
    HasDerivAt (fun u : ℝ => smoothCountingPrimitive T u)
      (zeroDensityRho X) X := by
  have hX : 0 < X := lt_of_lt_of_le hT hTX
  have hX_cont : ContinuousAt zeroDensityRho X := zeroDensityRho_continuousAt hX
  have h_int : IntervalIntegrable zeroDensityRho MeasureTheory.volume T X :=
    zeroDensityRho_intervalIntegrable hT hTX
  -- StronglyMeasurableAtFilter via a continuity neighborhood: on `Ioi 0`,
  -- `ρ` is continuous, hence AE-strongly-measurable.
  have h_Ioi_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 X := Ioi_mem_nhds hX
  have h_smaf : StronglyMeasurableAtFilter zeroDensityRho (𝓝 X) MeasureTheory.volume :=
    ⟨Set.Ioi 0, h_Ioi_mem,
     zeroDensityRho_continuousOn_Ioi.aestronglyMeasurable measurableSet_Ioi⟩
  exact intervalIntegral.integral_hasDerivAt_right h_int h_smaf hX_cont

/-- ⭐ **PROVED — `smoothCountingPrimitive T0 u = N₀(u) − N₀(T0)`** for
positive `T0 ≤ u`, via FTC and `hasDerivAt_smoothZeroCountingN0`. -/
lemma smoothCountingPrimitive_eq_N0_diff
    {T0 u : ℝ} (hT0 : 0 < T0) (hT0u : T0 ≤ u) :
    smoothCountingPrimitive T0 u
      = smoothZeroCountingN0 u - smoothZeroCountingN0 T0 := by
  unfold smoothCountingPrimitive
  have h_deriv : ∀ v ∈ Set.uIcc T0 u,
      HasDerivAt smoothZeroCountingN0 (zeroDensityRho v) v := by
    intro v hv
    rw [Set.uIcc_of_le hT0u] at hv
    exact hasDerivAt_smoothZeroCountingN0
      (lt_of_lt_of_le hT0 hv.1)
  have h_int : IntervalIntegrable zeroDensityRho MeasureTheory.volume T0 u :=
    zeroDensityRho_intervalIntegrable hT0 hT0u
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int

/-- 🌟🌟🌟 **PROVED — paired arctan-tail rational lower bound.**
For `y > 0`, `T - |x| > 0`, `T + |x| > 0`:

  `y · (T-|x|)/((T-|x|)² + y²) + y · (T+|x|)/((T+|x|)² + y²)
     ≤ (π/2 − arctan((T-x)/y)) + (π/2 − arctan((T+x)/y))`.

Each LHS term is bounded by `one_side_tail_lower_rational`; case-split
on `0 ≤ x` aligns the arctan arguments. -/
lemma paired_arctan_tail_lower_rational
    {x y T : ℝ}
    (hy : 0 < y)
    (hminus : 0 < T - |x|)
    (hplus : 0 < T + |x|) :
    y * (T - |x|) / ((T - |x|) ^ 2 + y ^ 2)
      + y * (T + |x|) / ((T + |x|) ^ 2 + y ^ 2)
    ≤ (Real.pi / 2 - Real.arctan ((T - x) / y))
      + (Real.pi / 2 - Real.arctan ((T + x) / y)) := by
  have h_minus := one_side_tail_lower_rational hminus hy
  have h_plus := one_side_tail_lower_rational hplus hy
  by_cases hx : 0 ≤ x
  · have habs : |x| = x := abs_of_nonneg hx
    rw [habs] at h_minus h_plus
    rw [habs]
    linarith
  · push Not at hx
    have habs : |x| = -x := abs_of_neg hx
    have eq1 : T - (-x : ℝ) = T + x := by ring
    have eq2 : T + (-x : ℝ) = T - x := by ring
    rw [habs] at h_minus h_plus
    rw [eq1] at h_minus
    rw [eq2] at h_plus
    rw [habs, eq1, eq2]
    linarith

/-- 🌟🌟🌟 **PROVED — paired `positiveSmoothKernel` tail integral
Tendsto.** Sum of two one-sided arctan-shift Tendsto results
(§CCLXXII-C5) with `a := x` and `a := -x`. -/
theorem positiveSmoothKernel_tail_integral_tendsto
    (x T : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun X : ℝ => ∫ u in T..X, positiveSmoothKernel x y u)
      Filter.atTop
      (𝓝 ((Real.pi / 2 - Real.arctan ((T - x) / y))
          + (Real.pi / 2 - Real.arctan ((T - (-x)) / y)))) := by
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have h1 := cauchy_one_side_tail_integral_tendsto x T hy
  have h2 := cauchy_one_side_tail_integral_tendsto (-x) T hy
  have h_sum := h1.add h2
  refine h_sum.congr' ?_
  refine Filter.Eventually.of_forall (fun X => ?_)
  -- ∫_T^X positiveSmoothKernel = (∫ ... a=x) + (∫ ... a=-x)
  have hpoint : ∀ u : ℝ,
      positiveSmoothKernel x y u
        = y / ((u - x) ^ 2 + y ^ 2) + y / ((u - (-x)) ^ 2 + y ^ 2) :=
    fun u => positiveSmoothKernel_eq_sum_one_sides x y u
  have hcongr_integrand :
      (∫ u in T..X, positiveSmoothKernel x y u)
        = ∫ u in T..X,
            (y / ((u - x) ^ 2 + y ^ 2) + y / ((u - (-x)) ^ 2 + y ^ 2)) :=
    intervalIntegral.integral_congr (fun u _ => hpoint u)
  have h_int_x := cauchy_one_side_intervalIntegrable x T X hy_ne
  have h_int_neg_x := cauchy_one_side_intervalIntegrable (-x) T X hy_ne
  have hsplit :
      (∫ u in T..X,
          (y / ((u - x) ^ 2 + y ^ 2)
            + y / ((u - (-x)) ^ 2 + y ^ 2)))
        = (∫ u in T..X, y / ((u - x) ^ 2 + y ^ 2))
            + ∫ u in T..X, y / ((u - (-x)) ^ 2 + y ^ 2) :=
    intervalIntegral.integral_add h_int_x h_int_neg_x
  exact (hsplit.symm.trans hcongr_integrand.symm)

/-- 🌟🌟🌟🌟 **PROVED — `SmoothDensityTailModelData` from `ρ ≥ 0` + UHP
norm majorant.** End-to-end UHP-restricted constructor. Mirrors
§CCXXXVII's `smoothDensityTailModelData_of_majorant_nonneg`. -/
noncomputable def smoothDensityTailModelData_of_majorant_nonneg_UHP
    (ρ : ℝ → ℝ) (T : ℝ)
    (hρ_nonneg : ∀ u, T ≤ u → 0 ≤ ρ u)
    (H : SmoothDensityTailMajorantDataUHP ρ T) :
    SmoothDensityTailModelData :=
  smoothDensityTailModelData_of_converges_UHP ρ T
    (smoothDensityTailModelConvergesUHP_of_majorant ρ T H)
    (smoothDensityTailFiniteAntiData_of_nonneg ρ T hρ_nonneg
      (fun X z hTX hz => H.integrand_intervalIntegrable z X hz hTX))

/-- 🌟🌟 **PROVED — `-Im` of the smooth-density finite partial as a
real integral.** Pointwise Im identity + `Complex.imCLM.intervalIntegral_comp_comm`
yields the positive real integrand. -/
lemma smoothDensityTailModelPartial_neg_im_eq_real_integral
    (ρ : ℝ → ℝ) (T X : ℝ) {z : ℂ}
    (h_int : IntervalIntegrable
              (fun u =>
                (ρ u : ℂ) *
                  ((1 : ℂ) / (z - (u : ℂ)) +
                   (1 : ℂ) / (z + (u : ℂ))))
              MeasureTheory.volume T X) :
    -(smoothDensityTailModelPartial ρ T X z).im
      = ∫ u in T..X,
          ρ u * (z.im *
            (1 / ((z.re - u)^2 + z.im^2)
              + 1 / ((z.re + u)^2 + z.im^2))) := by
  unfold smoothDensityTailModelPartial
  rw [show (∫ u in T..X,
              (ρ u : ℂ) *
                ((1 : ℂ) / (z - (u : ℂ)) +
                 (1 : ℂ) / (z + (u : ℂ)))).im
          = Complex.imCLM (∫ u in T..X,
              (ρ u : ℂ) *
                ((1 : ℂ) / (z - (u : ℂ)) +
                 (1 : ℂ) / (z + (u : ℂ)))) from rfl,
      ← Complex.imCLM.intervalIntegral_comp_comm h_int]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_
  intro u _
  change -(Complex.imCLM ((ρ u : ℂ) *
            ((1 : ℂ) / (z - (u : ℂ)) +
             (1 : ℂ) / (z + (u : ℂ)))))
    = ρ u * (z.im *
      (1 / ((z.re - u)^2 + z.im^2)
        + 1 / ((z.re + u)^2 + z.im^2)))
  rw [Complex.imCLM_apply]
  have hpair : (pairedCauchyKernel u z).im = pairedCauchyImKernel z.re z.im u := by
    have h := pairedCauchyKernel_im_eq_imKernel z.re z.im u
    rw [Complex.re_add_im z] at h
    exact h
  have h_im :
      ((ρ u : ℂ) *
        ((1 : ℂ) / (z - (u : ℂ)) + (1 : ℂ) / (z + (u : ℂ)))).im
        = ρ u * pairedCauchyImKernel z.re z.im u := by
    change ((ρ u : ℂ) * pairedCauchyKernel u z).im
          = ρ u * pairedCauchyImKernel z.re z.im u
    have hmul : ((ρ u : ℂ) * pairedCauchyKernel u z).im
            = ρ u * (pairedCauchyKernel u z).im := by
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hmul, hpair]
  rw [h_im]
  have hneg : -pairedCauchyImKernel z.re z.im u
              = z.im * (1 / ((z.re - u)^2 + z.im^2)
                        + 1 / ((z.re + u)^2 + z.im^2)) :=
    neg_pairedCauchyImKernel_eq z.re z.im u
  linear_combination ρ u * hneg

/-- ⭐ **PROVED — `ρ · K` is interval-integrable on `[a, b] ⊂ (0, ∞)`.** -/
lemma zeroDensity_mul_positiveSmoothKernel_intervalIntegrable
    {x y a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : y ≠ 0) :
    IntervalIntegrable
      (fun u => zeroDensityRho u * positiveSmoothKernel x y u)
      MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  refine ContinuousOn.mul ?_ ((positiveSmoothKernel_continuous hy).continuousOn)
  exact zeroDensityRho_continuousOn_Ioi.mono
    (fun u hu => lt_of_lt_of_le ha hu.1)

/-- 🌟🌟 **PROVED — finite-window integral lower bound** factoring
`ρ(T)` outside the integral.

  `ρ(T) · ∫_T^X K(u) du ≤ ∫_T^X ρ(u) · K(u) du`

for `T ≥ 2π` and `T ≤ X`, by pointwise `ρ` monotonicity (§CCLXXII-A).
Integrability of both integrands is taken as a hypothesis here (to be
discharged downstream by continuity). -/
theorem zeroDensity_realIntegral_ge_constDensity_finite
    {x y T X : ℝ}
    (hT : 2 * Real.pi ≤ T)
    (hTX : T ≤ X)
    (hy : 0 < y)
    (hKInt : IntervalIntegrable
              (fun u => positiveSmoothKernel x y u)
              MeasureTheory.volume T X)
    (hRInt : IntervalIntegrable
              (fun u => zeroDensityRho u * positiveSmoothKernel x y u)
              MeasureTheory.volume T X) :
    zeroDensityRho T * (∫ u in T..X, positiveSmoothKernel x y u)
      ≤ ∫ u in T..X, zeroDensityRho u * positiveSmoothKernel x y u := by
  -- Rewrite the constant times the integral as an integral of the
  -- constant-scaled kernel.
  rw [← intervalIntegral.integral_const_mul]
  -- Now apply pointwise monotone comparison on `[T, X]`.
  apply intervalIntegral.integral_mono_on hTX
  · -- integrability of the LHS integrand `ρ(T) * K(u)`
    exact hKInt.const_mul (zeroDensityRho T)
  · -- integrability of the RHS integrand `ρ(u) * K(u)`
    exact hRInt
  · -- pointwise comparison: `ρ(T) * K(u) ≤ ρ(u) * K(u)` on `[T, X]`
    intro u hu
    have hTu : T ≤ u := hu.1
    exact zeroDensity_kernel_lower_bound hT hTu hy

/-- ⭐ **PROVED — sum's `.im` matches `lowFiniteFluctuationContribution`.** -/
lemma lowFiniteBoundary_add_kernelIntegral_im
    (Dzero : OrderedFluctuationMeasureData) (T0 : ℝ) (z : ℂ) :
    (lowFiniteBoundaryTerm Dzero T0 z
        + lowFiniteKernelIntegral Dzero T0 z).im
      = lowFiniteFluctuationContribution Dzero T0 z := by
  unfold lowFiniteFluctuationContribution lowFiniteKernelIntegral
  rw [Complex.add_im, lowFiniteBoundaryTerm_im]

/-- ⭐ **PROVED — `S_smooth(u) · k'(u)` is interval-integrable** on
`[T, X]` for `0 < T ≤ X` and `0 < y`. Both factors are continuous on
`[T, X]`: `S_smooth` via the existing `HasDerivAt` (differentiable ⇒
continuous), and `k'` via `pairedCauchyImKernelDeriv_continuous`. -/
lemma smoothCountingPrimitive_mul_kernelDeriv_intervalIntegrable
    {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable
      (fun u => smoothCountingPrimitive T u
                  * pairedCauchyImKernelDeriv x y u)
      MeasureTheory.volume T X := by
  -- S_smooth is continuous on [T, X] via HasDerivAt → differentiableAt → continuousAt
  have h_S_cont : ContinuousOn (fun u => smoothCountingPrimitive T u)
      (Set.Icc T X) := by
    intro u hu
    have h_diff : DifferentiableAt ℝ (fun v => smoothCountingPrimitive T v) u :=
      (smoothCountingPrimitive_hasDerivAt hT hu.1).differentiableAt
    exact h_diff.continuousAt.continuousWithinAt
  have h_k_cont : ContinuousOn (fun u => pairedCauchyImKernelDeriv x y u)
      (Set.Icc T X) :=
    (pairedCauchyImKernelDeriv_continuous hy x).continuousOn
  have h_prod_cont : ContinuousOn
      (fun u => smoothCountingPrimitive T u
                  * pairedCauchyImKernelDeriv x y u)
      (Set.Icc T X) :=
    h_S_cont.mul h_k_cont
  exact ContinuousOn.intervalIntegrable_of_Icc hTX h_prod_cont

/-- 🌟 **PROVED — explicit Tendsto for the majorant integral.**
The integral `∫_T^X M(u) du` tends to `−P(T)` as `X → ∞`. Explicit
form (the existence-only `derivativeSideMajorantConverges` is the
∃-wrapped version of this). -/
theorem derivativeSideMajorant_integral_tendsto_atTop
    (_x y T C D : ℝ) (hT : 0 < T) :
    Tendsto (fun X => ∫ u in T..X, derivativeSideMajorant y C D u)
      Filter.atTop (𝓝 (-derivativeSideMajorantPrimitive y C D T)) := by
  have hprim0 := derivativeSideMajorantPrimitive_tendsto_zero y C D
  have hconst : Tendsto (fun _ : ℝ => derivativeSideMajorantPrimitive y C D T)
      Filter.atTop (𝓝 (derivativeSideMajorantPrimitive y C D T)) :=
    tendsto_const_nhds
  have hsub : Tendsto (fun X : ℝ =>
      derivativeSideMajorantPrimitive y C D X
        - derivativeSideMajorantPrimitive y C D T) Filter.atTop
      (𝓝 (0 - derivativeSideMajorantPrimitive y C D T)) :=
    hprim0.sub hconst
  rw [show (0 - derivativeSideMajorantPrimitive y C D T
            = -derivativeSideMajorantPrimitive y C D T) from by ring] at hsub
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop T] with X hTX
  symm
  exact derivativeSideMajorant_integral_eq_sub y C D T X hT hTX

/-- ⭐ **PROVED — structural identity for `finiteFluctuationPrimitive`**
on the first-zero gap under `DzeroStartsAfter`:
`S(T0, u) = N₀(T0) − N₀(u)`. -/
theorem finiteFluctuationPrimitive_eq_N0_diff_of_startsAfter
    {Dzero : OrderedFluctuationMeasureData} {T0 γ u : ℝ}
    (H : DzeroStartsAfter Dzero γ)
    (hT0_pos : 0 < T0) (hT0u : T0 ≤ u) (hu : u ≤ γ) :
    finiteFluctuationPrimitive Dzero T0 u
      = smoothZeroCountingN0 T0 - smoothZeroCountingN0 u := by
  unfold finiteFluctuationPrimitive
  rw [discreteCountingPrimitive_eq_zero_of_startsAfter H hu,
      smoothCountingPrimitive_eq_N0_diff hT0_pos hT0u]
  ring

end OverflowResidueRH
