/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import RiemannHypothesis.ComplexAnalysis.AntiHerglotz
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.Xi.Definitions
import RiemannHypothesis.Xi.SignTargets
import RiemannHypothesis.CauchyKernel.Basic

/-!
# XiDecomposition.Model

The model + error-margin decomposition of the pullback logarithmic derivative.

The route writes `Λ[Ξ] = model + error`, where `model` is anti-Herglotz on the upper
half-plane (the known real-zero cloud plus the smooth positive density tail) and the
`error` (the zero-counting fluctuation) is controlled in imaginary part by the model's
own negative margin: `|Im error(z)| ≤ −Im model(z)`. Since `Im model ≤ 0`, the sum still
has `Im ≤ 0`, i.e. `Λ[Ξ]` is anti-Herglotz — exactly `XiPullback.AntiHerglotzSign`.

## Main declarations

* `AntiHerglotzWithErrorMargin` — the abstract model+error margin hypothesis.
* `antiHerglotz_of_model_plus_error_margin` — model + error margin ⟹ sum anti-Herglotz.
* `XiCloudDensityErrorPackage` — the ξ-facing instance, with `decomp` tying it to `Λ[Ξ]`.
* `XiCloudDensityErrorPackage.implies_xiAntiHerglotzSign` — discharges
  `XiPullback.AntiHerglotzSign` from the package.
-/

namespace OverflowResidueRH

open Filter Topology

/-- **Abstract model + error-margin hypothesis.** A function on the upper
half-plane splits as `model + error`, where `model` is anti-Herglotz on the
UHP and the error's imaginary part is bounded in absolute value by the
model's (negative) imaginary part:
  `|Im error(z)| ≤ −Im model(z)`  for  `Im z > 0`.

Geometrically: the model contributes `Im ≤ 0`, the error has imaginary
part bounded by that negative margin in absolute value, so their sum
still has `Im ≤ 0`. -/
structure AntiHerglotzWithErrorMargin (model error : ℂ → ℂ) : Prop where
  modelAnti : AntiHerglotzUHP model
  margin :
    ∀ z : ℂ, 0 < z.im →
      |(error z).im| ≤ -(model z).im

/-- ⭐ **PROVED — model + error margin ⟹ sum is anti-Herglotz.**
The error's imaginary part is bounded by `|Im error| ≤ −Im model`, so
`Im(model + error) = Im model + Im error ≤ Im model + |Im error|
                    ≤ Im model + (−Im model) = 0`. -/
theorem antiHerglotz_of_model_plus_error_margin
    {model error : ℂ → ℂ}
    (H : AntiHerglotzWithErrorMargin model error) :
    AntiHerglotzUHP (fun z => model z + error z) := by
  intro z hz
  change (model z + error z).im ≤ 0
  rw [Complex.add_im]
  have h_margin := H.margin z hz
  have h_model := H.modelAnti z hz
  have h_err_le_abs : (error z).im ≤ |(error z).im| := le_abs_self _
  linarith

/-- **Xi cloud-density-error package.** The xi-facing instance of the
margin theorem: `Λ[Ξ]` splits as `model + error`, where `model` is
anti-Herglotz (typically the known real-zero cloud plus the smooth
positive density tail `∫_{γ_M}^∞ K_u(z) ρ(u) du`) and `error` carries
the zero-counting fluctuation `∫_{γ_M}^∞ K_u(z) dS(u)` bounded in
imaginary part by the model's negative margin.

This is the abstract version of the empirical margin-plot data:
`|Im E_{N,M}| ≤ −Im M_{N,M}` everywhere. -/
structure XiCloudDensityErrorPackage where
  model : ℂ → ℂ
  error : ℂ → ℂ
  decomp :
    ∀ z : ℂ, logDerivativeResponse XiPullback z = model z + error z
  modelAnti : AntiHerglotzUHP model
  errorMargin :
    ∀ z : ℂ, 0 < z.im →
      |(error z).im| ≤ -(model z).im

/-- Project the xi error package to the abstract margin structure. -/
noncomputable def XiCloudDensityErrorPackage.toAntiHerglotzWithErrorMargin
    (P : XiCloudDensityErrorPackage) :
    AntiHerglotzWithErrorMargin P.model P.error where
  modelAnti := P.modelAnti
  margin := P.errorMargin

/-- ⭐ **PROVED — xi cloud-density-error package ⟹ xi anti-Herglotz
sign.** One-line composition: rewrite via `decomp`, apply the abstract
margin theorem. -/
theorem XiCloudDensityErrorPackage.implies_xiAntiHerglotzSign
    (P : XiCloudDensityErrorPackage) :
    XiPullback.AntiHerglotzSign := by
  intro z hz
  rw [P.decomp z]
  exact antiHerglotz_of_model_plus_error_margin
    P.toAntiHerglotzWithErrorMargin z hz

/-! ## Localized / adaptive margin packages and covering families

The fixed-window margin model fails when `|Re z|` is large relative to the modeled
zero cutoff `γ_M`. The fix is to let the window (and the model) depend on `z`: each `z`
is covered by a *local* package valid on a region containing `z`, and the global sign
condition follows from the union of regions covering the upper half-plane. -/

/-- **Localized xi cloud-density error package.** Same data as
`XiCloudDensityErrorPackage` but the decomposition `Λ[Ξ] = model + error`
and the margin condition only need to hold on a `region ⊆ ℂ`. The
`modelAnti` field stays *global* — the model is constructed as a
finite cloud plus positive density tail, both of which are
unconditionally anti-Herglotz, so the model is well-defined and
anti-Herglotz on all of ℂ even when the chosen `(N, M)` only matches
`Λ[Ξ]` accurately on `region`. -/
structure LocalXiCloudDensityErrorPackage where
  model : ℂ → ℂ
  error : ℂ → ℂ
  region : ℂ → Prop
  decomp :
    ∀ z : ℂ, region z →
      logDerivativeResponse XiPullback z = model z + error z
  modelAnti : AntiHerglotzUHP model
  errorMargin :
    ∀ z : ℂ, region z → 0 < z.im →
      |(error z).im| ≤ -(model z).im

/-- ⭐ **PROVED — localized margin package ⟹ anti-Herglotz on the
region.** Same chain as the global theorem but applied per-`z` to the
points in the region. -/
theorem LocalXiCloudDensityErrorPackage.implies_regionAntiHerglotz
    (P : LocalXiCloudDensityErrorPackage) :
    ∀ z : ℂ, P.region z → 0 < z.im →
      (logDerivativeResponse XiPullback z).im ≤ 0 := by
  intro z hreg hz
  rw [P.decomp z hreg, Complex.add_im]
  have h_model := P.modelAnti z hz
  have h_margin := P.errorMargin z hreg hz
  have h_err_le_abs : (P.error z).im ≤ |(P.error z).im| := le_abs_self _
  linarith

/-- **Reusable cutoff-region shape.** A region of the form
  `{ z : ℂ | A · (1 + |Re z| + Im z) ≤ γ_M }`,
encoding "the zero window `[0, γ_M]` covers the probe location `z` with
slack factor `A`". -/
def gammaCutoffRegion (gammaM : ℝ) (A : ℝ) : ℂ → Prop :=
  fun z => A * (1 + |z.re| + z.im) ≤ gammaM

/-- **Xi cloud-density covering family.** A countable family of localized
packages whose regions jointly cover the open upper half-plane. -/
structure XiCloudDensityCoveringFamily where
  package : ℕ → LocalXiCloudDensityErrorPackage
  covers : ∀ z : ℂ, 0 < z.im → ∃ n : ℕ, (package n).region z

/-- ⭐ **PROVED — covering family ⟹ xi anti-Herglotz sign.**
For each upper-half-plane `z`, pick a covering package and apply its
local theorem. The honest global bridge: the model window adapts to the
probe location. -/
theorem XiCloudDensityCoveringFamily.implies_xiAntiHerglotzSign
    (F : XiCloudDensityCoveringFamily) :
    XiPullback.AntiHerglotzSign := by
  intro z hz
  obtain ⟨n, hn⟩ := F.covers z hz
  exact (F.package n).implies_regionAntiHerglotz z hn hz

/-- **Adaptive window data.** The data driving an adaptive choice of model
window per probe `z`: slack factor `A`, per-index lower/upper cutoffs
`N`, `M`, the zero-ordinate sequence `gamma`, the divergence
`γ_{M(n)} → ∞` (what makes the family eventually cover any probe), and
positivity of `A`. -/
structure AdaptiveWindowData where
  A : ℝ
  N : ℕ → ℕ
  M : ℕ → ℕ
  gamma : ℕ → ℝ
  gamma_tendsto_atTop :
    Tendsto (fun n => gamma (M n)) atTop atTop
  A_pos : 0 < A

/-- ⭐ **PROVED — adaptive window cutoffs cover the upper half-plane.**
For every `z` with `Im z > 0`, some index `n` has adaptive cutoff
`γ_{M(n)}` exceeding the slack-weighted probe size `A·(1 + |Re z| + Im z)`.
Direct consequence of `γ_{M(n)} → ∞`. -/
theorem adaptiveWindow_covers_UHP
    (W : AdaptiveWindowData) :
    ∀ z : ℂ, 0 < z.im →
      ∃ n : ℕ, gammaCutoffRegion (W.gamma (W.M n)) W.A z := by
  intro z _hz
  have h_bound :
      ∀ᶠ n in atTop, W.A * (1 + |z.re| + z.im) ≤ W.gamma (W.M n) :=
    W.gamma_tendsto_atTop
      (Filter.eventually_ge_atTop (W.A * (1 + |z.re| + z.im)))
  exact h_bound.exists

/-- **Adaptive xi-margin family.** Combines `AdaptiveWindowData` with a
per-index `LocalXiCloudDensityErrorPackage` whose region is exactly the
adaptive cutoff region `gammaCutoffRegion (γ_{M n}) A`. -/
structure AdaptiveXiMarginFamily where
  W : AdaptiveWindowData
  package : ℕ → LocalXiCloudDensityErrorPackage
  package_region :
    ∀ n : ℕ,
      (package n).region = gammaCutoffRegion (W.gamma (W.M n)) W.A

/-- ⭐ **PROVED — adaptive family ⟹ xi cloud-density covering family.**
The adaptive-window covering theorem provides the witness for each
upper-half-plane probe; rewriting through `package_region` gives the
covering property. -/
def AdaptiveXiMarginFamily.toCoveringFamily
    (F : AdaptiveXiMarginFamily) :
    XiCloudDensityCoveringFamily where
  package := F.package
  covers := by
    intro z hz
    obtain ⟨n, hn⟩ := adaptiveWindow_covers_UHP F.W z hz
    refine ⟨n, ?_⟩
    rw [F.package_region n]
    exact hn

/-- ⭐ **PROVED — adaptive family ⟹ xi anti-Herglotz sign.**
Compose the covering-family construction with the covering theorem. The
genuine open content is the per-window inequality `|Im error| ≤ −Im model`
on `gammaCutoffRegion (γ_{M(n)}) A`. -/
theorem AdaptiveXiMarginFamily.implies_xiAntiHerglotzSign
    (F : AdaptiveXiMarginFamily) :
    XiPullback.AntiHerglotzSign :=
  F.toCoveringFamily.implies_xiAntiHerglotzSign

/-- **Canonical cutoff region** with `A = 2` — the constant the empirical
adaptive sweep prefers (simple, comfortably below ratio 1). -/
def canonicalGammaCutoffRegion (gammaM : ℝ) : ℂ → Prop :=
  gammaCutoffRegion gammaM 2

/-- **Canonical xi adaptive error-margin hypothesis** (the `A = 2`
specialization). The single user-facing hypothesis collapsing the
RH-facing analytic content into one structure: zero-ordinate sequence and
cutoffs, per-window model + error, divergence `γ_{M(n)} → ∞`, the
decomposition `Λ[Ξ] = model + error` on `2(1 + |Re z| + Im z) ≤ γ_{M(n)}`,
global anti-Herglotz of each model, and the per-window margin inequality.
The genuine open mathematical content is precisely `errorMargin`. -/
structure XiAdaptiveErrorMarginHypothesis where
  gamma : ℕ → ℝ
  N : ℕ → ℕ
  M : ℕ → ℕ
  model : ℕ → ℂ → ℂ
  error : ℕ → ℂ → ℂ
  gamma_tendsto :
    Tendsto (fun n => gamma (M n)) atTop atTop
  decomp :
    ∀ n : ℕ, ∀ z : ℂ,
      gammaCutoffRegion (gamma (M n)) 2 z →
        logDerivativeResponse XiPullback z = model n z + error n z
  modelAnti :
    ∀ n : ℕ, AntiHerglotzUHP (model n)
  errorMargin :
    ∀ n : ℕ, ∀ z : ℂ,
      gammaCutoffRegion (gamma (M n)) 2 z → 0 < z.im →
        |(error n z).im| ≤ -(model n z).im

/-- Project a `XiAdaptiveErrorMarginHypothesis` to an
`AdaptiveXiMarginFamily` at `A = 2`. -/
def XiAdaptiveErrorMarginHypothesis.toAdaptiveXiMarginFamily
    (H : XiAdaptiveErrorMarginHypothesis) :
    AdaptiveXiMarginFamily where
  W :=
    { A := 2
      N := H.N
      M := H.M
      gamma := H.gamma
      gamma_tendsto_atTop := H.gamma_tendsto
      A_pos := by norm_num }
  package := fun n =>
    { model := H.model n
      error := H.error n
      region := gammaCutoffRegion (H.gamma (H.M n)) 2
      decomp := H.decomp n
      modelAnti := H.modelAnti n
      errorMargin := H.errorMargin n }
  package_region := fun _n => rfl

/-- ⭐ **PROVED — canonical `A = 2` hypothesis ⟹ xi anti-Herglotz sign.**
Compose the projection with the adaptive-family capstone. The single
user-facing theorem whose hypothesis is the sharpest the project isolates:
per-window decomposition plus the empirical margin inequality on
`2(1 + |Re z| + Im z) ≤ γ_{M(n)}`. -/
theorem XiAdaptiveErrorMarginHypothesis.implies_xiAntiHerglotzSign
    (H : XiAdaptiveErrorMarginHypothesis) :
    XiPullback.AntiHerglotzSign :=
  H.toAdaptiveXiMarginFamily.implies_xiAntiHerglotzSign

/-! ## Limit-transfer: anti-Herglotz and margin domination under pointwise limits

The smooth density-tail integral `∫_{γ_M}^∞ K_u(z)·ρ(u) du` is realized as the pointwise
limit of positive paired-Cauchy Riemann sums (`finitePositivePairedTail`). The sign
condition `Im ≤ 0` and the margin inequality `|Im error| ≤ −Im model` both survive such
limits, so the density tail is anti-Herglotz without formalizing improper integration. -/

/-- ⭐ **PROVED — anti-Herglotz is preserved under pointwise limits.**
If `F n` is anti-Herglotz on the UHP for every `n` and `F n z → G z`
pointwise, then `G` is anti-Herglotz on the UHP. -/
theorem antiHerglotz_of_pointwise_limit
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ n, AntiHerglotzUHP (F n))
    (hlim : ∀ z : ℂ, Tendsto (fun n => F n z) atTop (𝓝 (G z))) :
    AntiHerglotzUHP G := by
  intro z hz
  have h_im_lim : Tendsto (fun n => (F n z).im) atTop (𝓝 (G z).im) :=
    (Complex.continuous_im.tendsto _).comp (hlim z)
  exact le_of_tendsto h_im_lim (Filter.Eventually.of_forall (fun n => hF n z hz))

/-- ⭐ **PROVED — pointwise limit of finite positive paired tails is
anti-Herglotz.** Specialization to the Riemann-sum approximants for an
integral `∫ pairedCauchyKernel u z · ρ(u) du` with `ρ ≥ 0`. -/
theorem antiHerglotz_of_finitePositivePairedTail_limit
    {G : ℂ → ℂ}
    (nodes : ℕ → List ℝ) (weights : ℕ → List ℝ)
    (hweights : ∀ n, ∀ w ∈ weights n, 0 ≤ w)
    (hlim : ∀ z : ℂ,
      Tendsto (fun n => finitePositivePairedTail (nodes n) (weights n) z)
        atTop (𝓝 (G z))) :
    AntiHerglotzUHP G :=
  antiHerglotz_of_pointwise_limit
    (fun n => finitePositivePairedTail_antiHerglotz (nodes n) (weights n) (hweights n))
    hlim

/-- **Positive paired tail limit.** Packages `T : ℂ → ℂ` with data witnessing
it as a pointwise limit of approximants, each anti-Herglotz on the UHP. -/
structure PositivePairedTailLimit (T : ℂ → ℂ) where
  approximants : ℕ → ℂ → ℂ
  approximantsAnti : ∀ n, AntiHerglotzUHP (approximants n)
  tendsto_tail : ∀ z : ℂ, Tendsto (fun n => approximants n z) atTop (𝓝 (T z))

/-- ⭐ **PROVED — a positive paired tail limit is anti-Herglotz.** -/
theorem PositivePairedTailLimit.antiHerglotz
    {T : ℂ → ℂ} (P : PositivePairedTailLimit T) :
    AntiHerglotzUHP T :=
  antiHerglotz_of_pointwise_limit P.approximantsAnti P.tendsto_tail

/-- ⭐ **PROVED — scalar margin domination survives pointwise limits.**
If `errorBound_n z ≤ −(model_n z).im` for all `n` and both sequences
converge pointwise, the inequality holds for the limit. -/
theorem marginDomination_of_pointwise_limit
    {errorBound_n : ℕ → ℂ → ℝ}
    {model_n : ℕ → ℂ → ℂ}
    {errorBound : ℂ → ℝ}
    {model : ℂ → ℂ}
    {z : ℂ}
    (hdom : ∀ n, errorBound_n n z ≤ -(model_n n z).im)
    (hError : Tendsto (fun n => errorBound_n n z) atTop (𝓝 (errorBound z)))
    (hModel : Tendsto (fun n => model_n n z) atTop (𝓝 (model z))) :
    errorBound z ≤ -(model z).im := by
  have h_im : Tendsto (fun n => (model_n n z).im) atTop (𝓝 (model z).im) :=
    (Complex.continuous_im.tendsto _).comp hModel
  have h_neg : Tendsto (fun n => -((model_n n z).im)) atTop (𝓝 (-(model z).im)) :=
    h_im.neg
  exact le_of_tendsto_of_tendsto' hError h_neg hdom

/-- ⭐ **PROVED — xi-shape error-imaginary domination survives pointwise
limits.** If `|(error_n z).im| ≤ −(model_n z).im` for all `n` and both
sequences converge pointwise, the inequality holds for the limit. -/
theorem errorImDomination_of_pointwise_limit
    {error_n model_n : ℕ → ℂ → ℂ}
    {error model : ℂ → ℂ}
    {z : ℂ}
    (hdom : ∀ n, |(error_n n z).im| ≤ -(model_n n z).im)
    (hError : Tendsto (fun n => error_n n z) atTop (𝓝 (error z)))
    (hModel : Tendsto (fun n => model_n n z) atTop (𝓝 (model z))) :
    |(error z).im| ≤ -(model z).im := by
  have h_err_im : Tendsto (fun n => (error_n n z).im) atTop (𝓝 (error z).im) :=
    (Complex.continuous_im.tendsto _).comp hError
  have h_err_abs :
      Tendsto (fun n => |(error_n n z).im|) atTop (𝓝 |(error z).im|) :=
    (_root_.continuous_abs.tendsto _).comp h_err_im
  have h_mod_im :
      Tendsto (fun n => (model_n n z).im) atTop (𝓝 (model z).im) :=
    (Complex.continuous_im.tendsto _).comp hModel
  have h_neg :
      Tendsto (fun n => -((model_n n z).im)) atTop (𝓝 (-(model z).im)) :=
    h_mod_im.neg
  exact le_of_tendsto_of_tendsto' h_err_abs h_neg hdom

/-- **Margin-domination limit package (scalar errorBound form).** Transports
a strict margin inequality on a `region` through pointwise limits. -/
structure MarginDominationLimit
    (errorBound : ℂ → ℝ) (model : ℂ → ℂ) (region : ℂ → Prop) where
  errorBound_n : ℕ → ℂ → ℝ
  model_n : ℕ → ℂ → ℂ
  approximantsDom :
    ∀ n : ℕ, ∀ z : ℂ, region z → errorBound_n n z ≤ -(model_n n z).im
  tendsto_error :
    ∀ z : ℂ, region z →
      Tendsto (fun n => errorBound_n n z) atTop (𝓝 (errorBound z))
  tendsto_model :
    ∀ z : ℂ, region z →
      Tendsto (fun n => model_n n z) atTop (𝓝 (model z))

/-- ⭐ **PROVED — limit margin dominates limit error on the region.** -/
theorem MarginDominationLimit.toMarginInequality
    {errorBound : ℂ → ℝ} {model : ℂ → ℂ} {region : ℂ → Prop}
    (M : MarginDominationLimit errorBound model region) :
    ∀ z : ℂ, region z → errorBound z ≤ -(model z).im := by
  intro z hz
  exact marginDomination_of_pointwise_limit
    (fun n => M.approximantsDom n z hz)
    (M.tendsto_error z hz)
    (M.tendsto_model z hz)

/-- **Error-imaginary domination limit package (xi shape).** Same as
`MarginDominationLimit` but with complex `error` and the absolute-imaginary
inequality used by the xi machinery. -/
structure ErrorImDominationLimit
    (error : ℂ → ℂ) (model : ℂ → ℂ) (region : ℂ → Prop) where
  error_n : ℕ → ℂ → ℂ
  model_n : ℕ → ℂ → ℂ
  approximantsDom :
    ∀ n : ℕ, ∀ z : ℂ, region z → |(error_n n z).im| ≤ -(model_n n z).im
  tendsto_error :
    ∀ z : ℂ, region z →
      Tendsto (fun n => error_n n z) atTop (𝓝 (error z))
  tendsto_model :
    ∀ z : ℂ, region z →
      Tendsto (fun n => model_n n z) atTop (𝓝 (model z))

/-- ⭐ **PROVED — xi-shape: limit model margin dominates limit error
on the region.** -/
theorem ErrorImDominationLimit.toErrorMarginInequality
    {error model : ℂ → ℂ} {region : ℂ → Prop}
    (E : ErrorImDominationLimit error model region) :
    ∀ z : ℂ, region z → |(error z).im| ≤ -(model z).im := by
  intro z hz
  exact errorImDomination_of_pointwise_limit
    (fun n => E.approximantsDom n z hz)
    (E.tendsto_error z hz)
    (E.tendsto_model z hz)

/-! ## Concrete `M_{N,M}` model package (cloud + density-tail)

`M_{N,M}(z) = Σ_{N<n≤M} K_{γ_n}(z) + ∫_{γ_M}^∞ K_u(z)·ρ(u) du` splits as `cloud + densityTail`,
with `cloud` anti-Herglotz and `densityTail` a `PositivePairedTailLimit`. -/

/-- **Abstract `M = cloud + density-limit` model package.** -/
structure FiniteCloudPlusDensityLimitModel (model : ℂ → ℂ) where
  cloud : ℂ → ℂ
  densityTail : ℂ → ℂ
  decomp : ∀ z : ℂ, model z = cloud z + densityTail z
  cloudAnti : AntiHerglotzUHP cloud
  densityTailLimit : PositivePairedTailLimit densityTail

/-- ⭐ **PROVED — abstract cloud + density-limit model is anti-Herglotz.** -/
theorem FiniteCloudPlusDensityLimitModel.antiHerglotz
    {model : ℂ → ℂ} (P : FiniteCloudPlusDensityLimitModel model) :
    AntiHerglotzUHP model := by
  intro z hz
  rw [P.decomp z, Complex.add_im]
  have h_cloud := P.cloudAnti z hz
  have h_dens : (P.densityTail z).im ≤ 0 := P.densityTailLimit.antiHerglotz z hz
  linarith

/-- **Xi-facing known-zeros + density model.** The unbundled
`FiniteCloudPlusDensityLimitModel` with `model` carried as a field
(`cloud := Σ_{N<n≤M} pairedCauchyKernel (γ_n)`, `densityTail :=` the
density-integral Riemann-sum limit). -/
structure XiKnownZerosDensityModel where
  model : ℂ → ℂ
  cloud : ℂ → ℂ
  densityTail : ℂ → ℂ
  decomp : ∀ z : ℂ, model z = cloud z + densityTail z
  cloudAnti : AntiHerglotzUHP cloud
  densityTailLimit : PositivePairedTailLimit densityTail

/-- Project an `XiKnownZerosDensityModel` to the abstract
`FiniteCloudPlusDensityLimitModel`. -/
def XiKnownZerosDensityModel.toFiniteCloudPlusDensityLimitModel
    (P : XiKnownZerosDensityModel) :
    FiniteCloudPlusDensityLimitModel P.model where
  cloud := P.cloud
  densityTail := P.densityTail
  decomp := P.decomp
  cloudAnti := P.cloudAnti
  densityTailLimit := P.densityTailLimit

/-- ⭐ **PROVED — the xi known-zeros + density model is anti-Herglotz.** -/
theorem XiKnownZerosDensityModel.modelAnti
    (P : XiKnownZerosDensityModel) :
    AntiHerglotzUHP P.model :=
  P.toFiniteCloudPlusDensityLimitModel.antiHerglotz

/-- **Xi zero-counting error-margin package.** The concrete fixed-window
bridge: `Λ[Ξ] = modelPackage.model + error` with `|Im error| ≤ −Im model`,
where `modelPackage` carries the cloud + density-tail decomposition and
`error` carries the `S = N − N₀` fluctuation. -/
structure XiZeroCountingErrorMarginPackage where
  modelPackage : XiKnownZerosDensityModel
  error : ℂ → ℂ
  decomp :
    ∀ z : ℂ,
      logDerivativeResponse XiPullback z = modelPackage.model z + error z
  errorMargin :
    ∀ z : ℂ, 0 < z.im →
      |(error z).im| ≤ -(modelPackage.model z).im

/-- Project an `XiZeroCountingErrorMarginPackage` to the abstract
`XiCloudDensityErrorPackage`. -/
noncomputable def XiZeroCountingErrorMarginPackage.toXiCloudDensityErrorPackage
    (P : XiZeroCountingErrorMarginPackage) :
    XiCloudDensityErrorPackage where
  model := P.modelPackage.model
  error := P.error
  decomp := P.decomp
  modelAnti := P.modelPackage.modelAnti
  errorMargin := P.errorMargin

/-- ⭐ **PROVED — xi zero-counting error-margin package ⟹ xi anti-Herglotz
sign.** Project to `XiCloudDensityErrorPackage` and apply its bridge. The
fixed-window structural bridge: once the model package and the margin
inequality are exhibited, the sign condition follows. -/
theorem XiZeroCountingErrorMarginPackage.implies_xiAntiHerglotzSign
    (P : XiZeroCountingErrorMarginPackage) :
    XiPullback.AntiHerglotzSign :=
  P.toXiCloudDensityErrorPackage.implies_xiAntiHerglotzSign

end OverflowResidueRH
