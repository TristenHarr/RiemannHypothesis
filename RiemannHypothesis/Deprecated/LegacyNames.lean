/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.ComplexAnalysis.LogDerivative
import RiemannHypothesis.ComplexAnalysis.PoleProbe
import RiemannHypothesis.RealZeros.Engine
import RiemannHypothesis.Xi.SignTargets
import RiemannHypothesis.XiDecomposition.Model
import RiemannHypothesis.HadamardProduct.CompletedXi
import RiemannHypothesis.HadamardProduct.EntireXi
import RiemannHypothesis.ExplicitFormula.Stieltjes

/-!
# Legacy name compatibility aliases

Old exploratory declaration names, kept alive as thin aliases pointing at the
clean professional names in the structured tree. **This file is never imported
by production modules** — its sole consumer is
`Deprecated/StrippingMonolith.lean`, whose not-yet-migrated regions still
reference the old names. As each later batch migrates those regions, the
corresponding aliases here can be deleted.

Each `alias` is annotated `DEPRECATED: use <clean name>`.
-/

namespace OverflowResidueRH

/-- DEPRECATED: use `positiveEscape_of_localLogDerivPole`. -/
alias localLogDerivPoleDecomposition_forces_escape := positiveEscape_of_localLogDerivPole

/-- DEPRECATED: use `im_principalPart_at_lowerProbe`. -/
alias upper_pole_probe_imag := im_principalPart_at_lowerProbe

/-- DEPRECATED: use `im_principalPart_at_lowerProbe_pos`. -/
alias upper_pole_probe_imag_positive := im_principalPart_at_lowerProbe_pos

/-- DEPRECATED: use `lowerProbe_ne_pole`. -/
alias engine_probe_is_not_the_zero := lowerProbe_ne_pole

/-- DEPRECATED: use `realZeros_of_antiHerglotz_logDerivative`. -/
alias antiHerglotz_plus_symmetry_forces_real_zeros_complex :=
  realZeros_of_antiHerglotz_logDerivative

/-- DEPRECATED: use `AntiHerglotzReflectionData` (generic — the "Xi"/"overflow"
in the old name were exploratory; the structure mentions neither). -/
abbrev AbstractXiOverflowPackage := AntiHerglotzReflectionData

-- Batch 2 (Xi sign conditions): `…Target` → `…Sign`.

/-- DEPRECATED: use `XiPullback.AntiHerglotzSign`. -/
abbrev XiPullbackAntiHerglotzTarget := XiPullback.AntiHerglotzSign

/-- DEPRECATED: use `XiPullback.HerglotzSign`. -/
abbrev XiHerglotzTarget := XiPullback.HerglotzSign

/-- DEPRECATED: use `CompletedXi.leftHalfPlaneLogDerivSign`. -/
abbrev XiLeftHalfLogDerivSignTarget := CompletedXi.leftHalfPlaneLogDerivSign

/-- DEPRECATED: use `XiPullback.AntiHerglotzSign_of_leftHalfPlaneLogDerivSign`. -/
alias XiPullbackAntiHerglotzTarget_of_XiLeftHalfLogDerivSignTarget :=
  XiPullback.AntiHerglotzSign_of_leftHalfPlaneLogDerivSign

/-- DEPRECATED: use `XiPullback.zeros_real_of_regularity_factorization_sign`. -/
alias XiPullback_zeros_real_of_threePackages :=
  XiPullback.zeros_real_of_regularity_factorization_sign

-- Batch 2b (Mathlib-grounded entire ξ): `…Target` → `…Sign`/`…Reflection`.

/-- DEPRECATED: use `EntireXi.schwarzReflection`. -/
abbrev entireRiemannXi_schwarz_target := EntireXi.schwarzReflection

/-- DEPRECATED: use `EntireXiPullback.AntiHerglotzSign`. -/
abbrev EntireXiPullbackAntiHerglotzTarget := EntireXiPullback.AntiHerglotzSign

/-- DEPRECATED: use `EntireXi.leftHalfPlaneLogDerivSign`. -/
abbrev EntireXiLeftHalfLogDerivSignTarget := EntireXi.leftHalfPlaneLogDerivSign

/-- DEPRECATED: use `EntireXiPullback.AntiHerglotzSign_of_leftHalfPlaneLogDerivSign`. -/
alias EntireXiPullbackAntiHerglotzTarget_of_EntireXiLeftHalfLogDerivSignTarget :=
  EntireXiPullback.AntiHerglotzSign_of_leftHalfPlaneLogDerivSign

/-- DEPRECATED: use `EntireXiPullback.antiHerglotzReflectionData`. -/
noncomputable alias EntireXiPullback_overflowPackage :=
  EntireXiPullback.antiHerglotzReflectionData

/-- DEPRECATED: use `EntireXiPullback.zeros_real_of_regularity_and_sign`. -/
alias EntireXiPullback_zeros_real_of_regularity_and_signTarget :=
  EntireXiPullback.zeros_real_of_regularity_and_sign

/-- DEPRECATED: use `EntireXiPullback.zeros_real_of_schwarz_and_sign`. -/
alias EntireXiPullback_zeros_real_of_schwarz_and_signTarget :=
  EntireXiPullback.zeros_real_of_schwarz_and_sign

-- Batch 2b-ii (Mellin/Hurwitz Schwarz discharge + capstones).

/-- DEPRECATED: use `EntireXi.schwarzReflection_holds`. -/
alias entireRiemannXi_schwarz_target_holds := EntireXi.schwarzReflection_holds

/-- DEPRECATED: use `EntireXiPullback.zeros_real_of_hurwitzReality_and_sign`. -/
alias EntireXiPullback_zeros_real_of_hurwitz_target_and_signTarget :=
  EntireXiPullback.zeros_real_of_hurwitzReality_and_sign

/-- DEPRECATED: use `EntireXiPullback.zeros_real_of_sign`. -/
alias EntireXiPullback_zeros_real_of_signTarget :=
  EntireXiPullback.zeros_real_of_sign

-- XiDecomposition.Model (error-margin engine): `…implies_XiPullbackAntiHerglotzTarget`
-- → `…implies_xiAntiHerglotzSign`.

/-- DEPRECATED: use `XiCloudDensityErrorPackage.implies_xiAntiHerglotzSign`. -/
alias XiCloudDensityErrorPackage.implies_XiPullbackAntiHerglotzTarget :=
  XiCloudDensityErrorPackage.implies_xiAntiHerglotzSign

/-- DEPRECATED: use `XiCloudDensityCoveringFamily.implies_xiAntiHerglotzSign`. -/
alias XiCloudDensityCoveringFamily.implies_XiPullbackAntiHerglotzTarget :=
  XiCloudDensityCoveringFamily.implies_xiAntiHerglotzSign

/-- DEPRECATED: use `XiAdaptiveErrorMarginHypothesis.implies_xiAntiHerglotzSign`. -/
alias XiAdaptiveErrorMarginHypothesis.implies_XiPullbackAntiHerglotzTarget :=
  XiAdaptiveErrorMarginHypothesis.implies_xiAntiHerglotzSign

-- HadamardProduct.CompletedXi (Xi-Hadamard log-deriv sources): the exploratory `…AFZ`
-- jargon expanded to clean namespaced `…AwayFromZeros` names.

/-- DEPRECATED: use `XiPullback.HadamardLogDerivSource`. -/
abbrev XiHadamardLogDerivativeSource := XiPullback.HadamardLogDerivSource

/-- DEPRECATED: use `XiPullback.HadamardLogDerivSourceAwayFromZeros`. -/
abbrev XiHadamardLogDerivativeSourceAFZ := XiPullback.HadamardLogDerivSourceAwayFromZeros

/-- DEPRECATED: use `XiPullback.HadamardLogDerivSourceAwayFromZeros.of_unguarded`. -/
alias XiHadamardLogDerivativeSourceAFZ_of_unguarded :=
  XiPullback.HadamardLogDerivSourceAwayFromZeros.of_unguarded

/-- DEPRECATED: use `CompletedXi.LogDerivSourceAwayFromZeros`. -/
abbrev CompletedXiLogDerivativeSourceAFZ := CompletedXi.LogDerivSourceAwayFromZeros

/-- DEPRECATED: use `XiPullback.HadamardLogDerivSourceAwayFromZeros.of_completedXi`. -/
noncomputable alias XiHadamardLogDerivativeSourceAFZ_of_completedXi :=
  XiPullback.HadamardLogDerivSourceAwayFromZeros.of_completedXi

/-- DEPRECATED: use `CompletedXi.HadamardProductData`. -/
abbrev CompletedXiHadamardProductData := CompletedXi.HadamardProductData

/-- DEPRECATED: use `CompletedXi.LogDerivSourceAwayFromZeros.of_hadamardProductData`. -/
alias CompletedXiLogDerivativeSourceAFZ_of_hadamardProductData :=
  CompletedXi.LogDerivSourceAwayFromZeros.of_hadamardProductData

-- Wave 0. `AFZ` jargon expanded; the banned `Phase1IBP` namespace de-namespaced.

/-- DEPRECATED: use `EntireXiLogDerivativeSourceAwayFromZeros`. -/
abbrev EntireXiLogDerivativeSourceAFZ := EntireXiLogDerivativeSourceAwayFromZeros

/-- DEPRECATED: use `OrderedFluctuationMeasureData` (the `Phase1IBP` namespace is a banned name). -/
abbrev Phase1IBP.OrderedFluctuationMeasureData :=
  _root_.OverflowResidueRH.OrderedFluctuationMeasureData

/-- DEPRECATED: use `smoothCountingPrimitive` (the `Phase1IBP` namespace is a banned name). -/
noncomputable alias Phase1IBP.smoothCountingPrimitive :=
  _root_.OverflowResidueRH.smoothCountingPrimitive

-- Wave 1.

/-- DEPRECATED: use `CompletedXi.LogDerivSourceAwayFromZeros.of_entireXi`. -/
noncomputable alias CompletedXiLogDerivativeSourceAFZ.of_entireXi :=
  _root_.OverflowResidueRH.CompletedXi.LogDerivSourceAwayFromZeros.of_entireXi

/-- DEPRECATED: use `canonicalEntireXiLogDerivativeSourceAwayFromZeros`. -/
noncomputable alias canonicalEntireXiLogDerivativeSourceAFZ :=
  _root_.OverflowResidueRH.canonicalEntireXiLogDerivativeSourceAwayFromZeros

/-- DEPRECATED: use `discreteCountingPrimitive` (the `Phase1IBP` namespace is a banned name). -/
noncomputable alias Phase1IBP.discreteCountingPrimitive :=
  _root_.OverflowResidueRH.discreteCountingPrimitive

-- Wave 2. `AFZ` jargon expanded; the banned `Phase1IBP` namespace de-namespaced.

/-- DEPRECATED: use `canonicalCompletedXiLogDerivativeSourceAwayFromZeros`. -/
noncomputable alias canonicalCompletedXiLogDerivativeSourceAFZ :=
  _root_.OverflowResidueRH.canonicalCompletedXiLogDerivativeSourceAwayFromZeros

/-- DEPRECATED: use `finiteFluctuationPrimitive` (the `Phase1IBP` namespace is a banned name). -/
noncomputable alias Phase1IBP.finiteFluctuationPrimitive :=
  _root_.OverflowResidueRH.finiteFluctuationPrimitive

end OverflowResidueRH
