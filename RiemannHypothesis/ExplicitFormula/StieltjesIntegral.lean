/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# ExplicitFormula.StieltjesIntegral

The abstract limit step behind the Stieltjes explicit formula: if finite Hadamard/zero
contributions converge, the finite tails converge, and each finite stage decomposes as
`A F = M + Tail F`, then the limiting contribution decomposes as `Z = M + L`. Identity
content only.

## Main declarations

* `stieltjes_limit_identity_of_finite_decompositions` — finite Stieltjes decompositions
  pass to the limit.
-/

namespace OverflowResidueRH

open Filter Topology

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
