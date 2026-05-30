The finished migration should preserve **the mathematical spine**, **the build/caching gains**, and **the audit boundary**. Everything else is negotiable.

## 1. The core theorem chain must survive

At the end, the project should still prove this chain:

```text
Turing/Backlund bounds
+ Hadamard product identity
+ Stieltjes explicit-formula identities
+ zero-start / first-zero gap data
⇒ XiPullbackAntiHerglotzTarget
⇒ zeros of Xi are real, via the sign-law engine
```

The old sketch’s cleanest form is essentially:

```lean
XiPullbackAntiHerglotzTarget_of_directNonTuringInputsAFZ_turingBundle
```

but in the new project we should expose this under a cleaner name like:

```lean
XiPullback.antiHerglotz_of_explicitFormulaReduction
```

or:

```lean
XiPullback.antiHerglotz_of_hadamard_stieltjes_turing
```

Do not regress to a theorem that requires a giant undifferentiated hypothesis blob.

## 2. The sign-law engine must remain independent

This is the reusable heart:

```text
anti-Herglotz log derivative
+ Schwarz/reflection symmetry
+ local pole behavior at zeros
⇒ all zeros real
```

This layer should remain **zeta-free** and **Xi-free**. It should live in something like:

```text
ComplexAnalysis/
RealZeros/
```

Key declarations to preserve:

```lean
AntiHerglotzUHP
logDerivativeResponse
LocalLogDerivPoleDecomposition
LogDerivPoleWitnessLaw
antiHerglotz_plus_symmetry_forces_real_zeros_complex
entire_function_roots_real_of_analytic_factor_antiHerglotz_and_conjSymm
```

This is one of the highest-value parts of the formalization.

## 3. The Xi definitions and sign targets must remain clear

We need clean, stable definitions of:

```lean
completedXiFunction
XiPullback
entireRiemannXi
EntireXiPullback
XiPullbackAntiHerglotzTarget
XiLeftHalfLogDerivSignTarget
EntireXiLeftHalfLogDerivSignTarget
```

And the chain-rule bridges:

```lean
XiPullback_logDeriv_chain_rule
EntireXiPullback_logDeriv_chain_rule
```

The project should always make clear which function is:

```text
textbook Xi with Gamma factor
```

and which is:

```text
Mathlib-grounded entire Xi
```

That distinction is mathematically important and should not get blurred.

## 4. The decomposition must remain definitional

This is a major non-regression point:

```text
Λ[Ξ] = finite cloud + smooth tail + residual
```

The residual should remain defined as the difference:

```lean
xiResidualError M z =
  logDerivativeResponse XiPullback z - M.model z
```

So the decomposition is not a fragile analytic assumption; it is a definitional identity.

Preserve:

```lean
pairedFiniteCloudFromZeros
zeroDensitySmoothTailModel
CloudDensityTailModelDecomposition
honestZeroDensityModelTwoPi
xiResidualError
xiResidualError_decomp
```

## 5. The model side must stay unconditional

The migration must preserve the fact that the finite cloud and smooth tail are anti-Herglotz by construction.

Core facts:

```text
paired Cauchy kernels have nonpositive imaginary part in UHP
finite positive clouds inherit anti-Herglotz
smooth density tail inherits anti-Herglotz
smooth tail has quantitative lower bound
low-box model arithmetic is discharged
```

Key declarations or replacements:

```lean
pairedCauchyKernel
pairedCauchyImKernel
pairedCauchyKernel_im_nonpos_at
smoothTailRationalLowerBoundAbs
HonestSmoothTailRationalLB_twoPi
hmodelAnti_of_honestZeroDensityModel
LowExplicitArithmeticBound_11_14_half
```

Do not accidentally turn model-side facts back into hypotheses.

## 6. The AFZ guard discipline must survive

This is crucial. Any public analytic identity involving:

```lean
logDerivativeResponse XiPullback
xiResidualError
Hadamard zero contribution
Stieltjes equality
```

must be **away from zeros** unless there is a specific totalization lemma handling the zero case.

In public names, prefer:

```lean
AwayFromZeros
```

over cryptic `AFZ`, but the concept must remain.

Non-regression rule:

```text
No unguarded Hadamard/Stieltjes/log-derivative identity over Xi zeros.
```

This protects the project from smuggling RH into a hypothesis.

## 7. The Hadamard and Stieltjes hypotheses must remain identity-only

The old audit layer is one of the most valuable pieces conceptually. Preserve the classification:

```text
Hadamard product theorem = identity/growth/LUC content
Stieltjes explicit formula = identity content
Turing/Backlund envelope = sign/estimate content
```

Core audit goal:

```text
If RH-strength enters, it enters through Turing/Backlund/zero-gap estimates, not through Hadamard or Stieltjes identities.
```

Preserve or rename:

```lean
HadamardInputsAreClassical
StieltjesInputsArePureIdentities
PathBSignOrEnvelopeInputs
```

as something like:

```lean
HadamardIdentityContent
StieltjesIdentityContent
SignEstimateContent
ReductionHypothesisAudit
```

## 8. Gamma cancellation must remain discharged

The refactor should not reintroduce Gamma cancellation as an external hypothesis.

The project should preserve:

```text
textbook completed Xi = Mathlib entire Xi away from Gamma-pole pullbacks
Gamma-pole set is closed
raw completed-zeta off-pole formula is proved from Mathlib
Gamma bridge disappears from final hypotheses
```

Key declarations or replacements:

```lean
gammaPoleSet
isClosed_gammaPoleSet
CompletedXiNonzeroExcludesGammaPole
CompletedRiemannZetaRawOffPoleFormula
completedRiemannZetaRawOffPoleFormula
entireXiToCompletedXiLogDerivBridge
completedXiRawEntireXiOffPolePointwiseFormula
```

The final reduction should not ask the user for a Gamma-bridge hypothesis.

## 9. The remaining assumptions should be exactly the classical ones

At the end, the project should make the remaining mathematical obligations obvious:

```text
P1. Backlund/Turing envelope bounds.
P2. Entire-Xi Hadamard product theorem.
P3. AFZ Stieltjes explicit-formula identities.
```

Plus simple zero-start/gap data like `Z ≥ 15`.

If the final theorem requires fifteen technical adapter structures, the migration failed aesthetically.

A clean final hypothesis structure might be:

```lean
structure ReductionHypotheses where
  turingBounds : TuringBoundHypotheses
  hadamard : EntireXiHadamardIdentity
  stieltjes : PullbackStieltjesIdentities
  zeroStart : ZeroStartHypothesis
```

## 10. Build-time goals must be measurable

The migration should not just “look nicer.” It should make local work fast.

Core build goals:

```text
1. Foundational files check quickly.
2. Editing Cauchy kernels does not rebuild Hadamard or Turing certificates unless imported.
3. Editing a certificate table does not rebuild the sign-law engine.
4. The old monolith is not imported by default.
5. There is no new mega-file replacing the old mega-file.
```

Practical invariant:

```bash
lake env lean RiemannHypothesis/ComplexAnalysis/AntiHerglotz.lean
lake env lean RiemannHypothesis/RealZeros/Engine.lean
lake env lean RiemannHypothesis/Xi/SignTargets.lean
```

should be routine.

The full build can be slower, but day-to-day agent work should use one-file checks.

## 11. Public names should be mathematical, not historical

Do not regress to names like:

```text
PathB
Phase1
FrontDoor
FullBundle
DirectInputs
SourceInputs
RawComponents
grid2
CW34
```

Those can live in `Deprecated/LegacyNames.lean` if needed.

Public-facing modules should use names like:

```text
ExplicitFormula
Reduction
HadamardProduct
GammaCancellation
StieltjesIntegral
TuringBoundHypotheses
AnalyticIdentityHypotheses
PullbackStieltjesIdentities
```

## 12. No proof-integrity regression

The old sketch emphasizes:

```text
no axioms
no executable sorry
sorry only in prose/comments
```

The new project should enforce:

```bash
grep -R "^axiom " RiemannHypothesis
grep -R "sorry" RiemannHypothesis
grep -R "admit" RiemannHypothesis
```

Any exception should be intentional, documented, and temporary. Ideally there are none.

---

# The finish-line checklist

When the migration is “done,” we should be able to say yes to all of these:

```text
[ ] The sign-law engine is small, reusable, and Xi-free.
[ ] Polynomial real-rootedness sanity check still works.
[ ] Entire-function real-zero capstone still works.
[ ] Xi textbook and Mathlib-grounded definitions are both present and clearly related.
[ ] Xi sign targets and chain rules are intact.
[ ] Cloud + smooth tail model is anti-Herglotz unconditionally.
[ ] Residual is defined by difference, not postulated.
[ ] Low/mid/high residual regions are represented cleanly.
[ ] AFZ / away-from-zeros discipline is preserved.
[ ] Hadamard identity content is separated from sign estimates.
[ ] Stieltjes identity content is separated from sign estimates.
[ ] Gamma cancellation is discharged internally.
[ ] Final reduction depends only on Turing/Backlund, Hadamard, Stieltjes, and zero-start/gap hypotheses.
[ ] Deprecated exploratory names are quarantined.
[ ] No new monolith exists.
[ ] Local file checks are fast enough for agents.
[ ] No new axioms/admits/executable sorries.
```

In one sentence: **the finished migration should preserve the theorem chain and audit boundary while replacing exploratory scaffolding with a clean mathematical API and fast modular builds.**
