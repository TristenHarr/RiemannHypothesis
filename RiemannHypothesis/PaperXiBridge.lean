/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.PaperCore
import RiemannHypothesis.ComplexAnalysis.SymmetryGrowthObstruction
import RiemannHypothesis.HadamardProduct.CompletedLFunction
import RiemannHypothesis.HadamardProduct.CanonicalProductMultiplicity
import RiemannHypothesis.RealZeros.LaguerrePolyaApproximation
import RiemannHypothesis.RealZeros.SymmetricQuartetProbe
import RiemannHypothesis.Reduction.ArgumentPrincipleBacklund
import RiemannHypothesis.Reduction.BacklundCanonicalDivisor
import RiemannHypothesis.Xi.CanonicalDivisor
import RiemannHypothesis.Xi.CanonicalProductCharacteristicGrowth
import RiemannHypothesis.Xi.CanonicalProductOrderOneGrowth
import RiemannHypothesis.Xi.CanonicalProductPairedGrowth
import RiemannHypothesis.Xi.CanonicalQuotientCriterion
import RiemannHypothesis.Xi.CanonicalQuotientCharacteristicGrowth
import RiemannHypothesis.Xi.CanonicalQuotientLogNormGrowth
import RiemannHypothesis.Xi.CanonicalQuotientThetaCharacteristicGrowth
import RiemannHypothesis.Xi.CompletedLFunctionInstance
import RiemannHypothesis.Xi.DerivativeCompanionHermiteBiehlerCriterion
import RiemannHypothesis.Xi.DyadicZeroCountBridge
import RiemannHypothesis.Xi.EntireXiLogNormGrowth
import RiemannHypothesis.Xi.EntireXiMellinGrowth
import RiemannHypothesis.Xi.EntireXiOrderOneGrowth
import RiemannHypothesis.Xi.EntireXiIndicatorUpper
import RiemannHypothesis.Xi.HadamardLogDerivativeCriterion
import RiemannHypothesis.Xi.JensenDyadicCountBridge
import RiemannHypothesis.Xi.JensenHermiteBiehlerCriterion
import RiemannHypothesis.Xi.RiemannHypothesisBridge
import RiemannHypothesis.Xi.StrictLagariasCriterion
import RiemannHypothesis.Xi.ThetaKernelMellinGrowth
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence
import RiemannHypothesis.Xi.ZetaBacklundTuringCriterion
import RiemannHypothesis.Xi.ZetaMultiplicityBridge
import RiemannHypothesis.Xi.ZetaSquareCompletedLFunctionInstance

/-!
# Riemann-xi bridge for the paper artifact

This aggregate extends the reusable logarithmic-derivative core by the exact
connection to Mathlib's `RiemannHypothesis`.  It proves that the zeros of the
project's Mathlib-grounded entire xi function are precisely Mathlib's
nontrivial zeta zeros, including the exceptional-point analysis at `0`, `1`,
and the negative even integers.  Consequently, Mathlib's Riemann hypothesis is
equivalent both to critical-line localization of `entireRiemannXi` and to
real-rootedness of `EntireXiPullback`.

The strict Lagarias positivity condition implies RH without any auxiliary
factorization assumption; the positivity condition itself is not proved. In
the reverse direction, the pullback's canonical analytic-order divisor is now
constructed unconditionally, including its finite origin multiplicity,
multiplicity-bearing nonzero occurrences, local finiteness, norm properness,
and countability. Exact analytic multiplicity is transferred to the
corresponding zeta zeros. Under the inverse-square distribution input, the
occurrence-indexed canonical product is entire and its analytic order agrees
with the xi pullback at every point, including the origin; its logarithmic
derivative is the regularized series away from its indexed zeros. A
multiplicity-aware Backlund--Turing bridge proves that an eventual logarithmic
norm-shell count supplies the complete inverse-square distribution input. Its
canonical reduction-layer adapter derives the shell geometry. The canonical
positive-height occurrence count is proved equal to the actual
multiplicity-weighted Mathlib zeta-zero count.  At the older concrete-
remainder interface the only field is the logarithmic bound for `Nζ - N₀`;
the newer direct contour front end exposes the two analytic constructions
needed to supply it: a Riemann--von Mangoldt argument formula tied to the fixed
rectangle integral and a Backlund bound for that same argument term.

The remaining sufficient input is isolated in a smaller punctured
logarithmic-derivative package. In its canonical specialization the fields are
the zero distribution, a constant coefficient, and the expansion itself.
Exact negation pairing forces that coefficient to be zero, while evenness and
proved nonconstancy force nonempty residue support. Backlund--Turing can
discharge the distribution field but not the expansion. An alternative
canonical-remainder package asks for an entire sublinear extension and derives
the constant expansion by Cauchy rigidity. The canonical quotient package
goes further: divisor matching automatically completes a nowhere-zero entire
quotient and constructs a global entire logarithm. Borel--Caratheodory shows
that only a one-sided subquadratic upper bound on the logarithm of the quotient
norm is needed; no reciprocal or imaginary-part estimate is assumed.
An alternative dyadic-count bridge applies Mathlib's Jensen inequality to the
actual xi pullback. It proves the exact occurrence-to-divisor comparison and
turns a dyadic xi boundary bound into
`N(2^n) = O((n+1) 2^n)` and hence inverse-square distribution. A broader fixed
geometric rate below `4^n` is also supported; bare `o(4^n)` is correctly not
treated as summable. Mathlib's actual modified self-dual theta kernel has
global two-sided exponential decay, and its Mellin transform satisfies an
explicit factorial envelope. The factorial-to-dyadic conversion and the
polynomial prefactor of xi are now formalized, so this route constructs the
canonical xi-zero distribution unconditionally.

The quotient-growth boundary is sharpened by a Poisson--Nevanlinna route.
Subquadratic upper growth of xi and subquadratic characteristic of the
canonical product imply the one-sided pointwise quotient log-norm estimate;
no reciprocal or pointwise denominator lower bound is used. Evenness then
kills the affine slope and yields a nonzero constant-times-product
factorization. Maximum modulus propagates the unconditional theta/Jensen
circle estimate to subquadratic pointwise xi log-norm growth. A finite-head,
inverse-square-tail majorant gives subquadratic log-norm and Nevanlinna
characteristic growth of the canonical product. Thus the quotient-growth
package, canonical logarithmic-derivative expansion, constant factorization,
and RH--Lagarias equivalence are all constructed without auxiliary
hypotheses. The older exact affine genus-one factorization package maps to the
same minimal interface by a proved adapter. The concrete zeta
Backlund--Turing remainder bound remains a separate classical route to the
distribution result, but is no longer needed for the unconditional capstone.

The follow-up layer strengthens and stress-tests this architecture.  The
dyadic theta estimate is propagated to an explicit radial `O(r log r)` upper
bound for `log ‖EntireXiPullback z‖`, retaining visible constants instead of
only its subquadratic consequence.  The actual nonzero-zero canonical product
also receives explicit dyadic `O(r (log r + 1)^2)` growth data with visible
constants and no finite-type claim.  A generic completed-L-function package,
independent of xi imports, derives canonical-product divisor and growth
theorems plus an all-real-zeros/strict-anti-Herglotz equivalence; the actual xi
pullback inhabits that package unconditionally.  A first Laguerre--Polya
closure layer passes the logarithmic-derivative sign and real-rootedness from
locally uniformly convergent real-rooted polynomial approximants.  Explicit
symmetric-quartet probes witness how an off-real orbit violates the sign away
from its zeros.  Conversely, multiplication by `exp(z^2)` preserves the zero
set, evenness, and Schwarz symmetry while adding the exact drift `2z` to the
logarithmic derivative, formally ruling out symmetry-only shortcuts.  A
lightweight derivative-companion bridge identifies the strict sign exactly
with `||F + I F'|| > ||F - I F'||` in the upper half-plane and yields an
unconditional Hermite--Biehler-style xi criterion; it does not claim the full
classical Hermite--Biehler theorem or de Branges theory.

The completed-L product closure is instantiated by the centered entire
completion of `zeta(s)^2`. This is a genuine degree-two self-dual product
L-function and a fully inhabited second package, but it is deliberately not
presented as an arithmetically independent primitive L-function: squaring
does not change the zero set, so its real-zero and sign criteria remain
equivalent to RH.

The optional direct route is now attached to a fixed four-edge rectangle
integral of `zeta'/zeta`; its argument index cannot be manufactured by simply
declaring it equal to the desired zero count.  A Riemann--von Mangoldt formula
for that explicit argument term and an eventual Backlund `O(log T)` estimate
produce the existing concrete remainder package, and the resulting divisor
is propositionally identical to the theta/Jensen divisor.  The residue
identity and Backlund estimate remain the honest analytic work on this
independent route.
-/
