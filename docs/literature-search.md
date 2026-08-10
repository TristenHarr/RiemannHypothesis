# Bounded literature and novelty search

**Search status:** refreshed 2026-08-04.

This note records the prior-art search used to calibrate the paper's novelty
claims. It is a bounded search, not a proof of priority: public source-code
search can miss unindexed repositories, private developments, unpublished
work, and work described under different terminology. Any priority wording in
the paper should therefore remain qualified by "to our knowledge" and should
be revisited immediately before submission.

## Reviewer-facing conclusion

The mathematics motivating this artifact is classical. In particular,
Lagarias proved the Riemann hypothesis equivalent to strict positivity of the
real part of the logarithmic derivative of the Riemann xi function in the
half-plane `Re(s) > 1/2`. The paper must not present that criterion, the local
pole argument, the canonical-product calculation, or the polynomial root
criterion as new mathematics.

The defensible contribution is instead a formalization and integration claim:

> The underlying complex analysis and number theory are classical. To our
> knowledge, after the bounded search documented below, this is the first Lean
> development we located that combines a local logarithmic-derivative
> pole-exclusion argument for nontrivial entire functions, exact polynomial
> half-plane and real-rootedness equivalences, a normalized genus-one product
> convergence and logarithmic-derivative sign theory, and an exact bridge from
> the Riemann-xi pullback zero statement to Mathlib's
> `RiemannHypothesis`. Novelty is claimed only for the verified formal
> architecture and its integration with Mathlib, not for the underlying
> mathematical criteria.

This is deliberately a claim about the combined Lean development. The search
does **not** justify claims such as "the first formalization in any proof
assistant," "the first formalization of the Riemann hypothesis," "the first
Herglotz formalization," or "a new criterion for the Riemann hypothesis."

## Exact status of the Lagarias equivalence

The distinction between an unconditional equivalence and a proof of either
side is essential.  The artifact now proves the assumption-free theorem

```lean
riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional :
  RiemannHypothesis <-> EntireXi.LagariasPositivity
```

This proves neither `RiemannHypothesis` nor
`EntireXi.LagariasPositivity`.

The artifact unconditionally proves:

- `EntireXi.LagariasPositivity` is equivalent to the totalized strict
  right-half-plane sign formulation;
- that sign formulation is equivalent to strict anti-Herglotz behavior of the
  critical-line pullback;
- either strict sign formulation implies Mathlib's literal
  `RiemannHypothesis`.

Earlier modules expose the reverse implication through three explicit
canonical interfaces in
[`RiemannHypothesis/Xi/HadamardLogDerivativeCriterion.lean`](../RiemannHypothesis/Xi/HadamardLogDerivativeCriterion.lean)
and
[`RiemannHypothesis/Xi/CanonicalQuotientCriterion.lean`](../RiemannHypothesis/Xi/CanonicalQuotientCriterion.lean).
`EntireXiPullbackCanonicalHadamardLogDerivativeData` asks for the exact
multiplicity-weighted inverse-square distribution and a punctured canonical
response expansion.  The alternative, growth-explicit
`EntireXiPullbackCanonicalRemainderData` asks instead for that distribution
plus an entire extension of the response remainder satisfying
`o(‖z‖)` growth.  A moving-center Cauchy estimate proves that remainder
constant, and exact negation symmetry then forces the constant to vanish.
The corresponding conditional capstone is

```lean
theorem riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalRemainderData
    (H : EntireXiPullbackCanonicalRemainderData) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity
```

Those signatures remain useful for modularity.  They are no longer the final
claim boundary: `UnconditionalLagariasEquivalence.lean` constructs the
canonical response data through the quotient-growth route.

The older `EntireXiPullbackExpAffineHadamardData` remains as a stronger
compatibility route and maps to the smaller response interface by a proved
adapter.  The active theta--Mellin/Jensen route now constructs the canonical
distribution.  Maximum modulus constructs xi upper growth, inverse-square
summability constructs canonical-product characteristic growth, and the First
Main Theorem plus Poisson constructs the one-sided quotient bound.  Borel--
Caratheodory and Cauchy rigidity then construct the response package and exact
Lagarias equivalence.  The entire-remainder, explicit-log, and Backlund--
Turing structures remain alternative interfaces rather than missing inputs
to the headline theorem.

Accordingly, the artifact contains an unconditional formalization of the full
Lagarias `if and only if`, but it does not prove RH. The detailed theorem and
dependency boundary is recorded in
[`paper-theorem-map.md`](paper-theorem-map.md) and
[`paper-architecture.md`](paper-architecture.md).

## Closest mathematical prior work

### The exact classical criterion

1. Jeffrey C. Lagarias, "On a positivity property of the Riemann
   xi-function," *Acta Arithmetica* **89**(3) (1999), 217--234.
   [DOI: 10.4064/aa-89-3-217-234](https://doi.org/10.4064/aa-89-3-217-234)
   ([publisher record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/89/3/110751/on-a-positivity-property-of-the-riemann-function)).
   This is the closest mathematical predecessor. It proves the strict
   logarithmic-derivative positivity criterion for xi and gives a more general
   theorem for admissible zero sets and canonical products.

2. Jeffrey C. Lagarias, "Correction to: 'On a positivity property of the
   Riemann xi-function'," *Acta Arithmetica* **116**(3) (2005), 293--294.
   [DOI: 10.4064/aa116-3-5](https://doi.org/10.4064/aa116-3-5)
   ([publisher record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/116/3/81942/correction-to-8220-on-a-positivity-property-of-the-riemann-xi-function-8221-acta-arith-89-1999-217-8211-234)).
   The correction repairs Lemma 3.1 and a sign in equation (3.8); both the
   original article and the correction should be cited.

3. Masatoshi Suzuki, "Aspects of the screw function corresponding to the
   Riemann zeta-function," *Journal of the London Mathematical Society*
   **108**(4) (2023), 1448--1487.
   [DOI: 10.1112/jlms.12785](https://doi.org/10.1112/jlms.12785)
   ([author preprint, arXiv:2206.03682](https://arxiv.org/abs/2206.03682)).
   Suzuki explicitly places the rotated logarithmic derivative in the
   Nevanlinna/Pick/Herglotz framework. This supports the terminology but also
   rules out presenting that interpretation as new.

### Recent work on the same positivity function

- Edvinas Goldštein and Andrius Grigutis, "On a positivity property of the
  real part of logarithmic derivative of the Riemann xi-function,"
  *Journal of Mathematical Inequalities* **18**(3) (2024), 829--845,
  [DOI: 10.7153/jmi-2024-18-45](https://doi.org/10.7153/jmi-2024-18-45)
  ([arXiv:2201.08599](https://arxiv.org/abs/2201.08599)). This studies
  positivity in subregions near the critical line; it is mathematical rather
  than proof-assistant prior art.
- Andrius Grigutis and Lukas Turčinskas, "Note on the positivity of the real
  part of the log-derivative of the Riemann xi-function near the critical
  line," *Lithuanian Mathematical Journal* (2026),
  [DOI: 10.1007/s10986-026-09708-3](https://doi.org/10.1007/s10986-026-09708-3)
  ([arXiv:2509.18963](https://arxiv.org/abs/2509.18963)). This is a recent
  continuation of the analytic study and is not a Lean formalization of the
  Lagarias equivalence.

These papers reinforce that the positivity problem itself is an active but
established analytic-number-theory topic. They do not overlap the present
formal proof architecture.

## Closest formalizations and formal libraries

| Source | What it contains | Relation to this artifact |
|---|---|---|
| David Loeffler and Michael Stoll, "Formalizing zeta and L-functions in Lean," *Annals of Formalized Mathematics* **1** (2025), [DOI: 10.46298/afm.15328](https://doi.org/10.46298/afm.15328), [journal record](https://afm.episciences.org/paper/view/id/15954) | Mathlib's zeta and L-function infrastructure, including a formal statement of RH. | The closest published Lean foundation. It does not claim the Lagarias logarithmic-derivative criterion. |
| Mathlib, [`Mathlib.NumberTheory.LSeries.RiemannZeta`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/RiemannZeta.html) | `riemannZeta`, completed zeta, functional equations, and `RiemannHypothesis`. | The present xi bridge targets this literal definition rather than a custom proxy. No Lagarias criterion was found in the searched snapshot. |
| Manuel Eberl, "Nine Chapters of Analytic Number Theory in Isabelle/HOL," ITP 2019, [DOI: 10.4230/LIPIcs.ITP.2019.16](https://doi.org/10.4230/LIPIcs.ITP.2019.16); [AFP zeta entry](https://isa-afp.org/entries/Zeta_Function.html) | Riemann and Hurwitz zeta functions, Dirichlet L-functions, and major analytic-number-theory results in Isabelle/HOL. | Important cross-prover prior art, but no located logarithmic-derivative RH criterion. |
| Brandon H. Gomes and Alex Kontorovich, [`lean-riemann-hypothesis`](https://github.com/bhgomes/lean-riemann-hypothesis) | An eta-based RH statement built from an explicit assumption layer, with a Mathlib witness for those assumptions. | RH-adjacent Lean work, but not a log-derivative criterion and not the exact Mathlib xi/RH bridge proved here. |
| [`seb488/LeanComplexAnalysis`](https://github.com/seb488/LeanComplexAnalysis) | Among other results, a Lean Herglotz--Riesz representation theorem for positive harmonic functions on the unit disk. | Different theorem and domain. Its existence makes any broad "first Herglotz formalization" claim untenable. |
| Avi Gershon, "On the Log-Concavity of the Riemann Xi Kernel," [Preprints.org v2 (2026)](https://www.preprints.org/manuscript/202604.0159), with [`xi-log-concavity`](https://github.com/gershonavi/xi-log-concavity) | Lean work on xi-kernel log-concavity/TP2. The preprint is not peer reviewed, and its status table marks several analytic bridge facts as axiomatized. | Adjacent xi-related Lean work, but a different criterion; TP2 is explicitly weaker than the TP-infinity/real-zero condition associated with RH. |
| Zhixin Hu, Tao Xu, Xiaodian Sun, Li Jin, and Momiao Xiong, "VGPT-RSI for RH-Adjacent Formal Progress," [arXiv:2606.15096](https://arxiv.org/abs/2606.15096) | Rocq/CoqInterval finite certificates for the *elementary divisor-sum* criterion also associated with Lagarias; the authors explicitly leave the global tail and equivalence route unresolved. | Different theorem from Lagarias's 1999 xi logarithmic-derivative criterion. It is relevant when checking broad cross-prover priority or ambiguous uses of "Lagarias criterion," but does not overlap the present analytic formalization. |

This table prevents several overbroad priority claims. The present artifact is
not the first Lean project to mention RH, zeta, xi, or Herglotz ideas. The
potentially distinctive point is the particular combination of
logarithmic-derivative pole exclusion, exact polynomial equivalences,
genus-one product analysis, and the literal Mathlib RH bridge.

In particular, "Lagarias criterion" is ambiguous in search results: it can
refer either to the 1999 xi logarithmic-derivative positivity theorem studied
here or to Lagarias's later elementary divisor-sum inequality. Results about
the latter are not prior formalizations of the former and should be identified
by their full statement rather than by surname alone.

## Search protocol and bounds

The search was refreshed on 2026-08-04 using the following sources and terms.

### Formal-library search

- The repository is pinned to Mathlib revision
  [`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f)
  (stable `v4.31.0`) in `lake-manifest.json`.
- A recursive search of that snapshot's Lean sources used the terms
  `Lagarias`, `Riemann xi`, `RiemannXi`, `Herglotz`, `Nevanlinna`, `Hadamard
  product`, and `canonical product`, followed by combined searches for RH and
  logarithmic derivatives.
- No occurrence of `Lagarias`, and no theorem combining Mathlib's RH with a
  logarithmic derivative, was found. Hits for "Nevanlinna" concerned value
  distribution, while hits for "Herglotz" concerned the Herglotz--Riesz
  kernel and Poisson formulas. Those are related vocabulary, not the criterion
  formalized here.
- Current Mathlib generated documentation and the public Mathlib source tree
  were also inspected, especially the Riemann-zeta and complex-analysis
  modules.

### Publication and repository search

Publisher/DOI records, arXiv, Isabelle AFP, public GitHub repositories, and
the current Mathlib documentation were searched using combinations of:

```text
"Lagarias" + Lean / Isabelle / Coq / HOL
"Riemann xi" + Lean / formalization / proof assistant
"logarithmic derivative" + Riemann hypothesis + formalization
"anti-Herglotz" / "Nevanlinna" / "Pick function" + Lean
"canonical product" / "Hadamard factorization" + Lean
"real-rooted" + polynomial + Lean
```

Primary sources were preferred: publisher pages and DOIs for papers, official
generated documentation for Mathlib, AFP for Isabelle entries, and authors'
repositories for code artifacts. Search-engine snippets and tertiary summaries
were not treated as evidence of mathematical or formal priority.

### What the search does and does not establish

The search found no earlier public development containing the same combined
Lean theorem package. That supports the qualified claim above. It does not
establish universal priority across all proof assistants, and it cannot rule
out private, unpublished, unindexed, renamed, or newly released work. The
search should be rerun at submission and revision time, and any reviewer-supplied
reference should supersede this provisional assessment.

## Claims checklist for submission

Safe:

- the mathematical criteria are classical;
- the contribution is formal proof architecture and Mathlib integration;
- no prior Lean development with this exact combination was located in the
  bounded search;
- the full strict xi--Lagarias equivalence is machine-checked without
  auxiliary hypotheses in
  `riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional`;
- the theta--Mellin/Jensen zero distribution, xi upper growth, canonical-
  product characteristic growth, Nevanlinna quotient bridge, constant
  factorization, and canonical response expansion are all instantiated; and
- this is a formalization of a classical equivalence, not a proof of RH or of
  Lagarias positivity.

Unsafe:

- "the artifact proves RH" or "advances the truth of RH";
- "Lagarias positivity is proved";
- "the classical xi--Lagarias equivalence is new";
- "first RH, xi, Herglotz, or analytic-number-theory formalization";
- "new mathematical criterion" or "new proof of a classical criterion."
