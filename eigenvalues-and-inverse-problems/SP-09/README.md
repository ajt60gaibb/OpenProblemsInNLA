# SP-09 — Unitary-orbit distance under finite block repetition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-09-14  

**Rating rationale:** Challenging reflects preservation of a nontrivial spectral-norm orbit distance under larger unitary mixing; specialist impact concerns finite matrix amplification and operator-algebraic nearness.

## Resolution — 15 December 2026

**Lean verified, negative.** Ezzeri Esa, [*Finite repetition can decrease unitary-orbit distance*](../../references/esa-sp09-2026-12-15/paper.pdf),
Theorem 1.2 (p. 1; proof in Sections 2–7, pp. 3–13), answers no. It gives an explicit family of diagonal complex
matrices $`A(t),B(t)`$ of order 18 such that every sufficiently small $`t>0`$ gives

```math
\delta_{36}\bigl(A(t)^{(2)},B(t)^{(2)}\bigr)<\delta_{18}\bigl(A(t),B(t)\bigr).
```

Diagonal matrices are normal, so the equality fails for $`n=18`$ and $`k=2`$: once both matrices are repeated, a
larger unitary can mix the copies and bring the orbits closer. The construction splits the eigenvalues of the rigid
three-point pair of the manuscript retained with the 14 September report below, using that report's reference
geometry and local coordinates. Its rigidity theorem (Theorem 3.1, p. 4) is checked with an exact certificate
generated for this proof. Theorem 1.4 (p. 3), on which repetition counts lower the distance, is proved in the paper
only and is not needed for the answer.

The written argument passed informal AI audits: three successive reader tests, the last of which requested nothing.
There has been no external human peer review. The ratings shown are historical.
[Paper, audit table, source files and AI disclosure](../../references/esa-sp09-2026-12-15/README.md).

## Lean proof and verification evidence

Added 15 December 2026. The public Lean repository is
[`savarin/NLA-SP-09-orbit-distance-block-repetition`, revision `e05a1b8`](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/tree/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/lake-manifest.json).

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/lean/Challenge.lean), which imports only mathlib.
The result declarations, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/lean/Solution.lean), are

- `NLA.SP09.doubling_decreases_orbit_distance`
- `NLA.SP09.block_repetition_question_false`

Their correspondence with the original target:

- **Distance.** `orbitDist A B` is the infimum of $`\|A-U^*BU\|`$ over all $`U`$ with $`U^*U=I`$, in the operator
  norm. It equals the original minimum, because the unitary matrices form a compact set.
- **Repetition.** `blockRepeat k A` is $`I_k\otimes A`$, with rows and columns indexed by (copy, index) pairs.
  Relabelling a basis is a unitary similarity, so the distance is unchanged.
- **Counterexample.** `doubling_decreases_orbit_distance`: there are $`a,b\in\mathbb C^{18}`$ such that
  $`A=\mathrm{diag}(a)`$ and $`B=\mathrm{diag}(b)`$ satisfy $`\delta_{36}(A^{(2)},B^{(2)})<\delta_{18}(A,B)`$.
- **Answer.** `block_repetition_question_false` is the negation of the original question as stated: for every
  $`n\ge3`$, every $`k\ge2`$ and all $`A,B`$ with $`AA^*=A^*A`$ and $`BB^*=B^*B`$, equality of the two distances.

The Lean records less than the paper: one pair of order 18, not the family $`A(t),B(t)`$. No assumption beyond
the original target's is added. Claude Opus 5.5 compared these definitions and quantifiers with the question.

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `python3 scripts/check_boundary.py comparator.json`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels; `LOCAL=1` outside Linux)
- `bash scripts/negative_control.sh` (must reject one copy in place of two)
- `python3 certificates/rigidity_check.py certificates/own_certificate.json` (the certificate, in exact arithmetic)

The public verification record is GitHub Actions run
[49610825498](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/actions/runs/49610825498) on revision `e05a1b8`, 15 December 2026,
18:07–20:16 UTC: the build completed (7,749 jobs), the boundary check passed all five checks, and the transitive
axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for both declarations. Comparator, with both
kernels, and the negative control ran locally on macOS on 15 December 2026 on the same Lean files
([record](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/certificates/public-validation.json)). No `sorry`, custom axiom or native execution supports the
theorems. This update relies on those records; the catalog did not rerun the checks. The repository is queued for
submission to the Palomar registry. [AI disclosure](../../references/esa-sp09-2026-12-15/README.md#ai-disclosure).

## Submitted follow-up on repetition patterns — 1 January 2027

Ximing Wang's [*Every additive monoid as an exact attainment pattern for normal unitary-orbit distances*](https://github.com/vexpaer/justsomepaper/blob/c6cb13532d71637a168fcd1fa2e9f9de81ef4dec/papers/normal-orbit-amplification-monoids/paper.pdf)
takes up the first question in the Open Questions section of
[Esa's December manuscript](https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition/blob/e05a1b8cf34c46e1d86622c4f2db563b08a1aa69/paper/paper.pdf).
Writing $`\Delta_h=\delta_{nh}(A^{(h)},B^{(h)})`$ for a fixed pair,
Theorem 1 gives an order-18 diagonal normal pair with
$`\Delta_1>\Delta_2<\Delta_3>\Delta_4<\cdots`$ for all positive repetition
counts. More generally, for an additive monoid generated by
$`k_1,\ldots,k_r\ge2`$, the claimed construction has order
$`9\sum_i k_i`$ and satisfies $`\Delta_h^2=27/13`$ at every positive
member and $`\Delta_h^2>27/13`$ at every nonmember. Theorem 2 concerns
exact attainment of that threshold in infinite UHF algebras and
characterizes it by divisibility of the supernatural number by
$`\gcd(k_1,\ldots,k_r)`$.

Wang discloses AI assistance and credits Esa's reference geometry
and trace certificate. Codex reproduced the finite arithmetic checks
for the trace identity and matching construction. The claims for all
repetition counts and for infinite UHF algebras rely on the manuscript's
analytic argument. The Lean verification above covers Esa's original
counterexample.
[Submission #562](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/562) ·
[Pinned manuscript source, scripts and audit](https://github.com/vexpaer/justsomepaper/tree/c6cb13532d71637a168fcd1fa2e9f9de81ef4dec/papers/normal-orbit-amplification-monoids).

## Further partial result: first-order spectral splitting — 14 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation). The [report](../../references/holden-sp-continuations-2026-09-14/SP-09/report.pdf) proves first-order finite-amplification invariance under independent spectral splitting about fixed repetitions of the certified three-point pair. The squared amplification gain is nonnegative and at most $`C_{r,k}t^{3/2}`$ for sufficiently small nonnegative $`t`$. The constants and radius can depend on dimensions and splitting directions. This is not exact equality at nonzero perturbation and is not uniform in amplification. General normal pairs remain unresolved; status stays Partially resolved.

See the [independent informal Codex AI-agent review](../../references/holden-sp-continuations-2026-09-14/SP-09/independent-review.md) for the exact audited scope and checks, and the [submission record](../../references/holden-sp-continuations-2026-09-14/README.md) for verified affiliation, original materials and reproduction details. No full resolution, external human peer review, formal verification or historical novelty is claimed. No Lean verification was performed.

## Further partial result — 12 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) proves in [Theorem 1 and its amplification corollary](../../references/holden-spectral-2026-09-12/SP-09/proof.md) that the spectral-norm unitary-orbit distance equals the bottleneck spectral-matching distance when at least one normal input has at most two distinct eigenvalues. The explicit matching-capacity conditions are unchanged by finite block repetition, proving the displayed equality for this subclass, with arbitrary multiplicities and an arbitrary normal spectrum for the other input.

The argument passed an [independent informal Codex AI-agent audit](../../references/holden-spectral-2026-09-12/verification/SP-09-SP-07-SP-03-review.md). Status remains Partially resolved: normal pairs with at least three distinct eigenvalues in each spectrum remain unresolved. [Submission and verified affiliation](../../references/holden-spectral-2026-09-12/README.md). No novelty, external human peer review or formal verification is claimed.


## Problem statement

For $`A,B\in\mathbb C^{n\times n}`$, define the distance between their unitary
similarity orbits in the spectral norm by

```math
\delta_n(A,B)=\min_{U\in\mathbb C^{n\times n},\ U^*U=I_n}
\|A-U^*BU\|_2.
```

For a positive integer $`k`$, write $`A^{(k)}=I_k\otimes A`$, the block diagonal
matrix with $`k`$ copies of $`A`$. Is it true that, for every $`n\ge3`$, every
finite integer $`k\ge2`$, and every pair of normal matrices
$`A,B\in\mathbb C^{n\times n}`$,

```math
\delta_{nk}\bigl(A^{(k)},B^{(k)}\bigr)=\delta_n(A,B)?
```

Normality means $`AA^*=A^*A`$ and $`BB^*=B^*B`$. The minimizing unitary on
the left is unrestricted in dimension $`nk`$; it may mix different copies.
Thus the question asks whether block repetition can improve the best
unitary-similarity fit between normal matrices.

## Why it matters

This is a matrix-nearness problem with prescribed spectra. It tests whether
a structured enlargement changes the optimum in spectral norm, a metric for
which matching eigenvalues alone need not give the orbit distance.

## References

L. W. Marcoux and Y. Zhang,
[*On Specht's Theorem in UHF C*-algebras*](https://doi.org/10.1016/j.jfa.2020.108778),
Journal of Functional Analysis 280 (2021), 108778, §5, Question 5.4,
pp. 26–27; [institutional full text](https://uwspace.uwaterloo.ca/items/5359b050-4379-49b2-bdda-66ac3611d3ca).

L. W. Marcoux, P. Sarkowicz, and Y. Zhang,
[*Kaplansky's problem and unitary orbits in matrix amplifications*](https://arxiv.org/html/2508.13834v1),
arXiv:2508.13834v1 (2025), §3.5 and Propositions 3.15, 3.21, and 4.14.

## Earlier status check — 2026-09-08

Theorem 5.3 of the source proves equality for normal matrices of order two.
Theorem 5.1 establishes a strict decrease for some unrestricted matrices,
so normality cannot simply be omitted. The example after Question 5.4 uses
infinitely many copies and does not resolve the finite-$`k`$ question.
The direct follow-up 2508.13834v1 records the order-two result after Corollary 3.5. The corollary itself proves equality for self-adjoint matrices of every order.
Its normal-element Propositions 3.15 and 3.21 concern zero orbit distance;
its Proposition 4.14 counterexamples have no normality requirement. Neither
settles preservation of all distances for finite normal matrices.
The published §5 and these later passages were checked. Searches for `Marcoux Zhang Question
5.4 normal matrices`, `normal matrices ampliations unitary orbit distance`,
and 2025/2026 follow-ups found no finite-dimensional normal counterexample or
general proof. This is limited search evidence, not a certificate of openness.

## Audit update — 2026-09-10

Rechecked [Marcoux–Sarkowicz–Zhang](https://arxiv.org/html/2508.13834v1), Corollary 3.5: equality is proved for every pair of self-adjoint matrices, in every dimension and finite multiplicity. This substantive normal subclass was missing from the earlier status explanation. General normal matrices remain unresolved in the checked sources; finite-normal amplification searches found no completion. The nonnormal counterexamples and zero-distance results do not settle the remaining positive-distance question.
