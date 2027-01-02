# MI-25 — Dimension-independent Hlawka constants for Schatten norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-11-26

**Rating rationale:** Sharp cancellation constants for entire Schatten classes require new control across the Schatten scale, a challenging norm-geometry question; dimension-independent control would inform perturbation estimates across the community.

## Partial result — 2026-09-11

**Partial result by Matthew J. Colbrook**, Department of Applied Mathematics and Theoretical Physics, University of Cambridge. **Independent proof review: PASS for the stated partial result.**

The trace-norm endpoint has $`C_1=\infty`$: a real $`2\times3`$ rank-one family has defect ratio asymptotic to $`2/(3t)`$ as $`t\downarrow0`$. Zero-row padding gives the same failure on real $`3\times3`$ matrices.

**Still open:** The remaining finite Schatten exponents $`1< p<\infty`$ are undetermined by this result; the known value $`C_2=1`$ is unchanged. The ratings apply to this surviving question.

**Primary manuscript:** [complete proof PDF](solution.pdf), [standalone TeX](solution.tex), Theorem 1.1 and its proof; [authorship and scope](solution.md). The [independent review](../../references/colbrook-matrix-2026-09-11/verification/reviews/MI-25-review.md) checks the full original argument and records its hash. The draft was AI-assisted; this is independent agent verification, not external human peer review or formal certification. [Submission record](../../references/colbrook-matrix-2026-09-11/README.md).

## Partial result — Growth at the trace endpoint (2026-12-28)

[Paper with technical appendices (PDF)](endpoint.pdf) · [Standalone TeX](endpoint.tex) · [Review and scope](endpoint-review.md)

Appendix F gives the following bound for finite complex rectangular matrices and $`0<\varepsilon\le 1/4096`$.

```math
\varepsilon\log(1/\varepsilon)\, C_{1+\varepsilon}\le 5\,700 .
```

With $`z=\varepsilon\log(1/\varepsilon)`$, the real $`2\times2`$ example in Section 6 and Appendix E.2 gives $`\liminf_{\varepsilon\downarrow0}zC_{1+\varepsilon}\ge 2/3`$. Thus $`C_{1+\varepsilon}`$ has order $`1/z`$. Its scaled limit and the general optimal constants remain open.

**Contributions.** [lcjy24000](https://github.com/lcjy24000) coordinated the project. ChatGPT developed the argument and wrote the paper. Gemini reviewed the proof and contributed to the Lean work.

**Independent AI review.** Gemini reviewed the paper and Appendices A–F. OpenAI Codex independently checked the estimates, endpoint example, and constant. Lean verification is pending.

## Problem statement

For each $`1\le p<\infty`$, determine the smallest $`C_p\in[0,\infty]`$ such that for every pair of positive integers $`N,M`$ and every $`X,Y,Z\in\mathbb C^{N\times M}`$,

```math
\|X\|_p+\|Y\|_p+\|Z\|_p-\|X+Y+Z\|_p
\le C_p\bigl(D_p(X,Y)+D_p(X,Z)+D_p(Y,Z)\bigr),
```

where $`D_p(U,V)=\|U\|_p+\|V\|_p-\|U+V\|_p`$ and $`\|U\|_p=(\sum_j s_j(U)^p)^{1/p}`$. The value $`C_p=\infty`$ means that no finite constant works uniformly over dimensions. The inequality must also hold when the parenthesized expression vanishes; a ratio definition must not discard such triples.

This asks whether the cancellation loss in a three-term matrix sum can be controlled sharply by the cancellation losses of its pairs. Such estimates concern the geometry of the matrix norms used in perturbation bounds and low-rank approximation.

## Literature update — 2026-10-06

Ezzeri Esa's September 2026 *Dimension-independent Hlawka constants for Schatten norms* proof release states that a finite dimension-independent constant exists for every $`1< p<\infty`$. The pinned source declaration `PalomarHlawkaSchatten.dimension_independent_hlawka_constant_for_schatten_norms` uses the Schatten norm defined from singular values and quantifies over all finite-dimensional complex domain and codomain spaces. Its inequality includes triples with zero total pair defect, so its stated scope matches the finiteness part of this problem for rectangular complex matrices ([release README](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/README.md), [existence solution](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/ExistenceSolution.lean)). The author does not claim to determine the sharp constants for general operators.

The September 25, 2026 [Palomar record, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1), lists three verified declarations in the `ConstructionDiagonal` namespace within `PalomarHlawkaSchatten`:

- `diagonal_hlawka_bound`;
- `diagonal_hlawka_sharp`;
- `cyclic_maximum_attained`.

These concern an explicit sharp constant for complex diagonal matrices when $`p\ge256`$, expressed as a one-variable maximum over $`[1/2,2]`$ and attained by a three-coordinate cyclic construction. The bound is uniform in dimension, with sharpness in each dimension at least three ([pinned diagonal solution](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/ConstructionDiagonalSolution.lean), [registry comparator](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/comparator-construction-diagonal.json)). The registry's listed declarations do not include the general-matrix existence theorem; its diagonal verification record must be distinguished from the author's broader existence proof release.

**Scope and remaining gap:** The existence theorem and the sharp diagonal subcase are partial progress toward the original target. Determining the least constants for general complex matrices, beyond already settled cases such as $`C_2=1`$, remains open. The status remains **Partially resolved**. This update inspected the pinned source and registry record; it did not run Lean or independently audit the complete existence proof, and it does not assign full-target formal verification.

## Literature update — 2026-11-26

Seokbin Lee gives an elementary real $`2\times2`$ trace-norm counterexample
in Theorem 2.1 and a written proof of Esa's finiteness result for
$`1< p<\infty`$ in Theorem 2.3. The proof covers the rectangular complex
formulation through Hermitian dilation. Section 3 discusses the sharp
diagonal result and leaves the sharp constants for general complex
matrices open beyond the settled cases.
[Preprint, Theorems 2.1 and 2.3 and §3](https://arxiv.org/html/2611.30356v1).

## References

1. K. M. R. Audenaert and F. Kittaneh, *Problems and Conjectures in Matrix and Operator Inequalities*, arXiv:1201.5232v3 (2012), §8.2, Problem 7, equation (48), and the following discussion. [Full text](https://arxiv.org/html/1201.5232).
2. Audenaert and Kittaneh, published version in *Études opératorielles*, Banach Center Publications 112 (2017), §8.2, Problem 6, equation (48), p. 25. [Publisher PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/111309).
3. E. Esa, *Dimension-independent Hlawka constants for Schatten norms*, September 2026 proof release, pinned at commit `1829591140522193a81ae721330e4d775c81123e`; general existence and diagonal construction are separate declarations. [Source](https://github.com/savarin/hlawka-schatten/tree/1829591140522193a81ae721330e4d775c81123e). The diagonal construction is recorded as PALOMAR-2026-09-25-000006, version 1. [Registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1).

Status check (2026-09-10): the source gives $`C_2=1`$ and demonstrates nonexistence of a finite constant for the operator norm, while posing the Schatten constants generally. Current source records and searches for “Hlawka Schatten constant”, “Hlawka operators Audenaert Kittaneh”, and 2025/2026 found no determination of all $`C_p`$. Later determinantal Hlawka inequalities concern a different inequality and do not answer this norm-deficit question. The search is bounded; individual $`p`$-cases should be rechecked before treating them as new results.

## A dimension-free bound on cancellation losses

A direct estimate complementary to the finiteness arguments of Esa and [Lee, Theorem 2.3](https://arxiv.org/abs/2611.30356), is $`C_p\le4\max(p,p/(p-1))`$ for $`1< p<\infty`$. It is weaker in order near one than the logarithmically improved endpoint result above. A Hermitian dilation scaled by $`2^{-1/p}`$ preserves all relevant norms. For Hermitian $`X,U`$ of unit Schatten $`p`$- and conjugate $`q`$-norm, respectively, put $`F=\mathrm{diag}(X_+^{p/2},X_-^{p/2})`$, $`A=\mathrm{diag}(U_+^{q/2},U_-^{q/2})`$, $`\alpha=1/p`$, $`\beta=\min(\alpha,1-\alpha)`$. Then

```math
\beta\|A-F\|_F^2\le1-\mathrm{tr}(XU)\le2\|A-F\|_F^2.
```

Indeed, the weighted arithmetic-geometric mean gap for $`a^2,f^2`$ with weights $`1-\alpha,\alpha`$ lies between $`\beta(a-f)^2`$ and $`(a-f)^2`$. Sum over eigenbases with squared overlap weights. Opposite signs add a nonnegative term bounded by Young's inequality by the weighted sum of the squared norms of $`A`$ and $`F`$ restricted to opposite-sign supports of the other. Each restriction has squared norm at most $`\|A-F\|_F^2`$ because the other matrix vanishes there.

Normalize the three inputs as $`a_iX_i`$ with unit $`X_i`$ and nonnegative weights summing to one. Testing each nonzero pair with a norming functional and minimizing a weighted squared distance gives defect at least $`\beta a_i a_j\|F_i-F_j\|_F^2/(a_i+a_j)`$. For the triple average the norming functionals of $`X_j`$ with weights $`a_j`$. Their images $`A`$ are $`F_j`$, so the defect is at most $`2\sum_{i,j}a_i a_j\|F_i-F_j\|_F^2`$. Comparison gives the bound, omitting any zero inputs.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-25 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
