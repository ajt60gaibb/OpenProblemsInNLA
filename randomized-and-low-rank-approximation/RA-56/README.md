# RA-56 — Can the connectivity threshold alone control PSD support?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Solved  
**Last checked:** 2027-01-01

**Rating rationale:** The redundancy certificate identifies one replaceable summand at a time. Converting it into simultaneous control in every direction would yield dimension-independent sparsification results for structured operator families.

## Problem statement

For PSD matrices $`A_1,\ldots,A_m`$, set $`\alpha=(\sqrt{7/3}-1)/2`$ and let $`N`$ be one plus the largest size of a subset $`T`$ in which no $`i\in T`$ satisfies $`\alpha A_i\preceq\sum_{j\in T\setminus\{i\}}A_j`$. Can every subset sum be approximated in Loewner order within $`1\pm0.9`$ using nonnegative weights on at most $`CN`$ of its summands for an absolute $`C`$?

## Relevance

It would replace ambient dimension by a measurable redundancy property of matrix-valued data.

## References and status check

Basu, Kothari, Liu & Meka (2025), Defs. 1.3–1.4 and Question 1.12 in the revised paper. [*Sparsifying Sums of Positive Semidefinite Matrices*](https://arxiv.org/abs/2508.08169).

The known support guarantee has extra factors logarithmic in dimension and family size. Optimal bounds for sums of seminorms control a different objective.

## Resolution — 1 January 2027

**Solved, negative.** In [#560](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/560),
`magna2645` points out that the diagonal encoding in
[Basu, Kothari, Liu and Meka, Lemma 1.10](https://arxiv.org/pdf/2508.08169v2#page=7)
and the chain construction in
[Lovett, Meka and Wang, Lemma 5.2](https://arxiv.org/pdf/2605.08676v2#page=22)
give a counterexample with connectivity threshold two. In
[#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561),
`magna2645` clarified that ChatGPT 6.3 Astra in Persistent mode did the
research for RA-56. Pro mode helped prepare the collection.
An [independent informal Codex audit](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/563)
checked the matrix proof below against the original question.

For any positive integer $`r`$, put $`m=20^r`$. Let $`A_i`$ be the
diagonal projection onto coordinates $`i,\ldots,m`$. In every subset
of size at least two, the projection with largest index is dominated
by the one with smallest index. Since $`0<\alpha<1`$, the largest-index
projection is redundant in the sense of the question. Each singleton
is nonredundant because its projection is nonzero and $`\alpha>0`$.
Thus $`N=2`$.

The $`j`$th diagonal entry of the full sum is $`j`$. Any admissible
nonnegative weights must therefore satisfy

```math
\frac{j}{10}\le S_j:=\sum_{i=1}^j w_i\le\frac{19j}{10}
\qquad (1\le j\le m).
```

The lower bound forces $`w_1>0`$. For $`j=1,20,\ldots,20^{r-1}`$,
we have $`S_{20j}\ge 2j>19j/10\ge S_j`$. Each of these $`r`$
disjoint intervals $`(j,20j]`$ contains an index with positive
weight. The support thus has at least $`r+1`$ elements, which grows
without bound while $`N=2`$.

For any $`m\ge1`$, the same projections give a support lower bound of
$`1+\lfloor\log_{20}m\rfloor`$. As observed in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561),
it suffices to stop at the largest power of twenty at most $`m`$.
