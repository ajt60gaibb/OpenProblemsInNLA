# MD-10 — Can diagonal sign choices force singularity?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** All diagonal completions share the same off-diagonal randomness, so rare dependencies may occur in large families. An answer would measure the resilience of invertibility to structured entry changes.

## Problem statement

For a square matrix of independent uniform signs, does the probability tend to one that every one of the $`2^n`$ replacements of its diagonal by signs is nonsingular?

## Relevance

The perturbation can touch every row, but its support is prescribed. This differs from minimizing the total number of edits.

## References and status check

Vu (2020), Conjecture 11.6. [*Recent progress in combinatorial random matrix theory*](https://arxiv.org/abs/2005.02797).

**Editorial formulation.** Single-matrix singularity probabilities do not directly control all the correlated diagonal choices. The problem is also listed at [paper](https://mathdb.com/p/j23651633ccb/the-stubborn-matrix-conjecture-for-random-sign-matrices).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Uniform invertibility under diagonal sign changes

The note combines two preprint estimates **before averaging over the last column**. Expose all columns except $`C_j`$ and choose a measurable unit normal $`Y_j`$ to their span. By [Xinyuan Xie, Theorem 3 and Remark 4](https://arxiv.org/abs/2609.29756v2), outside an event $`E_j`$ of probability $`O_D(n^{-D})`$ the exposed columns are independent and their span contains only those sign vectors and their negatives. The theorem’s fixed $`D=99`$ suffices for convergence.

For an independent sign column $`\xi`$ write $`p(y)=\Pr(\langle y,\xi\rangle=0)`$. With the compressible and incompressible classes of [Xuanang Hu, Zeyan Song and Xinglong Wu, §5](https://arxiv.org/pdf/2609.39463v2#page=42), the estimate immediately preceding (5.6) together with (5.2), using alphabet size two and exponent two, gives

```math
\Pr\{Y_j\ \mathrm{incompressible},\ p(Y_j)>L(n+1)^2 2^{-n}\}\le4^{-n}.
```

By (5.1) applied to the transpose, a compressible left null vector occurs with probability at most $`n(n-1)2^{-n}+2^{-n}e^{-\eta n}`$. Equal or opposite row pairs are included and their individual probabilities sum to the first term. Pairwise intersections cost $`O(n^4 4^{-n})`$ in total. Removing those row pairs therefore leaves at most $`2^{-n}e^{-\eta n}+O(n^4 4^{-n})`$.

A singular matrix with no equal or opposite row or column pair has some column in the span of the others, forcing $`E_j`$. Outside the compressible case the normal for that column is incompressible. Since $`E_j`$ and $`p(Y_j)`$ are measurable before revealing $`C_j`$, conditioning and summing over $`j`$ adds at most $`n4^{-n}+O_D(n^{3-D}2^{-n})`$. Each fixed set of diagonal flips preserves the law, so these remainders can be summed over $`2^n`$ sets. For equal or opposite pairs only the $`n-2`$ unaffected positions need testing directly, costing $`O(n^22^{-n})`$ over all pairs. Subject to the cited estimates this gives failure probability $`O_A(n^{-A})`$ for any fixed $`A`$ by choosing $`D=A+4`$. The note also allows a fixed number of extra off-diagonal flips by increasing $`D`$ to absorb their polynomial count.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-10 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
