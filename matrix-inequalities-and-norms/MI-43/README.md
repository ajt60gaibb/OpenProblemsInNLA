# MI-43 — When is a balanced multipartite adjacency matrix extremal?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The optimizer can change as the exponent shifts mass toward the largest singular value. A full classification would locate the transition away from balanced block structure.

## Problem statement

For each fixed $`k\ge4`$, determine all $`1\le p<2`$ for which the balanced complete $`k`$-partite graph uniquely maximizes $`(\sum_{i=1}^k s_i(A)^p)^{1/p}`$ over simple graphs of every sufficiently large order, up to relabeling. Here $`A`$ is the adjacency matrix.

## Relevance

This asks when an extremal matrix has a prescribed rank and block pattern under a change of norm.

## References and status check

Lin (2026), Problem 7.2. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

The author proves the exponent $`\log((k-1)(k-2)/2)/\log(k-1)`$ works. Complete graphs obstruct exponents near two.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A two-sided test for the Turán exponent

A necessary condition for eventual extremality in [Lin's Problem 7.2](https://arxiv.org/abs/2611.26648) is

```math
\frac{r-2}{2r-1}\le r^{p-2}\le\frac{r}{2r+1},\qquad r=k-1.
```

To test the balanced graph, assign mass $`(1-t)/k`$ to each of its $`k`$ classes and mass $`t`$ to one additional independent class joined to $`m`$ of them. With $`A_0=(J-I)/k`$ and $`h`$ the indicator of those neighbors, the normalized quotient has leading block $`(1-t)A_0`$, last column above the diagonal $`\sqrt{t(1-t)/k}\,h`$ and last diagonal entry zero. Put $`a=r/k`$, $`b=1/k`$. Eliminating the last coordinate at a nonzero eigenvalue $`z`$ adds $`t(1-t)hh^\top/(kz)`$ to the leading block. Projecting onto the $`a`$ and $`-b`$ eigenspaces at zero therefore gives the right derivative of the sum of the top $`k`$ singular values to power $`p`$ as

```math
p\left[b^{p-2}\left(\frac{m}{k}-(1-r^{p-2})\frac{m^2}{k^2}\right)-a^p-rb^p\right].
```

It vanishes at $`m=r`$. Requiring nonpositivity for $`m=r-1,r+1`$ gives the two inequalities. A positive derivative gives a strict gain at fixed small $`t`$, surviving integer rounding for all sufficiently large orders by continuity. The test gives no sufficiency or uniqueness conclusion.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-43 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
