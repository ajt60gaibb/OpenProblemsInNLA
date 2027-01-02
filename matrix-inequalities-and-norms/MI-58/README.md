# MI-58 — Normalized sparse rectangle sums

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sparse matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Choosing the two supports independently permits strong cancellations in the signed entries. A sharper guarantee would improve detection of small, dense rectangular submatrices under worst-case noise.

## Problem statement

Fix $`0<\delta<1/2`$ and $`k=\lceil p^{1/2-\delta}\rceil`$. Given rational $`p\times p`$ input $`M`$, is there a polynomial-time $`O_\delta(\sqrt{k/\log(ep/k)})`$-factor approximation to

```math
\max_{1\le|R|,|C|\le k}|\mathbf1_R^TM\mathbf1_C|/\sqrt{|R||C|}?
```

## Relevance

It bounds localized block aggregates with independent row and column supports.

## References and status check

Tang, Han and Zhang (2026), (19) and §5, upper-bound target. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

The cited deterministic guarantee is $`\sqrt{k}`$ and the lower scale assumes planted-clique hardness. Independent normalized indicators are essential here.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Independent supports in the rectangle problem

The planted-clique argument also works for independent row and column supports, under a stronger hypothesis than hardness at density $`1/2`$. Assume that for arbitrarily large fixed integers $`t`$, no uniform randomized polynomial-time test distinguishes $`G(p,2^{-t})`$ from its version with a uniformly planted $`k`$-clique with sum of errors $`o(1)`$. Compare [Hajek, Wu and Xu, Hypothesis 1](https://arxiv.org/abs/1406.6625) and [MI-52](../MI-52/README.md).

Let $`\gamma=2^{-t}`$, $`L=\log(ep/k)`$, $`M=A-\gamma(J-I)`$ for adjacency matrix $`A`$. Under the null each centered edge $`\xi`$ satisfies $`\mathbb E e^{(t\log2)\xi^2/4}<2`$ for large $`t`$. Each normalized rectangle uses independent upper-triangular edge variables with squared weights summing to at most two, even when supports overlap. Its absolute value has tail at most $`2e^{-ctu^2}`$ at $`u`$. A union bound over both supports gives a maximum at most $`B\sqrt{kL/t}`$ with exponentially high probability for an absolute $`B`$. The planted clique supplies one rectangle of value $`(1-\gamma)(k-1)\ge k/3`$ eventually.

For an estimate of the maximum $`N`$ in $`[N/\rho,\zeta N]`$ with $`\rho\zeta\le D\sqrt{k/L}`$, choose an admissible $`t>(3BD)^2`$. Amplify per-input success $`2/3`$ by medians to error below $`p^{-3}`$ and compare against $`p`$ independent null estimates. A strict maximum has null probability at most $`1/(p+1)`$ by exchangeability and planted probability tending to one by separation. Thus the proposed product distortion would contradict the hypothesis. The algorithm is free to use unequal supports throughout.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-58 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
