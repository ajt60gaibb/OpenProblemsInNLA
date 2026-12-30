# TR-62 — Can polynomial flattenings improve additive rank detection?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The mixed terms must contribute their full ranks simultaneously despite sharing tensor factors. This would test whether polynomial matrix constructions can detect substantially higher decomposition ranks.

## Problem statement

Does there exist a fixed $`q\ge2`$ and $`\eta>0`$ with the following property for arbitrarily large $`n`$? A polynomial-size matrix-valued symmetric $`q`$-linear map $`F`$ on real order-three side-$`n`$ tensors has generic rank $`s>0`$ on $`q`$ rank-one arguments. For $`r=\lceil(2+\eta)n\rceil`$ generic rank-one tensors $`T_i`$, require

```math
\mathop{\mathrm{rank}}\nolimits\sum_{|I|=q}F((T_i)_{i\in I})=s\binom rq.
```

## Relevance

The distinct-index terms are a necessary test for using nonlinear matrix constructions to identify the number of components beyond the linear barrier.

## References and status check

Kothari, Moitra and Wein (2024), Definition 2.11, Theorem 2.12 and §2.4 question 2. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

For fixed $`q`$ the source limits $`r`$ to $`O_q(n)`$. Lovitz’s sharper $`2n-1`$ bound controls the linear case. The question concerns improvement in the leading constant. [arXiv 2610.08504](https://arxiv.org/abs/2610.08504)

The literature check through 30 December 2026 found no complete resolution of the stated target.
