# TR-62 — Can polynomial flattenings improve additive rank detection?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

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

## Solution claim — 2026-12-31

[Issue #530](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/530) by `magna2645` gives this AI-assisted proof.

For $`n\ge2`$ and $`r\ge q`$, exact additivity forces $`r\le 2n+q-3`$ regardless of the output size.

Every summand has rank at most $`s`$ even on complex rank-one inputs. Its minors of order $`s+1`$ are polynomials in the factor vectors and vanish on generic real tuples, hence identically. In a tuple attaining the stated equality, any $`a`$ summands must add to rank $`as`$ by subadditivity applied to the complementary sum.

Keep the subsets containing $`\{1,\ldots,q-1\}`$. Their sum is $`L(T_q+\cdots+T_r)`$ for the linear map $`L(X)=F(T_1,\ldots,T_{q-1},X)`$. The maximum rank of $`L`$ on simple complex tensors is $`s`$, attained at $`T_q`$. Thus [Lovitz, Theorem 1.2, (1.3)](https://arxiv.org/pdf/2610.08504#page=2) gives

```math
r-q+1=\frac{\mathrm{rank}\,L(T_q+\cdots+T_r)}s
\le 2n-2+\frac{2}{n+1}<2n-1.
```

Integrality gives the bound, excluding $`r=\lceil(2+\eta)n\rceil`$ for fixed $`q,\eta>0`$ and large $`n`$.
