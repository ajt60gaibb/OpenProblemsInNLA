# IE-41 — Finding both diagonal scalings of a rectangular matrix

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Left weights change the geometry in which the right scaling is chosen. Handling the coupling at sparse multiplication cost would benefit rectangular least-squares preconditioners.

## Problem statement

Given a sparse real full-column-rank $`m\times n`$ matrix $`A`$, let $`\kappa_*=\inf_{L,R}\kappa_2(LAR)`$ over positive diagonal $`L,R`$. For fixed $`0<\varepsilon<1/2`$, can one find $`L,R`$ attaining at most $`(1+\varepsilon)\kappa_*`$ with probability $`0.9`$ in $`\widetilde O((m+\mathop{\mathrm{nnz}}\nolimits A)\mathop{\mathrm{poly}}\nolimits(\kappa_*))`$ arithmetic operations? Allow logarithms of $`\kappa_2(A)`$ and of the dynamic range of near-optimal scalings.

## Relevance

Joint row and column scaling preserves sparsity and can reduce conditioning more than either side alone.

## References and status check

Jambulapati et al. (2023), §1.1, footnote 3 and Thms. 1–2. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** The near-linear methods treat one set of weights at a time. The combined optimization admits a generic SDP approach in [arXiv 2209.00809](https://arxiv.org/abs/2209.00809). The runtime target formalizes the proposed extension to joint scaling.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Two-sided diagonal scaling with a range bound

For **square invertible** $`A`$ the note proposes a method given a bound $`2^r`$ on the ratio of largest to smallest scaling on each side for some $`(1+\varepsilon/16)`$-optimal pair. The claimed cost at constant failure probability is $`O_\varepsilon((n+\mathrm{nnz}(A))\kappa_*(1+r+\log(2n\kappa_*))^{O(1)})`$. The range bound restricts the logarithmic scaling variables to a box after normalizing $`A`$ and the smallest target singular value.

For a trial condition bound $`K`$, write $`B=LAR`$, $`x_i=\sigma_i(B)^2`$, $`a=1-\varepsilon/16`$, $`b=(1+\varepsilon/16)K^2`$. For a large even $`p`$ take $`w_+(x)=(x/b)^p`$ and $`w_-(x)=((1+a)/(1+x))^p`$. The potential and certificate are

```math
H=\sum_i\left(\frac{w_+(x_i)}p+\int_{x_i}^\infty w_-(t)\frac{dt}{t}\right),
\qquad W=\sum_i(w_+(x_i)+w_-(x_i)).
```

If $`W<1`$, every $`x_i`$ lies between $`a`$ and $`b`$. In log scalings the ordered partial sums of log singular values are convex by the three-lines theorem on exterior powers. Their total is affine by the square determinant formula. Thus majorization gives convexity of $`H`$ since each scalar summand has increasing derivative $`2(w_+-w_-)`$ in $`\log\sigma`$.

The gradient blocks are diagonals of $`2(w_+(M)-w_-(M))`$ for $`M=BB^T,B^TB`$. Clipped sign descent can estimate these by random probes. The shift in $`w_-`$ allows Chebyshev approximation of $`(I+M)^{-1}`$ at cost controlled by a test on the largest singular value even when the smallest is tiny. For rectangular matrices the log-volume need not be affine and $`BB^T`$ has additional zero modes. Extending the argument to the stated rectangular problem remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-41 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
