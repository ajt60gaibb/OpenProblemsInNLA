# MD-16 — Sharp Gaussian signing threshold at fixed aspect ratio

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Exponentially many correlated sums compete at a fixed spectral threshold. Identifying the limiting optimum would connect matrix discrepancy with the extremes of random matrices.

## Problem statement

Let $`A_1,\ldots,A_N`$ be independent real GOE matrices of order $`d`$ with off-diagonal variance $`1/d`$ and diagonal variance $`2/d`$. For every fixed $`\tau>0`$ and $`N=\lfloor\tau d^2\rfloor`$, determine the limit in probability of

```math
\min_{\sigma\in\{\pm1\}^N}\|\sum_i\sigma_iA_i\|_2/\sqrt N
```

as $`d\to\infty`$.

## Relevance

The limiting value would quantify the cancellation achievable by scalar signs when the number of inputs matches the dimension of the symmetric matrix space.

## References and status check

Maillard (2024), Open Question 1.2, reiterated by Kızıldağ and Li (2026), footnote 2. [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

Small-margin asymptotics and bounds on stable or online algorithms leave the fixed-margin optimum unresolved. [arXiv 2610.01591](https://arxiv.org/abs/2610.01591)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A gap above the first-moment threshold

The note proposes an exclusion region strictly above the first-moment threshold for some $`\kappa`$. For $`0<\kappa<2`$ use the one-sign rate of [Maillard, Proposition 2.1](https://arxiv.org/abs/2410.17887) and set

```math
\begin{aligned}
I&=-\kappa^4/128+\kappa^2/8-\tfrac12\log(\kappa/2)-3/8,\\
s&=(1-\kappa^2/4)^2,\quad m=1-s,\quad t=\sqrt{2\tau}.
\end{aligned}
```

For $`t< s`$ the proposed condition for exponentially small feasibility probability is
$`\tau\log2< I+(1-t-\sqrt{m(1-t^2/s)})^2/4`$. At $`\kappa=1`$ one has $`I/\log2=1/2-33/(128\log2)< s^2/2`$, leaving room for strict improvement.

To see the extra obstruction, write $`X`$ for the standardized Gaussian coordinate matrix of the inputs in a Frobenius orthonormal basis, with $`a=d(d+1)/2`$ rows. Typically $`S=\sigma_{\min}(X)/\sqrt a\ge1-t-o(1)`$. Rotate a fixed signing direction into the first column and condition on its feasibility. By Maillard’s Theorem 2.2 the squared length of this column divided by $`a`$ tends to $`m`$, while the other columns remain Gaussian. Bidiagonalizing $`X/\sqrt a`$ then gives fixed leading blocks converging to an upper bidiagonal operator $`B`$ with diagonal $`\sqrt m,1,1,\ldots`$ and superdiagonal $`t`$. The vector $`x_1=1`$, $`x_j=\sqrt m(-t/s)^{j-1}`$ for $`j\ge2`$ is square summable and satisfies $`B^TBx=m(1-t^2/s)x`$.

Truncating this vector bounds the conditional mean of $`S`$ asymptotically by $`\sqrt{m(1-t^2/s)}`$. The squared spectral gap identity $`(1-t)^2-m(1-t^2/s)=(s-t)^2/s`$ gives strict separation. The note uses Gaussian concentration under convex conditioning for the $`1/\sqrt a`$-Lipschitz statistic $`S`$, followed by a union bound over signings on the typical event for $`S`$. The full limiting curve remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-16 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
