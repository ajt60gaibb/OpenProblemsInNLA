# IE-40 — Can the cost of finding a diagonal preconditioner match the solve?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Finding a near-optimal scale involves a sequence of spectral tests on changing operators. Matching the solve cost could make automatic equilibration practical even for one right-hand side.

## Problem statement

Let $`K\in\mathbb R^{d\times d}`$ be SPD, let

```math
\kappa_*=\inf_{D\succ0\,\mathrm{diagonal}}\kappa_2(DKD)
```

and let $`T`$ be the cost of multiplying $`K`$ by a vector, at least $`d`$. For fixed $`0<\varepsilon<1/2`$, can a randomized algorithm with failure probability at most $`1/d`$ find such a $`D`$ with $`\kappa_2(DKD)\le(1+\varepsilon)\kappa_*`$ in $`\widetilde O(T\sqrt{\kappa_*})`$ time?

## Relevance

The target matches the cost of a preconditioned Krylov solve if the best rescaling were supplied.

## References and status check

Jambulapati et al. (2023), Thm. 1, §1.3 under Further work, Appendix D. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** Their runtime has power $`3/2`$ instead of $`1/2`$ in $`\kappa_*`$. Appendix D gives a conditional route. Footnote 9 flags an error in an earlier positive SDP claim.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Finding a one-sided diagonal scaling at solve cost

The note proposes solve-cost scaling **assuming that the diagonal of $`K`$ can also be read in $`O(T)`$ time**, as in [Jambulapati et al., Theorem 14](https://arxiv.org/abs/2310.18265). Let $`J_{ii}=K_{ii}^{-1/2}`$ and $`G=JKJ`$. An optimal scaling normalized by $`I\preceq D_*GD_*\preceq\kappa_*I`$ satisfies $`I\preceq D_*^2\preceq\kappa_*I`$ by the unit diagonal. Thus $`\kappa_*^{-1}I\preceq G\preceq\kappa_*I`$, and the same scaling gives condition at most $`\kappa_*`$ for every shifted $`G+\lambda I`$, $`\lambda\ge0`$.

For $`D=\mathrm{diag}(e^{z_i})`$, $`M=D(G+\lambda I)D`$ and even $`p`$ of order $`\varepsilon^{-1}\log(2d)`$, use

```math
F(z)=p^{-1}\log(\mathrm{tr}(M^p)\mathrm{tr}(M^{-p})),\qquad
\nabla F=2\left(\frac{\mathrm{diag}(M^p)}{\mathrm{tr}(M^p)}
-\frac{\mathrm{diag}(M^{-p})}{\mathrm{tr}(M^{-p})}\right).
```

The error above $`\log\kappa_2(M)`$ is at most $`2\log(d)/p`$. Differentiating the traces twice and applying the weighted arithmetic–geometric mean inequality in an eigenbasis gives $`0\le h^T\nabla^2Fh\le8p\|h\|_\infty^2`$. Comparing diagonal entries bounds the distance to an optimal log scaling modulo constants by $`\log\kappa_2(M)`$, making a small gradient in one-norm a stopping criterion.

For a doubling guess $`B\ge\kappa_*`$, halve the shift from $`B`$ to $`1/B`$ and then remove it. Each transition changes the current scaled matrix by at most a factor two in Loewner order. The proposal combines sign descent with randomized spectral tests, Chebyshev inverse approximation of degree $`\widetilde O(\sqrt B)`$, and fresh random sign probes to estimate both diagonals. The claimed $`\widetilde O_\varepsilon(T\sqrt{\kappa_*})`$ real-arithmetic cost depends on controlling these tests through all adaptive iterations. Diagonal access is an additional assumption for a matrix supplied only through products.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-40 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
