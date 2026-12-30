# IE-50 — Sharp convergence with prescribed matrix preconditioners

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Flexible GMRES  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** The extremal residual geometry must coexist with a sequence of linearly independent directions produced by fixed preconditioners. This distinction determines the reach of worst-case guarantees for flexible Krylov solvers.

## Problem statement

Given $`0<\mu\le1/2`$, $`0\ne b\in\mathbb C^N`$ and any fixed invertible matrices $`M_1,\ldots,M_{N-1}`$, is there an invertible $`A`$ for which exact flexible GMRES (FGMRES) from zero, with Arnoldi vectors $`v_j`$ and $`z_j=M_j^{-1}v_j`$, has $`\|v_j-Az_j\|_2\le\mu`$ and $`\|b-Ax_j\|_2=\|b\|_2\mu^{j/2}/\sqrt{U_j(1/(2\mu))}`$ at every step $`1\le j< N`$? Here $`U_j`$ is the second-kind Chebyshev polynomial.

## Relevance

It would determine whether fixing a preconditioner sequence in advance improves the worst-case convergence guarantee.

## References and status check

Güttel & Nyman (2026, October revision), Thm. 3.6 and Conj. 4.3. [*Flexible GMRES converges in two phases*](https://arxiv.org/abs/2604.27971).

The bound can be attained when the preconditioners are constructed for a given system. Linear independence of the preconditioned search directions is the obstacle when the preconditioners are prescribed.

An editorial argument awaits independent review. Fix $`v_1=b/\|b\|_2`$. Choose an orthonormal basis completing it so that the $`z_j`$ for $`j< N`$ are independent. Indeed, allowing arbitrary $`v_j\in v_1^\perp`$ for $`j>1`$ first, each $`M_j^{-1}v_1^\perp`$ has dimension $`N-1`$ and can avoid the span of the earlier columns. Thus some maximal minor is a nonzero complex polynomial in the coordinates of the completion. It cannot vanish on all unitaries. Substituting $`U\mathrm{diag}(t)V`$ with fixed unitaries and varying each phase extends vanishing to all complex $`t`$ by polynomial identity, then to all matrices by the SVD. Set $`q_0=v_1`$, $`\beta_0=1`$, $`\alpha_j=\mu/\beta_{j-1}`$, $`\beta_j=\sqrt{1-\alpha_j^2}`$, $`q_j=-\alpha_j q_{j-1}+\beta_jv_{j+1}`$ and $`w_j=v_j+\mu q_j`$. Writing $`U_j=U_j(1/(2\mu))`$, the Chebyshev recurrence gives $`\beta_j^2=\mu U_{j+1}/U_j>0`$. The $`w_j`$ have positive Arnoldi subdiagonals $`\mu\beta_j`$, so extend $`Az_j=w_j`$ to an invertible map. In the first $`j+1`$ basis directions, $`q_j`$ is the unit normal to $`w_1,\ldots,w_j`$ by induction. Thus the relative GMRES residual is $`\prod_{i=1}^j\alpha_i=\mu^{j/2}/\sqrt{U_j}`$ as required.
