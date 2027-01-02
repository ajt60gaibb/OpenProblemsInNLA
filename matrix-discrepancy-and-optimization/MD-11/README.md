# MD-11 — A solver for mixed positive semidefinite constraints

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Controlling both extremal eigenvalues through normalized exponential gradients imposes stringent access and iteration constraints. A solution would connect scalable semidefinite optimization to preconditioner design.

## Problem statement

For nonzero PSD $`P_i`$ and PSD $`C_i`$ of orders at most $`d`$, $`i\le n`$, put $`P(w)=\sum_iw_iP_i`$, $`C(w)=\sum_iw_iC_i`$, and $`\rho=\max(1,\max_i\|C_i\|_2/\|P_i\|_2)`$. Find nonzero $`w\ge0`$ with $`\lambda_{\max}P(w)\le(1+\varepsilon)\lambda_{\min}C(w)`$ or certify infeasibility with multiplier one. Can this be done in $`\mathop{\mathrm{poly}}\nolimits(\log(2nd\rho),1/\varepsilon)`$ iterations, each using a constant number of vector operations and approximate normalized exponential gradients for $`P(w)`$ and $`-C(w)`$ with the tolerances and argument bounds of (44)?

## Relevance

A positive answer would accelerate several preconditioner constructions in which each constraint is a weighted sum of PSD matrices.

## References and status check

Jambulapati et al. (2023), Appendix D, Def. 3 and Assumption 1. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** The restriction on each iteration is essential. Footnote 9 flags a flaw in an earlier claim. Recent work at [arXiv 2611.30805](https://arxiv.org/abs/2611.30805) concerns linear constraints. Requiring a nonzero weight vector excludes the vacuous homogeneous solution.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A hidden signed cycle in the exponential-gradient model

The proposed obstruction concerns an algorithm that must succeed for **every admissible sequence of approximate replies** in [Jambulapati et al., Appendix D, (44)](https://arxiv.org/abs/2310.18265). For $`\varepsilon=1/4`$ the note proposes $`\Omega(n^{1/3}/\log n)`$ calls for success probability $`2/3`$, even allowing exact packing gradients and $`O(n^{4/3})`$ extra individual entry reads. This formulation restricts access to the covering matrices. It does not cover exact covering gradients or unrestricted matrix operations.

Take $`T=4k^2`$, $`n=T^3`$, $`d=n^5`$, with one $`T`$-cycle and $`n-T`$ disjoint isolated edges. Randomize the edge labels. Give each vertex a disjoint coordinate pair defining $`f_r=(e_{r+}-e_{r-})/\sqrt2`$, with $`L_0=1`$, $`L_r=4\sqrt T`$ elsewhere. For edge $`i=\{r,s\}`$ set

```math
\begin{aligned}
A&=2I-\tfrac74 f_0f_0^T+\mathbf1\mathbf1^T/d,\qquad P_i=[1],\\
v_i&=L_rf_r-\sigma_i L_sf_s,\qquad C_i=A+T^2v_iv_i^T .
\end{aligned}
```

With all signs positive the vector $`\sum_{r\ \mathrm{on\ cycle}} f_r/L_r`$ annihilates every update, giving $`\lambda_{\min}C(w)<3\sum_iw_i/8`$ for nonzero weights. Reverse the sign of the edge opposite zero. For unit total weight distributed uniformly on the cycle, the signed differences of $`u_r=L_rf_r^Tx`$ telescope after multiplication by preceding signs to $`2u_0`$. Cauchy–Schwarz then gives $`C(w)\succeq2I`$.

The oracle argument retains the full common part $`(\sum_iw_i)A`$ but truncates edge updates after $`O(\log n)`$ lightly weighted edges in each direction from zero when forming the normalized exponential. Heavy-edge exponentials preserve their connected components. After subtracting the contribution without the distinguished negative term, low-degree terms in the light-edge expansion cannot propagate past the retained paths. The proposed lower bound depends on the tail estimate keeping these truncated replies inside the allowed tolerances and on adaptive exposure of only $`O(\log n)`$ new labels per call. Opposite feasibility outcomes alone do not give the query bound.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-11 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
