# MI-38 — A two-sided Ky Fan bound for a generalized commutator

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Commutators  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The difficult regime requires tracking the interaction of two independent singular bases while discarding all but the leading two singular values. A sharp estimate would refine a common bound for bilinear matrix maps.

## Problem statement

Write $`h(X)=(s_1(X)^2+s_2(X)^2)^{1/2}`$ for the Euclidean norm of the largest two singular values. For complex square matrices of order at least two, is $`\|XZY-YZX\|_F\le h(Z)h(X)\|Y\|_F`$?

## Relevance

The conjecture would control this matrix map using just two singular values of each coefficient. MI-13 instead involves an operator norm and a different factor.

## References and status check

Suzuki (2026), Conjecture 5.1. [arXiv 2611.28196v1](https://arxiv.org/abs/2611.28196v1).

Suzuki proves the version using $`\|X\|_F`$ and explains the cases $`\mathrm{rank}(X)\le2`$ or tied top singular values of $`X`$ or $`Z`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## One orthogonality condition for the generalized commutator

One proposed sufficient condition is that a leading right singular vector of $`X`$ be orthogonal to a leading left singular vector of $`Z`$, or vice versa. Normalize $`h(X)=h(Z)=1`$. Trace duality exchanges $`X,Z`$ in the induced norm and adjoints exchange the two overlap conditions. By convexity each trailing singular value may be replaced by either sign of the second one, absorbing signs into the singular bases. In suitable coordinates it suffices to consider

```math
X=D=aP_e+bQ_e,\quad Z=U(cP_e+dQ_e)V^*,\quad
c\ge a\ge b\ge d,\quad Ue=u\perp e,\quad Ve=v,
```

where $`P_e=ee^*`$ and $`Q_e=I-P_e`$. Assume $`d>0`$ by continuity. For the adjoint map $`Z^*DW-WDZ^*`$ set $`S=WD/b`$, $`x=u^*Su`$, $`y=v^*Sv`$, $`\xi=b^2/a^2`$ and $`\omega=b^2-d^2`$. Split rows along $`v,v^\perp`$ and columns along $`u,u^\perp`$. Apply $`\|A-B\|_F^2\le\|A\|_F^2/\theta+\|B\|_F^2/(1-\theta)`$ blockwise with successive row weights $`(b^2,c^2)`$ and $`(d^2,a^2)`$. Keeping the first block exact saves $`c^2a^2|x+\xi y|^2`$. Using $`Du=bu`$ and $`\|D\|_2=a`$ bounds the excess over $`\|W\|_F^2`$ by

```math
\begin{aligned}
&\omega\left(|x|^2+\xi|y|^2-\xi\|Q_uSQ_u\|_F^2-\|Q_vSQ_v\|_F^2\right)\\
&\hspace{2em}-c^2a^2|x+\xi y|^2 .
\end{aligned}
```

For any rank-two projection $`R`$ containing $`u,v`$ put $`z=\mathrm{tr}(RS)`$. The two compression norms dominate $`|z-x|,|z-y|`$ respectively. Minimizing the weighted sum of these squares leaves at most $`(\omega-c^2)a^2|x+\xi y|^2\le0`$. The case of two nonzero overlaps remains.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-38 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
