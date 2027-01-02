# FR-16 — Complex equiangular lines with fixed coherence

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Frame design  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Continuous phases leave many more possible Gram matrices than a real sign pattern permits. An eventual exact formula would quantify the capacity of complex equal-coherence frames.

## Problem statement

For fixed $`0<\alpha<1`$, determine the maximum order of a Hermitian positive semidefinite matrix of rank at most $`d`$, unit diagonal and every off-diagonal modulus $`\alpha`$, for all sufficiently large $`d`$.

## Relevance

This is the size limit of a complex fixed-coherence dictionary. The prescribed angle excludes the changing-coherence SIC problem.

## References and status check

Zhao (2024), Problem 13. [*Equiangular lines and eigenvalue multiplicities*](https://arxiv.org/abs/2410.20738).

**Editorial formulation.** Balla gives an $`O_\alpha(d)`$ upper bound. The real fixed-angle formula uses restrictions on signs that complex phases need not satisfy.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Complex equiangular lines above one half

The note proposes the eventual maximum $`2d-1`$ for each fixed $`1/2<\alpha<1`$. Compare [Balla, Theorem 1.11](https://arxiv.org/abs/2110.15842). For an order-$`n`$ Gram matrix $`G`$, let $`s=1-\alpha^2`$, $`D=n\alpha^2+s`$, $`J=\mathbf1\mathbf1^T`$, $`P=I-J/n`$. Write $`L,M`$ for its two largest eigenvalues, with unit eigenvectors $`u_1,u_2`$ and $`p_j=|u_j|^2`$ entrywise. Compressing the positive outer-product expansion of $`G\circ\bar G=sI+\alpha^2J`$ by $`P`$ and retaining one term at a time gives

```math
\lambda_j^2\|Pp_j\|^2\le s,\qquad LM\langle p_1,p_2\rangle\le s.
```

Thus $`LM/n\le2s`$ and $`M\le2s/\alpha^2`$ since $`D\le L\le\sqrt{nD}`$ by traces. Rephase to write $`G=bb^T+Z`$ with $`b=\sqrt L\,u_1\ge0`$. Then $`D=(G^2)_{ii}\le Lb_i^2+M`$, so $`m=\min_i b_i^2>1/2`$ for large $`n`$. As $`Mm\le s`$, the Schur product theorem yields $`Z\circ\bar Z\preceq M(1-m)I\prec sI`$. Consequently $`G\circ\bar G-Z\circ\bar Z`$ is positive definite, yet its rank is at most $`1+2\,\mathrm{rank}(Z)\le2d-1`$.

For the matching construction let $`n=2d-1`$. Choose a real skew circulant $`K`$ by assigning opposite random Fourier eigenvalues $`\pm i`$ to each nonzero frequency pair and zero to the constant mode. Bounded differences and a union bound give a choice with $`\max|K_{ij}|=o(1)`$ and $`\|P(K\circ K)P\|=o(1)`$, since a sign flip changes each entry and each Fourier coefficient of the squared first row by at most $`8/n`$.

Set $`\delta=1-\alpha`$. On symmetric circulants annihilating $`\mathbf1`$ near $`\delta P`$, use $`Y=XK`$ and $`E_{ij}=\alpha-\sqrt{\alpha^2-Y_{ij}^2}`$. The map $`X\mapsto\delta P-PEP`$ has displacement $`o(1)`$ at the center by Taylor expansion. On a small fixed radius-$`r`$ ball, rationalizing the square roots and applying rowwise Cauchy–Schwarz gives Lipschitz constant at most $`(\delta+r)/\sqrt{\alpha^2-4r^2}<1`$. At the fixed point, $`\delta I+\alpha J-E+iY`$ has the required moduli and a positive constant mode. On $`\mathbf1^\perp`$ it equals $`X(I+iK)`$, with exactly one positive eigenvalue per frequency pair. The contraction argument leaves $`\alpha\le1/2`$ open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-16 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
