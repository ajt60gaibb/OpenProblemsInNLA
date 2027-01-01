# IE-47 — Does a triangular solve preserve the BMGS bound?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Orthogonalization  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The triangular correction sends rounding errors from earlier projections into later blocks. Quantifying that amplification would clarify the reliability of a low-synchronization QR kernel.

## Problem statement

For full-column-rank real $`X`$, apply BMGS-LTS (Algorithm 10 of the source) with Householder QR within blocks. If $`C u\kappa_2(X)<1`$, is $`\|I-\widehat Q^T\widehat Q\|_2\le C'u\kappa_2(X)`$ for dimension-dependent polynomial factors $`C,C'`$? Here $`u`$ denotes the unit roundoff.

## Relevance

This would justify reducing synchronization without a quadratic condition-number penalty.

## References and status check

Carson et al. (2022), §4.6 and Table 3. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

**Editorial formulation.** The survey distinguishes the proven compact Stiefel variant from the triangular-solve variant. The later classical Gram–Schmidt analysis [arXiv 2408.10109](https://arxiv.org/abs/2408.10109) changes the recurrence.

The literature check through 30 December 2026 found no complete resolution of the stated target.

**Proposed bound (1 January 2027).** Nima Sahraneshinsamani’s [IE-47 manuscript, v2](https://github.com/snima/OpenProblemsInNLA/blob/f05edee64c14411ddcb0023cf07cad06344f8fae/research/standalone-v2/IE-47/IE-47.pdf) builds on the IE-47 note by magna2645 in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564). For the Householder and substitution kernels in §3, Theorem 1 proposes the stated bound with $`C=C'=10^{11}(m+n+1)^8`$, assuming sequential dot products and no underflow or overflow. The argument bounds the inverse of the triangular factor before estimating global orthogonality. The proof awaits independent review.

## A single triangular bound for block Gram–Schmidt

The original argument for [Carson et al., Algorithm 10](https://arxiv.org/abs/2010.12058v3) bounds a single triangular product. On each computed prefix write $`Q^TQ=I+D+D^T+H`$ with $`D`$ strictly block upper triangular and $`H`$ block diagonal. With identity diagonal correction blocks, denote the projection coefficients by $`r_j=R_{< j,j}`$. Define errors by

```math
\begin{aligned}
Q_{< j}^TX_j&=(I+D_{< j}^T)r_j+F_j,\\
X_j&=Q_{< j}r_j+Q_jR_{jj}+E_j .
\end{aligned}
```

Subtracting the first relation from the projected second one gives $`((D+H)R)_{< j,j}=F_j-Q_{< j}^TE_j`$. The diagonal block is $`H_{jj}R_{jj}`$. Standard substitution, product and Householder estimates (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Chapters 3, 8 and 19) are applied to these local errors. With $`d=m+n+1`$ the note proposes $`\|(D+H)R\|_2=O(d^7u\|X\|_2)`$. The least singular value of every input prefix is at least $`\sigma_{\min}(X)`$, so a prefix backward-error estimate bounds $`\|R^{-1}\|_2`$ before recovering $`D+H`$. Block diagonal compression then bounds $`H`$ and hence $`D`$. This explains the origin of the single condition-number factor in the proposed argument and complements Sahraneshinsamani’s later explicit constants.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-47 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
