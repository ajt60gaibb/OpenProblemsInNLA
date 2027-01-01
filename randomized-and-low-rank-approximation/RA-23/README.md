# RA-23 — Can one outperform generalized Nyström on the same data?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The two independent sketches overlap on a small core that can become ill-conditioned. Establishing whether alternative reconstructions reduce the worst loss would guide the design of single-pass factorizations.

## Problem statement

For $`A\in\mathbb R^{m\times n}`$ of rank $`r`$, given both sketches $`A\Omega,\Psi^\top A`$ and independent Haar frames of widths $`\ell,k`$ with $`q+1<\ell< k-1`$ and $`k< r`$, is there a nonempty range of $`(m,n,r,q,\ell,k)`$ in which a rank-at-most-$`\ell`$ decoder can strictly lower the worst ratio $`\sup_A\mathbb E\|A-\hat A\|_F^2/\|A-A_q\|_F^2`$ attained by $`A\Omega(\Psi^\top A\Omega)^\dagger\Psi^\top A`$? Here $`A_q`$ is a best rank-$`q`$ approximation.

## Relevance

A better decoder would improve accuracy without another pass over the input.

## References and status check

Epperly & Webber (2026), Thm. 4.2 and §7. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

**Editorial formulation.** The paper proves sharp bounds for the displayed reconstruction. The authors ask if a different decoder could improve on these bounds. This formulation fixes the real orthonormal sketch model and asks for a strict gain on a nontrivial range of dimensions.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For $`m=r=8`$, $`n\ge8`$ and $`(q,\ell,k)=(1,5,7)`$, the proposed decoder discards the fifth column of the right sketch and applies generalized Nyström to the remaining data. The truncated frame is still Haar and independent of the left frame. Applying Epperly and Webber’s Theorem 4.2 to both widths gives a drop in the worst squared error ratio from $`32/21`$ to $`9/7`$ with output rank at most four.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
