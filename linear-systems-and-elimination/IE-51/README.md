# IE-51 — Can a fixed window exploit a deltoid spectrum?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A short residual history must implicitly reproduce the polynomial behavior near three spectral cusps. An affirmative result would justify using a fixed storage budget for accelerating slow linear fixed points.

## Problem statement

Let $`\Gamma=\{(2z+z^{-2})/3:|z|=1\}`$. For real normal $`W`$ with spectrum on $`q\Gamma`$, $`0< q<1`$, run ordinary sliding-window Anderson acceleration on $`x=Wx+b`$, minimizing the norm of an affine combination of the last $`m+1`$ residuals before applying the fixed-point map. Do fixed $`m`$ and $`c>0`$ give $`\limsup_k\|r_k\|_2^{1/k}\le1-c\sqrt{1-q}`$ for every start and dimension as $`q\uparrow1`$?

## Relevance

The cusps allow rapid polynomial approximation. It is unclear whether residual minimization with limited history can exploit them.

## References and status check

Lerman & Zhang (2026), Thm. 6.5, (6.7) and Supplement S5. [*When Windowed Anderson Acceleration Converges Faster*](https://arxiv.org/abs/2610.30073).

A stationary three-step scheme achieves square-root acceleration on this region. Existing fixed-degree certificates give weaker estimates for ordinary Anderson acceleration. This version asks for the asymptotic factor.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A conserved quantity for windowed Anderson acceleration

A proposed invariant concerns the special case of active Krylov dimension $`D=m+1`$ with $`m\ge1`$ and the usual startup of [Lerman and Zhang](https://arxiv.org/abs/2610.30073). Let $`z_i`$ minimize the norm on the affine hull of the current residual window, $`r_{i+1}=Wz_i`$, $`R_i=\|z_i\|`$, $`y_i=z_i/R_i^2`$, $`g_i=y_i-y_{i-1}`$ and $`h_i=z_i-z_{i-1}`$. For invertible real normal $`W`$ with $`\|W\|\le q<1`$ define

```math
\beta_i=\frac{\langle g_{i+1},Wg_i\rangle}{\|g_{i+1}\|\|g_i\|},
\qquad C_i=\frac{R_i}{R_{i-1}}\prod_{\ell=i}^{i+D}\beta_\ell.
```

Projection gives $`\langle y_l,Wz_j\rangle=1`$ for $`\max(0,l-D)\le j< l`$. The startup yields $`D`$ independent projected vectors by increasing Krylov degree. Independence propagates by taking consecutive column differences in the matrix of pairings between the next $`D`$ normalized vectors and the previous $`D`$ images. The resulting determinant has absolute value equal to the product of $`D-1`$ factors $`1-\langle y_j,Wz_j\rangle\ge1-q`$.

Both $`Wh_i`$ and $`W^Tg_{i+D+1}`$ are perpendicular to $`y_{i+1},\ldots,y_{i+D-1}`$. Their common orthogonal complement within the active space is a line, so $`g_{i+D+1}`$ is proportional to $`W^{-T}Wh_i`$. Normality makes $`W^{-T}W`$ orthogonal and commuting with $`W`$. Differencing the pairing identities gives $`\beta_i>0`$ and $`\beta_{i+D+1}/\beta_i=R_i^2/(R_{i-1}R_{i+1})`$, so $`C_i`$ is constant. The resulting lower bound $`R_i/R_{i-1}\ge C_1/q^{D+1}`$ depends on the orbit. A uniform acceleration estimate across all active dimensions remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-51 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
