# SP-61 — What is the jump correction for a variable tridiagonal determinant?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured determinants  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Grid shifts affect diagonal and edge samples differently at each discontinuity. An explicit correction would quantify determinant errors in tridiagonal discretizations with interfaces.

## Problem statement

Let $`b,c`$ be real, right-continuous and piecewise $`C^2`$ on $`[0,1]`$ with finitely many jumps and $`\inf b>2\|c\|_\infty`$. Set $`(J_n)_{jj}=b(j/n)`$ and $`(J_n)_{j,j+1}=(J_n)_{j+1,j}=-c((j+1/2)/n)`$ for $`j`$ starting at one. Find $`\log\det J_n-n\int_0^1\log[(b+\sqrt{b^2-4c^2})/2]\,dx`$ up to $`o(1)`$, including dependence on the jump locations relative to the mesh.

## Relevance

The correction distinguishes discretizations with the same leading log determinant but different transmission across interfaces.

## References and status check

Bourget, Alvarez Loya and McMillen (2016), Problem 6, symmetric positive case. [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084).

**Editorial formulation.** The constant off-diagonal case already exhibits mesh-dependent oscillation. Later smooth-symbol expansions do not address such jumps. [arXiv 1609.04125](https://arxiv.org/abs/1609.04125)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed correction separates endpoint terms, quadrature errors at the jumps and factors from reconnecting the tridiagonal blocks. For $`s=\lceil n\xi\rceil-n\xi`$ at a jump $`\xi`$, the incoming edge uses the left limit of $`c`$ when $`s<1/2`$ and the right limit otherwise. The note gives a closed formula for pieces absolutely continuous up to their ends and a trace expansion under weaker endpoint regularity.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
