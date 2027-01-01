# IE-57 — Can Dubrulle’s residual basis lose a search direction?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Block conjugate gradients  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An arbitrary orthonormal completion affects future directions even when the associated residual component vanishes. A precise criterion would guide the handling of rank loss in block conjugate gradients.

## Problem statement

For real SPD $`A`$, start with $`S_0=W_0`$ from the thin QR factorization $`R_0=W_0\Sigma_0`$ of a residual block. Iterate $`W_k Z_k=W_{k-1}-AS_{k-1}(S_{k-1}^\top AS_{k-1})^{-1}`$ by thin QR, $`S_k=W_k+S_{k-1}Z_k^\top`$, $`\Sigma_k=Z_k\Sigma_{k-1}`$. When a QR input loses rank, characterize the orthonormal completions that preserve block residual orthogonality $`R_i^\top R_j=0`$ for $`i\ne j`$, $`R_i=W_i\Sigma_i`$, and keep every search Gram matrix invertible up to convergence.

## Relevance

An exact criterion would say when a solver can continue with a fixed block width after some right-hand sides have converged.

## References and status check

Tichý, Meurant & Šimonová (2025), Algorithm 5, §8. [*Block CG algorithms revisited*](https://arxiv.org/abs/2502.16998).

**Editorial formulation.** The derivation assumes full ranks. The paper asks which orthogonalities persist and whether the direction solves always exist. The variable-width Lanczos analysis at [arXiv 2609.08066](https://arxiv.org/abs/2609.08066) uses explicit truncation instead.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed determinant invariant $`\det(W_k^\top S_k)=1`$ keeps the search Gram matrix positive definite for every orthonormal completion in exact arithmetic. A separate projection test characterizes the completions that make the next residual orthogonal to all earlier ones, and a four-dimensional example shows that some choices fail. Completing inside the orthogonal complement of the preceding basis whenever space permits, then including the entire remaining complement, gives the proposed termination bound of $`\lceil n/b\rceil`$ updates for block width $`b`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
