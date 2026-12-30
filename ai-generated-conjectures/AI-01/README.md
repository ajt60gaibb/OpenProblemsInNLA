# AI-01 — Which unitary matrix slows GMRES the most?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

The identity and cyclic shift both have condition number one. GMRES solves the first system in one step. On the second, $`b=e_1`$ gives no progress until step $`n`$. What happens over many unrelated loads? The conjecture would give a sharp benchmark at every iteration for uniformly distributed unit right-hand sides. A counterexample would show how spectral geometry can delay the typical solve even more.

## Proposed problem

Let $`C_n`$ be the cyclic shift on $`n`$ coordinates and let $`b`$ be uniform on the complex unit sphere. For unitary $`U`$ of order $`n\ge 2`$, run unrestarted GMRES for $`Ux=b`$ from zero. Let $`r_k(U,b)`$ be its residual after $`k`$ steps, set to zero after convergence.

**Conjecture.** Every such $`U`$ satisfies

```math
\mathbb E_b \Vert r_k(U,b)\Vert_2^2 \le \mathbb E_b \Vert r_k(C_n,b)\Vert_2^2,\qquad 1\le k< n.
```

## Why the regular polygon is a candidate

Write $`\rho_k=\lVert r_k(U,b)\rVert_2`$. In an eigenbasis of $`U`$ with eigenvalues $`z_i`$, the squared coordinates of $`b`$ have the law $`w_i=X_i/\sum_j X_j`$ for independent mean-one exponential variables $`X_i`$. Thus

```math
\rho_k^2=\min_{\deg p\le k,\ p(0)=1}\sum_i w_i |p(z_i)|^2.
```

The polynomial can have complex coefficients. The shift $`C_n e_j=e_{j+1}`$, with $`e_{n+1}=e_1`$, has the vertices of a regular $`n`$-gon as its eigenvalues. Can any other configuration on the unit circle make the average minimum larger?

## Evidence and obstacles

The [endpoint calculations](endpoints.md) give the proposed inequality for $`k=1`$ by a fourth-moment calculation and for $`k=n-1`$ by Lagrange interpolation. GMRES chooses the minimizing polynomial separately for each right-hand side. The first remaining case is $`n=4`$, $`k=2`$.

## A first test

At $`n=4`$, give three eigenvalues weight $`1/3`$ each and the fourth weight zero. Three cube roots of unity give $`\rho_2^2=1`$, while three vertices of a square give $`2/3`$. A pointwise comparison fails. Try averaging over the random weights at this order.

Across 1,461 alternative spectra and 12,681 intermediate-step comparisons, 122 sample differences favored a competitor. None exceeded 1.77 paired standard errors with 4,096 draws per order. Small differences remain unresolved.

## Related work

See [Liesen and Tichý, §5](https://page.math.tu-berlin.de/~liesen/Publicat/LieTic04.pdf) and [Duintjer Tebbens et al.](https://doi.org/10.1016/j.laa.2014.02.044).

<!-- navigation -->
[All AI-generated conjectures](../README.md) · [AI-02 →](../AI-02/README.md)
<!-- /navigation -->
