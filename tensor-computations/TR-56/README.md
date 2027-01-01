# TR-56 — Moment-map gap for a chain of matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor scaling  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The noncommuting changes of basis can destroy the obstruction seen for diagonal scalings. The gap determines how finely one must resolve a residual to detect instability in this family.

## Problem statement

Orient a path of $`d`$ vertices alternately, with $`d\to d-1`$, one complex $`n\times n`$ matrix per arrow and determinant-one basis changes at vertices. On nonzero tuples scaled to total squared Frobenius norm one, take the traceless part of the incoming minus outgoing Gram sum at each vertex. Is the smallest positive infimum of their combined Frobenius norm over normalized orbits at least $`1/\mathop{\mathrm{poly}}\nolimits(n,d)`$?

## Relevance

This tests whether ordinary scaling algorithms can detect unstable chains at moderate precision.

## References and status check

Franks and Reichenbach (2021), Problem 4.27. [*Barriers for recent methods in geodesic optimization*](https://arxiv.org/abs/2102.06652).

**Editorial formulation.** Theorem 4.25 gives an exponentially small gap for multiple arrows and an exponentially small diagonal weight margin for one arrow. The full group with one arrow is the remaining case.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Exact moment gap for an alternating path

With $`d\ge2`$ vertices, one matrix on each edge and dimension $`n\ge2`$ at every vertex, the proposed alternating-path gap is

```math
\gamma=\left(\frac{n^2d(d^2-1)}{24}
 +\frac{n(n-2)}{2d}\left\lfloor\frac{d^2}4\right\rfloor\right)^{-1/2}.
```

Use the normalization of [Franks and Reichenbach, Definition 4.3 and Problem 4.27](https://arxiv.org/abs/2102.06652). On an oriented tree the product of special linear groups acts by $`A_{x\to y}\mapsto g_y A_{x\to y}g_x^{-1}`$. Set $`\sum_e\|A_e\|_F^2=1`$. The moment at a vertex is the traceless part of the incoming sum of $`A_eA_e^*`$ minus the outgoing sum of $`A_e^*A_e`$. Use the sum of squared Frobenius norms for the squared moment norm.

Instability is equivalent to singularity of every edge. Indeed, an invertible edge has nonzero invariant determinant. Otherwise start at a root and choose the group element of each child to shrink its parent edge arbitrarily. On the image of the edge matrix of rank $`r< n`$ scale by $`\epsilon`$, compensating on its complement by $`\epsilon^{-r/(n-r)}`$. For the reverse orientation use the inverse transformation on the adjoint image. No earlier edge changes. If some edges are invertible, first make them scalar along their forest using $`n`$th roots of their determinants. Contract that forest and shrink the singular edges, preserving all scalar ones. The nonzero limit has zero moment.

### A dual formula on a tree

Choose unitary coordinates successively from the root so that the two Gram matrices of each edge have the same representation $`H_e`$. The absence of cycles matters here because they are unitarily similar and each child has only one parent. Write $`P_e`$ for the traceless part. For singular edges $`H_e=P_e-\lambda_{\min}(P_e)I`$. Conversely, any traceless Hermitian $`P_e`$ can be used with $`A_e=H_e^{1/2}`$. Let $`B`$ be the incidence matrix with positive entries at heads. Then $`\mu=BP`$ and, with $`w(u)=I/n-uu^*`$,

```math
1=n\max_{\|u_e\|=1}\sum_e\langle P_e,w(u_e)\rangle .
```

For each choice of unit vectors there is a unique mean-zero vertex field satisfying $`Z_y-Z_x=w(u_e)`$ on $`e:x\to y`$. The pairing above equals $`\langle BP,Z\rangle`$. Write $`M=\max\|Z\|`$. The lower bound $`1/(nM)`$ for the moment norm is attained. For a maximizing field solve $`BP=Z`$, possible because $`B`$ maps onto the mean-zero space. Then the maximum pairing is exactly $`M^2`$ by Cauchy–Schwarz. Normalizing the resulting tuple by the square root of its total squared norm $`nM^2`$ gives equality. By the variance identity,

```math
\gamma^{-2}=\frac{n^2}{d}\max_{\|u_e\|=1}
 \sum_{a< b}\left\|\sum_{e\in\mathcal P(a,b)}\sigma_e w(u_e)\right\|_F^2,
```

where $`\sigma_e`$ is the orientation along the unique path from $`a`$ to $`b`$.

For a chain in vertex order, $`\langle w(u),w(v)\rangle=|\langle u,v\rangle|^2-1/n`$. Every cross term is simultaneously maximized by choosing one common unit vector for forward arrows and an orthogonal vector for backward arrows. A subpath of length $`\ell`$ contributes $`\ell^2/2+(n-2)(\sum\sigma_e)^2/(2n)`$. In the alternating case the last square is the parity of $`\ell`$. There are $`\lfloor d^2/4\rfloor`$ odd-length pairs and $`\sum_{\ell=1}^{d-1}(d-\ell)\ell^2=d^2(d^2-1)/12`$, proving the formula.

For any orientation of a tree the same argument gives $`\gamma\ge\sqrt{12/(n(n-1)d(d^2-1))}`$, with equality on the consistently directed path. Indeed, the triangle inequality bounds each contribution by $`(1-1/n)\ell^2`$. Removing a leaf adds at most $`\sum_{i=1}^{d-1}i^2`$ to the squared-distance sum since its $`i`$th closest vertex is at distance at most $`i`$. Induction completes the bound.

This argument assumes one matrix per arrow and equal vertex dimensions. In particular the proposed formula gives an inverse-polynomial bound under the normalization in the question.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-56 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
