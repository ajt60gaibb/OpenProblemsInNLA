# SP-57 — Can small quaternion transform blocks eliminate boundary outliers in two dimensions?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A single transform must handle noncommuting stencil coefficients and two-dimensional boundary effects with bounded block sizes. A sharp obstruction would guide preconditioner design for quaternionic convolutions.

## Problem statement

For the $`n\times n`$ square grid, does there exist a fixed block size bound $`b`$ and quaternion unitary transforms $`U_n`$, independent of the stencil, such that every fixed finite Hermitian convolution stencil with quaternion coefficients and uniformly positive complex Fourier symbol has the following property? For its zero-boundary Toeplitz section $`A_n`$, form $`P_n`$ by retaining only prescribed diagonal blocks of $`U_n^*A_nU_n`$ of sizes at most $`b`$ and transforming back. For every $`\varepsilon>0`$, only $`O(1)`$ eigenvalues of $`P_n^{-1}A_n`$ lie outside $`[1-\varepsilon,1+\varepsilon]`$.

## Relevance

A fixed upper bound on the number of exceptions is stronger than convergence of the bulk spectrum and would support fast Krylov preconditioning.

## References and status check

Lailoune, Loi and Serra-Capizzano (2026), §6, topological-obstruction question, bounded-block formulation. [*Weyl distributions, spectral properties, and circulant approximation results for quaternion block multilevel Toeplitz matrix sequences*](https://arxiv.org/abs/2511.22422).

**Editorial formulation.** The authors construct circulant approximating classes. They identify the extension of multilevel impossibility results to quaternionic preconditioning as a further problem.

## Solution claim — 2026-12-31

[Issue #534](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/534) by `magna2645` reports the following result and discloses AI assistance.

The answer is negative. For a common partition, two real symmetric stencils already suffice. They generate matrix units near opposite edges of the grid, violating a polynomial identity satisfied by every algebra of blocks of bounded size.

**What clustering implies.** Let $`\mathcal J`$ consist of uniformly bounded matrix sequences for which, at each fixed $`\eta>0`$, only $`O_\eta(1)`$ singular values exceed $`\eta`$. Equivalently, at each tolerance they are sums of a uniformly bounded rank sequence and an error of norm at most that tolerance, by the quaternion SVD. Thus $`\mathcal J`$ is closed under finite sums and multiplication on either side by uniformly bounded sequences.

Suppress the index $`n`$. Our stencils satisfy $`\alpha I\preceq A\preceq MI`$ uniformly with $`\alpha>0`$, as do their block compressions $`P`$. The hypothesis implies

```math
P^{-1/2}(A-P)P^{-1/2}\in\mathcal J,
```

since this matrix is Hermitian and similar to $`P^{-1}A-I`$. Hence $`A-P\in\mathcal J`$.

Let $`S`$ be the one-sided shift of order $`n`$ and put

```math
X=(S+S^*)\otimes I_n,\qquad Y=(S^2+(S^*)^2)\otimes I_n.
```

The stencils $`3I+X`$ and $`3I+Y`$ have symbols $`3+2\cos\theta_1`$ and $`3+2\cos(2\theta_1)`$, respectively. Both are admissible. The identity survives compression, so in the common transformed coordinates $`X,Y`$ are block diagonal modulo $`\mathcal J`$.

**A polynomial identity.** Put $`d=4b^2+1`$. The alternating product

```math
\mathcal A(Z_1,\ldots,Z_d)=
\sum_{\pi\in S_d}\mathrm{sgn}(\pi)\, Z_{\pi(1)}\cdots Z_{\pi(d)}
```

vanishes on each block by real multilinearity and alternation, since the real dimension of the block algebra is at most $`4b^2`$. Thus for any fixed real noncommutative polynomials $`Z_j`$ in $`X,Y`$, the sequence $`\mathcal A(Z_1,\ldots,Z_d)`$ must belong to $`\mathcal J`$. This follows by substituting the block compressions and expanding the difference, then conjugating back.

**The boundary violates the identity.** Write $`E_{ij}`$ for matrix units of order $`n`$, and define

```math
F_{ij}=(E_{ij}+E_{n+1-i,n+1-j})\otimes I_n,\qquad
1\le i,j\le d+1.
```

For $`n>2(d+1)`$ these satisfy the matrix-unit relations $`F_{ij}F_{kl}=\delta_{jk}F_{il}`$. They are fixed polynomials in $`X,Y`$, since

```math
F_{11}=2I+Y-X^2,\qquad F_{i+1,1}=XF_{i1}-F_{i-1,1},
\qquad F_{ij}=F_{i1}F_{j1}^*,
```

with $`F_{01}=0`$. Adjoint just reverses the words since $`X,Y`$ are Hermitian.

Take $`Z_j=F_{j,j+1}`$. Only the identity ordering contributes to the alternating product, giving $`F_{1,d+1}`$. This has $`2n`$ singular values equal to one, contradicting membership in $`\mathcal J`$.

**If the partition may depend on the stencil.** The same obstruction holds provided the transform is fixed. In transformed coordinates let $`B,C`$ be the respective block compressions for $`X,Y`$, after subtracting the identity shifts. For each $`t=0,1,\ldots,b`$, also use the admissible stencil $`(3+2b)I+X+tY`$ and denote the compression after removing the shift by $`D_t`$. Then

```math
B+tC-D_t\in\mathcal J .
```

These differences have at most $`3b`$ nonzeros in each row and column. Thus at most $`O_{\eta,b}(1)`$ entries have magnitude above any fixed $`\eta>0`$. Indeed, select such an entry and discard the rows meeting its column and columns meeting its row in a nonzero entry. Each step removes at most $`2(3b)^2`$ candidates. The selected rows and columns give a diagonal submatrix with all singular values above $`\eta`$, whose order is bounded by the singular value count of the original matrix.

Remove the indices of all these exceptional entries for all $`t`$. Join remaining distinct indices $`i,j`$ if either $`|B_{ij}|`$ or $`|C_{ij}|`$ exceeds $`(2b+1)\eta`$. At most one value of $`t`$ can satisfy $`|B_{ij}+tC_{ij}|\le\eta`$ on such an edge. Two would imply $`|C_{ij}|\le2\eta`$ and then $`|B_{ij}|\le(2b+1)\eta`$. Thus the edge is present in all but at most one $`D_t`$.

A tree of $`b`$ edges would survive in at least one of the $`b+1`$ matrices $`D_t`$, putting $`b+1`$ vertices in one block. Hence every component has at most $`b`$ vertices. Compress $`B,C`$ to this common component partition, leaving removed indices as singletons. Errors involving removed indices have bounded rank for fixed $`\eta`$. All other discarded entries give norm at most $`b(2b+1)\eta`$ by the row and column sums.

Substitution in the fixed polynomial above therefore changes its value by a bounded rank term plus a term of norm $`O_b(\eta)`$, by telescoping products of uniformly bounded factors. Since $`\eta`$ is arbitrary, the polynomial value again belongs to $`\mathcal J`$, the same contradiction.
