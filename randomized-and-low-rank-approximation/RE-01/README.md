# RE-01 — Constant-factor HSS approximation in polynomial time

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because shared HSS bases couple approximation choices across levels; community impact is reliable compression for hierarchical numerical solvers.  
**Status:** Partially resolved
**Area:** structured low-rank matrix approximation  
**Last checked:** 2026-11-28

## Context and notation

Use exact real arithmetic, with comparisons, standard Gaussian sampling, and exact SVDs available as primitives; charge an SVD of an $`a\times b`$ matrix $`O(ab\min(a,b))`$ operations. This states the idealized arithmetic model used here, rather than a finite precision or bit complexity claim. A matrix–vector query returns either $`Av`$ or $`A^\mathsf Tv`$ for one chosen real vector $`v`$; both types count toward the total. Randomized guarantees are for every fixed input, with probability or expectation over the algorithm's randomness.

For $`N=2^{L+1}k`$, $`k,L\ge1`$, form the perfect binary tree that successively halves the ordered index set $`[N]=\{1,\ldots,N\}`$ until every leaf contains $`2k`$ indices. Define $`\mathcal S_{L,k}`$ to contain precisely the real $`N\times N`$ matrices $`B`$ such that, for every nonroot node $`I`$ of this tree,

```math
\mathop{\mathrm{rank}}\nolimits B[I,[N]\setminus I]\le k,
\qquad
\mathop{\mathrm{rank}}\nolimits B[[N]\setminus I,I]\le k.
```

This is the HSS class with rank at most $`k`$, including its constraints across levels. There is no restriction inside a leaf diagonal block. Set

```math
E_{L,k}(A)=\min_{B\in\mathcal S_{L,k}}\|A-B\|_F^2.
```

The minimum exists. The rank definition follows Stefano Massei, Leonardo Robol, and Daniel Kressner, [*hm-toolbox: MATLAB Software for HODLR and HSS Matrices*](https://arxiv.org/pdf/1909.07909v3), SIAM Journal on Scientific Computing **42** (2020), C43–C68, §2.2, Definition 3. Equivalence with the telescoping representation and existence of a minimizer are recorded in Amsel et al., cited below, Definition 3 and Appendix D.

## Problem statement

Do absolute constants $`C,c>0`$ and a uniform randomized algorithm exist that, given the entries of any $`A\in\mathbb R^{N\times N}`$ and integers $`k,L\ge1`$ with $`N=2^{L+1}k`$, returns $`B\in\mathcal S_{L,k}`$ using $`O(N^c)`$ arithmetic operations and satisfies

```math
\mathbb E\|A-B\|_F^2\le C\,E_{L,k}(A)?
```

The exponent and approximation constant must be independent of $`k,L,A`$. A deterministic algorithm is allowed. The output must retain rank at most $`k`$.

## Reference

Noah Amsel, Tyler Chen, Feyza Duman Keles, Diana Halikias, Cameron Musco, Christopher Musco, and David Persson, [*Quasi-optimal Hierarchically Semi-separable Matrix Approximation*](https://arxiv.org/html/2505.16937v2), SIAM Journal on Matrix Analysis and Applications **47** (2026), 586–621, §3.4; Theorems 6 and 12. That section expressly asks for a polynomial-time constant-factor approximation.

## Status evidence

At arbitrary depth, independent optimal rank-$`k`$ truncations of all
ordered sibling blocks give a polynomial-time exact approximation
whenever the assembled result passes the HSS cut-rank tests. This
criterion includes non-HSS inputs with full-rank sibling blocks, at all
depths and ranks. [Proof and examples](compatible-sibling-truncations.md)

A depth-independent approximation factor for unrestricted inputs
remains open.

The known squared-error factor is $`O(L)`$. The lower bound near $`2`$ concerns the analyzed greedy algorithm, not all algorithms. Searches for “HSS constant-factor approximation 2026” and “hierarchically semiseparable approximation constant 2026” found no resolution. The latest arXiv version is v2, September 6, 2025; the [journal version](https://doi.org/10.1137/25M176622X) appeared online May 8, 2026.

## Audit — 2026-09-10

Rechecked [Amsel et al., §3.4 and Appendix B.1](https://arxiv.org/html/2505.16937v2) and its [2026 journal record](https://doi.org/10.1137/25M176622X). Constant-factor polynomial-time HSS approximation remains unresolved. Constant-factor and later HSS searches found no solution; the known depth-dependent factor is weaker than this target.

## Random deletion of singular directions in HSS approximation

A proposed randomized deletion algorithm works with output cut rank $`r\ge k`$ on the original tree and yields

```math
\mathbb E\|A-B\|_F^2\le\frac{r+1}{r+1-k}\,E_{L,k}(A).
```

For a current cut $`X=U\Sigma V^\top`$ of rank $`m>r`$ choose one positive singular direction $`j`$ with probability $`\sigma_j^{-2}/Z`$, where $`Z=\sum_i\sigma_i^{-2}`$. This is implemented by minimizing $`\sigma_i^2(g_i^2+h_i^2)`$ over independent standard Gaussian pairs, using the exponential race. Apply $`I-u_ju_j^\top`$ on the cut and, for analysis only, to the matching cut $`Y`$ of a comparison matrix initially in $`\mathcal S_{L,k}`$. If $`Y`$ has rank at most $`k`$, the expected squared losses satisfy

```math
\mathbb E\|u_j^\top X\|^2=m/Z,\qquad
\mathbb E\|u_j^\top(X-Y)\|^2
=Z^{-1}\|V^\top-\Sigma^{-1}U^\top Y\|_F^2
\ge(m-k)/Z.
```

The inequality uses the $`m`$ unit singular values of $`V^\top`$. Process all row cuts with descendants first, then do the same on the transpose. Earlier descendant projections act on a later ancestor cut by a common row map. On an opposite cut each projection either misses the rectangle or applies a common row map, by nesting or disjointness. Hence the required comparison ranks hold. On an already processed cut, a later ancestor's deleted left singular vector restricts to the retained column space because the ancestor complement is smaller. This preserves the rank bound and orthogonality to every past deletion. The transpose pass preserves these spaces by column combinations or leaves them untouched.

Consequently the squared output error is the sum of the squared deletions, while the squared losses on the comparison difference telescope to at most its initial squared norm. The ratio $`m/(m-k)`$ is at most $`(r+1)/(r+1-k)`$, giving the proposed bound. Even recomputing SVDs at every deletion costs $`O(N^5)`$ in the stated model. The factor is $`k+1`$ at the required rank, including two for $`k=1`$, and below two at rank $`2k`$. The latter relaxes the rank constraint. For $`X=I_{k+1}`$, some unit $`v`$ has $`\mathbb E|u^\top v|^2\le1/(k+1)`$ for any random unit deletion direction $`u`$. Taking $`Y=I-vv^\top`$ shows the limitation of this local comparison, leaving the uniform constant at rank $`k`$ open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RE-01 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
