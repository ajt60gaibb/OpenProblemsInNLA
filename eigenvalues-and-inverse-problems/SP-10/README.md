# SP-10 — The graph complement conjecture for minimum symmetric rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-27

**Rating rationale:** Extreme reflects a longstanding bound over all symmetric sparsity patterns, still beyond the available general rank estimates. Community impact comes from its central role in graph inverse eigenvalue problems and complementary low-rank realizations.


## A degree-five extension beyond bipartite graphs, 27 December 2026

Suppose $`V(G)=A\sqcup B`$, where $`B`$ is independent and each of its vertices has degree at most five. Allow edges inside $`A`$, subject only to the condition that $`G[A]`$ contains none of $`K_{1,5},K_{2,4},K_{3,3}`$ as a subgraph, induced or otherwise. Then

```math
\nu(G^c)\ge n-6,\qquad
\xi(G)+\nu(G^c)\ge n-2.
```

Here $`\xi`$ is the largest nullity of a real symmetric matrix with the prescribed graph and the Strong Arnold Property (SAP), and $`\nu`$ imposes positive semidefiniteness as well. Thus the second inequality gives SP-10, even with positive semidefiniteness required on the complement side. In the bipartite case compare [Holden, Theorem 2.1](../../references/holden-further-2026-09-14/SP-10/manuscript.md) and the [one-sided bound with SAP, Theorem 2](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/blob/main/problems/graph-complement-nu/README.md). The point here is to accommodate edges within the other part.

**A five-dimensional starting point.** Add six auxiliary isolated vertices to $`G[A]`$ to form $`H`$ of order $`m`$. Its complement is $`(m-5)`$-connected. Otherwise deleting fewer than $`m-5`$ vertices leaves at least six vertices split into two nonempty parts with all cross edges in $`H`$, giving a forbidden subgraph. By [Lovász, Saks and Schrijver, corrected Theorem 1, p. 102](https://ir.cwi.nl/pub/53/0053D.pdf#page=2) applied to $`H^c`$, there are vectors $`x_i\in\mathbb R^5`$ with every five independent and with $`x_i^\top x_j=0`$ on the edges of $`H`$.

**A faithful lift.** In a fixed order, project $`(x_i,t_i)`$ orthogonally onto the orthogonal complement of the earlier neighbours' lifted vectors in $`H`$, obtaining $`y_i`$. For a matrix $`Q`$ of those earlier columns the projection is

```math
I-Q(Q^\top Q)^{-1}Q^\top,
```

with the identity used for no columns. At zero parameters we recover $`(x_i,0)`$. There are at most four neighbours, so the inverses exist near zero and the vectors are rational functions of the parameters there.

If the nonzero parameters are supported on an independent set of $`H`$, no projection changes its input. For any six vertices, turning on just one of their parameters makes their determinant nonzero by independence of the other five original vectors. For each nonedge $`ij`$ of $`H`$, varying just $`t_i,t_j`$ gives inner product $`x_i^\top x_j+t_it_j`$. Thus all the required determinants and nonedge inner products have nonzero polynomial numerators. Their product is nonzero as a polynomial, so all can be made nonzero simultaneously arbitrarily close to the origin.

**Adding the independent set.** For each $`b\in B`$, pad its neighbourhood to five with distinct auxiliary vertices, reusing them across neighbourhoods as needed. Project the sixth coordinate vector onto the orthogonal complement of those five lifted columns. This gives a vector $`z_b`$ tending to the sixth coordinate vector as the parameters tend to zero. Hence all mutual products within $`B`$ are positive for sufficiently small parameters. By six-column independence, no other vertex of $`A`$ is orthogonal to $`z_b`$.

Discard the auxiliary columns and let $`U`$ collect the remaining vectors. The Gram matrix $`M=U^\top U`$ has graph $`G^c`$ and rank at most six. For SAP let $`X`$ be symmetric, supported only on the edges of $`G`$, with $`MX=0`$. Then $`UX=0`$. Each column indexed by $`B`$ gives a relation on at most five independent vectors, so these columns and, by symmetry, rows vanish. Each remaining column involves at most four independent vectors. Thus $`X=0`$.

**Finishing the rank sum.** At tree-width at most three, [Sinkovic and van der Holst, Theorem 7, p. 1473](https://doi.org/10.1016/j.laa.2010.11.013) gives the bound with $`\nu`$ on both sides. Otherwise $`\xi(G)\ge4`$ by the forbidden minors in [Barioli et al., Proposition 2.9 and proof of Corollary 2.10](https://doi.org/10.1016/j.laa.2010.12.024). Adding the complement bound proves the claim. The high tree-width argument gives no corresponding two-sided positive-semidefinite claim.

**Sharpness of the complement bound.** Take $`G[A]=K_5\sqcup K_3`$ on eight cyclically numbered vertices, the first five forming the larger clique. Give each of eight independent vertices five consecutive neighbours in $`A`$, one starting at each position. The hypotheses hold and $`G`$ contains a six-clique. Those six vertices are non-isolated in $`G^c`$, so any positive-semidefinite realization of $`G^c`$ requires six mutually orthogonal nonzero vectors. Hence $`\nu(G^c)=n-6`$.

**Why the three exclusions are exact.** Fix $`G[A]`$ and ask for the six-dimensional complement bound for *every* such extension by $`B`$. If a forbidden subgraph occurs on $`a_1,\ldots,a_6`$, add six independent vertices $`b_i`$ with neighbourhoods $`\{a_j:j\ne i\}`$ among these six and no further neighbours. In any faithful complement Gram representation the cross inner-product matrix on these two lists is diagonal and invertible. In dimension six the $`a_i`$ vectors therefore form a basis, with the $`b_i`$ vectors a rescaled dual basis. The two parts of the forbidden subgraph span orthogonal subspaces, so the dual vectors in opposite parts are also orthogonal. This contradicts the clique on $`B`$ in $`G^c`$. So this extension needs more than six dimensions even without SAP. This obstruction gives no counterexample to the rank sum.

This AI-assisted argument concerns a special case. The literature check included the cited papers, the bipartite results and later searches for a resolution of the graph complement conjecture. The unrestricted problem remains open in the sources checked. No priority or formal verification is claimed.

## Further partial resolution — bipartite degree-four class, 14 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation. [Verified affiliation and submission record](../../references/holden-further-2026-09-14/README.md).

[Theorem 4.1](../../references/holden-further-2026-09-14/SP-10/manuscript.pdf) proves the stronger positive-semidefinite rank-sum bound, and hence the original real symmetric bound, for every bipartite graph with all degrees at most four on one specified side. Theorem 2.1 constructs a faithful complement Gram representation in dimension $`d+1`$ when that side has degrees at most $`d`$; Theorem 3.1 gives a four-dimensional complement representation for partial 2-trees. Theorem 5.1 supplies an open-set obstruction to exact support in one proposed SDP route, not a counterexample to the graph complement conjecture.

A separate [independent Codex AI-agent audit](../../reviews/2026-09-14-further-submissions/SP-10-review.md) passed Sections 2–5, including the standard minor-monotonicity dependency used in Theorem 4.1. All 16 unit tests and 524 exact complement-only witness checks passed, with the defective SDP pair correctly rejected. These witnesses are not 524 full graph/complement rank-pair certificates. The optional SymPy crosscheck was unavailable and is not claimed as rerun. Section 6 and inherited archives are outside this fresh audit.

**The arbitrary-graph inequality remains unresolved**, so status remains Partially resolved. [Proof text](../../references/holden-further-2026-09-14/SP-10/manuscript.md). AI assistance is disclosed; no Lean verification, external human peer review, formal verification or novelty claim is asserted. The original problem and prior-source credit below are unchanged.


## Problem statement

For a finite simple undirected graph $`G`$ with vertex set $`\{1,\ldots,n\}`$, $`n\ge1`$, define

```math
\mathcal S(G)=\{A\in\mathbb R^{n\times n}:A=A^T,\ \mathcal G(A)=G\},
\qquad
\mathop{\mathrm{mr}}\nolimits(G)=\min_{A\in\mathcal S(G)}\mathop{\mathrm{rank}}\nolimits A.
```

Here $`\mathcal G(A)`$ has an edge $`\{i,j\}`$ exactly when $`i\ne j`$ and $`a_{ij}\ne0`$. Diagonal entries are unrestricted. Let $`G^c`$ have exactly the complementary edges between distinct vertices. Does every such graph satisfy

```math
\mathop{\mathrm{mr}}\nolimits(G)+\mathop{\mathrm{mr}}\nolimits(G^c)\le n+2?
```

## Relevance and ratings

 This is a structured low-rank feasibility problem for complementary symmetric sparsity patterns. Because diagonal shifts preserve those patterns, minimum rank also determines the largest eigenvalue multiplicity realizable with a prescribed off-diagonal pattern. It is an inverse eigenvalue problem, not a claim about the rank of the unweighted adjacency matrix.

## References

- F. Barioli, S. M. Fallat, H. Gupta, and Z. Li, *The weak version of the graph complement conjecture and partial results for the delta conjecture*, Discrete Mathematics 349 (2026), 114861, Conjecture 1.1 ([primary manuscript](https://arxiv.org/html/2505.24577v1); [journal](https://doi.org/10.1016/j.disc.2025.114861)).
- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph: A survey*, Linear Algebra and its Applications 426 (2007), 558–582, introduction and discussion of minimum rank ([primary manuscript](https://aimath.org/WWN/matrixspectrum/FallatHogbenMinRank07.pdf); [journal](https://doi.org/10.1016/j.laa.2007.05.036)).

- M. Jansrang and S. K. Narayan, *Graph complement conjecture for classes of shadow graphs*, Operators and Matrices 15 (2021), 589–614, §1 and Theorem 1 ([primary paper](https://files.ele-math.com/articles/oam-15-40.pdf); [journal](https://doi.org/10.7153/oam-2021-15-40)).

## Status check

 The 2026 paper resolves a weak version with a coefficient strictly below $`2`$ in front of $`n`$, not the displayed coefficient $`1`$. Searches for “graph complement conjecture”, “minimum rank”, “solved”, “proof”, and 2025–2026 found no general resolution. The source's May 2025 arXiv version and the 2026 journal record were checked. No positive-semidefinite or strong-Arnold variant is separately counted here.

## Audit update — 2026-09-10

**Partially resolved:** trees, unicyclic graphs, chordal graphs and partial 3-trees satisfy the stronger real positive-semidefinite version; Jansrang–Narayan §1 records these results and Theorem 1 proves additional shadow-graph families. Since unrestricted minimum rank is no larger than PSD minimum rank, these are cases of the displayed target. The general graph case remains the unresolved question. The full primary manuscript and 2026 publication record above, the 2021 paper, and targeted later-resolution searches were checked; no full resolution was located.
