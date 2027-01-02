# RE-02 — HSS approximation from a number of matvecs independent of depth

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because reusing sketches introduces dependencies across the hierarchy; community impact is reducing operator access in black-box HSS compression.  
**Status:** Partially resolved
**Area:** randomized matrix compression  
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

Do absolute constants $`C_q,C_e,c>0`$ and a uniform randomized algorithm exist that, for every $`k,L\ge1`$ and every $`A\in\mathbb R^{N\times N}`$, $`N=2^{L+1}k`$, accesses $`A`$ solely through at most $`C_qk`$ matrix–vector queries and returns $`B\in\mathcal S_{L,k}`$ satisfying

```math
\mathbb E\|A-B\|_F^2\le C_e L\,E_{L,k}(A),
```

with at most $`O(N^c)`$ additional arithmetic operations? Queries may be adaptive. The budget counts both transpose and forward products and is a bound on every execution.

## References

Amsel et al., [*Quasi-optimal Hierarchically Semi-separable Matrix Approximation*](https://arxiv.org/html/2505.16937v2), §1.2, Theorem 13, §§4.4–5. James Levitt and Per-Gunnar Martinsson, [*Linear-Complexity Black-Box Randomized Compression of Rank-Structured Matrices*](https://arxiv.org/pdf/2205.02990v3), SIAM Journal on Scientific Computing **46** (2024), A1747–A1763, Algorithm 4.1 and Remark 4.3.

## Status evidence

For every depth, the stated query and approximation bounds hold on
inputs whose squared distance to prescribed per-row subspaces of
dimension $`O(k)`$ is at most a constant times $`E_{L,k}(A)`$. This
includes matrices whose closest HSS approximation has a prescribed
sparsity pattern with $`O(k)`$ entries per row, even when the input
is dense. A general algorithm must also use at least $`3k`$ queries
in the worst case, already for exact HSS inputs.
[Proofs and scope](row-subspace-approximation.md)

The claim for unrestricted inputs remains open.

The proved guarantee uses $`O(kL)`$ queries. Reusing sketches reduces the query count, but its approximation guarantee remains unproved. Searches for “HSS O(k) approximation 2026 matvec” and “HSS approximation logarithmic 2026” found no resolution. Levitt–Martinsson's latest arXiv version is v3, submitted June 21, 2024. Christopher Musco's [February 2026 ICERM slides](https://app.icerm.brown.edu/assets/568/10574/10574_5858_Musco_020420261630_Slides.pdf), numbered slide 14, still list $`O(k\log N)`$ queries for HSS approximation.

[RE-01](../RE-01/README.md) permits full access and asks for a constant error factor. RE-02 retains the known dependence of the error factor on depth and asks for fewer queries. Neither target directly implies the other.

## Audit — 2026-09-10

Rechecked [Amsel et al., Theorem 13 and §4.4](https://arxiv.org/html/2505.16937v2). The proved approximation uses depth-dependent queries; the reused-sketch algorithm lacks the requested guarantee. HSS matvec and later-publication searches found no resolution with a query count independent of depth.

## Regression when both nested bases are known

A proposed special case assumes both nested basis families are supplied. Let the node bases $`U_i,V_i`$ have widths at most $`r`$, full spaces on leaves and zero spaces at the root. Each parent space lies in the direct sum of its child spaces. Let $`\mathcal S`$ allow arbitrary diagonal leaf blocks and sibling blocks $`U_iB_{ij}V_j^\top`$. At each internal node complement the parent spaces inside the child sums by $`W_i,Z_i`$. Merging the child coefficient spaces then gives the orthogonal representation

```math
H=\sum_i(W_i X_i V_i^\top+U_i Y_i Z_i^\top+W_i B_i Z_i^\top).
```

Choose independent sketches $`\Phi,\Omega`$ of width $`q=Cr`$ for a sufficiently large constant $`C`$. From the root down draw $`D_i=\Phi^\top W_i`$ as a uniform orthonormal frame perpendicular to the known $`P_i=\Phi^\top U_i`$. The change of coordinates from parent and complement to child spaces determines the next images. Similarly use $`Q_i=\Omega^\top V_i,E_i=\Omega^\top Z_i`$. Fresh frames are conditionally centered, and completeness of the complements gives $`\mathbb E\Phi\Phi^\top=\mathbb E\Omega\Omega^\top=I`$.

For arbitrary coefficient tests $`C_j^x,C_j^y,C_j^b`$ and strict ancestors $`i\prec j`$ define recursively

```math
\begin{aligned}
M_j&=\sum_{i\prec j}P_i y_i Z_i^\top V_j,\quad
L_j=\sum_{i\prec j}(Q_i x_i^\top+E_i b_i^\top)W_i^\top U_j,\\
x_j&=C_j^x-D_j^\top M_j,\quad
y_j=C_j^y-L_j^\top E_j,\quad b_j=C_j^b.
\end{aligned}
```

Estimate the tested coefficient sum by pairing $`x_i Q_i^\top+b_iE_i^\top`$ with $`W_i^\top A\Omega`$ and $`P_i y_i`$ with $`\Phi^\top A Z_i`$ in the Frobenius inner product and summing over nodes. On $`\mathcal S`$ the ancestor contributions cancel the two corrections exactly. Conditional centering and isotropy give unbiasedness for the projection coefficients on general inputs.

The proposed depth-independent variance bound is $`\mathbb E\|\widehat H-P_{\mathcal S}A\|_F^2\le C'\|A-P_{\mathcal S}A\|_F^2`$, using moment bounds for the ancestor sums with Gaussian tests. This addresses regression in a prescribed linear space. Learning suitable bases within the same query budget remains necessary, and full leaf bases alone need not enforce the requested rank $`k`$ on leaf cuts.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RE-02 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
