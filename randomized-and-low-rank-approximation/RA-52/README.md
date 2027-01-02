# RA-52 — All edge effective resistances without an expansion promise

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Graph Laplacians  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A slowly mixing graph can contain edge resistances controlled by several scales of connectivity. Uniform estimates would improve a basic primitive for Laplacian solvers, random spanning trees and graph sampling.

## Problem statement

Fix $`0<\varepsilon<1`$. Given a connected positively weighted undirected graph with $`m`$ edges and Laplacian $`L`$, can a randomized algorithm estimate every $`b_e^\top L^\dagger b_e`$ simultaneously to relative error $`\varepsilon`$ with high probability in $`\widetilde O(m/\varepsilon)`$ time, where $`b_e`$ is the signed edge incidence vector?

## Relevance

These diagonal quantities determine leverage-score sampling and edge importance.

## References and status check

Dwaraknath, Karmarkar & Sidford (2023), concluding paragraph, p. 26. [*Towards Optimal Effective Resistance Estimation*](https://arxiv.org/abs/2306.14820).

**Editorial formulation.** The paper attains this time on expanders. Fast estimation for selected pairs or bounds containing a mixing-time factor do not yield the stated worst-case guarantee.

The expander result treats graphs with rapid mixing. The issue is avoiding dependence on a possibly small spectral gap.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Effective resistances from short paths and localized currents

One component of the proposed general-graph algorithm extends the absolute-current estimate of [Schild, Rao and Srivastava, Theorem 1.5](https://arxiv.org/abs/1708.01632) to an auxiliary weighted incidence matrix $`F`$ with $`FF^\top\preceq L`$. Write $`h=\max(4,\lceil\log(2n)\rceil)`$ and $`P_t=\exp(-tL)`$. For $`p=P_te_i`$, entropy differentiation gives

```math
4\int_0^\infty\sqrt p^\top L\sqrt p\,dt\le\log n .
```

For nonnegative coefficients $`a_e`$ put $`d_u=\sum_{e\ni u}a_e^2`$. Factoring differences of squares and applying Cauchy–Schwarz gives $`(\sum_e a_e|(F^\top p)_e|)^2\le2(P_t d)_i\sqrt p^\top L\sqrt p`$. For the stationary reversible chain with generator $`-L`$, the conditional expectation of $`d(X_0)`$ given the future from $`t`$ is $`(P_td)(X_t)`$. Conditioning back on $`X_0`$ gives $`(P_{2t}d)(X_0)`$. The martingale maximal inequality on decreasing time grids with exponent $`1+1/h`$ therefore gives $`\sum_i\sup_t(P_t d)_i=O(h)\|d\|_1`$. Integrating and summing in the identity $`F^\top L^\dagger F=2\int_0^\infty F^\top P_tP_tF\,dt`$ yields $`\||F^\top L^\dagger F|\|_2=O(h^2)`$ with entrywise absolute values.

The notes propose repeated random contractions on sparse approximate Schur complements, using [Durfee et al., Theorem 2.2](https://arxiv.org/abs/1611.07451). In each stage red vertices of low incident leverage choose a neighbor proportionally to weight and move only to blue neighbors. The desired outcome is a polylogarithmic family of trees with coarse resistances $`r_e\asymp R_e`$ and columns $`F_e=b_e/\sqrt{r_e}`$. Each tree should satisfy $`FF^\top\preceq O(h^3)L`$, and every requested pair should have a path in some tree with $`|P|=O(h^2)`$ and $`\sum_{e\in P}r_e=O(h^2 R_{uv})`$.

Given those properties, $`G=F^\top L^\dagger F`$ has $`\||G|\|_2\le K=O(h^5)`$. On any principal submatrix at least three quarters of the absolute row sums are at most $`2K`$, by applying the norm bound to the all-ones vector. Cauchy probes identify a constant fraction of rows with sums $`O(K)`$. Hashing columns into $`O(K/\eta)`$ buckets then bounds expected absolute interference per queried entry by a small multiple of $`\eta`$. Medians over logarithmically many trials, followed by removing those rows and columns, give a proposed entrywise estimate from $`\widetilde O(1/\eta)`$ Laplacian solves. For $`\eta=c\varepsilon/h^4`$ the path quadratic form has error at most $`\eta |P|\sum_{e\in P}r_e\le\varepsilon R_{uv}`$. The solver step invokes [Kyng and Sachdeva, Theorem 3.1](https://arxiv.org/abs/1605.02353). The contraction estimates, simultaneous success and solver precision require review before inferring the claimed general-graph time in the real-arithmetic model.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-52 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
