# RA-71 — Quantum local queries for spectral density

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral estimation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A classical output has to summarize the entire spectrum using only local coherent queries. The optimal error exponent would quantify the advantage available for very large graph spectra.

## Problem statement

Given coherent degree and indexed-neighbor oracles to a simple unweighted graph, determine up to logarithms the worst-case query complexity over all graph sizes to output a classical probability measure within Wasserstein-1 distance $`\varepsilon`$ of the normalized adjacency matrix’s empirical eigenvalue distribution with probability $`2/3`$.

## Relevance

The output approximates a spectrum even when reading the graph would be prohibitive.

## References and status check

R.-H. Li, Liao & Yang (2026), Thms. 2–3 and conclusion. [arXiv 2608.22769](https://arxiv.org/abs/2608.22769).

Quantum exponents lie between $`4/3`$ and $`3`$ in inverse accuracy. The paper reports matching exponential dependence for classical local access.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A multiscale quantum query bound for spectral density

The proposed multiscale construction targets $`\widetilde O(\varepsilon^{-2})`$ queries with unrestricted input-independent gates. First zero the rows and columns of vertices of degree above $`D=\lceil128/\varepsilon^2\rceil`$, keeping the original normalization elsewhere. In each row the squared mass toward high-degree neighbors is at most $`1/D`$. By symmetry and Hoffman–Wielandt the resulting spectral measure moves by at most $`\sqrt{2/D}`$ in Wasserstein distance.

Let $`h=2^{-J}`$ and randomize the dyadic band boundaries by a common multiplier $`c`$ uniform on the mesh of step $`h`$ in $`[1,2)`$. For each sign, $`\lambda=1,1/2,\ldots,h`$ and $`s=\lambda,\lambda/2,\ldots,h`$, split $`[c\lambda,2c\lambda)`$ into $`\lambda/s`$ cells, with a separate outside label. The crucial proposed sampler would return a coherent label distribution $`\nu`$ with $`\mathbb E_c\|\nu-p\|_1=O(h/s)`$ for the true cell masses $`p`$, using $`\widetilde O(1/(\lambda h))`$ queries.

The suggested approach uses state conversion as in [Belovs and Yolcu](https://arxiv.org/abs/2301.02003). Ignore eigenvectors within $`h`$ of a boundary, costing expected mass $`O(h/s)`$. For retained eigenpairs $`(x_i,u_i)`$ of different inputs, the desired Gram difference is $`\mathbf1_{\{b_i\ne b_j\}}\langle u_i,u_j\rangle`$ for cell labels $`b_i`$. Decompose $`(x_i-x_j)\langle u_i,u_j\rangle`$ into differences of neighbor-oracle responses grouped by degree. For eigenvalues on opposite sides of a separating boundary $`a`$, the reciprocal gap factors via

```math
\frac1{|x_i-x_j|}=\int_0^\infty e^{-t|x_i-a|}e^{-t|x_j-a|}\,dt.
```

The resulting query-factor norms and simultaneous conversion error are the main estimates needing audit.

Conditional on the sampler, Joran van Apeldoorn’s Theorem 9 (2021), quoted in [Li, Liao and Yang, Lemma 36](https://arxiv.org/abs/2608.22769v2), is invoked to estimate cell masses to additive $`h/(4\lambda)`$ in $`\widetilde O(\lambda/h)`$ calls. Minimize the sum over levels of $`s`$ times the absolute mass discrepancies over the non-outside cells, using a probability vector at the finest centers and zero. Moving mass up the nested cells bounds transport cost by a constant times this objective plus rounding error. Each level contributes $`O(h)`$ in expectation on successful estimation, giving the proposed rate with $`h`$ of order $`\varepsilon/\log^2(2/\varepsilon)`$. The gap to the lower bound would remain.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-71 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
