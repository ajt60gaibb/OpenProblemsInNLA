# MI-52 — The logarithmic gap in sparse spectral certificates

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sparse matrix norms  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Maximization over principal submatrices involves correlated choices of rows and columns. Recovering even the logarithmic gain would bring worst-case sparse PCA certificates to a proposed computational threshold.

## Problem statement

Fix $`0<\delta<1/2`$ and $`k=\lceil p^{1/2-\delta}\rceil`$. Can a polynomial-time algorithm approximate $`\max_{|S|\le k}\|M_{S,S}\|_2`$ for every rational symmetric $`p\times p`$ matrix within $`O_\delta(\sqrt{k/\log(ep/k)})`$ multiplicative distortion?

## Relevance

On PSD matrices this is the sparse PCA objective. A better certificate would help bound restricted singular values.

## References and status check

Tang, Han and Zhang (2026), §3, Remark 3 and §5, upper-bound target. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

The deterministic certificate loses $`\sqrt k`$. The planted-clique reduction excludes smaller factors under the authors’ computational assumptions.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A conditional obstruction at every constant factor

A conditional obstruction depends on the choice of background edge density. Suppose for arbitrarily large fixed integers $`t`$ no uniform randomized polynomial-time test distinguishes $`G(p,2^{-t})`$ from its version with a uniformly planted $`k`$-clique with sum of errors $`o(1)`$. Compare [Hajek, Wu and Xu, Hypothesis 1](https://arxiv.org/abs/1406.6625). This uses more than hardness at density $`1/2`$ alone.

Write $`\gamma=2^{-t}`$, $`L=\log(ep/k)`$ and $`M=A-\gamma(J-I)`$ for adjacency matrix $`A`$. Under the null a centered edge $`\xi`$ has $`\mathbb E\exp((t\log2)\xi^2/4)\le e^{(t\log2)4^{-t}/4}+2^{-3t/4}<2`$ for large $`t`$. Thus a unit bilinear form has tail at most $`2e^{-ctu^2}`$ at $`u`$ by independence and the bound two on the sum of squared edge weights. A union bound over pairs of supports and $`1/4`$-nets of size at most $`9^k`$ on each yields

```math
\Pr\left\{\max_{|R|,|C|\le k}\|M_{R,C}\|_2>u\right\}
\le2\exp(C_0 kL-c_0tu^2).
```

The null objective is therefore at most $`B\sqrt{kL/t}`$ with high probability for an absolute $`B`$, while a planted clique gives at least $`k/3`$ eventually. For an estimate in $`[N/\rho,\zeta N]`$ of the objective $`N`$, suppose $`\rho\zeta\le D\sqrt{k/L}`$. Choose an admissible $`t>(3BD)^2`$. Compare the estimate against $`p`$ independent null estimates, amplifying per-input success $`2/3`$ by medians to error below $`p^{-3}`$. Declaring a clique only for a strict maximum gives null error at most $`1/(p+1)`$ by exchangeability and vanishing alternative error by separation. This would contradict the hypothesis under the stated product convention for distortion.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-52 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
