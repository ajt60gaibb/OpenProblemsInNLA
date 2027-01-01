# MF-39 — Variation diminishing at the level of density

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Total positivity  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Coefficients far outside a sampling interval can affect zeros inside it. A uniform density estimate would extend oscillation control for totally positive sampling operators to infinite data.

## Problem statement

Let $`g`$ be a strictly positive Pólya frequency function, $`c`$ a bounded real two-sided sequence, and $`f(x)=\sum_{k\in\mathbb Z}c_k g(x-k)`$ nonzero with isolated zeros. Is the upper Beurling density of its distinct real zeros at most that of the indices where the next nonzero coefficient has the opposite sign?

## Relevance

This would connect a local determinant property of sampling matrices to the asymptotic number of oscillations in their outputs.

## References and status check

Gröchenig (2026), Problem 4.12, upper-density version with isolated zeros. [DOI 10.1007/s44146-026-00264-3](https://doi.org/10.1007/s44146-026-00264-3).

The article establishes equality for certain regularly spaced alternating coefficients. A bound by one for selected kernels does not track lower densities of sign changes.

For either discrete set $`S`$, the upper density is $`\limsup_{R\to\infty}\sup_{x\in\mathbb R}\#(S\cap[x,x+R])/R`$. For sign changes count the index of the first nonzero member of each consecutive opposite-sign pair in the nonzero subsequence.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Sparse sign changes and dense groups of zeros

A proposed counterexample to the stated upper-density inequality uses $`g(x)=e^{-x^2}`$. This kernel is strictly totally positive. After positive row and column scaling, its minors are $`\det(e^{2x_i y_j})`$ for increasing nodes. They never vanish, since successive division by the first exponential and differentiation bound the number of distinct zeros of a nontrivial $`k`$-term exponential sum by $`k-1`$. Their sign is positive by the Vandermonde specialization $`x_i=i-1`$.

Set $`J_m=2^{m+3}`$ for $`m\ge1`$ and $`T_\ell=\ell(\ell+1)/2`$. Use only the following nonzero coefficients.

```math
\begin{aligned}
\tau_{T_{\ell-1}+s}&=J_{T_\ell+1}+s &&(1\le s\le\ell),\\
h_1&=J_1^2,\qquad h_{m+1}=h_m+2(J_{m+1}-J_m)\tau_m,\\
c_{J_m}&=(-1)^m\exp(J_m^2-h_m).
\end{aligned}
```

Since $`\tau_m\ge J_{m+1}`$, induction gives $`h_m\ge J_m^2`$. Thus the coefficients are bounded by one, and the lacunary support has at most $`1+\log_2(1+R/16)`$ points in any interval of length $`R`$. Its sign changes have upper density zero.

After multiplication by $`e^{x^2}`$ the entire series has alternating terms with log magnitudes $`L_m=2J_m x-h_m`$ on the real axis. Consecutive differences are $`2(J_{m+1}-J_m)(x-\tau_m)`$. At $`\tau_m\pm1/4`$ all consecutive gaps have magnitude at least eight, with maximum term at indices $`m`$ and $`m+1`$, respectively. The other terms total at most $`2/(e^8-1)`$ times that maximum in absolute value. The signs therefore differ, giving a distinct zero in each such interval. Local uniform convergence follows from the Gaussian tails, so the nonzero function has isolated zeros. Each group of $`\ell`$ crossing times places at least $`\ell`$ zeros in an interval of length $`\ell`$, giving upper density at least one. This construction uses arbitrarily small nonzero coefficients.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-39 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
