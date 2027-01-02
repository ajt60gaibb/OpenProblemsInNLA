# FR-22 — How sparse can an injective window ambiguity function be?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A smallest support has to arise from an autocorrelation and still separate every pair of signals. This compatibility constraint is central to designing sparse time-frequency measurements.

## Problem statement

For $`g,f\in\mathbb C^d`$ define

```math
V_g f(a,b)=\sum_{j\in\mathbb Z_d}f_j\bar g_{j-a}e^{-2\pi i b j/d}.
```

Determine $`\min_g|\mathrm{supp}(V_gg)|`$ among windows for which $`|V_g f|`$ determines every $`f`$ up to a global phase.

## Relevance

This measures how many Fourier coefficients of diagonals of a rank-one lift must survive a structured measurement.

## References and status check

Bartusel (2026), closing problems, and Allain et al. (2025), Question 8.1. [arXiv 2605.31507](https://arxiv.org/abs/2605.31507).

Sufficient support patterns are available, including large prescribed holes. A pattern that suffices for uniqueness need not occur as the exact support of a window. [DOI 10.1007/s43670-025-00117-0](https://doi.org/10.1007/s43670-025-00117-0)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Sparse ambiguity functions with phase recovery

Let $`M(d)`$ denote the minimum in the question. The proposed construction yields $`\liminf_{d\to\infty}M(d)/d^2=0`$. For odd $`d`$, choose positive even $`B< d/2`$ and write $`q^x=e^{2\pi i x/d}`$. With $`v`$ the zero-padded coefficient vector of

```math
P(z)=\prod_{j=-(B-1)/2}^{(B-1)/2}(1+q^jz)
```

in unit steps, take $`g=\mathbf1+tv`$ for generic complex $`t`$. The missing entries are exactly $`|a|_d>B`$ and $`b\in F`$, where $`F`$ consists of the $`B`$ consecutive residues centered at $`d/2`$. Indeed, the linear terms vanish together precisely on these frequencies by the roots of $`P`$. For $`|a|_d\le B`$, the quadratic term in $`|t|^2`$ is, up to phase, coefficient $`C_{B+a}`$ of $`P(q^{-b/2}z)P(q^{b/2}z)`$. With $`|b|< d/2`$ and $`s_j=\sin(\pi j/d)`$, shifting the argument by $`q^{\pm1/2}`$ and canceling factors gives

```math
s_jC_j=2\cos(\pi b/d)s_{B+1-j}C_{j-1}+s_{2B+2-j}C_{j-2}.
```

Starting at $`C_{-1}=0,C_0=1`$ this gives positivity to the middle, then by reversal throughout. For larger lags the quadratic term vanishes by disjoint support.

Equal measured magnitudes force each diagonal $`u_a(j)=(ff^*-hh^*)_{j,j-a}`$ to have Fourier support in $`F`$, and $`u_a=0`$ for $`|a|_d\le B`$, by transforming the squared measurements in both variables. In particular the signals have common support, with the phase ratio constant across gaps of at most $`B`$. If this leaves several components, at least two gaps exceed $`B`$. Every diagonal then has at least $`2B`$ zeros, forcing it to vanish since after modulation it samples a polynomial of degree below $`B`$.

Choosing $`B=d/4+O(1)`$ gives support fraction $`7/8+o(1)`$. In coprime dimensions the Chinese remainder theorem identifies tensor windows with product systems. Support fractions multiply, and phase retrieval extends from product frame vectors to arbitrary product vectors by applying the two recovery properties successively to contractions. Their projectors span the Hermitian matrices. Products of distinct large odd primes therefore give the stated liminf, leaving the exact minimum open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-22 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
