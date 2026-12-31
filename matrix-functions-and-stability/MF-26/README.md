# MF-26 — Common poles for the exponential integrator functions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Shared poles must accommodate several different tails at negative infinity without slowing the exponential approximation. This would allow shifted factorizations to be reused across an integrator stage.

## Problem statement

Fix $`L\ge1`$ and put $`\varphi_j(x)=\sum_{k\ge0}x^k/(k+j)!`$. For real polynomials $`q,p_0,\ldots,p_L`$ of degree at most $`n`$, with $`q`$ nonvanishing on $`(-\infty,0]`$, let $`E_n`$ be the infimum of

```math
\max_{0\le j\le L}\|\varphi_j-p_j/q\|_{\infty,(-\infty,0]}.
```

Is $`\lim E_n^{1/n}=1/H\approx0.1076539192`$, where $`H`$ is the Halphen constant for the exponential?

## Relevance

For a negative semidefinite Hermitian matrix, the same shifted factorizations could then serve all functions in an exponential integrator without a loss in asymptotic convergence.

**Possible first step.** Start with the exponential and the first integrator function. The numerator correction at zero preserves the poles, leaving a weighted error estimate.

## References and status check

Schmelzer (2026), §5, first question after Theorem 4.4. [arXiv 2609.14489](https://arxiv.org/abs/2609.14489).

Theorem 4.4 proves the rate separately for every fixed function. The paper proposes correcting the numerator of the exponential approximant while leaving its poles unchanged.

## Solution claim — 2026-12-31

[Issue #540](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/540) by `magna2645` gives this AI-assisted proof.

Write $`e_N`$ for the best type $`(N,N)`$ error for $`e^x`$ on the half-line. Then $`E_n\ge e_n`$ by $`j=0`$. For even $`0< m\le n`$, take a type $`(n-m,n-m)`$ approximant $`P/Q`$ with error $`\eta`$ and no denominator zeros there. Put $`q=(1+x^m)Q`$ and $`A_j=\sum_{i=0}^{j-1}x^i/i!`$. Use

```math
p_j=x^{m-j}(P-A_jQ)+Q\sum_{i=0}^{m-1}\frac{x^i}{(i+j)!}\quad(0\le j< m),
\qquad p_j=0\quad(j\ge m).
```

All degrees are at most $`n`$. For $`j< m`$, use $`x^j\varphi_j=e^x-A_j`$ and Taylor's remainder through degree $`m+j-1`$ to bound the error by $`(|x|^{m-j}\eta+|x|^m/(m+j)!)/(1+|x|^m)\le\eta+1/m!`$, including at zero by continuity. For $`j\ge m`$, Taylor's remainder gives $`|\varphi_j|\le1/j!`$.

Thus $`E_n\le e_{n-m}+1/m!`$ uniformly in $`L`$. For $`m\sim cn/\log n`$ with $`c>\log H`$, Stirling gives $`(1/m!)^{1/n}\to e^{-c}< H^{-1}`$. Since $`e_N^{1/N}\to H^{-1}`$ and $`m=o(n)`$, the two bounds give the same root limit.
