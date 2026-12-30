# SP-59 — A Fisher–Hartwig term for a locally Toeplitz determinant

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured determinants  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A fractional zero produces long-range Fourier interactions while the smooth weight varies across the grid. A strong limit would show which part of singular Toeplitz determinant asymptotics survives spatial variation.

## Problem statement

Fix $`0<\alpha<1`$ and real analytic $`V(x,t)`$ periodic in $`t`$. Put $`a=e^V|1-e^{it}|^{2\alpha}`$ and $`K_n=[\widehat a_{j-i}((i+j)/(2n))]_{i,j=0}^{n-1}`$ using Fourier coefficients in $`t`$. Assuming $`K_n`$ is positive definite eventually, does $`\log\det K_n-n\int_0^1\widehat V_0(x)\,dx-\alpha^2\log n`$ tend to a finite limit?

## Relevance

This asks whether a fractional spectral zero produces the same determinant correction under spatial variation as in a translation-invariant system.

## References and status check

Bourget, Alvarez Loya and McMillen (2016), Problem 2, one-root specialization. [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084).

**Editorial formulation.** The classical singular-symbol formula handles $`x`$-independent data. Later smooth-symbol expansions impose off-diagonal decay that a fractional zero need not satisfy. [arXiv 2406.12781](https://arxiv.org/abs/2406.12781)

The literature check through 30 December 2026 found no complete resolution of the stated target.
