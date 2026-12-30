# SP-56 — Can a rotating quaternionic eigenspace change the leading spectral edge?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A rotating low-energy subspace can couple slowly varying modes to higher branches near a symbol zero. The result would delimit the predictive power of scalar edge asymptotics for quaternionic systems.

## Problem statement

Take fixed quaternion matrix coefficients $`C_{-j}=C_j^*`$ of finite support and $`T_n=[C_{i-j}]`$. In the standard complex representation $`\chi`$ form $`H(t)=\sum_j\chi(C_j)e^{ijt}`$. Suppose $`H(t)\succ0`$ off $`0`$ modulo $`2\pi`$, its two lowest eigenvalues both equal $`ct^{2p}+o(t^{2p})`$ near zero with $`p\ge2`$ integral and $`c>0`$, and all higher branches stay bounded away from zero. Is

```math
\lim n^{2p}\lambda_{\min}(T_n)=c\inf_{0\ne u\in H_0^p(0,1)}\|u^{(p)}\|_2^2/\|u\|_2^2?
```

## Relevance

The leading coefficient would predict conditioning for systems with a flat spectral edge and no fixed simultaneous eigenbasis.

## References and status check

Lailoune, Loi and Serra-Capizzano (2026), §6, extremal eigenvalue program, two-branch formulation. [*Weyl distributions, spectral properties, and circulant approximation results for quaternion block multilevel Toeplitz matrix sequences*](https://arxiv.org/abs/2511.22422).

**Editorial formulation.** The paper provides exact complex embeddings and distribution results. The question specializes its extremal program to the constant predicted by the scalar Toeplitz model.

The literature check through 30 December 2026 found no complete resolution of the stated target.
