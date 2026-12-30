# IE-58 — Rational compression of Arnoldi without an adjoint

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** For a general Arnoldi process, discarded vectors may be needed to orthogonalize the next basis vector. Preserving rational approximation quality under a strict storage and product budget would extend memory-efficient matrix-function methods.

## Problem statement

Let $`A`$ be an arbitrary complex $`n\times n`$ matrix, $`f`$ analytic on its numerical range $`W(A)`$ and $`q`$ a polynomial of degree at most $`k`$ with zeros outside that set. With $`N=k+sm\le n`$, can an exact-arithmetic algorithm using at most $`N`$ forward products, no shifted solves and $`O(n(k+m))`$ working storage approximate the full Arnoldi vector $`\|b\|_2V_Nf(V_N^*AV_N)e_1`$ with error at most $`Cs\|b\|_2\min_{\deg p< k}\|f-p/q\|_{\infty,W(A)}`$ for an absolute $`C`$? Assume no breakdown.

## Relevance

The target preserves rational exactness while making storage independent of the number of compression cycles.

## References and status check

Casulli & Simunec (2024), Algorithm 3, Prop. 4.2 and §6. [*A low-memory Lanczos method with rational Krylov compression for matrix functions*](https://arxiv.org/abs/2403.04390).

**Editorial formulation.** The paper proves a bound with $`4(s-1)`$ for Hermitian inputs. This specifies a non-Hermitian extension for the polynomial outer iteration. The short Lanczos recurrence used to release storage is unavailable for general Arnoldi.

The literature check through 30 December 2026 found no complete resolution of the stated target.
