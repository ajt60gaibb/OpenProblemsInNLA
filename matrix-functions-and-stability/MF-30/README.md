# MF-30 — The next-order threshold for a positivity-preserving rational exponential

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The leading asymptotic discards the scale on which finite-degree positivity constraints change. A remainder bound would quantify the usable step sizes of this repeated-pole family.

## Problem statement

For $`s\ge1`$ let $`B_s`$ be the supremum of $`r`$ for which some $`R(z)=P(z)/(1-z/b)^s`$ with $`b>0`$, $`P`$ real of degree at most $`s`$, and $`R(z)-e^z=O(z^3)`$ at zero satisfies $`R^{(j)}(x)\ge0`$ for all $`j\ge0`$ on $`[-r,0]`$. Is $`B_s\le s^2/\pi^2+Cs`$ for an absolute $`C`$?

## Relevance

One repeated pole permits repeated solves with the same shifted matrix. The radius controls positivity and contractivity for linear time stepping.

## References and status check

Sunil (2026), Theorem B and explicit conjecture on p. 23. [*Threshold factors of rational approximations to the exponential grow quadratically*](https://hexagonmath.org/pdf/2612.01797v1).

The preprint reports $`B_s/s^2\to1/\pi^2`$ and a lower bound with linear term $`8s/\pi^2`$. Even a uniform upper bound on the scale of a linear correction is listed as open.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For the repeated-pole family, the note proposes $`B_s\le\coth^2(\pi/(s+4))+9s/4\le s^2/\pi^2+6s`$. Absolute monotonicity gives a lattice distribution with equal mean and variance. Smoothing this law and bounding the spacing of zeros of Laguerre combinations leads to the proposed linear remainder. The optimal linear coefficient remains open.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
