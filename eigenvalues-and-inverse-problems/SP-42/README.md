# SP-42 — The hard edge of a rectangular Toeplitz covariance

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The support question requires a positive fraction of singular values arbitrarily near zero. Its resolution would distinguish a bulk conditioning problem from isolated bad directions in random lag matrices.

## Problem statement

For a $`p\times n`$ matrix $`T_{ij}=g_{j-i}`$ with independent standard real Gaussian $`g_k`$ and $`p/n\to c\in(0,1)`$, determine the infimum of the support of the limiting empirical eigenvalue law of $`TT^T/n`$. Is it zero?

## Relevance

The answer distinguishes a few unstable modes from a positive fraction near any prescribed small cutoff.

## References and status check

Onatski & Kargin (2025), discussion of Bose et al. on p. 3. [*The smallest singular value of large random rectangular Toeplitz and circulant matrices*](https://arxiv.org/abs/2412.17091).

The minimum eigenvalue tends to zero. That allows a vanishing fraction of small eigenvalues below a positive limiting edge.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed proof of a zero lower edge embeds the Toeplitz matrix in a circulant of size $`n+p-1`$. Each padded Fourier basis vector has a uniformly positive probability of a Rayleigh quotient below any fixed positive cutoff. Summing the corresponding spectral projection estimates in expectation would place positive mass arbitrarily near zero in every weak limit of the expected empirical laws.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
