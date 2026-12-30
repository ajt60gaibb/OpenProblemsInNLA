# SP-40 — Closure of generalized locally Toeplitz sequences under direct sums

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** The scalar spatial sampling convention changes with the block boundaries. Checking exactly how it interacts with closure would justify symbolic assembly rules for a finite number of GLT pieces.

## Problem statement

Given fixed $`k`$ scalar one-level generalized locally Toeplitz sequences $`A_{j,n}`$ of order $`n`$ with symbols $`a_j`$, is the ordered block diagonal sum of order $`kn`$ again scalar GLT, and what is its symbol in terms of $`a_1,\ldots,a_k`$?

## Relevance

Direct sums represent independently discretized subdomains. A symbol rule would allow their spectral distributions to be tracked within the same algebra.

## References and status check

Garoni (2026), closing question on p. 21, equal-size formulation. [*Tensor product of GLT sequences*](https://arxiv.org/abs/2603.00083).

**Editorial formulation.** The paper handles Kronecker products and cites a partial result for pure Toeplitz blocks. The unpermuted scalar direct sum is a different operation.

Check a possible direct argument before admission. On $`(j-1)/k< x\le j/k`$ use the candidate symbol $`a_j(kx-j+1,\theta)`$. Diagonal samplers obey this change of variables. For banded Toeplitz generators one can mask a full section on both sides by the interval projections, with at most bounded-rank boundary changes. The remaining check is that approximating-class closure carries this block embedding to arbitrary GLT sequences of the indicated sizes.

The closure step requires review before this question can be counted as open.
