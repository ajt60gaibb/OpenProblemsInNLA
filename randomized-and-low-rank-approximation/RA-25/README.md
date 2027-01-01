# RA-25 — Can unmasked Gaussian probes handle irregular sparsity?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The same Gaussian coordinates enter several successive elimination steps. Controlling the resulting correlations would clarify when a single collection of probes can serve multiple sparsity patterns.

## Problem statement

Fix $`0<\varepsilon<1`$. Let $`s`$ be the maximum, over nonempty submatrices of a prescribed binary $`m\times n`$ mask, of the smallest row or column sum in that submatrix. Using only $`O(s\log(m+n)/\varepsilon)`$ independent standard Gaussian probes of $`A`$ and $`A^\top`$, can one return in polynomial time a matrix on the mask within $`1+\varepsilon`$ of best Frobenius error with probability $`0.9`$ for every real $`A`$?

## Relevance

A positive result would allow the same stored sketches to be reused when the pattern changes.

## References and status check

Musco & Ramesh (2026), §5, Algorithm 2 question. [arXiv 2606.12179](https://arxiv.org/abs/2606.12179).

Dense Gaussian probes suffice for exact recovery on the pattern. With off-pattern noise the approximation proof masks the probes. This question fixes the distribution and permits the logarithm.

Exact recovery gives the required zero error when the input is supported on the mask. The difficulty is preserving relative error in the presence of unrestricted off-pattern entries.

The literature check through 30 December 2026 found no complete resolution of the stated target.

**Proposed bound (1 January 2027).** Nima Sahraneshinsamani’s [RA-25 manuscript, v2](https://github.com/snima/OpenProblemsInNLA/blob/f05edee64c14411ddcb0023cf07cad06344f8fae/research/standalone-v2/RA-25/RA-25.pdf) builds on the RA-25 note by magna2645 in [issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). Theorem 1 proposes $`O(s/\varepsilon+s\min\{s,\log(m+n)\})`$ dense Gaussian probes. A fresh batch corrects a preliminary estimate. The probability guarantee is for each fixed input and mask and need not hold simultaneously for masks selected after seeing the responses. The proof awaits independent review.
