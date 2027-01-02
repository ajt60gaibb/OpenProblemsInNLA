# IE-47 — Does a triangular solve preserve the BMGS bound?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Orthogonalization  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** The triangular correction sends rounding errors from earlier projections into later blocks. Quantifying that amplification would clarify the reliability of a low-synchronization QR kernel.

## Problem statement

For full-column-rank real $`X`$, apply BMGS-LTS (Algorithm 10 of the source) with Householder QR within blocks. If $`C u\kappa_2(X)<1`$, is $`\|I-\widehat Q^T\widehat Q\|_2\le C'u\kappa_2(X)`$ for dimension-dependent polynomial factors $`C,C'`$? Here $`u`$ denotes the unit roundoff.

## Relevance

This would justify reducing synchronization without a quadratic condition-number penalty.

## References and status check

Carson et al. (2022), §4.6 and Table 3. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

**Editorial formulation.** The survey distinguishes the proven compact Stiefel variant from the triangular-solve variant. The later classical Gram–Schmidt analysis [arXiv 2408.10109](https://arxiv.org/abs/2408.10109) changes the recurrence.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Solution claim — 1 January 2027

Nima Sahraneshinsamani’s [IE-47 manuscript, v2](https://github.com/snima/OpenProblemsInNLA/blob/f05edee64c14411ddcb0023cf07cad06344f8fae/research/standalone-v2/IE-47/IE-47.pdf) builds on the IE-47 note by magna2645 in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564). For the Householder and substitution kernels in §3, Theorem 1 proposes the stated bound with $`C=C'=10^{11}(m+n+1)^8`$, assuming sequential dot products and no underflow or overflow. The argument bounds the inverse of the triangular factor before estimating global orthogonality.

The catalog checked the lower-solve and strict block-upper extraction
identities against Algorithm 10. The roundoff estimates for the stated
Householder and substitution kernels await a full independent audit. [Submission #570](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/570).
