# TR-48 — Identifiability of entrywise products of CP models

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor decomposition  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Even a finite generic fiber can contain several inequivalent factorizations. A criterion for uniqueness would distinguish parameter counts from actual recoverability in entrywise product models.

## Problem statement

Let $`X\subset\mathbb P^N`$ be a complex Segre variety, with each rank-$`r_i`$ secant $`\sigma_{r_i}(X)`$ generically CP-identifiable. Suppose the entrywise product of these secants has dimension $`\sum_i\dim\sigma_{r_i}(X)-(m-1)\dim X< N`$. When is a generic product uniquely factored into its $`m`$ tensors, up to permutations of equal-rank factors and entrywise rank-one rescalings whose product is all ones?

## Relevance

Even at the expected dimension a finite ambiguity can prevent recovery of the individual low-rank tensors.

## References and status check

Antolini, Montúfar and Oneto (2025), §5.2 Question C, Segre case with identifiable factors. [*Hadamard ranks of algebraic varieties*](https://arxiv.org/abs/2510.05231).

**Editorial formulation.** Oneto and Vannieuwenhoven give sufficient conditions based on uniqueness after expansion. The target is a criterion beyond that range, conditional on the dimension count already holding.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed finite test normalizes the ordered CP terms by the first term of each factor. Two polynomial evaluation matrices then give the generic fiber size as a ratio of extension degrees. Uniqueness holds in this test when the ratio equals $`(\prod_i r_i!)\prod_{r\ge2}e_r!`$, where $`e_r`$ counts the factors of rank $`r`$. The note also proposes uniqueness for five rank-two factors in format $`141\times12\times2`$, where the 32-term expansion exceeds the maximum possible CP rank of 24.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
