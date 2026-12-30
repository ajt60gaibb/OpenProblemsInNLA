# TR-60 — The even-dimensional linear flattening barrier

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor rank  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The certificate requires a large ratio between matrix ranks on general and decomposable inputs. Resolving the parity gap would delimit the power of linear matrix methods for tensor lower bounds.

## Problem statement

For even $`n\ge4`$, can a linear map $`F:(\mathbb C^n)^{\otimes3}\to\mathbb C^{a\times b}`$ certify border rank $`2n-1`$ for some tensor $`T`$? More precisely, writing

```math
s=\max_{x,y,z}\mathop{\mathrm{rank}}\nolimits F(x\otimes y\otimes z)>0,
```

can $`\lceil\mathop{\mathrm{rank}}\nolimits F(T)/s\rceil=2n-1`$?

## Relevance

The answer fixes the strongest rank certificate available by applying a linear map and computing an ordinary matrix rank.

## References and status check

Lovitz (2026), abstract, even-dimensional gap. [*Explicit tensors beyond the linear flattening barrier*](https://arxiv.org/abs/2610.08504).

The new upper bound is $`2n-1`$, attained for odd $`n`$. Even-dimensional Koszul flattenings give at least $`2n-2`$. Explicit high-border-rank tensors alone cannot close the certificate gap.

The literature check through 30 December 2026 found no complete resolution of the stated target.
