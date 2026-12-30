# TR-58 — A sharp spectral certificate for multiplication subrank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The witness must separate two convex sets using only marginal spectra. Sharp separation would turn a tensor restriction bound into a test involving ordinary matrices.

## Problem statement

Let $`r=\lceil3n^2/4\rceil+1`$ for $`n\ge2`$. Is there a point of $`\Delta(U_r)`$ outside $`\Delta(M_n)`$ for every $`n`$? Here $`U_r`$ is the order-three unit diagonal padded to side $`n^2`$, $`M_n`$ encodes matrix multiplication, and $`\Delta`$ records the closed set of normalized unfolding Gram spectra after invertible complex mode maps.

## Relevance

Such a witness would certify the optimal upper bound for diagonal extraction by spectral data alone.

## References and status check

Van den Berg et al. (2025), §1, discussion preceding “Characterizing moment polytope inclusion”. [*The moment polytope of matrix multiplication is not maximal*](https://arxiv.org/abs/2503.22633).

Theorem 1.4 covers $`r>n^2-n+1`$. Their sharper proof for subrank uses extra structure. The missing target is a spectral obstruction at the first forbidden rank.

The cited strict inequality holds for the proposed $`r`$ when $`n=2,3`$. At $`n=4`$ the two thresholds coincide and the strict inequality fails.

The literature check through 30 December 2026 found no complete resolution of the stated target.
