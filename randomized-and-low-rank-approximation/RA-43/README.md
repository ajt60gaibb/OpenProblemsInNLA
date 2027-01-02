# RA-43 — Communication cost below the least-squares exponent

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Distributed regression  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Cancellation between servers obstructs local sensitivity estimates. The missing dependence on accuracy determines when distributed regression below exponent two can match the communication cost of least squares.

## Problem statement

Fix $`1< p<2`$. In the randomized coordinator model, $`s`$ servers hold polynomially bounded integer arrays $`A_j\in\mathbb Z^{n\times d},b_j\in\mathbb Z^n`$. Determine, up to logarithms, the worst bits needed to return $`x`$ with $`\|\sum_j(A_jx-b_j)\|_p`$ within $`1+\varepsilon`$ of optimal with probability $`2/3`$, for sufficiently large $`n`$.

## Relevance

Each server holds a contribution to every row, so local row sampling can miss cancellations.

## References and status check

Li, Lin & Woodruff (2023), p. 3, Open Problems. [arXiv 2307.05117](https://arxiv.org/abs/2307.05117).

**Editorial formulation.** The authors obtain $`\Omega(sd^2+sd/\varepsilon)`$ versus $`\widetilde O(sd^2/\varepsilon+sd/\mathop{\mathrm{poly}}\nolimits(\varepsilon))`$. The high-dimensional regime alone leaves an inverse-accuracy factor.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For fixed $`1< p<2`$ and $`n\ge d/\varepsilon`$, the proposed bit complexity is $`\widetilde\Theta_p(sd^2+sd/\varepsilon)`$ for $`s\ge2`$ and $`\widetilde\Theta_p(d^2)`$ for one server. The protocol exchanges indices and probabilities for $`\widetilde O_p(d/\varepsilon)`$ rows, then requests full data for only $`\widetilde O_p(d)`$ rows per iteration to approximate the nonlinear remainder. The model allows public randomness and unrestricted local computation.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
