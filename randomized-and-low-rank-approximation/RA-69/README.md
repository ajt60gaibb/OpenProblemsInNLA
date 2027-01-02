# RA-69 — Quantum query cost of estimating all row sums

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix scaling  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A procedure must distribute accuracy among all rows without knowing their masses. The tradeoff determines the oracle cost of estimating marginals in quantum matrix scaling.

## Problem statement

For an entry oracle to an $`n\times n`$ nonnegative matrix of total mass one, determine up to logarithms the worst-case quantum queries to output a classical vector within $`\ell_1`$ distance $`\varepsilon`$ of its row sums with probability $`2/3`$, when $`1/n\le\varepsilon\le 1/10`$.

## Relevance

These marginals are needed in scaling and optimal transport.

## References and status check

Gribling & Nieuwboer (2021), §1.3, Thm. 1.2. [*Improved quantum lower and upper bounds for matrix scaling*](https://arxiv.org/abs/2109.15282).

**Editorial formulation.** The bounds include $`\Omega(n/\varepsilon)`$ and, at small constant error, $`\Omega(n^{3/2})`$, against $`\widetilde O(\min(n^2,n^{3/2}/\varepsilon))`$. The issue is varying accuracy.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed query complexity is $`\widetilde\Theta(n^{3/2}/\sqrt{\varepsilon})`$ throughout the stated accuracy range. The algorithm selects the largest $`\lceil1/\varepsilon\rceil`$ entries in each row and applies amplitude estimation to the remaining mass. The lower bound encodes one bit per row pair by moving a single marked entry between the rows and tracks the resulting change in quantum state overlaps.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
