# MI-45 — A strict growth bound for maximal real Schur norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The estimate asks for a gain over the preceding order even when no orthogonal sign matrix exists. It would distinguish adjacent extremal norms in a basic matrix multiplier problem.

## Problem statement

Is

```math
\max_{S\in\{\pm1\}^{n\times n}}\max_{\|X\|_2=1}\|S\circ X\|_2>\sqrt{n-1}
```

for every $`n\ge2`$, using real $`X`$ and spectral norm?

## Relevance

The universal upper bound $`\sqrt n`$ would then imply strict growth in the matrix order and exclude repeated rows or columns from optimizers.

## References and status check

Holbrook, Johnston and Schoch (2022), §8, second question. [*Real Schur norms and Hadamard matrices*](https://arxiv.org/abs/2206.02863).

**Editorial formulation.** Nondecreasing behavior is proved. Their finite computations give the conjectured strict inequality at small orders.

At every real Hadamard order, choosing $`S=H`$ and $`X=H/\sqrt n`$ gives $`\|S\circ X\|_2=\sqrt n`$. The issue includes orders without such a design.

The literature check through 30 December 2026 found no complete resolution of the stated target.
