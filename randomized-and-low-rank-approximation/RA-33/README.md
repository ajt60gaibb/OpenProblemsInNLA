# RA-33 — Deterministic covariance tracking at optimal update cost

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Streaming matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Expiring a row can remove the very direction that justified retaining earlier sketch information. A deterministic update at the storage bound would make worst-case accuracy affordable in streaming spectral analysis.

## Problem statement

For a stream of unit vectors in $`\mathbb R^d`$, let $`A`$ contain the last $`N`$ rows. Can a deterministic algorithm maintain a sketch $`B`$ with $`\|A^\top A-B^\top B\|_2\le\varepsilon\|A\|_F^2`$ at every step using $`O(d/\varepsilon)`$ words and $`O(d/\varepsilon)`$ amortized work per arrival, for $`1/d\le\varepsilon<1`$?

## Relevance

This would give predictable storage and cost for a rolling PCA computation.

## References and status check

Yin et al. (2026), Problem 2, Thm. 3.1 and §6. [*AeroSketch: Near-Optimal Time Matrix Sketch Framework for Persistent, Sliding Window, and Distributed Streams*](https://arxiv.org/abs/2601.02019).

AeroSketch gives a randomized update with an extra logarithmic factor for bounded row norms. This is the normalized sliding-window version of the authors’ deterministic target.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed deterministic algorithm extracts large rows by a Cholesky test, timestamps them and periodically compresses the residual by congruence elimination. Charging each compression to the discarded trace or to the number of arrivals gives $`O(d/\varepsilon)`$ words and amortized work per arrival. This counts a real number or timestamp as one word and assumes unit-cost exact arithmetic, comparisons and square roots.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
