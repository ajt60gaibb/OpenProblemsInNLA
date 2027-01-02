# MI-44 — Smallest truncated Schatten norm under connectivity

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Connectivity limits how much spectral mass can be moved out of the leading terms. A classification must handle changes in both truncation and exponent across the family of graph adjacency matrices.

## Problem statement

For $`p\ge1`$ and $`2\le k< n`$, determine the minimum of $`(\sum_{i=1}^k s_i(A)^p)^{1/p}`$ and the minimizing matrices among connected simple graph adjacency matrices of order $`n`$, with $`s_i`$ decreasing.

## Relevance

Connectivity excludes the zero matrix and forces a nontrivial lower bound on leading singular mass.

## References and status check

Lin (2026), Problem 7.5. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

The star minimizes some full-spectrum norms. At fixed $`k`$ a path has bounded objective while the star’s grows as $`\sqrt n`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The path uniquely minimizes a short truncation

For [Lin's Problem 7.5](https://arxiv.org/abs/2611.26648), the note proposes that for $`n\ge10^9 k^{\max(1,2/p)}`$ the unique minimizer up to relabeling is the path, with minimum to power $`p`$ equal to

```math
\sum_{i=1}^k\left(2\cos\frac{\pi\lceil i/2\rceil}{n+1}\right)^p .
```

The scale has a simple obstruction when $`1\le p<2`$. If $`n\sim a k^{2/p}`$ the path norm is asymptotic to $`2k^{1/p}`$, whereas the star has norm $`2^{1/p}\sqrt{n-1}`$. Thus the star wins for $`0< a<2^{2-2/p}`$.

The proposed upper range uses a local spectral test. Mark connected subgraphs on at most ten vertices with spectral radius at least $`2+1/420`$. For example, on the three-arm tree of lengths $`1,2,6`$ start at one at the center and decrease by $`1/(s+1)`$ on each edge of an arm of length $`s`$. Then $`x^\top(A-2I)x=1/42`$ and $`\|x\|^2\le10`$. A degree-five star and a degree-four star extended by one edge also qualify. Without marks, in any component of order above 100 a degree-three vertex must have two leaf neighbors. Otherwise a shortest path of length six from that vertex gives the three-arm tree or a short cycle with a pendant edge. This leaves paths, cycles and paths with a pair of leaves attached at one or both ends.

To treat the other graphs, the note packs disjoint marks. Their Perron vectors give a gain in a prefix sum via Ky Fan's principle. After deleting the marks, explicit spectra for the remaining components bound the loss in the later singular values by compression. The quantitative balance between the gain and loss is needed for the proposed constant. For $`p>2`$ the argument uses the bound at exponent two for every prefix and convexity. A classification for all truncation lengths remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-44 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
