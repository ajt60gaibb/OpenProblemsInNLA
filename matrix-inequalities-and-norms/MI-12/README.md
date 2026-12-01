# MI-12 — Marcus's inequality for the permanent of block permanents

**Difficulty:** extreme  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-11-29

**Rating rationale:** The all-block-count inequality is a longstanding permanent conjecture; its immediate payoff is the specialized theory of PSD block permanents.

For a square matrix $`C`$ of order $`r`$, write

```math
\mathop{\mathrm{per}}\nolimits C=\sum_{\sigma\in S_r}\prod_{i=1}^r c_{i,\sigma(i)}.
```

Let $`m,k\ge2`$ be arbitrary integers and let $`A\in\mathbb C^{mk\times mk}`$ be Hermitian positive semidefinite. Partition $`A`$ into an $`m\times m`$ array of $`k\times k`$ blocks $`A_{ij}`$, and form

```math
G=(g_{ij})_{i,j=1}^m,\qquad g_{ij}=\mathop{\mathrm{per}}\nolimits(A_{ij}).
```

Must

```math
\mathop{\mathrm{per}}\nolimits A\ge\mathop{\mathrm{per}}\nolimits G
```

always hold?

## Relevance
 This asks how a costly matrix polynomial behaves under block aggregation by the same polynomial. It is a precise constraint on hierarchical permanent computation for PSD matrices; positivity is assumed for the whole matrix, not separately for off-diagonal blocks.

## References

- I. M. Wanless, *Lieb's permanental dominance conjecture* (2022), Conjecture 3 and the following paragraph ([primary manuscript](https://arxiv.org/pdf/2202.01867)).
- F. Zhang, *An update on a few permanent conjectures*, Special Matrices 4 (2016), 305–316, discussion of Marcus's permanent-of-permanents conjecture ([primary manuscript](https://arxiv.org/pdf/1608.02844); [journal](https://doi.org/10.1515/spma-2016-0030)).
- E. H. Lieb, *Proofs of some Conjectures on Permanents*, Journal of Mathematics and Mechanics 16 (1966), 127–134, the two-block inequality ([publisher's first page](https://iumj.s3-us-west-2.amazonaws.com/abstracts/16008_abs.pdf)).

## Status check — 2026-09-10
 Wanless records this inequality as open and identifies Lieb's proof for $`m=2`$. Searches for “Marcus conjecture”, “permanent of permanents”, “block permanents”, “proof”, and 2025–2026 found no general resolution. This entry is specifically the inequality component: some historical formulations additionally conjecture an equality characterization. The trivial block sizes $`m=1`$ and $`k=1`$ are omitted, and no unqualified equality characterization is imported. Lieb's general permanental dominance conjecture would imply this assertion, but this is a separately stated historical conjecture.

**Audit update (2026-09-10):** Rechecked Wanless Conjecture 3 and its following paragraph. The $`m=2`$ theorem and a real-matrix regime are partial cases; later searches for the permanent-of-permanents inequality found no unrestricted resolution. This is a bounded literature check, not a proof that no solution exists.

## Three and four blocks, and a large-block regime — 2026-11-29

Daniel Tubbenhauer proves the inequality for every block size when
$`m\le4`$, for $`m=5`$ when $`k\ge3`$, and for arbitrary $`m\ge2`$
whenever

```math
2^k-1\ \ge\ \frac{m(m-1)(2m-1)}{6\lfloor m/2\rfloor}.
```

In particular, $`k\ge2\log_2m`$ suffices. Theorem 1A.1 has the same
complex Hermitian positive-semidefinite hypothesis and the same
block permanent as the statement above. Section 1C places the result
after Lieb's two-block theorem, Lavi's announced case $`(m,k)=(3,2)`$,
and Pate's large-block result over the reals. Section 1D and the proof
at the end of §8 identify the arguments for the separate parameter
ranges. [Tubbenhauer, *Positivity in symmetric webs and block permanents*, Theorem 1A.1](https://arxiv.org/html/2611.22058v1#S1.SS1).

The author reports a Lean development whose inputs include results
from the literature as axioms (Remark 1A.3). The five-block case
$`k=2`$ and the smaller block sizes outside the stated condition for
$`m\ge6`$ remain open. Section 9 exhibits an obstruction to positivity
of an intermediate term in the proof strategy.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
