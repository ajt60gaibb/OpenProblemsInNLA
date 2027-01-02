# MD-09 — How many flips destroy full rank?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Lower bounds must rule out adversarial changes spread across many dependent rows. A sharp threshold would quantify the robustness of discrete random rank against sparse corruption.

## Problem statement

For an $`n\times n`$ matrix of independent uniform signs, is the fewest individual sign changes needed to make it singular $`(1/2+o(1))n`$ with probability tending to one?

## Relevance

This is a discrete distance to singularity under adversarial changes.

## References and status check

Vu (2020), Conjecture 11.5. [*Recent progress in combinatorial random matrix theory*](https://arxiv.org/abs/2005.02797).

**Editorial formulation.** Making two rows agree up to sign gives the upper bound. The result for sufficiently rectangular random matrices in [arXiv 1910.03619](https://arxiv.org/abs/1910.03619) does not cover the square case.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## How the support of a new null vector affects resilience

Let $`R`$ be the minimum number of flips. The note proposes the following bounds with high probability, using natural logarithms.

```math
\frac{n\log 2}{\log n+\log\log n+2}\le R\le n/2 .
```

For the lower bound there is enough slack to use the ordinary $`O(n^22^{-n})`$ singularity estimate of [Hu, Song and Wu, Theorem 1.1](https://arxiv.org/abs/2609.39463v2). Each fixed set of flips preserves the law. If $`t`$ is the floor of the left endpoint, the number of sets of at most $`t`$ flips is bounded by $`(en^2/t)^t`$. Its logarithm is at most $`n\log2-\Omega(n/\log n)`$ since $`\log(en^2/t)=\log n+\log\log n+1-\log\log2+o(1)`$ and $`1-\log\log2<2`$. A union bound suffices.

A stronger restriction holds for a new left or right null vector supported on $`k\le n/4`$ indices. Fewer than $`n/2-n/\log n`$ flips would leave at least $`n/2+n/\log n`$ original rows or columns orthogonal to it. Sperner’s theorem bounds the hitting probability of a fixed such hyperplane by $`\min(1/2,C/\sqrt k)`$. For bounded $`k`$ the finitely many patterns per support permit a Hoeffding bound. For $`k_0< k\le n/4`$, choose $`\lceil n/2\rceil`$ orthogonal rows and $`k-1`$ among them spanning their restrictions, padding if necessary. Select a full-support normal from the spanning rows if possible. The remaining rows must annihilate it, costing at most $`(C/\sqrt{k_0})^{n/4}`$ for each of at most $`8^n`$ choices per side.

For $`n/4\le k\le n-\lceil(\log_2 n)/2\rceil`$, suppose every signed sum of the nonzero coefficients has multiplicity at most $`n^A`$ for fixed $`A`$. The same spanning argument after any fixed flips bounds the event by $`2\binom nk\binom n{k-1}(n^A2^{-k})^{n-k+1}`$. Its log is at most $`-(n/2)\log n+O_A(n)`$ by concavity of $`(n-k+1)(k\log2-A\log n)`$. This permits a union bound through $`n/2-C_A n/\log n`$ flips for sufficiently large $`C_A`$. More structured or nearly full supports remain outside these sharper estimates.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-09 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
