# IE-36 — The limiting pivot permutation for Gaussian symmetric matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized elimination  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Each pivot exposes correlated entries of a symmetric trailing matrix. A limit theorem would show how far permutation models for independent data carry over to symmetric elimination.

## Problem statement

For $`A_n`$ from the Gaussian orthogonal ensemble, let $`\pi_n`$ be the permutation factor in exact GEPP. Does $`n^{-1}\sum_{j=1}^n\delta_{(j/n,\pi_n(j)/n)}`$ converge weakly in probability to uniform area measure on the unit square?

## Relevance

This tests whether the first-pivot bias of a symmetric random matrix persists at macroscopic scale.

**Possible first step.** Track the number of pivot locations in a fixed rectangle of the rescaled permutation plot. Start with its expectation before tackling concentration.

## References and status check

Gunawan, Peca-Medlin & Zhong (2026), Conj. 1 and Prop. 2. [*Random permutations using GEPP*](https://arxiv.org/abs/2610.10481).

The authors quantify a strong finite-size first-pivot bias and provide numerical evidence for the limiting law. This focuses the broader Wigner and independent-entry conjecture on its canonical real symmetric model.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The initial pivot labels of a GOE matrix

The note proposes a coupling for the original row labels of the first $`k=o(\sqrt n)`$ GEPP pivots. Run GEPP on just the bottom $`N=n-k`$ rows of the first $`k`$ columns. These rows are independent standard Gaussians. Given this run, let $`B`$ be the set of extra rows that would change at least one winning pivot and let $`\delta=\Pr(Z\in B)`$ for a fresh standard Gaussian row. Exchangeability of $`N+1`$ rows gives $`\mathbb E\delta=k/(N+1)`$.

The leading block is independent of this run. Its $`i`$th row has density ratio $`L_i(Z)=2^{-1/2}\exp(Z_i^2/4)`$ against the reference Gaussian law. A union bound controls intrusion by $`\mathbb E_Z[\mathbf1_B\sum_i L_i]`$, even though the actual block rows are dependent. Under the reference law the ratios are independent. Truncate at $`T=\sqrt n/(\log n)^{1/4}`$. The tail $`O(u^{-2}/\sqrt{\log u})`$ gives total truncation error $`o(1)`$, and Hölder’s inequality with the fourth moment of the centered truncated sum gives an upper bound

```math
k\delta+C\delta^{3/4}(kT^2/\sqrt{\log n}+k^2\log n)^{1/4}+o(1).
```

Averaging gives $`o(1)`$. The bottom-row pivot labels are uniform without replacement, and a uniform permutation of all rows touches the leading block in its first $`k`$ positions with probability at most $`k^2/n`$. This gives a candidate total variation estimate for a vanishing initial fraction of the permutation. The macroscopic rectangle counts in the question remain uncontrolled.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-36 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
