# RA-16 — Super-exponential decay of the zero-permanent probability

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme
**Importance:** interesting to the community
**Rating rationale:** Extreme difficulty reflects the unresolved passage from a fixed exponential rate to arbitrarily large rates, despite the recent exponential breakthrough. The question concerns a central cancellation phenomenon in combinatorial random-matrix theory, supporting community importance.
**Status:** Partially resolved
**Last checked:** 2026-11-29

## Problem statement

For each integer $`n\ge1`$, let $`A_n=(a_{ij})\in\mathbb R^{n\times n}`$ have independent entries with
$`\Pr(a_{ij}=1)=\Pr(a_{ij}=-1)=1/2`$. Define

```math
\mathop{\mathrm{per}}\nolimits A_n=\sum_{\sigma\in S_n}\prod_{i=1}^n a_{i,\sigma(i)}.
```

Is it true that, for every real $`c>0`$, there exists $`N_c`$ such that

```math
\Pr(\mathop{\mathrm{per}}\nolimits A_n=0)\le e^{-cn}\qquad\text{for every }n\ge N_c?
```

Equivalently, $`\lim_{n\to\infty}\Pr(\mathop{\mathrm{per}}\nolimits A_n=0)^{1/n}=0`$.
This explicitly quantifies the source's phrase “super exponentially small.”

## Relevance and ratings

The question concerns cancellation in a multilinear function of a random matrix. It complements random-matrix invertibility theory and bounds for randomized permanent calculations, with connections to combinatorial probability. The large gap beyond the current exponential estimate justifies extreme difficulty.

## References

- V. H. Vu, *Recent progress in combinatorial random matrix theory*, Probability Surveys 18 (2021), 179–200, Conjecture 6.12 ([primary paper](https://arxiv.org/pdf/2005.02797); [journal](https://doi.org/10.1214/20-PS346)).
- Z. Hunter, M. Kwan and L. Sauermann, *Exponential anticoncentration of the permanent* (2025), Theorem 1.1 and §1.4 ([primary manuscript](https://arxiv.org/abs/2509.22577); [author PDF](https://mkwn.github.io/EAP.pdf)).

## Status check

Hunter–Kwan–Sauermann prove the displayed bound for one absolute positive constant, and explicitly identify Vu's stronger assertion as a future direction. Their result resolves exponential growth of the permanent range, which is not counted separately. Searches for Vu's conjecture, super-exponential permanent anticoncentration, and 2025–2026 found no complete resolution. The July 2026 [Ginibre-ensemble paper](https://arxiv.org/abs/2607.20329) treats Gaussian entries and does not establish the discrete Bernoulli assertion.

## Signed permutation symmetries — 2026-11-27

A [counting argument](signed-symmetry.md) establishes that the event of a
permanent-negating signed row and column symmetry has probability zero at
odd orders. At even orders its probability is between $`2^{-n^2/2}`$ and
$`2^{2n}(n!)^2 2^{-n^2/2}`$. The bound concerns the part of the zero event
certified by such a symmetry. The conjecture still asks for a bound on all
zero permanents.

There is also a classical infinite subsequence with zero probability of
vanishing, namely $`n=2^k-1`$. See [Wanless, §4](https://users.monash.edu.au/~iwanless/papers/wangconjLAMA.pdf)
for the result and the attribution to Kräuter–Seifter and Simion–Schmidt.

## Partial progress on zero-forcing entry assignments — 2026-11-29

Let $`m`$ be the largest integer of the form $`2^k-1`$ at most
$`n`$. After fixing any set of entries, suppose the positions left
free contain $`n-m`$ positions in distinct rows and columns.
Conditional on the fixed entries, the permanent is nonzero with
probability at least $`2^{-(n-m)}`$. In particular, any coordinate
subcube contained in the zero event must fix at least $`n(m+1)`$
entries. This bound is sharp for every $`n=2^k+t`$ with
$`0\le t< k`$. In these orders the largest such subcube has dimension
$`nt`$. At orders $`n=2^k`$, every single-entry flip of a zero
permanent produces a nonzero permanent.
[Conditional bound and sharp constructions](zero-subcubes.md).

This determines the size of the largest set of zero permanents
certified by fixing individual entries in the stated orders. The
super-exponential upper bound on the probability of the full zero
event remains open. A November literature check found the fixed-rate
bound of Hunter, Kwan and Sauermann and their later estimates for
reductions modulo fixed odd primes. The latter take the matrix order
to infinity with the prime fixed.
[Exponential anticoncentration, Theorem 1.1 and §1.4](https://arxiv.org/html/2509.22577#S1.SS4) ·
[Finite-field estimates, Theorem 1.4](https://arxiv.org/html/2603.15856#Thmtheorem4).

## Audit — 2026-09-10

Independently rechecked [Vu, Conjecture 6.12](https://arxiv.org/pdf/2005.02797) and [Hunter–Kwan–Sauermann, Theorem 1.1 and §1.4](https://arxiv.org/html/2509.22577). The September 2025 manuscript explicitly leaves super-exponential decay open. That theorem establishes a fixed positive exponential rate. Targeted later searches also checked the authors' [March 2026 finite-field paper, Theorems 1.3–1.4](https://arxiv.org/html/2603.15856) and the [July 2026 Gaussian paper](https://arxiv.org/abs/2607.20329): their different field or entry distribution does not prove this real Rademacher assertion. No complete resolution was located in this bounded search.
