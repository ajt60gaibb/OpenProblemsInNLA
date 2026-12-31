# AI-09 — Can two randomized FFTs replace a dense rotation before LU?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A dense random rotation can protect a linear solve against a bad initial row order. Applying it to a dense matrix costs as much in order as the factorization. Two passes of a fast Fourier transform would reduce this preprocessing to $`O(n^2\log n)`$ while preserving every singular value. A single pass leaves an instructive failure.

## Proposed problem

Let $`F`$ be the unitary discrete Fourier matrix of order $`n`$. Let $`D_1,D_2`$ be diagonal with all phases independent and uniform on the unit circle. For any fixed unitary $`Q`$, form $`M=FD_1FD_2Q`$ and $`B_k=M[1{:}k,1{:}k]`$. The conjecture is that for every $`\varepsilon>0`$, uniformly over the input,

```math
\lim_{n\to\infty}\sup_{Q^*Q=I}\Pr\!\left\{\max_{1\le k< n}\|B_k^{-1}\|_2> n^{3/2+\varepsilon}\right\}=0.
```

Count singular blocks as infinite.

## What an answer would change

For $`A=QR`$ nonsingular this controls every leading inverse after mixing by the same factor times $`\|A^{-1}\|_2`$. Indeed each mixed leading block factors as $`B_kR[1{:}k,1{:}k]`$. It would bound Schur complements for a fixed elimination schedule. A separate rounding analysis would be needed for a solver.

## Evidence and obstacles

For $`Q=I`$, one pass $`FD_2`$ merely changes phases of columns in the Fourier corners. The polynomial $`(1-z)^{k-1}`$ on the first $`k=\lfloor n/6\rfloor`$ roots has modulus at most one but exponentially large coefficient norm. With two passes, the median maximum inverse norm at $`n=128`$ ranged from $`0.27n^{3/2}`$ to $`0.53n^{3/2}`$ over five inputs with 80 trials each. The challenge is uniformity over all input subspaces.

## A first test

Try $`Q=I`$ and $`k=\lfloor n/2\rfloor`$. Even here the entries of the mixed corner are highly dependent. A bound for this corner would separate the effect of the second transform from that of the input.

## Related work

[Pan, Qian and Yan](https://doi.org/10.1016/j.laa.2015.04.021) exhibit structured failures for random circulant preprocessing. The question quantifies the protection from a second set of independent phases.

<!-- navigation -->
[← AI-08](../AI-08/README.md) · [All AI-generated conjectures](../README.md) · [AI-10 →](../AI-10/README.md)
<!-- /navigation -->
