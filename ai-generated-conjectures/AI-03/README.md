# AI-03 — Can one ordering reveal every rank?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Suppose a simulation stores selected columns and later requests a tighter tolerance. Replacing a previous column can force the code to discard expensive work. A positive answer would let one retain every earlier selection while keeping both the independence of the chosen columns and the quality of the approximation under control. A negative answer would identify an inherent cost of requiring nested sets, even for an algorithm allowed to inspect the entire matrix.

## Proposed problem

**Conjecture.** There exists an absolute constant $`C`$ such that for every $`n\ge2`$ and every real orthogonal matrix $`Q`$ of order $`n`$, some permutation $`\pi`$ of its rows satisfies

```math
\Vert B_k^{-1}\Vert_2\le C\sqrt{1+k(n-k)},\qquad
B_k=Q[\pi(1{:}k),1{:}k],\qquad 1\le k< n.
```

A singular block has infinite cost. For one prescribed rank a maximum-volume submatrix gives $`C=1`$. The same order must work at every rank here. A simultaneous estimate with $`C=\sqrt{n-1}`$ follows from coupled determinantal sampling. An example forces any absolute constant to be at least $`\sqrt{2}`$.

## What an answer would change

Take $`Q`$ to be a full matrix of right singular vectors of a real square matrix $`A`$, ordered by decreasing singular value. Let $`S_k=\pi(1{:}k)`$ and let $`P_k`$ project orthogonally onto the span of $`A[:,S_k]`$. With $`c_k=C\sqrt{1+k(n-k)}`$, the same prefixes would satisfy

```math
\sigma_k(A[:,S_k])\ge \frac{\sigma_k(A)}{c_k},\qquad
\lVert(I-P_k)A\rVert_2\le c_k\sigma_{k+1}(A).
```

The first inequality follows by retaining the top $`k`$ singular directions. For the second, interpolate the top $`k`$ right singular vectors on $`S_k`$. The resulting oblique projector and its complement have norm $`\lVert B_k^{-1}\rVert_2`$. A fast way to find the ordering would be a further result.

## Why nesting is difficult

At a fixed rank, let $`T`$ express the unselected rows of $`Q[:,1{:}k]`$ in the chosen basis. Each entry of $`T`$ has absolute value at most one for a maximum-volume choice, by Cramer's rule. Orthogonality gives $`\lVert B_k^{-1}\rVert_2^2=1+\lVert T\rVert_2^2\le1+k(n-k)`$. The maximizing subsets at different ranks can be incompatible.

## A first test

Search over all orders by dynamic programming. For each subset $`S`$ of $`k`$ rows, let $`c(S)`$ be the inverse norm of $`Q[S,1{:}k]`$ divided by $`\sqrt{1+k(n-k)}`$. Set $`c([n])=0`$ and $`F(\varnothing)=0`$. The smallest possible worst cost along a chain ending at $`S`$ satisfies

```math
F(S)=\max\left\{c(S),\min_{i\in S}F(S\setminus\{i\})\right\}.
```

Across 32,776 Gaussian QR samples of orders 3 through 16, the largest optimized cost was 1.124. Can a structured family force a cost growing with the order?

**Supporting argument.** [Upper and lower bounds for nested selections](nesting.md).

## Related work

See [Shah and Urschel, Lemma 3.2](https://arxiv.org/abs/2608.19189) and the [fixed-rank submatrix problem](https://arxiv.org/abs/2612.26932).

<!-- navigation -->
[← AI-02](../AI-02/README.md) · [All AI-generated conjectures](../README.md) · [AI-04 →](../AI-04/README.md)
<!-- /navigation -->
