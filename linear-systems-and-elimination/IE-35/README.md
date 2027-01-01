# IE-35 — How much growth can the best row ordering avoid?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An ordering must keep the multipliers small while controlling every successive Schur complement. The optimum would give a benchmark for any strategy restricted to row interchanges.

## Problem statement

For each nonsingular real $`A`$ minimize $`\max(\|L\|_{\max},\|U\|_{\max}/\|A\|_{\max})`$ over permutations $`P`$ admitting $`PA=LU`$ with unit lower $`L`$. Determine the order in $`n`$ of the supremum of that minimum.

## Relevance

This is the stability available without any column reordering, even with advance knowledge of the entire matrix.

## References and status check

Shah & Urschel (2026), §3, Theorems 3.1 and 3.4. [arXiv 2608.19189](https://arxiv.org/abs/2608.19189).

**Editorial formulation.** This version asks for a matching lower and upper bound. Volume pivoting gives a quadratic upper bound. Hadamard matrices force at least linear growth along a subsequence. Computing an exact optimizer is separately hard.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Row ordering by nested volume sampling

With $`\|A\|_{\max}=1`$, the note proposes $`O(n^2/\sqrt{\log(2n)})`$ growth using the nested volume sampling of [Shah and Urschel, §3](https://arxiv.org/abs/2608.19189). Let $`Q_k`$ contain the first $`k`$ QR columns and sample nested row prefixes $`S`$ with probabilities $`\det(Q_k[S,:])^2`$. In the minor formula for each pivot row the squared denominator cancels the previous prefix probability. Counting the possible last rows gives

```math
\mathbb E\max_j|U_{kj}|^2
\le k\sum_{|J|=k}\max_j|\det([Q_{k-1},a_j][J,:])|^2,
```

where $`a_j`$ are columns of $`A`$. The analogous row-exchange count gives $`\mathbb E\|L\|_F^2\le\sum_k(1+k(n-k))`$.

For $`d=n-k+1`$ start with $`P_d=I-Q_{k-1}Q_{k-1}^T`$. At rank $`m`$ choose $`i`$ with probability $`(P_m)_{ii}/m`$, normalize $`P_me_i`$ to $`u_i`$, and set $`P_{m-1}=P_m-u_i u_i^T`$. The deleted set $`J^c`$ has probability $`\det P_d[J^c,J^c]/d`$, by multiplying successive Schur pivots and summing over deletion orders. This determinant is the squared cofactor norm for the last column on $`J`$, with normalized cofactor vector spanning the final range. Thus the displayed bound becomes $`kdn\rho`$, where $`\rho=\mathbb E\max_j\|P_1a_j/\sqrt n\|^2`$.

The proposed logarithmic improvement rests on $`\rho=O(1/\log n)`$ for $`d\ge n^{7/8}`$. The note tracks the conditional projector split according to which column maximizes the final projection and sums a moment inequality of order $`1+1/\log n`$ over ranks down to $`\lceil n^{3/4}\rceil`$. For smaller $`d`$, even $`\rho\le1`$ suffices after summation. A lower bound above $`n/2`$ at every order follows by padding the largest Sylvester Hadamard block of order $`m\le n`$ with an identity. In every admissible row order the final Hadamard pivot has modulus $`m`$ by the inverse entry formula. The exact order remains unresolved.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-35 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
