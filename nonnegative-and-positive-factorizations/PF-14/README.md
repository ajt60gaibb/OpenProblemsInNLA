# PF-14 — Exact PSD rank of regular polygons

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** An optimal lift can break the rotational symmetry of the input. Exact rank would give a benchmark for the cost of symmetry in structured matrix factorizations.

## Problem statement

For every $`N\ge3`$, is the real PSD rank of a slack matrix of a regular $`N`$-gon exactly $`1+\lceil\log_2 N\rceil`$, allowing arbitrary PSD trace-product factors without equivariance?

## Relevance

This tests the benefit of dropping symmetry constraints. NR-01 instead minimizes the inner dimension of entrywise nonnegative linear factors.

## References and status check

Vandaele, Glineur and Gillis (2017), Conjecture 1. [*On Ranks of Regular Polygons*](https://doi.org/10.1137/16M1105608).

Bhardwaj, §8 P4, notes that bounded vertex-factor rank gives logarithmic order, leaving the exact unrestricted target. [arXiv 2610.04498](https://arxiv.org/abs/2610.04498)

Bhardwaj, Theorem 7.1 and Corollary 7.7, give rank four for the regular octagon, in agreement with the proposed formula.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Signed square roots of odd regular polygons

For odd $`N`$ the proposed obstruction concerns signed entrywise square roots of the slack matrix. The note claims nonvanishing of every minor of size $`d=\min(N,2^m+1)`$ for $`m\ge1`$, in particular full rank. In a size-$`(d-1)`$ PSD factorization, $`d`$ rank-one factors on each side would produce such a square root on the corresponding submatrix by taking inner products of their generating vectors. Hence the claim would exclude this rank pattern. Arbitrary higher-rank factors remain possible.

Here is the mechanism for the minor test. After positive scalings the entries are $`t_0=x+x^{-1}-\zeta-\zeta^{-1}`$ with $`\zeta=-e^{\pi i/N}`$ and $`x=x_i y_j`$ from two lists of all $`N`$th roots. Work in the algebraic closure of the 2-adics with $`\nu(2)=1`$. Odd-order roots remain distinct upon reduction, and fractional powers of those roots are taken modulo $`N`$. Set $`a_j=\zeta^{1/2^j}+\zeta^{-1/2^j}`$, $`t_j=x^{1/2^j}+x^{-1/2^j}-a_j`$. For either signed root $`r^2=t_0`$ the note uses

```math
S_l=t_1+\sum_{h=1}^l 2^{1-2^{-h}}a_{h+1}\prod_{j=2}^{h+1}t_j,
\qquad \nu(r-S_l)\ge 1-2^{-(l+1)}.
```

Indeed $`t_{j-1}=t_j^2+2a_jt_j`$. On squaring $`S_l`$, each new term cancels the preceding cross term modulo four, giving the stated precision via $`(r-S_l)(r+S_l)`$. Choose the least $`m`$ giving $`d`$ and put $`l=m-1`$. In $`z=x^{1/2^{l+1}}`$ earlier exponents double at each step. The new odd coefficients have valuation $`1-2^{-l}`$ because the reduced product is proportional to $`z^{-M}(z-\alpha)^M(z-\alpha^{-1})^M`$ with $`M=2^l-1`$ and $`\alpha`$ the reduction of $`\zeta^{1/2^{l+1}}`$. Its coefficients reduce to geometric sums of lengths at most $`2^l< N`$ and ratio $`\alpha^2`$. Any final collisions modulo $`N`$ have different parity and valuation. This gives $`d`$ consecutive frequencies with valuations below the error threshold. Evaluation on the selected rows and columns sandwiches the coefficients between two Vandermonde matrices invertible on reduction. After removing these factors and scaling by the inverse coefficients, the signed-root submatrix reduces to the identity.

**Source.** [magna2645](https://github.com/magna2645) submitted the [PF-14 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
