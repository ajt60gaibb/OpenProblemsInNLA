# TR-50 — Roundoff in decomposition by commuting extensions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Numerical stability  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Auxiliary eigenproblems may be much worse conditioned than the original decomposition. A precision bound in terms of the latter would make the stability guarantee useful to tensor software.

## Problem statement

Let $`T`$ be a generic real $`n\times n\times4`$ tensor of Frobenius norm one and rank $`n< r\le\lfloor4n/3\rfloor`$. Can Koiran’s commuting-extension algorithm recover its rank-one summands to maximum Frobenius error $`\epsilon`$ after matching, with success probability at least $`0.99`$, using polynomial work and $`\mathop{\mathrm{polylog}}\nolimits(n\kappa/\epsilon)`$ bits of precision? Here $`\kappa`$ is one plus the norm of the pseudoinverse of the differential of addition on the product of rank-one manifolds.

## Relevance

This tests whether the intrinsic conditioning controls accuracy lost in constructing and diagonalizing auxiliary matrices.

## References and status check

Koiran (2025 revision), §1.4 p. 8 and §5, intrinsic-condition target. [*An efficient uniqueness theorem for overcomplete tensor decomposition*](https://arxiv.org/abs/2404.07801).

**Editorial formulation.** The rational bit model and counting eigenvalue calls as primitives do not control real forward error. The complete symmetric case has a different condition measure and algorithm. [arXiv 2211.07407](https://arxiv.org/abs/2211.07407)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A finite-input obstruction for commuting extensions

The note proposes the following obstruction. In a model where the input entries themselves must be read at the allowed binary precision, the local condition number of tensor addition cannot give a uniform precision bound. The following construction has format $`6\times6\times4`$ and uses two lists of eight terms, which are then perturbed to generic rank-eight inputs. It does not concern exact access to arbitrary real inputs.

Put $`v_s(t;l)=(s^{-1}+st^4,t,t^2,t^3,0,\ldots,0)^\top\in\mathbb R^l`$, $`A(t)=v_2(t;6)\otimes v_{1/2}(t;6)\otimes v_1(t;4)`$. For $`I=\{2,3,4,5,6,7\}`$, $`I'=\{1/t:t\in I\}`$ set $`Q(z)=\prod_{t\in I\cup I'}(z-t)`$ and $`w_t=1/(tQ'(t))`$. Then

```math
\sum_{t\in I}w_t A(t)=\sum_{t\in I'}(-w_t) A(t).
```

Indeed $`\sum w_t t^j`$ over all twelve nodes is zero for $`1\le j\le11`$, one for $`j=12`$ by Lagrange interpolation, and $`-1`$ for $`j=0`$ by partial fractions at zero. Each entry polynomial has equal constant and leading degree-twelve coefficients. The orthogonal involution $`S`$ swapping the first two modes and interchanging coordinates two and four in every mode sends each left term to its right partner, since $`w_{1/t}=-t^{12}w_t`$. Add to both lists the two invariant terms $`e_{j+1}\otimes e_{j+1}\otimes(1,j,j^2,j)^\top`$, $`j=4,5`$. The lists differ even up to permutation, since coordinate ratios recover $`t`$.

**Finite rank check.** At each list the addition differential is injective. Here is a reproducible modular test. For each left triple $`a,b,c`$ omit nonzero scalar weights and stack as rows all flattened vectors

```math
e_i\otimes b\otimes c,\quad a\otimes e_j\otimes c,\quad
 a\otimes b\otimes e_k\qquad(i,j\le6,\ k\le4).
```

The [exact check](check_rank.py) also verifies both lists and their common sum. The resulting $`128\times144`$ matrix reduces to rank $`112`$ modulo $`10009`$. To replicate, replace $`1/2`$ by $`5005`$, scan columns in lexicographic tensor-index order, and for each nonzero remaining column pivot on the first available nonzero entry, normalize and eliminate below it. The rank equals the upper bound $`8(6+6+4-2)`$, so the rational rank is the same. Orthogonality transfers this to the other list.

Approach the first list by generic real lists $`D`$ and the second by $`SD`$, normalizing both sums to norm one. [Koiran, Theorems 1 and 37](https://arxiv.org/abs/2404.07801), give uniqueness for the generic sums in this range. The addition differentials have identical singular values by orthogonality and remain uniformly injective by continuity. Yet the inputs coalesce while the minimum over permutations of the largest termwise distance tends to some $`\eta>0`$.

Apply a common generic orthogonal mode change to avoid all dyadic rounding boundaries at the limiting sum. This is possible because each coordinate is a nonconstant analytic function of the rotations. For fixed error below $`\eta/4`$, any locally bounded precision rule based only on size, error and local condition number has a finite common bit ceiling. Sufficiently close inputs round identically at every precision up to it. Coupling the random bits then gives identical outputs, so at least one success probability is at most $`1/2`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-50 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
