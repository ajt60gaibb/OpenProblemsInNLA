# MI-34 — Stone’s principal-minor conjecture

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Complementarity  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Complementarity solvability imposes global constraints whose consequences must survive principal pivoting on singular submatrices. A proof would unify two structural tests used in complementarity theory.

## Problem statement

Let every valid principal pivot transform $`B`$ of a real square $`A`$ satisfy that each nonzero $`z\ge0`$ has some $`z_i>0`$ with $`(Bz)_i\ge0`$. Suppose for every $`q`$, feasibility of $`z\ge0,\ Az+q\ge0`$ implies feasibility with $`z^T(Az+q)=0`$. Must all principal minors of $`A`$ be nonnegative? A principal pivot transform on an index set $`I`$ exchanges the input and output coordinates indexed by $`I`$ in $`y=Ax`$ and rewrites the result as a linear map. It is valid when $`A[I,I]`$ is nonsingular, with the empty exchange allowed.

## Relevance

The conclusion would connect stability under complementary pivots to an algebraic test on submatrices.

## References and status check

Cao (2026), §1, Stone’s conjecture. [arXiv 2611.38511](https://arxiv.org/abs/2611.38511).

Cao reports the result through order six and structural restrictions on a minimal counterexample. A separate result treats positive determinant. [arXiv 2608.22829](https://arxiv.org/abs/2608.22829)

The literature check through 30 December 2026 found no complete resolution of the stated target.
