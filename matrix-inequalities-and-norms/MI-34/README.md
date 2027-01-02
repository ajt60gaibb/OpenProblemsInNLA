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

## Stone’s conjecture and an obstruction to complementarity

Seyed Mohsen Miri and Sohrab Effati claim the full implication in [Theorem 4.5 of their 30 December 2026 preprint](https://arxiv.org/pdf/2612.48030v1). Their classes $`E_0^f`$, $`Q_0`$ and $`P_0`$ are respectively the pivot hypothesis, the feasibility-to-complementarity implication and the desired principal-minor condition. The full proof awaits review here.

A useful obstruction from their Lemma 3.1 can be seen directly. Suppose a pivot transform $`B`$ has nonnegative first column, a strictly upper triangular leading block of order $`k`$ with negative superdiagonal, nonpositive first $`k-1`$ rows and $`B_{k\ell}>0`$ for some $`\ell>k`$. Take $`\eta>\max_i|B_{i\ell}|`$ and set

```math
q_i=\begin{cases}
\eta&i< k,\\
-B_{k\ell}&i=k,\\
\eta+R&i>k,
\end{cases}\qquad
R>\max_{i>k}\sum_{j=1}^{k-1}\frac{\eta|B_{i,j+1}|}{-B_{j,j+1}}.
```

Then $`e_\ell`$ is feasible. Feasibility forces $`z_{j+1}\le\eta/(-B_{j,j+1})`$ for every $`j< k`$. Hence the trailing right-hand side stays strictly positive after the first $`k`$ variables are included. Semimonotonicity of the trailing principal block, inherited by zero extension, forces the trailing variables of any complementary solution to vanish. This leaves negative slack in row $`k`$. Exchanging input and output coordinates under the pivot preserves complementarity and gives an invertible change of right-hand side, so this configuration precludes the second hypothesis.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-34 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
