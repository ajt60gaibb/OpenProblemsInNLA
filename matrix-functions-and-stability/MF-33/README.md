# MF-33 — Stability under strict almost-principal sign constraints

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix stability  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Making a vanishing minor product strictly positive can change the signs of many others. The outcome would distinguish robust instability from degeneracy in almost-principal minor tests.

## Problem statement

Suppose a real matrix has all principal minors positive and $`\det A[I,J]\det A[J,I]>0`$ for every pair of equal-size index sets differing by one exchange. Must its eigenvalues have positive real part?

## Relevance

It tests whether instability in weakly sign-symmetric matrices depends on vanishing minors.

## References and status check

Holtz and Schneider (2002), §3, Problem 1a, first question. [*Open problems on GKK tau-matrices*](https://arxiv.org/abs/math/0109030).

**Editorial formulation.** Holtz’s unstable examples satisfy only weak inequalities. A perturbation must preserve all the sign conditions simultaneously. This is the strict version, independent of the non-strict threshold question.

## Solution claim — 2026-12-31

In [Issue #520](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/520),
GitHub contributor `magna2645` gives the following counterexample and an exact
check in SymPy. The submission discloses AI assistance.

```math
A=\begin{pmatrix}
52965&2579&2579&2579&2579\\
1109&55&54&54&54\\
1109&18&55&54&54\\
1109&6&18&55&54\\
1109&2&6&18&55
\end{pmatrix}.
```

The minimum principal minors of orders 1 through 5 are
$`(55,2053,52911,51098,1)`$, respectively. The minimum products
$`\det A[I,J]\det A[J,I]`$ over one-exchange pairs of orders 1 through 4
are $`(108,108,108,2610952693)`$. This checks all 31 nonempty principal
minors and all 80 unordered pairs.

Put $`p(s)=\det(sI+A)`$ and $`z=i\sqrt{13}`$. Direct calculation gives

```math
p(z)=246884+123172z,\qquad p'(z)=-5760836-1420792z.
```

Let $`\lambda_1,\ldots,\lambda_5`$ be the eigenvalues of $`A`$, counted with multiplicity.
Since $`z`$ is purely imaginary and $`p(z)\ne 0`$, the logarithmic derivative gives

```math
\sum_{j=1}^5\frac{\mathrm{Re}\,\lambda_j}{|z+\lambda_j|^2}
=\mathrm{Re}\left(\frac{p'(z)}{p(z)}\right) < 0.
```

Hence at least one eigenvalue of $`A`$ has negative real part.
