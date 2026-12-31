# KE-01 — Exploit spectral outliers without losing input sparsity

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Topic:** sparse linear systems; randomized preconditioning  
**Last checked:** 2026-12-30  
**Status:** Solution claimed  

**Rating rationale:** Challenging reflects combining spectral deflation with an input-sparsity cost guarantee; community impact spans sparse solvers, preconditioning, and regression.

## Solution claim — 2026-12-30

Ashhad Khan's *Sparse outlier deflation in exact arithmetic* claims the
full KE-01 result. Theorem 2.1 gives the multiplication-based bound.
Corollary 2.2 and §2.3 give the stronger quadratic outlier bound

```math
O\!\left((N\kappa+k^2)[1+\log(n\kappa_2(A)/\varepsilon)]^{26}\right)
```

for the same sparse coordinate input, singular-tail promise, and
relative residual at success probability at least $`0.99`$. The bound
is worst-case over the random draws. Since $`k^2\le k^{\omega_0}`$ for
integer $`k\ge0`$ and $`\omega_0>2`$, this implies the requested bound.
[Preprint, Theorem 2.1 and Corollary 2.2](https://github.com/akhan343/Mathematics/blob/75e5144faa51d831de0af12488e66c537d0123b1/sparse-outlier-deflation/deflation.pdf) ·
[Submission #515](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/515).

The algorithm uses unit-cost exact real registers of unrestricted size,
consistent with the workshop's direct-access Real-RAM model. It packs
many coordinates into one register and recovers bounded signed digits
with field operations and comparisons. Exact residual and nonzero
Rayleigh-quotient tests govern termination and the scale search.
[Workshop Problem 2.5 and its arithmetic model](https://arxiv.org/html/2602.05394v3#S2.SS4).

The submitted Lean declarations `KE01.quadratic_solver` and
`KE01.KE_01` establish the claimed success probability and bound the assigned
kernel charges on every path in a fair-coin tree. The submission includes
a build and kernel replay record under Lean 4.37.0-rc1. The proof and
the correspondence between those charges and primitive operation counts
await independent review.
[Pinned Lean declarations](https://github.com/akhan343/Mathematics/blob/75e5144faa51d831de0af12488e66c537d0123b1/sparse-outlier-deflation/lean/KE01/Main.lean) ·
[Target comparison and verification record](https://github.com/akhan343/Mathematics/blob/75e5144faa51d831de0af12488e66c537d0123b1/sparse-outlier-deflation/REPORT.md).

## Partial results — Sidney Holden, 12 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) gives a deterministic $`O(N\min\{n,k+1+\kappa\log(2/\varepsilon)\})`$ solver in [Theorem 2.1](../../references/holden-ke01-2026-09-12/report.pdf). Corollary 2.2 achieves this entry's target when $`k=0`$, $`k\le\kappa`$, $`N\le k^{\omega_0-1}`$, or $`n\le2k`$.

Theorem 4.1 establishes the additive sparsity/outlier bound for explicitly sparse SPD matrices with an **exactly equal eigenvalue tail**. Corollary 5.1 covers an exactly flat singular tail with cost depending on the sum of squared row supports; that quantity can be quadratic in input sparsity. The counterexamples in Section 3 invalidate particular shortcuts, not all possible algorithms.

The September review left the general bounded-tail sparse-input target open. The restricted results passed a separate [independent informal Codex AI-agent audit](../../references/holden-ke01-2026-09-12/independent-review.md). This is not external human peer review or formal verification; no Lean verification was performed. [Source, attribution, verified affiliation and reproducibility record](../../references/holden-ke01-2026-09-12/README.md).

## Context and notation

All norms are Euclidean vector norms or their induced matrix norms.

## Problem statement

Let $`A\in\mathbb R^{n\times n}`$ be nonsingular, with singular values
$`\sigma_1\geq\cdots\geq\sigma_n>0`$, and write $`N=\mathop{\mathrm{nnz}}\nolimits(A)`$
and $`\kappa_2(A)=\sigma_1/\sigma_n`$.
The input consists of its nonzero entries and their indices, $`b\ne0`$,
$`\varepsilon\in(0,1/2)`$, $`k\in\{0,\ldots,n-1\}`$, and $`\kappa\geq1`$, with the promise
$`\sigma_{k+1}/\sigma_n\leq\kappa`$. Fix any exponent $`\omega_0>2`$ for which
square matrix multiplication has an $`O(m^{\omega_0})`$ arithmetic algorithm.

Does a randomized algorithm exist that, for every such input, produces
$`\widehat x`$ satisfying

```math
\|A\widehat x-b\|_2\leq\varepsilon\|b\|_2
```

with probability at least $`0.99`$, using at most

```math
C\bigl(k^{\omega_0}+N\kappa\bigr)
\bigl[1+\log(n\kappa_2(A)/\varepsilon)\bigr]^q
```

exact arithmetic operations? Here $`C,q`$ may depend on the chosen multiplication
algorithm, but not on the input. Direct entry access is allowed. The display
makes the workshop's suppressed logarithms and accuracy convention explicit;
$`\omega_0`$ avoids assuming that the infimum defining the multiplication
exponent is attained.

## References

Amsel et al., [*Linear Systems and Eigenvalue Problems*](https://arxiv.org/html/2602.05394v3#S2.SS4),
Definition 2.4 and Problem 2.5. Dereziński and Sidford,
[*Approaching Optimality for Solving Dense Linear Systems with Low-Rank Structure*](https://doi.org/10.1137/1.9781611978971.37),
SODA 2026, pp. 925–938; [full manuscript](https://arxiv.org/html/2507.11724),
Theorems 3 and 29, gives the dense-input predecessor.

## Earlier status check — 2026-09-08

Searches for `sparse outlying singular values solver 2026`
and `spectral outliers linear systems 2026` found the newer Liu, Nguyen, Peng,
and Yang [*Faster Solvers for Sparse Systems with Large Spectral Outliers*](https://yangpliu.github.io/pdf/faster-solvers-sparse-spectral-outliers.pdf).
Its Theorem 1.1 assumes an explicitly given factor $`B`$ in $`B^TBx=b`$, bounded
spectral tail, polynomial conditioning, and short rational input. For an
$`m\times d`$ factor with at most $`s`$ nonzeros per row, its bit bound includes
$`m^{o(1)}\widetilde O(ms+\sqrt{d/k}\,k^2+k^{\omega+\eta})`$. These input
restrictions and extra terms do not establish the requested general bound.
The workshop's August update records this as partial progress on Problem 2.9.

## Audit update — 2026-09-10

Rechecked [workshop Problem 2.5](https://arxiv.org/html/2602.05394v3) and [Liu–Nguyen–Peng–Yang](https://yangpliu.github.io/pdf/faster-solvers-sparse-spectral-outliers.pdf), Theorem 1.1. The latter is a meaningful newer sparse-factor result but retains different input assumptions and overhead, as detailed above. Spectral-outlier solver searches found no theorem establishing this entry's exact general bound; the author-hosted manuscript is identifiable through [Liu's publication list](https://yangpliu.github.io/research.html).
