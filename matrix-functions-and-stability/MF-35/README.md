# MF-35 — Critical exponents of perfect sparsity patterns

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Entrywise powers  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Even small perfect graphs admit nonintegral thresholds. A structural rule would identify admissible nonlinear transformations of sparse covariance matrices.

## Problem statement

For a finite perfect graph $`G`$, determine from its graph structure the infimum of $`s\ge0`$ such that $`A^{\circ p}\succeq0`$ for every $`p>s`$ and every entrywise nonnegative positive semidefinite $`A`$ vanishing on the off-diagonal nonedges of $`G`$.

## Relevance

Such a rule would allow correlation shrinkage that exploits zeros while guaranteeing positive semidefiniteness.

## References and status check

Belton et al. (2020), §4.1, Problem 3. [DOI 10.1090/conm/743/14958](https://doi.org/10.1090/conm/743/14958).

**Editorial formulation.** Chordal and bipartite cases are known. The five-vertex house is perfect and has exponent $`3/2`$, ruling out the old clique-based formula. [arXiv 2612.09089](https://arxiv.org/abs/2612.09089)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A variational formula using signed cycle covers

The note proposes a continuous variational description for any finite graph. A failure at $`p>0`$ can be witnessed by a positive definite input of unit diagonal with all permitted edges positive and negative full output determinant. Indeed, isolate a negative principal minor of the output, replace the remaining block by the identity and the cross block by zero, then perturb the input by a small positive multiple of $`I+\gamma\,\mathrm{Adj}(G)`$ for sufficiently small $`\gamma>0`$. Diagonal normalization preserves the output determinant sign.

Write each edge as $`e^{-z_e/p}`$. On each leading subgraph $`G_j`$ separate permutation cycle covers into positive and negative signs, allowing loops. For a distribution $`\xi`$ on covers, write $`a(\xi)`$ for its mean vector of edge multiplicities, ignoring loops, and $`H(\xi)`$ for entropy. Each determinant is a difference of two exponential sums. By the log-sum-exp variational identity, Sylvester's criterion and negative output determinant are equivalent to choosing positive-cover distributions $`\nu_j`$ and a full negative-cover distribution $`\mu`$ such that, for every competing negative $`\pi_j`$ and full positive $`\sigma`$,

```math
\begin{aligned}
(a(\nu_j)-a(\pi_j))^\top z&< p(H(\nu_j)-H(\pi_j)),\\
(a(\mu)-a(\sigma))^\top z&< H(\mu)-H(\sigma).
\end{aligned}
```

Skip leading subgraphs lacking negative covers. For fixed $`\nu_j,\mu`$, a common $`z`$ exists precisely when every convex combination canceling the left coefficient vectors has strictly positive right side. This follows by separating the compact convex hull of coefficient and right-side pairs from the nonpositive vertical ray. The resulting tests are linear in $`p`$, so each fixed choice gives an open interval of failures, possibly empty. The supremum of the right endpoints together with zero gives the critical exponent. Positive integers never fail by the Schur product theorem. This leaves the outer continuous optimization and a discrete graph classification unresolved.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-35 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
