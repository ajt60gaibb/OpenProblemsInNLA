# MD-18 — Are typical feasible matrix signings isolated?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Counting feasible pairs can put excessive weight on atypical samples with many solutions. Understanding a uniformly selected solution would reveal whether local sign searches can move between feasible states.

## Problem statement

Take $`N=\lfloor\tau d^2\rfloor`$ independent real GOE matrices $`A_i`$ of order $`d`$ with off-diagonal variance $`1/d`$. Fix $`0<\kappa<2`$ and $`\tau`$ for which

```math
\mathcal S=\{\sigma\in\{\pm1\}^N:\|\sum_i\sigma_iA_i\|_2\le\kappa\sqrt N\}
```

is nonempty with high probability. For a uniform draw from $`\mathcal S`$ after sampling the matrices, is the nearest other feasible signing at Hamming distance at least $`c(\tau,\kappa)N`$ with high probability for some $`c>0`$?

## Relevance

This tests whether local sign updates can explore typical good cancellations and clarifies the difference between a random feasible solution and those found algorithmically.

## References and status check

Maillard (2024), Open Question 1.3, isolation formulation. [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

**Editorial formulation.** Bounds on stable algorithms in the small-margin regime concern a class of procedures. They do not settle the geometry around a uniformly sampled solution. [arXiv 2610.01591](https://arxiv.org/abs/2610.01591)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Isolation from a comparison of two constrained Gaussian matrices

Let $`Z=|\mathcal S|`$ and let $`B`$ count feasible signings with another solution at distance at most $`cN`$. The proposed estimate is $`\mathbb E B\le\exp(-c'd^{2/3})\mathbb E Z`$ for sufficiently small fixed $`c>0`$. This controls a planted solution. For the uniform draw **after** sampling the matrices, the relevant quantity is $`\mathbb E[\mathbf1_{\{Z>0\}}B/Z]`$, interpreting the ratio as zero on $`Z=0`$. Splitting at $`Z=e^{-c'd^{2/3}/2}\mathbb E Z`$ gives the sufficient additional condition

```math
\Pr\{Z< e^{-c'd^{2/3}/2}\mathbb E Z\}=o(1).
```

High-probability existence alone does not provide this lower-tail estimate.

The pair argument writes two normalized sums at relative distance $`\delta`$ as $`S\pm\sqrt\delta H`$ with $`S=\sqrt{1-\delta}G`$ and independent normalized GOE matrices $`G,H`$. Both constraints imply $`\|S\|\le\kappa`$. On an $`\ell`$-dimensional eigenspace of $`S`$ above $`\kappa-Kb`$, they force the compression of $`H`$ to have norm at most $`Kb/\sqrt\delta`$. Its squared Frobenius norm has law $`(2/d)\chi^2_{\ell(\ell+1)/2}`$.

Taking $`b=\gamma\delta^{2/3}`$ with small $`\gamma`$, the key extra estimate is $`\ell\gtrsim d\sqrt b`$ except with probability $`O(e^{-c_1d^2b})`$ under constrained GOE. The note proposes proving it by a change of variables fixing the two endpoints and comparing the resolvent traces at $`\kappa+b`$ and $`\kappa+Kb`$, using [Maillard, Theorem 2.2](https://arxiv.org/abs/2410.17887) for the limiting second moment. A chi-square tail would then give pair suppression of order $`\exp(-c_2d^2\delta^{2/3})`$ relative to one signing, absorbing the density comparison $`\exp(O(d^2\delta))`$ and the neighbor count for small $`\delta`$. The distinction between planted and uniformly sampled solutions remains essential.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-18 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
