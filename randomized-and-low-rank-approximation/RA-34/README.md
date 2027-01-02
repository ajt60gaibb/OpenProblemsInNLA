# RA-34 — Parallel rounds for certifying a negative direction

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD testing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Feedback can concentrate measurements on a candidate negative eigenspace. A lower bound must quantify how much information each batch can extract while preserving one-sided correctness, a basic issue in parallel matrix testing.

## Problem statement

Given real symmetric $`A`$ through bilinear queries $`u^\top Av`$, determine up to logarithms the minimum total queries as a function of $`R,\varepsilon`$ in at most $`R`$ adaptive batches. Always accept PSD inputs and reject with probability $`2/3`$ if $`\lambda_{\min}(A)<-\varepsilon\|A\|_*`$, in worst-case dimension.

## Relevance

Sequential depth can dominate the cost of an inexpensive quadratic-form oracle.

## References and status check

Needell, Swartworth & Woodruff (2023 version), Table 1 and concluding questions. [*Testing Positive Semidefiniteness Using Linear Measurements*](https://arxiv.org/abs/2204.03782).

**Editorial formulation.** The reported endpoints are $`\widetilde\Theta(\varepsilon^{-2})`$ without feedback and $`\widetilde\Theta(\varepsilon^{-1})`$ with full feedback. The explicit rounds question also appears in Swartworth’s thesis, §3.8, [paper](https://escholarship.org/content/qt3j7494h8/qt3j7494h8.pdf).

The gap concerns intermediate round budgets between a single batch and unrestricted sequential access.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Accelerating one-sided PSD tests in batches

The notes propose an upper bound $`\widetilde O(D+D^2/R^4)`$ with $`D=1/\varepsilon\ge2`$. Normalize $`\|A\|_*=1`$ for the analysis. Query $`B=G^\top AG`$ for a standard Gaussian matrix with $`k`$ columns. A negative eigenvalue certifies rejection. Accept a singular positive semidefinite compression. For an indefinite input this event has probability zero, since a generic compression is nonsingular up to the input rank and preserves the negative inertia above that rank. If $`B`$ is positive definite, eliminate these directions with $`M=A-AGB^{-1}G^\top A`$. The identity

```math
x^\top Mx=\min_y(x+Gy)^\top A(x+Gy)
```

preserves one-sided correctness and gives $`-\lambda_{\min}(M)=\delta\ge 1/D`$ on negative instances. Comparing with elimination on $`A_+`$ bounds $`\mathrm{tr}(M_+)\le1`$. Fitting the leading $`\lfloor k/4\rfloor`$ eigenvectors of $`A_+`$ using the corresponding Gaussian row block gives the proposed high-probability bound $`\|M_+\|=O(1/k)`$. The pseudoinverse has norm $`O(k^{-1/2})`$ and the weighted tail block has norm $`O(1)`$ by its trace and top eigenvalue bounds.

With $`\eta=\min(k/C,1/\delta)`$, take independent $`n\times b`$ Gaussian sketches $`S_t`$ with entry variance $`1/b`$ and start at $`x_{-1}=x_0`$ standard Gaussian. The iteration

```math
x_{t+1}=2x_t-x_{t-1}-2\eta S_tS_t^\top Mx_t
```

has conditional noise covariance bounded by $`8\eta^2\|Mx_t\|^2I/b`$ about its Chebyshev recurrence. Its noiseless negative mode grows at rate $`\rho+\rho^{-1}=2(1+\eta\delta)`$, $`\rho>1`$. A proposed control of positive leakage turns off noise after the first negative test. Before that test $`\|Mx_t\|^2\le\|M_+x_t\|^2+\delta x_t^\top M_+x_t`$.

The suggested parameters are $`T\asymp\log(2D)/\sqrt{\eta\delta}`$ steps and $`b\asymp kT\log^2(2D)`$ columns. Each step queries $`G^\top Ax_t,x_t^\top Ax_t`$ and then the sketched products with $`A(x_t-GB^{-1}G^\top Ax_t)`$. For $`\delta\le100`$ and $`k\lesssim D`$ the budget is $`\widetilde O(k^2+D)`$ in $`\widetilde O(1+\sqrt{D/k})`$ batches. The proposed tradeoff uses $`k`$ of order $`D/R^2`$ up to logs, parallel scale guesses and separate Gaussian tests for unusually large negative trace. The noise and success estimates need review, and a matching intermediate-round lower bound remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-34 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
