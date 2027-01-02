# RA-45 — Logarithmic accuracy dependence for sums of residual norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Regression solvers  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A barrier with iteration count governed by the variable dimension must still admit inexpensive Hessian solves. This would improve high-accuracy algorithms for regression with groups of correlated residuals.

## Problem statement

For $`A`$ with $`n`$ columns and any partition of its rows into $`m`$ blocks, can a polynomial-time interior-point method find a $`(1+\varepsilon)`$-minimizer of $`\sum_i\|A_ix-b_i\|_2`$ with probability $`0.9`$ using $`\widetilde O(\sqrt n\log(1/\varepsilon))`$ Newton steps with block-weighted normal-equation solves, independently of $`m`$ up to logarithms?

## Relevance

This would combine high precision with an iteration count controlled by the number of variables.

## References and status check

Manoj & Ovsiankin (2024 version), after Thm. 3. [*The Change-of-Measure Method, Block Lewis Weights, and Approximating Matrix Block Norms*](https://arxiv.org/abs/2311.10013).

**Editorial formulation.** The two benchmarks are $`\widetilde O(\sqrt m\log(1/\varepsilon))`$ and $`\widetilde O(\sqrt n/\varepsilon)`$. The source asks for the combined iteration bound. The Newton-step formulation specifies the intended algorithmic class.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A weighted path for block regression

A proposed path following [Lee and Sidford](https://doi.org/10.1109/FOCS.2014.52) uses a dual constraint $`A^\top y=0`$ and unit balls $`\|y_i\|<1`$. Restrict to $`r`$ independent columns, subtract the least-squares fit and scale its nonzero residual $`b`$ so $`1\le\|b\|\le2`$. The normalized objective $`\sum_i\|b_i+A_i x\|`$ has minimum at least one. Write $`s_i=1-\|y_i\|^2`$ and let $`g_i,H_i`$ be the gradient and Hessian of $`-\log s_i`$. For fixed weights $`W=\mathrm{diag}(w_i I)`$ the Newton step eliminates the dual direction with normal matrix

```math
A^\top W^{-1}H^{-1}A=
\sum_i\frac{s_i}{2w_i}A_i^\top
\left(I-\frac{2y_i y_i^\top}{1+\|y_i\|^2}\right)A_i.
```

The rank-one correction makes each block anisotropic. A scalar-weight factorization followed by dense rank-one downdates is another way to form the inverse, since all intermediate matrices dominate the final positive definite one.

Put $`N=r+1`$, $`M=\lceil\log_2(2Nm)\rceil`$, $`\eta=2^{-12}/M^2`$ and $`\alpha=1-\eta`$. For the orthogonal projector $`P`$ onto the range of $`W^{-1/2}H^{-1/2}A`$ set $`\sigma_i=\mathrm{tr}(P_{ii})`$ and $`D_i=\sigma_i+1/m`$. The weights solve $`w_i=N^\eta D_i^\alpha`$. At fixed $`H`$, differentiating $`\sigma`$ with respect to log weights gives $`-K`$ with $`K_{ij}=\sigma_i\delta_{ij}-\|P_{ij}\|_F^2`$. The squared block norms form a positive semidefinite Gram matrix with row sums $`\sigma_i`$. Thus $`0\preceq K\preceq D=\mathrm{diag}(D_i)`$, and averaging the current log weights with the log right side has nonnegative Jacobian $`(I-\alpha D^{-1}K)/2`$ with row sums $`1/2`$. This proves contraction in the maximum norm.

For a displacement $`h`$ let $`a_i=\|H_i^{1/2}h_i\|`$ and $`l_i`$ be the directional derivative of $`\log w_i`$. The proposed centrality argument uses

```math
\|l\|_D\le 2\alpha\max_{0\le x\le1}
\frac{\sqrt{x}}{1+\alpha x}\|a\|_D
=\frac{2\alpha}{1+\alpha}\|a\|_D,
```

obtained from the differentiated fixed point and the spectrum of $`D^{-1/2}KD^{-1/2}`$. The resulting proposed step count is $`O(\sqrt N\log^6(2mN)\log(2mN/\varepsilon))`$. It counts Newton steps, allowing $`O(\log(2mN))`$ additional factorizations per step, multiple right-hand sides and trace computations. The centrality and rounding estimates need review under this cost model. A bound on individual scalar-weight solve calls would require further work.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-45 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
