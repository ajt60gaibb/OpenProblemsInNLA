# SP-46 — A spectral distribution for variable-coefficient Grünwald matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Variable coefficients break the fixed Toeplitz structure, and nonnormality prevents direct transfer of singular-value limits. A positive result would validate a spectral model for fractional diffusion discretizations.

## Problem statement

For $`1<\alpha<2`$ put $`g_k=(-1)^k\binom{\alpha}{k}`$ for $`k\ge0`$, zero otherwise, and $`G_n=[g_{i-j+1}]_{i,j=1}^n`$. For every positive continuous $`a`$ on $`[0,1]`$, do the empirical eigenvalue measures of $`\mathrm{diag}(a(i/(n+1)))G_n`$ converge weakly to the law of $`a(X)e^{-iT}(1-e^{iT})^\alpha`$ for independent uniform $`X\in[0,1]`$, $`T\in[-\pi,\pi]`$, using the principal power?

## Relevance

A positive answer would justify predicting the complex spectrum of a nonnormal fractional-diffusion discretization from its local coefficients.

## References and status check

Khan et al. (2026), question a3 after Theorem 3.5, positive continuous case. [*Structure-preserving preconditioning of discrete space-fractional diffusion equations with variable coefficient and θ-Method*](https://arxiv.org/abs/2603.15122).

The singular-value law follows from generalized locally Toeplitz theory. Constant coefficients have an eigenvalue theorem, while Figure 2 tests $`a(x)=1+x^2`$ numerically.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed counterexample uses $`a(x)=1/(2-x)`$ for every $`1<\alpha<2`$. A localized oscillatory integral produces exponentially small singular values of the shifted matrices throughout an open set of shifts. The resulting strict deficit in the logarithmic potential would exclude even subsequential convergence to the proposed eigenvalue law.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
