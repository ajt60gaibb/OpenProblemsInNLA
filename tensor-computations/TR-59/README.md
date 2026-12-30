# TR-59 — Is the dominant local mode of CP alternating least squares real?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Alternating least squares  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** A single regular stationary point with complex dominant modes suffices to falsify the claim. This tests the spectral assumption behind a parameter choice for accelerated alternating least squares.

## Problem statement

Let $`J`$ be the Jacobian of one cyclic least-squares sweep on the real CP objective

```math
\tfrac12\|T-\sum_{i=1}^r a_i\otimes b_i\otimes c_i\|_F^2
```

at a local minimum with nonsingular block normal matrices and Hessian positive definite transverse to the scaling orbit. On the quotient by the infinitesimal rescalings, suppose $`0<\rho(J)<1`$. Must $`\rho(J)`$ itself be an eigenvalue?

## Relevance

A dominant complex pair would invalidate a step used to predict the optimal stationary acceleration parameter.

## References and status check

De Sterck & He (2020 preprint), Conj. 3.1 and Thm. 3.6. [*On the Asymptotic Linear Convergence Speed of Anderson Acceleration, Nesterov Acceleration, and Nonlinear GMRES*](https://arxiv.org/abs/2007.01996).

**Editorial formulation.** The authors give numerical evidence. This version spells out the regular three-way case and removes the uninformative unit eigenvalues associated with factor scaling. It is a question about the iteration, independent of uniqueness of the decomposition.

An editorial counterexample awaits independent review. Take $`r=1`$ and $`T\in\mathbb R^{2\times2\times2}`$ with $`T_{111}=1`$, $`T_{122}=T_{212}=T_{221}=-1/4`$ and other entries zero. All three factors equal to $`e_1`$ give a fixed point with scalar block normal matrices equal to one. On the scaling quotient use the product amplitude and the three unit-vector angles $`x,y,z`$ from $`e_1`$. The amplitude Hessian is one, its mixed derivatives vanish, and the angular Hessian has diagonal one and off-diagonal $`1/4`$, so the quotient minimum is strict. The amplitude derivative of a sweep is zero. Differentiating the three contractions gives $`x'=-(y+z)/4`$, $`y'=-(x'+z)/4`$, $`z'=-(x'+y')/4`$. On $`(y,z)`$ this gives rows $`(1/16,-3/16)`$ and $`(3/64,7/64)`$. The characteristic polynomial of this block is $`t^2-11t/64+1/64`$, with two nonreal roots of modulus $`1/8`$. The other quotient eigenvalues vanish. Thus $`1/8`$ itself is absent from the spectrum.
