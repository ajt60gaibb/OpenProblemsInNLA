# RA-64 — Short exact certificates for Euclidean distance completion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Distance matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A short witness must certify feasibility even when the corresponding semidefinite constraints have no interior. This connects numerical distance reconstruction with exact complexity questions for convex feasibility.

## Problem statement

With rational nonnegative squared distances in a symmetric hollow partial matrix, is deciding existence of any Euclidean realization in unrestricted dimension in NP in the binary Turing model?

## Relevance

A polynomial certificate would bridge exact feasibility and approximation in a basic semidefinite completion problem.

## References and status check

Fomin et al. (2026), p. 8, EDM completion discussion. [*Algorithms for Euclidean Distance Matrix Completion: Exploiting Proximity to Triviality*](https://arxiv.org/abs/2603.19447).

The SDP formulation yields approximation methods. The question concerns exact feasibility with no prescribed embedding dimension.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Encoding exact semidefinite feasibility in two distances

The notes propose a reduction in the reverse direction to the usual Gram formulation $`X_{ii}+X_{jj}-2X_{ij}=d_{ij}`$, $`X\succeq0`$. For a rational system $`\mathcal A X=b`$, $`X\succeq0`$, the first step is to bound a feasible witness. Substitute $`X=YY^\top`$, clear denominators and sum the squared residuals to obtain a quartic $`q(y)`$ in $`r`$ variables. Minimizers of $`q(y)+\delta\sum_i y_i^6`$ stay bounded as $`\delta\downarrow0`$ by comparison with any zero, and limit points are zeros. The stationarity rules $`6\delta y_i^5=-\partial_i q`$ reduce total degree. On the list of $`5^r`$ monomials of individual degree at most four this yields a polynomial matrix for multiplication by $`(6\delta)^{4r+1}y_j`$ at a minimizer. Removing the common power of $`\delta`$ from its characteristic equation before specializing to zero gives a nonzero integer polynomial for the limiting coordinate. The proposed coefficient estimate yields $`X_{ii}\le2^{2^k}`$ for polynomially bounded $`k`$.

This bound would permit a compact normalization. Use $`z_0=1/2`$, $`0\le z_i\le1`$ and positive semidefinite blocks $`\left(\begin{smallmatrix}1&z_i\\z_i&z_{i+1}\end{smallmatrix}\right)`$. Then $`t=z_k\ge2^{-2^k}>0`$ with equality attainable. Impose $`W\succeq0`$, $`W_{ii}\le1`$ and $`\mathcal A W=tb`$. A Gram vector of norm at most one is the average of two unit vectors in a larger space, leaving linear equations in unit-vector inner products. Repeated halving and binary accumulation of integer coefficients reduce these to short signed sums, with all auxiliary scalars in $`[-1,1]`$.

A useful geometric device tests four inner products at once. For unit pairs $`(p_i,q_i)`$ orthogonal across pairs, require unit vectors $`a,b`$ with $`\langle a,p_i\rangle=\langle b,q_i\rangle=1/2`$ and $`a\perp b`$. Their prescribed projections exhaust their norms, forcing $`a=\sum_i p_i/2`$ and $`b=\sum_i q_i/2`$. Thus the four inner products sum to zero. The same test with orthogonal padding copies a scalar with sign reversal into a fresh plane. All specified squared distances are one or two, including distances to a common origin.

To reduce degrees, take orthogonal unit vectors $`a-c,b-c`$. Requiring squared distances $`2,1,1`$ from each of up to three points to $`c,a,b`$ forces all to equal $`a+b-c`$. Linking successive copies of a vertex by these triples bounds the degree by six. The full polynomial-size encoding and witness bounds require audit. Even an equivalence with exact semidefinite feasibility would leave NP membership itself undecided.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-64 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
