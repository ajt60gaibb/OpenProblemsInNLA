# SP-27 — The dimension cost in Davies’ perturbation bound

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A good perturbation has to control all eigenvector directions at once under a single norm budget. The dimension dependence affects backward-stable diagonalization of highly nonnormal matrices.

## Problem statement

Find the smallest order of $`c_n`$ such that every complex $`n\times n`$ contraction $`A`$ and $`0<\delta<1`$ admit $`B=VDV^{-1}`$ with $`D`$ diagonal, $`\|A-B\|_2\le\delta`$ and $`\kappa_2(V)\le c_n/\delta`$. Can $`c_n`$ be bounded uniformly?

## Relevance

A dimension-free answer would put an absolute price on regularizing a nonnormal eigenproblem.

## References and status check

Srivastava (2023), Q8 and equation (9). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The cited Gaussian bound gives $`4n^{3/2}`$. Polynomial conditioning plus efficient perturbation construction as in [IE-07](../../eigenvalues-and-inverse-problems/IE-07/README.md) has different quantifiers.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The dimension cost of a well-conditioned eigenbasis

The notes propose $`c_n=\Theta(\sqrt n)`$. The two arguments below concern existence and require independent review.

**Upper bound.** Write $`R=1+\delta`$, choose $`2\mu>R^2`$ and then $`\epsilon>0`$ so $`d=R^2+(2n-1)\epsilon<2\mu`$. With $`D`$ the characteristic discriminant and $`dA`$ planar area, maximize $`\Phi(A+\delta E)-\mu\|E\|_F^2`$ over $`\|E\|_2\le1`$, where

```math
\Phi(C)=\epsilon\log|D(C)|+
\frac1\pi\int_{|z|\le R}\log|\det(zI-C)|\,dA(z).
```

The integral is continuous by angular averaging and is a constant plus $`\frac12\sum_i|\lambda_i|^2`$ inside the disk. A maximizer exists and has simple spectrum. If a singular value of $`E`$ equals one, replace just that coefficient by $`\zeta`$. Along this rank-one line $`\Phi`$ is subharmonic with growth at most $`d\log|\zeta|+O(1)`$, since the determinant is affine and the Sylvester determinant for the discriminant has degree at most $`2n-1`$. Comparing on annuli with inner radius $`r<1`$ and outer radius tending to infinity bounds its value at one by the maximum at radius $`r`$ plus $`d\log(1/r)`$. Maximality then implies $`\mu(1-r^2)\le d\log(1/r)`$, impossible as $`r\uparrow1`$.

At the interior maximizer $`B=A+\delta E`$, average along $`B+tH`$ on a small complex circle. The log discriminant is harmonic. The linear coefficients of the analytic eigenvalue branches are $`y_i^*Hx_i`$ for biorthogonal eigenvectors $`y_i^*x_j=\delta_{ij}`$. Comparing the quadratic mean increase to the penalty gives $`\sum_i|y_i^*Hx_i|^2\le2\mu\|H\|_F^2/\delta^2`$. For $`V_w`$ with columns $`\sqrt{w_i}x_i`$, balancing the norms of the basis and its inverse and applying Sion's minimax theorem gives

```math
\begin{aligned}
\inf_{w>0}\kappa_2(V_w)
&=\inf_{w>0}\max_{\rho,\sigma}\frac12
\sum_i (w_i x_i^*\rho x_i+w_i^{-1}y_i^*\sigma y_i)\\
&=\max_{\rho,\sigma}\sum_i\sqrt{(x_i^*\rho x_i)(y_i^*\sigma y_i)} .
\end{aligned}
```

Here $`\rho,\sigma`$ range over positive semidefinite matrices of trace one. Test the derivative estimate with $`H=vu^*`$, averaging independently over unit eigenvectors of $`\rho,\sigma`$ with probabilities given by their eigenvalues. This bounds the sum of radicands by $`2\mu/\delta^2`$. Cauchy–Schwarz and $`2\mu\downarrow R^2`$ give the proposed upper bound $`2\sqrt n`$.

**Lower bound.** Take a large even $`N\le\sqrt n`$ maximal, $`J=\lceil2\log_2N\rceil`$, $`\omega=e^{2\pi i/N}`$, $`r_s=(N+s)/(16N)`$ and diagonal $`\Lambda`$ with entries $`r_s\omega^l`$ for $`1\le s\le N`$, $`0\le l< N`$. For $`0\le j\le J`$ use the orthonormal vectors

```math
c_j^2=N^{-1}\sum_s r_s^{2j},\qquad
(p_j)_{sl}=\frac{r_s^j\omega^{-jl}}{Nc_j},\qquad
(q_j)_{sl}=\frac{r_s^j\omega^{(N/2+j)l}}{Nc_j}.
```

Let $`V`$ scale $`p_j,q_j`$ by $`\alpha_j=\max(1,N^2 2^{-j})`$ and $`\alpha_j^{-1}`$ respectively, fixing the orthogonal complement. For $`A_N=V\Lambda V^{-1}`$ the maps $`A_N^*p_j,A_Nq_j`$ advance their chains for $`j< J`$ with factors $`(\alpha_j/\alpha_{j+1})(c_{j+1}/c_j)\le1/4`$. For the corresponding chain projections $`P,Q`$ excluding the last vectors, $`\|PA_N\|,\|A_NQ\|\le1/4`$ and $`\|(I-P)A_N(I-Q)\|\le1/8`$, so $`A_N`$ is a contraction. The projection $`\Pi`$ onto even $`l`$ gives $`p_0^*V\Pi V^{-1}q_0=N^4/2`$.

The crucial resolvent estimate is $`\|(zI-A_N)^{-1}\|\le CN^3`$ on circles of radius $`1/(128N)`$ around the eigenvalues. For $`D_z=(zI-\Lambda)^{-1}`$ only the block from $`Q`$ to $`P`$ needs cancellation. With $`a=N/2+j+k`$,

```math
\frac1N\sum_l\frac{\omega^{al}}{z-r_s\omega^l}
=\frac{r_s^{N-a}z^{a-1}}{z^N-r_s^N}.
```

On a circle centered at radius $`r_{s_0}`$, the denominator has size at least a constant times $`\max(|z|,r_s)^N`$ by radial separation for $`s\ne s_0`$ and the binomial expansion at the center for $`s=s_0`$. Both numerator exponents exceed $`N/4`$ for large $`N`$, giving decay $`O(e^{-c|s-s_0|})`$. Using $`r_s^j/c_j\le\sqrt{2j+1}`$ from the integral comparison for the radial sum gives $`|p_j^*D_zq_k|\le C\sqrt{(2j+1)(2k+1)}/N`$. Multiplication by $`\alpha_j\alpha_k=N^4 2^{-j-k}`$ for $`j,k< J`$ and summation of squares yield the estimate.

Pad with zeros to order $`n`$. A perturbation of norm $`\delta=\xi N^{-3}`$ changes the resolvent on those circles by at most $`2C^2\xi N^3`$ for small absolute $`\xi`$. The even circles have total length $`O(N)`$, so their spectral projection still has norm at least $`N^4/4`$ for sufficiently small $`\xi`$. Any diagonalizer must have condition number at least that norm. Multiplying by $`\delta`$ gives the proposed $`\Omega(\sqrt n)`$ obstruction.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-27 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
