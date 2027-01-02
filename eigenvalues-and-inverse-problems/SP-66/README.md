# SP-66 — Can the limiting spectral arcs accumulate?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Locally Toeplitz spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Local control of analytic branches can deteriorate at exceptional energies. Finite branching there would justify representing limiting spectra by a finite set of curves near singular points.

## Problem statement

Under the analytic continuation condition (H2′), the switching formula (Sw) and the no-open-ties condition of Shapiro’s Theorem 10.6, must the limiting normalized eigenvalue measure of the Dirichlet tridiagonal with analytic complex diagonal profile $`V(j/N)`$ and adjacent entries $`\alpha>0`$ have support locally equal to a finite union of analytic arcs and isolated points even at exceptional energies?

## Relevance

A positive answer would justify tracing the entire limiting spectrum using finitely many branches, including where the number of admissible continuations changes.

## References and status check

Shapiro (2026), Conjecture 10.17, addendum and §11. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

The local statement away from exceptional energies follows under these hypotheses. Controlling accumulation at exceptional energies is separate from proving the switching formula. The analytic hypotheses are specified in §10.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A logarithmic endpoint of the limiting spectrum

A proposed example distinguishes analyticity at an endpoint from finiteness of the number of branches. For small $`\alpha>0`$ let $`a=-1-2\alpha`$ and let $`\nu`$ be the law of $`\cos T'+2\alpha\cos T`$ for independent uniform angles on $`[0,\pi]`$. Write $`L_\nu(E)=\int\log|E-t|\,d\nu(t)`$. The notes take $`V(z)=\cos(2\pi z-i\delta)`$ with $`\delta=L_\nu(a)+\log 2`$. The key conditional step is the proposed local identity $`L_\mu(E)=\max\{L_\nu(E),L_\nu(a)\}`$ for the limiting potential.

Given that identity, the endpoint behavior follows from the convolution density at $`a+t`$,

```math
\rho(t)=\frac1{\pi^2}\int_0^1
\frac{du}{\sqrt{u(1-u)(2-tu)(4\alpha-t(1-u))}} .
```

This is analytic at zero with $`c=\rho(0)>0`$. Separating the constant density term in the local Cauchy transform and integrating gives, for $`z=x+iy`$ in the upper half-plane,

```math
L_\nu(a+z)-L_\nu(a)
=c\Re(z\log(-z))+d x+O(|z|^2\log(1/|z|)),\qquad d\in\mathbb R.
```

The difference is negative for small positive real $`x`$ and strictly increases with $`y>0`$. On the upper level branch $`y/x\to\infty`$, so $`\arg(-z)\to-\pi/2`$ and $`y\sim(2/\pi)x\log(1/x)`$. Reflection gives the lower branch. Such a logarithmic ratio is incompatible with analytic parametrization through the endpoint.

Establishing the potential identity under [Shapiro's hypotheses in Sections 6 and 10](https://arxiv.org/abs/2611.09301v2) is essential. In particular $`V(0)=V(1)`$, so the proposed local continuation and switching argument needs verification in place of direct application of the univalence criterion. Even if it works, this example would still have just two local open branches.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-66 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
