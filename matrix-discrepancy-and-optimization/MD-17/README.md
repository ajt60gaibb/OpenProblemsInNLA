# MD-17 — Can a signing algorithm reproduce the constrained spectral density?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Controlling eigenvalues near both boundaries while shaping the full spectral law is stronger than reducing the radius. This would test the distributional fidelity of discrepancy algorithms.

## Problem statement

For independent normalized GOE matrices $`A_i`$ of order $`d`$ with off-diagonal variance $`1/d`$, can a polynomial-time algorithm, for some fixed $`0<\kappa<2`$ and $`N=\lfloor\tau d^2\rfloor`$ with $`\tau`$ finite and positive, produce signs such that $`Y=N^{-1/2}\sum_i\sigma_iA_i`$ has norm at most $`\kappa+o(1)`$ and empirical law converging in probability to density $`(4+\kappa^2-2x^2)/(4\pi\sqrt{\kappa^2-x^2})`$ on $`(-\kappa,\kappa)`$?

## Relevance

Rounding can achieve a small spectral radius while producing the wrong distribution within the spectral interval. This asks for simultaneous control of the edge and the bulk.

## References and status check

Chen and El Alaoui (2026), §3, “Producing a typical spectrum” and Maillard (2024), Theorem 2.2. [*Free-Probabilistic State Evolution and Random Matrix Discrepancy*](https://arxiv.org/abs/2609.11836).

Their message-passing construction yields a compressed semicircle. The requested density instead describes one GOE draw conditioned on a small norm. [arXiv 2410.17887](https://arxiv.org/abs/2410.17887)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A lower bound for adaptive Gaussian measurements

The note proposes an $`\Omega(d^4)`$ lower bound on **adaptive scalar linear measurements** of the standardized Gaussian input, even for weak convergence to the target law $`\nu`$ alone. This is of input-size order. It allows polynomial-time algorithms that inspect the full input.

For $`g_\mu(z)=\int(z-x)^{-1}d\mu(x)`$, direct integration against the arcsine law gives

```math
g_\nu(z)=\frac{4+\kappa^2-2z^2}{4\sqrt{z^2-\kappa^2}}+\frac z2,
\qquad \sqrt{z^2-\kappa^2}\sim z.
```

At $`z=\kappa+i\eta`$, the limit of $`\eta^{3/2}g_\nu'(z)`$ as $`\eta\downarrow0`$ is $`(4-\kappa^2)e^{i\pi/4}/(8\sqrt{2\kappa})`$, with strictly positive real part. To detect an unmeasured GOE component of variance fraction $`u`$, the note uses $`\eta=\beta u^{2/3}`$ for small fixed $`\beta`$. For a deterministic shift plus this Gaussian component, Gaussian integration by parts gives an approximate resolvent equation $`m(z)=g_{\mu_{\mathrm{shift}}}(z-um(z))+o(1)`$ for the mean transform. Differentiating on a fixed positive range of scales gives $`|um'|\le|1-um'|+o(1)`$, incompatible with the target derivative for sufficiently small $`\beta`$.

For $`a=d(d+1)/2`$, let $`P_i`$ project onto the span of the first $`i`$ query matrices in $`\mathbb R^{a\times N}`$. With $`J_zv=vz^T`$ the quadratic form $`\mathrm{tr}(J_z^TP_iJ_z)/a`$ defines a positive contraction of trace at most $`i/a`$. Its eigenspace above $`\epsilon`$ therefore has dimension at most $`i/(a\epsilon)`$. The proposed adaptive argument counts signings as they first approach this space, using a net and Hamming balls. It needs a quantitative separation estimate uniform over shifts for signings still far from the preceding space. The obstruction concerns the information needed for the constrained edge law of [Maillard, Theorem 2.2](https://arxiv.org/abs/2410.17887), leaving computation after full observation open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-17 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
