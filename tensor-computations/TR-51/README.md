# TR-51 — Noise amplification in Koszul–Young decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Numerical stability  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Small noise can rotate an intermediate nullspace and then destabilize factor extraction. A single polynomial error bound through both stages would give a robustness guarantee for overcomplete recovery.

## Problem statement

For fixed $`0<\delta<1`$ and $`r=\lfloor(2-\delta)n\rfloor`$, set $`T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i`$ with all vectors independent and uniform on the real unit sphere in dimension $`n`$. Can a thresholded version of Algorithm 1, given $`r`$ and $`T+E`$, achieve maximum matched summand error $`\le n^C\|E\|_F`$ uniformly for $`\|E\|_F\le n^{-2C}`$ with high probability for some $`C=C(\delta)`$ in polynomial time?

## Relevance

A rank calculation with exact subspace intersections is fragile. This asks whether singular-value thresholding can make the entire extraction stable.

## References and status check

Kothari, Moitra and Wein (2024), §1.2, Algorithm 1 and Theorem 2.8, spherical stress test. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

**Editorial formulation.** Their generic exact proof uses rank-one recovery inside a subspace. A robust rejection test for subspaces without planted factors does not give the needed recovery estimate.

The error is measured in Frobenius norm on individual rank-one tensors after a common matching. The model must permit exact recovery at zero noise, for example through exact linear algebra primitives.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Polynomial noise amplification for spherical factors

For fixed $`\delta`$, the note proposes a thresholded implementation of [Kothari, Moitra and Wein, Algorithm 1](https://arxiv.org/abs/2411.14344v2) in exact real arithmetic, counting singular subspaces and simple real eigenlines as available linear algebra operations. The goal is one high-probability event in the factors that works for all admissible perturbations. There is no floating-point bit bound in this model.

An extraction step avoids choosing a random pencil. Suppose the restricted flattening yields the span of $`d_i\otimes b_i`$, where $`d_i`$ are short subvectors of the first factors. In an orthonormal basis $`U`$ write $`Uz_i=d_i\otimes b_i`$ and $`Z=[z_i]`$. Linearizing the two-row minors of the reshaped $`Uz`$ gives a map whose mixed columns in these coordinates are

```math
(d_i\wedge d_j)\otimes(b_i\wedge b_j),\qquad i< j.
```

If these columns are independent and $`Z`$ is invertible, the kernel on symmetric matrices is $`Z\,\mathrm{Diag}(\mathbb R^r)Z^\top`$. For a basis $`H_j`$ of that kernel and first-row projection $`\Pi`$, solve by least squares

```math
YH_j=H_jY^\top,\qquad
\mathrm{tr}(YH_j)=\mathrm{tr}(U^\top\Pi U H_j).
```

Testing on $`z_i z_i^\top`$ forces $`Yz_i=((d_i)_1^2/\|d_i\|^2)z_i`$. These ratios are shared by the construction with the last two factors exchanged. Their beta distributions give a polynomial separation with high probability, allowing matching by sorting. The remaining steps extract singular vectors and solve a linear least-squares problem for the first factors.

Transferring this calculation to noisy data requires inverse-polynomial lower bounds on the positive singular values of the restricted flattenings and the mixed-minor matrix. The latter has dependent columns whenever index pairs overlap. The note’s direct-sum and mixed-minor estimates are the probabilistic steps to audit before inferring the proposed uniform stability bound.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-51 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
