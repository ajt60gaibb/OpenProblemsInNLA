# AI-10 — Can one bit preserve a well-conditioned basis?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Suppose we store only the signs of a dense orthogonal basis. Independent random signs would give a poorly conditioned square matrix. Do the correlations inherited from orthogonality keep every direction visible, even after throwing away all magnitudes? The smallest singular value decides whether coefficient recovery is stable in the compressed basis.

## Proposed problem

Let $`Q`$ be Haar distributed on the real orthogonal group of order $`n`$ and set $`B_{ij}=\mathop{\mathrm{sign}}\nolimits(Q_{ij})/\sqrt n`$. Write $`a=\sqrt{2/\pi}`$, $`s=\sqrt{1-a^2}`$, and let $`0< w_-< w_+`$ be the two positive solutions of $`(w^2-a^2)^2=s^2(w^2+a^2)`$. With $`f(w)=w+s^2w/(w^2-a^2)`$, the conjecture is

```math
\big(\sigma_{\min}(B),\sigma_{\max}(B)\big)\xrightarrow{\mathbb P}\big(f(w_-),f(w_+)\big)\approx(0.10288,1.74003).
```

## What an answer would change

The condition number would converge to about 16.9. This would give a way to construct a binary basis with bounded distortion at arbitrarily large orders. It would still change the coordinates substantially. Recovering coefficients in the original basis would be a different task.

## Evidence and obstacles

For a standard normal $`g`$, the best linear predictor of its sign is $`ag`$ and the residual variance is $`s^2`$. Replacing that residual by independent Gaussian noise suggests the surrogate $`aI+sG/\sqrt n`$ with independent standard normal entries in $`G`$, leading to the proposed edges. At order 1,024, ten Haar draws gave median extreme singular values 0.106 and 1.731. Even convergence of the whole empirical distribution would allow a single nearly null direction.

## A first test

Try to prove $`\Pr\{\sigma_{\min}(B)>0.01\}\to1`$. This weaker statement, combined with a uniform upper bound on the largest singular value, already answers the storage question.

## Related work

[Speicher and Wendel](https://arxiv.org/abs/2412.06943) study spectral distributions after entrywise transformations of symmetric invariant matrices. This asks for both extreme singular values of a nonsymmetric sign matrix.

<!-- navigation -->
[← AI-09](../AI-09/README.md) · [All AI-generated conjectures](../README.md) · [AI-11 →](../AI-11/README.md)
<!-- /navigation -->
