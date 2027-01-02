# TR-05 — Infinite mean condition number in every identifiable tensor format

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because extending the mean-divergence theorem requires controlling singular decomposition geometry beyond the existing identifiability hypothesis; community importance comes from average numerical conditioning of CP decomposition.  
**Status:** Partially resolved  
**Last checked:** 2026-09-10  

## Context and notation

Fix $`d\ge3`$, $`n_j\ge2`$, and $`r\ge2`$. Assume generic complex identifiability: outside a proper algebraic exceptional set, a complex tensor of rank $`r`$ in this format has a unique unordered collection of $`r`$ rank-one summands. Let $`M_r`$ be the smooth identifiable locus of real rank-$`r`$ tensors, with induced Euclidean volume $`dV`$. The random input has density

```math
d\mu(A)=Z^{-1}e^{-\|A\|_F^2/2}\,dV(A).
```

For the addition map $`\Phi(a_1,\ldots,a_r)=\sum_i a_i`$ on rank-one tensors, let $`\Psi`$ be a local inverse at $`A`$. Use Frobenius norms and their product norm. Define

```math
\kappa(A)=\|D\Psi(A)\|_2,\qquad
\kappa_{\rm ang}(A)=\|D(p^{\times r}\circ\Psi)(A)\|_2,
\quad p(a)=a/\|a\|_F.
```

Values on measure-zero exceptional sets do not affect the expectations. This samples tensors by volume, not independent Gaussian summands.

## Problem statement

Under this probability model, prove or disprove

```math
\mathbb E_\mu\kappa(A)=\infty
```

for every admissible format and $`r\ge2`$. Rank two is already proved. The unresolved task removes the additional smaller-format identifiability assumption used for the higher-rank theorem; it must not be counted again for parameter ranges covered by that theorem.

## Reference

Carlos Beltrán, Paul Breiding, and Nick Vannieuwenhoven, [*The Average Condition Number of Most Tensor Rank Decomposition Problems Is Infinite*](https://doi.org/10.1007/s10208-022-09551-1), *Foundations of Computational Mathematics* 23 (2023), 433–491: Definition 1, Assumption 1, equation (5), Theorems 1–2, and Conjecture 1. The [author preprint](https://arxiv.org/pdf/1903.05527) labels the conjecture 1.8.

## Status check — 2026-09-10

Rechecked the [journal version, Theorems 1–2 and Conjecture 1](https://doi.org/10.1007/s10208-022-09551-1), and searched for subsequent average-condition-number resolutions. Rank two and the higher-rank formats satisfying the theorem’s extra smaller-format identifiability assumption are proved portions of the displayed family; removing that assumption remains unresolved. No later general proof was located. The latest explicit conjecture checked remains the 2023 journal version, so the later-status evidence is a bounded search.

## A cubic singularity in rank-two decomposition

For rank two, the note proposes the sharper tail law $`\Pr(\kappa>x)\sim Cx^{-2/3}`$ with $`0< C<\infty`$. This would put the threshold for finite positive moments at $`2/3`$, refining the mean divergence proved by [Beltrán, Breiding and Vannieuwenhoven, Theorem 1.5](https://arxiv.org/abs/1903.05527). It leaves the higher-rank question open.

Write the two terms as $`\lambda U,\mu V`$ with unit products and absorb signs into $`\mu`$. Order the mode angles as $`\theta_i=t\beta_i`$ with $`1=\beta_1\ge\cdots\ge\beta_d>0`$ and set $`m=\sum_i(n_i-1)`$. Let $`T`$ concatenate orthonormal tangent frames at the two terms. For fixed ratios, replace the second frame's angular columns by differences from the first divided by $`t`$. Replace its radial column by

```math
\frac{U-V(t)+t(V'(0)+V'(t))/2}{t^3}\longrightarrow \frac{V'''(0)}{12}.
```

After projection off the first frame, this last vector has triple coordinates $`\beta_i\beta_j\beta_l/2`$, orthogonal to the limiting difference columns. Those columns are independent since the pair equations $`h_i/\beta_i+h_j/\beta_j=0`$ force all $`h_i=0`$ for $`d\ge3`$, and replacements outside the angle planes have disjoint supports. The resulting limits are

```math
t^3\|T^\dagger\|\to\frac{2\sqrt2}{(\sum_{i< j< l}\beta_i^2\beta_j^2\beta_l^2)^{1/2}},
\qquad t^{-m-3}\sqrt{\det(T^\top T)}\to J_0>0.
```

Putting $`u=t\lambda`$, $`z=\lambda+\mu`$ gives a volume density of order $`t\,dt`$ at fixed interior ratios and $`u>0`$. For the tail integration the note bounds the Jacobian by $`C s_1^{m-1}s_2^2s_3^2`$ and the inverse norm by $`C/(s_1s_2s_3)`$, where $`s_i=\sin\theta_i`$. With $`t=x^{-1/3}y`$ these estimates yield an integrated majorant of order $`(\beta_2\beta_3)^{4/3}`$. Uniformity near the faces of the ratio simplex is essential for the tail claim.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-05 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
