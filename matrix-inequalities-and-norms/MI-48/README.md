# MI-48 — Exact stabilization of block amplification

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A nearly optimal block size can diverge as the tolerance shrinks. A way of preventing that escape would give a stopping criterion for exact multiplier norm calculations.

## Problem statement

Fix $`1< p<\infty`$, $`p\ne2`$, and $`A=(a_{ij})\in\mathbb C^{n\times n}`$. Let $`\nu_m(A)`$ be the Schatten-$`p`$ induced norm of $`[X_{ij}]\mapsto[a_{ij}X_{ij}]`$ on $`m\times m`$ blocks. Must $`\sup_m\nu_m(A)`$ be attained at a finite $`m`$ for each $`A`$? Can the level depend only on $`n,p`$?

## Relevance

This asks if one exact finite optimization suffices to compute a multiplier’s completely bounded norm.

## References and status check

Arhancet (2026), Questions 9.1–9.2. [Hexagon 2612.00960v1](https://hexagonmath.org/pdf/2612.00960v1).

The construction rules out any polynomial universal bound in $`n`$. Compactness supplies uniform finite approximation for fixed sizes and tolerances.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A single symbol with no finite maximizing level

The proposed example starts from a synchronous game whose losing indicator $`\ell_{ia,jb}`$ has infimum zero for the loss $`\sum\ell_{ia,jb}\mathrm{tr}_k(P_{ia}P_{jb})`$ over finite projection partitions, without any finite zero. Here $`\mathrm{tr}_k`$ is normalized and $`\sum_aP_{ia}=I_k`$ for each question. See [Kim, Paulsen and Schafhauser, Theorems 3.6 and 4.5 and Corollary 4.4](https://arxiv.org/abs/1707.01016v1) and [Slofstra](https://arxiv.org/abs/1703.08618v2). Pad the question set to a power of two $`d`$, take a Walsh matrix $`(b_{ij})`$, and put

```math
w_{ia,jb}=\ell_{ia,jb}+M\mathbf1_{i=j,\ a\ne b},\qquad
A(t)_{ia,jb}=b_{ij}(1-t w_{ia,jb}).
```

For $`p>2`$ use $`Y_{ia,jb}=P_{ia}P_{jb}/(d k^{1/p})`$ and $`X_{ia,jb}=b_{ij}Y_{ia,jb}`$. Stacking $`P_{ia}/\sqrt d`$ gives an isometry, so $`Y`$ is $`k^{-1/p}`$ times a rank-$`k`$ projection. Walsh orthogonality yields $`\|X\|_p=d^{1/p-1/2}`$. Pairing $`A(t)\circ X`$ with $`Y^{p-1}`$ gives the lower bound $`1-(t/d^2)\sum w_{ia,jb}\mathrm{tr}_k(P_{ia}P_{jb})`$ on its norm. The added synchrony penalty vanishes for these inputs. Hence the supremum is at least $`d^{|1/2-1/p|}`$, using duality for $`p<2`$.

The crucial reverse argument proposes a single large integer $`M`$ and small rational $`t>0`$ giving strict inequality below this threshold at **every** finite level. It uses pinching at an even exponent, a first variation penalizing game loss and estimates of higher terms uniform in block size, followed by interpolation and duality. Those uniform estimates need further review. Choosing $`t`$ separately for each level would not give the desired fixed symbol. Compare [Huang, Sukochev and Tomskova](https://arxiv.org/abs/2608.20933) on strict separation from the scalar level.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-48 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
