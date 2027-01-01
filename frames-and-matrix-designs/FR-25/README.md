# FR-25 — Can a local maximum of entrywise one-norm fail to be flat?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Unitary optimization  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Necessary stationarity conditions must distinguish flat matrices from nonglobal critical points with degenerate curvature. The answer would clarify when local optimization can construct unitary designs reliably.

## Problem statement

If $`U`$ locally maximizes $`\sum_{ij}|U_{ij}|`$ on the complex unitary group $`U(n)`$, must $`|U_{ij}|=1/\sqrt n`$ hold throughout?

## Relevance

This would rule out suboptimal local maxima in a simple optimization method for finding complex Hadamard matrices.

## References and status check

Banica and Nechita (2017), p. 5, Almost Hadamard Conjecture. [*Almost Hadamard matrices with complex entries*](https://arxiv.org/abs/1702.02220).

**Editorial formulation.** Recent analysis and numerical tests in low orders still describe this as conjectural. [Hexagon 2611.00632v1](https://hexagonmath.org/pdf/2611.00632v1)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A nonflat local maximum on the unitary group

The note proposes an order-nine counterexample to Banica and Nechita’s Conjecture 4.2. The predicted local maximum lies in $`(26.97,26.991)`$, below the flat value $`27`$. The integer arrays specify the center of a neighborhood. The rounded matrix by itself need not even be unitary.

Introduce a phase matrix $`S`$, $`|S_{ij}|=1`$, and maximize $`J(U,S)=\mathrm{Re}\,\mathrm{tr}(U^*S)`$ jointly. Simultaneous diagonal row and column phases let us fix the first row and column of $`S`$ to ones. For approximate bases $`V,P`$, consider

```math
f(K,T)=-J(Ve^K,P\circ e^{iT}_{\mathrm{entrywise}}),\qquad
\|(K,T)\|^2=\|K\|_F^2+\|T\|_F^2,
```

where $`K^*=-K`$ and $`T`$ is real with zero first row and column. In these 145 coordinates [the exact verifier](verify.py) checks both Frobenius defects $`\|V^*V-I\|_F`$ and $`\||P|^{\circ2}-\mathbf1\mathbf1^T\|_F`$ are at most $`10^{-14}`$, $`\min|V_{ij}|>0.30`$, $`26.98< J(V,P)<26.99`$, and $`\|df(0)\|\le2\cdot10^{-14}`$. A rerun of the submitted fraction-free elimination gave 145 positive leading principal minors for a positive multiple of $`H-10^{-4}G`$, with $`H`$ the Hessian at zero and $`G`$ the Gram matrix of the coordinate directions.

Passing to the unitary polar factor of $`V`$ and entrywise phases of $`P`$ moves each base by at most $`10^{-14}`$ in Frobenius norm. Bilinearity then bounds the new gradient by $`3\cdot10^{-13}`$ and the Hessian loss by $`6\cdot10^{-13}`$ in the stated metric. A third derivative bound of $`216`$ follows by distributing three derivatives between the two factors in $`2^3`$ ways. The exponential derivative on skew-Hermitian arguments has operator norm at most one on unit directions by its simplex integral, giving a Frobenius bound of $`3`$ for the first factor and $`9`$ for the second. On the radius-$`10^{-7}`$ ball the Hessian therefore dominates $`7\cdot10^{-5}G`$. The positive quadratic term on the boundary exceeds the linear error, yielding a strict interior minimum on the slice. The objective moves by at most $`54\cdot10^{-7}`$ plus the base correction.

All entries stay nonzero. Undoing the phase normalization preserves $`J`$, and local maximization in each phase forces $`S_{ij}=U_{ij}/|U_{ij}|`$. This choice varies continuously, transferring local maximality to the entrywise one-norm. Strictness is only modulo diagonal phases. The finite check concerns the certificate inequalities. The analytic transfer is an informal argument.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-25 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
