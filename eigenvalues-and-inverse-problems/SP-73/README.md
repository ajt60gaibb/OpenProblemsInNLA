# SP-73 — Unitary uniqueness from an isometric GLT symbol map

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Generalized locally Toeplitz sequences  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** A metric identification controls distances to zero. Recovering the multiplicative structure and the ranks of coherent projections would clarify what can be inferred from a symbol alone.

## Problem statement

If a maximal star algebra of matrix sequences is isometrically equivalent to the measurable functions on $`D=[0,1]\times[-\pi,\pi]`$ with normalized Lebesgue measure, must one unitary sequence conjugate the entire algebra to the standard generalized locally Toeplitz (GLT) algebra? The answer depends on what structure the equivalence preserves.

## Status check

**Needs verification.** The following editorial argument is conditional. The exact hypotheses on the symbol map and maximality must be matched to the conjecture before assigning a resolution. No independent proof audit has been completed.

## An explicit reading

Write $`Z`$ for the zero-distributed sequences. Assume the algebra contains $`Z`$, the quotient is a star algebra, and the map from $`L^0(D)`$ onto that quotient is an isometric star isomorphism carrying $`1`$ to the class of the ambient identities. Assume the usual approximating-class distance, given by the limsup of $`\inf_{t\ge0}\{t+N^{-1}\#\{i:\sigma_i(A_N-B_N)>t\}\}`$. For symbols use $`\inf_{t\ge0}\{t+\mu(|f-g|>t)\}`$.

## Recover ranks without assuming spectral laws

Lift $`1_E`$ to a Hermitian sequence $`H`$. Since $`H^2-H`$ is zero-distributed, rounding each eigenvalue at $`1/2`$ gives projections $`P_N`$ with $`H-P\in Z`$. Away from any fixed neighborhood of $`\{0,1\}`$ the scalar error $`|x^2-x|`$ is bounded below. The distance of $`P`$ from zero is the limsup of its normalized ranks, which equals $`\mu(E)`$. The complementary projections represent $`1_{D\setminus E}`$ and give the opposite bound. Hence $`\mathrm{rank}(P_N)/N\to\mu(E)`$.

## Match finite partitions

Use nested dyadic partitions generating the measurable sets modulo null sets. For each fixed partition the representative projections have pairwise zero-distributed products. Make them orthogonal successively by compressing each to the complement of the preceding projections and rounding again. This changes them by zero-distributed sequences. Their ranks differ from the target cell masses times $`N`$ by $`o(N)`$, so moving $`o(N)`$ basis vectors gives any common rounded ranks summing to $`N`$. Repeat for the standard algebra and match orthonormal bases of corresponding cells.

## Pass to one sequence

For partition level $`j`$ choose a size threshold after which the unitary match has distance below $`1/j`$ at that size for every cell of every level up to $`j`$. Use increasing thresholds tending to infinity and at each size use the last eligible level. The match works on the dense simple functions and hence on the full quotient by isometry. Both algebras contain $`Z`$, so the equality lifts to sequences.

## A necessary distinction

A metric bijection alone need not be a star homomorphism. The ambient unit also matters. Keep GLT sequences at even orders and require zero distribution along odd orders. This saturated algebra still has an isometric symbol quotient via the even subsequence, yet contains no ambient identity and cannot be a conjugate of GLT. This illustrates the unit issue only. It does not establish maximality in the authors’ class, which must be specified separately.

## References

- S. Serra-Capizzano, [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544), Research Program 7, p. 15.
- V. Loi and S. Serra-Capizzano, *Uniqueness conjectures on maximal GLT star-algebras*, §§1–2, Conjecture 2 (2026 manuscript).

Related questions include [SP-72](../../eigenvalues-and-inverse-problems/SP-72/README.md) and [SP-74](../../eigenvalues-and-inverse-problems/SP-74/README.md).
