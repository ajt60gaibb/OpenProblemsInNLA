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

## Recovering the scalar symbol algebra from distance

A proposed strengthening starts with a surjective metric isometry and retains the ambient identity and inclusion of $`Z`$. Separability forces tight singular-value tails for every sequence, since otherwise its real multiples would be uncountably many points a fixed distance apart. Consequently multiplication is continuous modulo $`Z`$ by the singular-value product inequality. Completeness allows singular-value truncation by polynomial approximation to the multiplier $`\min(1,M/\sqrt t)`$ on expanding intervals in $`A^*A`$, using tightness outside. Bounded classes are therefore dense, as is the real span of unitary classes by writing a self-adjoint contraction $`H`$ as the real part of $`H+i(I-H^2)^{1/2}`$.

A key metric observation is that $`0,aU`$ have a unique midpoint for unitary $`U`$ and $`0< a<1`$. For a midpoint $`Y`$ use near-minimizing thresholds $`s,t`$ for $`Y,aU-Y`$ at each size. The right singular subspaces below these thresholds intersect in codimension fraction at most $`a-s-t+o(1)<1`$, forcing $`s+t\ge a`$. Thus both tend to $`a/2`$, and on the intersection of codimension $`o(N)`$ the parallelogram identity gives $`\|(Y-aU/2)v\|^2\le(s^2+t^2)/2-a^2/4=o(1)`$ for unit $`v`$. Conversely on the nonatomic symbol domain uniqueness forces modulus $`a`$ almost everywhere. For a minimizing threshold $`t< a`$, split the exceptional set equally, allocating the full symbol to one half, zero to the other and half the symbol elsewhere. Swapping halves gives a second midpoint. At $`t=a`$ any slack permits opposite small perturbations of the half-symbol.

After translation to fix zero the isometry $`G`$ is affine on each unitary line by dyadic subdivision, with unimodular slope. Separate affinity on $`B+sU+tV`$ cannot have a mixed term, since the first slope stays unimodular for every integer $`t`$. Density gives real linearity. Normalize $`G(I)=1`$ by multiplication and $`G(iI)=i`$ by conjugation on a measurable set, using the unimodularity of $`G(e^{it}I)`$.

For bounded self-adjoint $`H`$, expanding $`G(e^{itH})`$ and $`G(ie^{itH})`$ in measure gives $`G(iH)`$ imaginary and $`G(H)`$ real. Unimodularity of the images of all real unit-circle combinations then gives $`G(iH)=iG(H)`$. The quadratic term gives $`G(H^2)=G(H)^2`$. Polarization and density give a complex Jordan star isomorphism. For $`P=G^{-1}(1_E)`$ the Jordan identity $`[P,[P,X]]=0`$ follows from commutativity on the symbol side. Multiplying by $`P`$ on either side shows $`PX=PXP=XP`$. Simple approximation now gives multiplicativity. This proposed route still assumes saturation and the ambient unit, whose relation to the intended maximality condition needs review.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-73 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
