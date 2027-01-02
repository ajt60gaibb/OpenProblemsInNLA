# SP-74 — Unitary uniqueness for block, multilevel and reduced GLT algebras

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Generalized locally Toeplitz sequences  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** Scalar eigenvalue matching cannot track the relative positions of block matrix units. A common choice of coordinates would transfer a symbol calculus across multilevel grids and restricted domains.

## Problem statement

For fixed $`r,d`$, does a maximal generalized locally Toeplitz (GLT) star algebra with alternative generators, or one with an isometrically equivalent symbol algebra, agree with the standard GLT algebra up to one common unitary conjugation at every size for $`r\times r`$ measurable symbols on $`D=\Omega\times[-\pi,\pi]^d`$? Take $`\Omega=[0,1]^d`$ or a bounded Jordan-measurable domain of positive measure. Match the actual matrix sizes in the two algebras and take the limit as $`\min_i n_i\to\infty`$. Here $`Z`$ denotes the sequences with empirical singular-value law tending to a point mass at zero.

## Status check

**Needs verification.** The following editorial argument is conditional. The exact hypotheses on the symbol map and maximality must be matched to the conjecture before assigning a resolution. No independent proof audit has been completed.

## What changes for blocks

Scalar partition projections do not encode matrix multiplication within a block. Under the saturated unital isometric star-isomorphism assumptions in [SP-73](../../eigenvalues-and-inverse-problems/SP-73/README.md), use nested finite algebras of step functions taking values in $`M_r(\mathbb C)`$. Assume the symbol distance of a projection from zero is its integrated normalized rank, as for the singular-value metric. Normalize the measure of $`D`$ to one.

## Lift the matrix units

For one finite partition, let $`e_{ab}^{E}=1_E e_{ab}`$ be the matrix units on a cell $`E`$. As in [SP-73](../../eigenvalues-and-inverse-problems/SP-73/README.md), replace their diagonal representatives by mutually orthogonal projections $`P_{Ea}`$ of normalized rank tending to $`\mu(E)/r`$. At size $`N`$ give all $`r`$ projections for one cell the same rank $`\lfloor N\mu(E)/r\rfloor`$. This costs only $`o(N)`$ dimensions for fixed partition. Leave the remaining $`o(N)`$ directions unused in both models.

## Recover coherent off-diagonal factors

For each cell lift $`e_{a1}^{E}`$ and compress the lift to a map $`T`$ from $`P_{E1}`$ to $`P_{Ea}`$. This represents the same class by the matrix-unit relations. Now $`T^*T-P_{E1}\in Z`$. The two ranges have equal dimension, so replacing the singular values of this map by one gives an isometry $`V_a`$ between them, differing from $`T`$ by a zero-distributed sequence. Use $`V_1=P_{E1}`$. The products $`V_aV_b^*`$ are exact matrix units and represent all the required classes simultaneously.

## Conjugate and exhaust

The two finite models have equal multiplicities on every cell. Send an orthonormal basis of the first range to its counterpart and transport it using the $`V_a`$. Extend on the unused directions. The diagonal selection in [SP-73](../../eigenvalues-and-inverse-problems/SP-73/README.md) applies to the finite matrix units, with thresholds in $`\min_i n_i`$. Simple matrix functions are dense. The reduced case uses the same argument on the restricted probability space. No special geometry of the grid enters after the two size sequences agree.

## Scope of this argument

This addresses the full symbol-quotient reading. To use it for an axiomatic formulation one must check the range, the quotient metric, the ambient identity and closure under zero-distributed perturbations. It gives no fast or sparse construction of the conjugating unitaries. For the reduced framework see Barbarino, §§2 and 4. [arXiv 2010.03492](https://arxiv.org/abs/2010.03492)

## References

- S. Serra-Capizzano, [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544), Research Program 7, p. 15.
- V. Loi and S. Serra-Capizzano, *Uniqueness conjectures on maximal GLT star-algebras*, §3, block, multilevel and reduced settings (2026 manuscript).

Related questions include [SP-72](../../eigenvalues-and-inverse-problems/SP-72/README.md) and [SP-73](../../eigenvalues-and-inverse-problems/SP-73/README.md).

## Fixed block sizes and multiple indices

A block-specific step concerns a possible reversal of multiplication. Suppose one has obtained a unital isometric complex Jordan star isomorphism $`T`$ from the full symbol space onto the sequence quotient. For any scalar indicator, its image $`P`$ satisfies $`[P,[P,X]]=0`$ for every $`X`$, an identity expressible using Jordan products. Since $`P^2=P`$, multiplication on either side by $`P`$ shows that $`P`$ is central. Thus $`T(gf)=T(gI)T(f)`$ for scalar $`g`$ by simple approximation. This argument also identifies central projections in the reverse direction.

For constant units define $`P_i=T(e_{ii})`$, $`X_{ij}=T(e_{ij})`$. The $`P_i`$ are orthogonal and sum to the identity. For $`i\ne j`$ the Jordan relations give

```math
X_{ij}=u_{ij}+v_{ji},\qquad
u_{ij}=P_iX_{ij}P_j,\qquad v_{ij}=P_iX_{ji}P_j.
```

Compressing $`X_{ij}^2=0`$ and $`X_{ij}X_{ji}+X_{ji}X_{ij}=P_i+P_j`$ gives $`u_{ij}v_{ji}=v_{ij}u_{ji}=0`$ and $`u_{ij}u_{ji}+v_{ij}v_{ji}=P_i`$. These latter summands are complementary projections. For distinct indices $`u_{ij}u_{jk}=u_{ik}`$ and similarly for $`v`$ by the Jordan product. Hence the range projection $`u_{ii}=u_{ij}u_{ji}`$ is independent of $`j\ne i`$ by mutual range inclusion, with only one choice for $`r=2`$. Setting $`v_{ii}=P_i-u_{ii}`$ gives two mutually annihilating systems of matrix units.

Their diagonal sums are central since they commute with both constant units and scalar symbols. Their preimages define a partition $`D_+,D_-`$. The map $`f\mapsto T(1_{D_+}f+1_{D_-}f^\top)`$ now preserves multiplication and distance, since transposition reverses products and preserves singular values. This supplies the orientation correction for the matching argument above. Deriving the initial Jordan isomorphism from the precise axioms remains a separate step.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-74 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
