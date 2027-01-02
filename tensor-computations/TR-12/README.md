# TR-12 — Classification of perfect tensor formats with generic unique decomposition

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Rating rationale:** Extreme because excluding every further perfect identifiable format is a global classification problem; community importance comes from determining when generic tensor factors are uniquely recoverable at the dimension threshold.  
**Last checked:** 2026-09-10  
**Status:** Partially resolved  

## Statement

Let $`d\ge3`$, $`n_1,\ldots,n_d\ge2`$, and suppose the dimension-count value

```math
r_*={\prod_{i=1}^d n_i\over 1+\sum_{i=1}^d(n_i-1)}
```

is an integer. Such a format is called perfect. The conjecture asserts that a generic tensor in $`\bigotimes_{i=1}^d\mathbb C^{n_i}`$ has a unique minimal-length decomposition as a sum of rank-one tensors if and only if, after permuting factors, the format is

```math
(2,k,k)\ (k\ge2),\qquad(3,4,5),\qquad(2,2,2,3).
```

Generic means on a nonempty Zariski-open subset of the entire tensor space. Rank one means $`v_1\otimes\cdots\otimes v_d`$ with nonzero complex factors. Two decompositions are the same when their rank-one tensor summands agree after permutation; reciprocal rescalings within a summand create no new decomposition. No symmetry constraints are imposed.

## Relevance

This determines whether a decomposition algorithm can uniquely recover components of a generic tensor at the parameter-count threshold. The exceptional positive cases support explicit decomposition algorithms.

## References

1. J. D. Hauenstein, L. Oeding, G. Ottaviani, and A. J. Sommese, *Homotopy techniques for tensor decomposition and perfect identifiability*, J. reine angew. Math. 753 (2019), 1–22. [DOI](https://doi.org/10.1515/crelle-2016-0067); [primary preprint](https://arxiv.org/pdf/1501.00090), §1, equation (2) and Conjecture 1.3, p.3; Theorems 1.1–1.2 establish the two sporadic positive cases.
2. A. Massarenti, M. Mella, and G. Staglianò, *Effective identifiability criteria for tensors and polynomials*, J. Symbolic Comput. 87 (2018), 227–237. [Author PDF](https://www.iris.unict.it/retrieve/dfe4d22d-829e-bb0a-e053-d805fe0a78d9/Massarenti__Mella__Staglian%C3%B2_-_Effective_identi%EF%AC%81ability_criteria_for_tensors_and_polynomials.pdf), §1, discussion of the Hauenstein et al. generic-identifiability conjecture.

## Status check — 2026-09-10

Rechecked [Hauenstein et al., Theorems 1.1–1.2 and Conjecture 1.3](https://arxiv.org/pdf/1501.00090), and searched for later perfect-format classifications. The listed positive cases are proved, while exhaustiveness of the nonsymmetric list remains conjectural. The solved symmetric analogue does not imply this claim. No full resolution was located; the 2019 publication remains the latest explicit source checked for this exact classification.

## A divisibility test for perfect formats

Here is a proposed necessary condition over $`\mathbb C`$. Put $`h=1+\sum_{i=1}^d(n_i-1)`$, $`N=\prod_i n_i`$, $`r=N/h\in\mathbb N`$ with $`n_i\ge2`$ and $`d\ge3`$. If generic minimal decomposition is unique up to scaling and permutation, then

```math
s_i=n_i/\gcd(n_i,r)
```

are pairwise coprime. For example, in format $`(2(u+2),u(u+1),u(u+1))`$ with $`u\ge3`$ one has $`r=u^2(u+2)`$ and the last two values equal $`u+1`$.

**Proposed argument.** Generic uniqueness forces generic rank $`r`$ by dimension. Write each summand as $`x_j=\bigotimes_i v_{ij}`$ with all factors nonzero. Restrict to pairwise nonproportional summands. This open set is invariant under independent factor scalings and contains every minimal decomposition. Divide by the torus of scalings with product one per summand, then by label permutations. The first quotient is locally trivial by choosing nonzero coordinates and the second is free and étale. The resulting smooth space $`Z`$ maps birationally to affine tensor space by addition, using characteristic zero. The deleted subsets in the original parameter space have codimension at least two.

Suppose a prime $`p`$ divides both $`s_i,s_k`$. The function $`H=\prod_j(v_{ij})_1`$ has invariant divisor and thus defines a divisor downstairs, by local trivialization and étale descent. For each component whose image has codimension one take the irreducible polynomial defining the image. Divide $`H`$ by the pullback of each such polynomial to the corresponding multiplicity. This removes all divisors lying over codimension one. Indeed at the two generic points the corresponding discrete valuation rings coincide by domination and birationality, and a valuation has a unique center by separatedness.

All remaining zeros and poles lie on divisors contracted by addition. These lie in the singular differential locus, since an invertible differential gives an étale map locally. That locus is proper and preserved by the connected group of independent vector scalings and simultaneous changes of basis in each mode. Consequently its divisorial components are each preserved. In the original affine parameter space their closures are hypersurfaces, and the adjusted rational function factors as an integer power product of their equations up to a scalar, by unique factorization and the codimension-two deletion. Permutations preserve its divisor, so the exponents are constant on each label orbit of factors.

Each orbit product is multihomogeneous of degree $`a_l`$ per label in mode $`l`$, and invariant under $`\mathop{\mathrm{SL}}\nolimits_{n_l}`$ because that group has no nontrivial characters. The center gives $`n_l\mid r a_l`$, hence $`s_l\mid a_l`$. In particular $`a_i-a_k`$ is divisible by $`p`$. But scaling mode $`i`$ by $`t`$ and mode $`k`$ by $`t^{-1}`$ in just one summand scales the adjusted function by $`t`$, because every pullback from tensor space is unchanged. Its exponent cannot be divisible by $`p`$. This contradiction gives the test. It leaves the classification of the other formats open.

The step requiring particular scrutiny is the descent of the divisor and the elimination of all noncontracted components before applying the character argument.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-12 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
