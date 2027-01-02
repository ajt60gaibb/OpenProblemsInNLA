# MI-49 — Can amplification increase a Schur norm by an unbounded factor?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Tensoring a strict separation can increase both norms at once. Controlling their relative growth would determine how much a scalar entrywise perturbation estimate loses on matrix blocks.

## Problem statement

For fixed $`1< p<\infty`$ with $`p\ne2`$, is the ratio of the largest block-amplified Schatten-$`p`$ multiplier norm to the ordinary one unbounded over nonzero finite symbols $`A=(a_{ij})`$ of all orders? Amplification replaces scalar $`x_{ij}\mapsto a_{ij}x_{ij}`$ by the same operation on arbitrary common-size matrix blocks, taking the supremum over sizes.

## Relevance

This would distinguish dimension-free scalar stability from stability under coupling to an auxiliary matrix space.

## References and status check

Arhancet (2026), Question 9.6 and Remark 8.11. [Hexagon 2612.00960v1](https://hexagonmath.org/pdf/2612.00960v1).

Strict separation is known, including order three for $`p=4`$. The family giving large attainment levels still has a bounded ratio. [arXiv 2609.29643](https://arxiv.org/abs/2609.29643)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Unbounded amplification and a prescribed comparison level

[Huang, Sukochev and Tomskova, Theorem 1.1 and Propositions 2.2 and 3.3](https://arxiv.org/pdf/2611.22111v2) report an affirmative answer. The key finite statement is (2.5). For $`p>2`$ their rectangular symbols indexed by $`N`$ have ordinary norm at most $`\sqrt2`$ and completely bounded norm at least $`N^{1/2-1/p}`$. Zero padding to a square preserves both norms by compression and extension. Schatten duality gives the range $`1< p<2`$ by conjugating symbols and using the conjugate exponent. The parameter $`N`$ need not be the symbol order. This records the preprint's claim and its scope pending a full proof audit.

The same conclusion extends to comparison with any fixed block size $`m`$. Write $`\nu_{m,p}`$ for the level-$`m`$ norm and $`\nu_{*,p}`$ for the supremum over levels. Permuting tensor factors makes the input an $`m\times m`$ array of scalar matrices, each a compression of the input. Embedding each output block separately and applying the triangle inequality gives $`\nu_{m,p}\le m^2\nu_{1,p}`$. Thus $`\nu_{*,p}/\nu_{m,p}`$ is still unbounded. Rational real and imaginary parts suffice by approximation, since the multiplier norm at every level changes by at most $`n^2`$ times the maximum entry perturbation for symbols of order $`n`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-49 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
