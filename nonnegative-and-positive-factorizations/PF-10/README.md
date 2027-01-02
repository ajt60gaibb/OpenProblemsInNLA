# PF-10 — Does a five-by-four form need fourteen squares?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** SOS factorizations  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A witness must exclude every lower-rank matrix in an affine family of Gram matrices. Resolving this small format would test methods for certifying minimal lengths of bilinear decompositions.

## Problem statement

Is there a real polynomial in $`x\in\mathbb R^5,y\in\mathbb R^4`$ expressible as a sum of squares of bilinear forms $`x^TB_i y`$ that cannot be represented using thirteen such squares?

## Relevance

It asks for a sharp worst-case minimum rank of a PSD Gram matrix subject to the coefficients of a biform.

## References and status check

Qi and Ouyang conjecture, updated by Marín Muñoz, Qi and Ouyang (2026), abstract. [paper](https://karlesmarin.github.io/papers/bsr-m-four/).

The reported bounds are thirteen and fourteen. A search of structured weighted candidates narrows one construction strategy at [paper](https://karlesmarin.github.io/papers/z2m-weighted-5x4/).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The five-by-four length is already determined

Yi Xu and Liqun Qi report a negative answer in [*Exterior Squares, Inertia Bounds, and the Slope 8/3 of Four-Column Biquadratic Sums of Squares*, Theorem 2.1](https://arxiv.org/pdf/2612.34179v1). Their theorem states that every real five-by-four biquadratic sum of squares has length at most thirteen. Their §9 construction attains thirteen, so the claimed sharp value is $`\mathrm{BSR}(5,4)=13`$.

To compare definitions, a linear functional on $`\mathbb R^5\otimes\mathbb R^4`$ evaluated at $`x\otimes y`$ is exactly a bilinear form $`x^\top B y`$. A PSD Gram matrix of rank $`r`$ factors into $`r`$ squares, and any representation by $`r`$ squares yields a Gram matrix of rank at most $`r`$. Thus the stated upper bound excludes the requested witness. This is a check of the theorem's scope, with the proof itself pending independent review.

**Source.** [magna2645](https://github.com/magna2645) submitted the [PF-10 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
