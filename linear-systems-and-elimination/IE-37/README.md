# IE-37 — Does the last factor capture growth for random butterflies?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized elimination  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The angle recursion is explicit, but the two children can undergo different pivot histories. Equality would allow a growth diagnostic from the final factor alone for this family of structured transforms.

## Problem statement

Build an order $`2^m`$ real orthogonal butterfly $`B`$ from leaves $`[1]`$, with each internal node $`(R(\theta)\otimes I)\mathop{\mathrm{diag}}\nolimits(B_1,B_2)`$, independent half-size children and independent uniform planar rotation angles on $`[0,2\pi)`$. In exact partial pivoting, does the largest absolute entry across the input and every intermediate Schur complement almost surely equal $`\|U\|_{\max}`$ for the final upper triangular factor?

## Relevance

The upper triangular factor and the largest input entry would certify element growth for a practical random preconditioner.

**Possible first step.** For small recursion depths, compare every intermediate maximum with the final upper factor. A strict violation away from pivot ties would persist on an open set of angles.

## References and status check

Gunawan, Peca-Medlin & Zhong (2026), §4.1, Conj. 2. [*Random permutations using GEPP*](https://arxiv.org/abs/2610.10481).

The simple case repeats the same child and has a closed formula. Experiments support the claim with independent children, where the row operations on the trailing block depend on the other child.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed order-128 butterfly has a Schur complement after 15 eliminations whose entry in the original position $`(32,65)`$ exceeds $`\|U\|_{\max}`$ in magnitude. The construction tracks the preserved sum of rows 16 and 32 in that column. Perturbing the boundary rotations preserves the strict gap and makes every pivot unique, giving a positive-probability event for independent uniform angles.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
