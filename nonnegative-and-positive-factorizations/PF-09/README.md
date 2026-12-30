# PF-09 — Five squares with separate permutation symmetry

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** SOS factorizations  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-30

**Rating rationale:** Averaging a Gram matrix over permutations can raise its rank. Controlling rank as well as symmetry is decisive for short certificates in this class of forms.

## Resolution (Lean-verified, negative) — 30 December 2026

Susie Lu's [pinned Lean proof](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample) shows that the answer is no. It gives a counterexample:

```math
f(x,y)=9\,\|x\|^2\|y\|^2-(x_1+x_2+x_3)^2\,(y_1+y_2+y_3)^2,\qquad x,y\in\mathbb R^3.
```

It is nonnegative and invariant under independent permutations of the $`x`$ and $`y`$ coordinates, and it is a sum of six squares $`(x^TB_j y)^2`$ but not of five. This disproves Conjecture 4.7 of Xu, Cui, and Qi.

The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3, and are verified in Lean.

### Lean proof and verification evidence

**Lean proof.** Folder [`pf09-counterexample/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample) of [`Susie-Lu/proofs-of-matrix-conjectures-in-lean`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean) at commit `8367506`, with Lean 4.34.1 and Mathlib `d13f23b7` (all dependencies pinned in `lake-manifest.json`).

- **Theorems:** `pf09_witness` is the result above. It implies `pf09_fiveSquares_false : ¬ FiveSquares`, where `FiveSquares` is this page's question stated in Lean. Both are in `PF09Proof/Final.lean` and take no hypotheses.
- **Statement correspondence:** [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample/LEAN_VERIFICATION.md) compares the Lean definitions with this page.
- **Reproduction:** run `./pf09-counterexample/verify.sh`. [`VERIFICATION.log`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample/VERIFICATION.log) records a successful run on 30 December 2026. The catalog did not rerun these checks.
- **Axioms:** `#print axioms` only reports `propext`, `Classical.choice`, and `Quot.sound` for both theorems. There is no `sorry` or `native_decide`.

## Problem statement

Is every real biquadratic form in $`x,y\in\mathbb R^3`$ that is nonnegative everywhere and invariant under independent permutations of the $`x`$ and $`y`$ coordinates a sum of at most five squares $`(x^TB_j y)^2`$?

## Relevance

This asks how much rank the symmetry saves in a positive Gram representation.

## References and status check

Xu, Cui and Qi (2025), Definition 4.1 and Conjecture 4.7. [*Sum of Squares Decompositions for Structured Biquadratic Forms*](https://arxiv.org/abs/2512.02734).

The paper proves existence of a sum of squares in this class. The length bound is stronger. Larger examples without the permutation symmetry do not rule it out.

The literature check through 30 December 2026 found no complete resolution of the stated target.
