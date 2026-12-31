# RA-22: reflection and minimax reduction

**Date:** 30 December 2026. **Source:** AI-derived argument, checked locally by
the implementing agent. No independent referee, human endorsement, priority
claim, or full-catalog-target Lean verification is asserted.

The [canonical entry](../../randomized-and-low-rank-approximation/RA-22/README.md)
contains the complete short mathematical argument. The original problem is
Epperly and Webber, [arXiv:2605.19096v2, Conjecture 7.1(b) and Theorems
3.2–3.3](https://arxiv.org/html/2605.19096v2). Credit the authors for the
conjecture and sharp numerical bounds; the reflection reduction is AI-derived.

## What the kernel checks

[Reflection.lean](Reflection.lean) uses real finite matrices, the explicit
two-pass oracle, and squared Frobenius loss defined as the trace of the Gram
matrix. It proves:

- `decoder_reflection`: a symmetric idempotent fixing the sampled range
  yields an orthogonal reflection that leaves both observed matrices
  unchanged. The paired loss bounds the squared unsampled residual.
- `averaged_pair` and `average_to_worst`: measure preservation and Tonelli
  establish the risk comparison, using extended nonnegative integrals so
  infinite decoder risks are allowed.
- `decoder_to_projection`: the actual matrix oracle on the orthogonal group,
  with a right-invariant probability measure and independent sketch measure.
- `rank_left`, `tailSq_left`, `normalized_minimax` and
  `minimax_comparison`: rank and squared best rank-at-most-q approximation
  error (the infimum over all such matrices) are invariant; every decoder's
  worst-case normalized loss dominates the corresponding projector loss.

The last theorem assumes a probability law on the orthogonal group with
measurable multiplication and right invariance (provided by normalized Haar
measure in the mathematical proof), a jointly measurable decoder loss, a
symmetric idempotent fixing the sampled columns for every input and sketch,
and a positive finite squared rank-tail error. This suffices for the
projection onto the sampled range. The actual construction of that projector,
existence of the normalized Haar law, and tail positivity for q < r are
standard mathematical facts used in the written proof. The nonnegative
integrals and the rank-tail invariance are checked, not replaced by abstract
propositions. The real field is the catalog target; the complex extension is
only a written argument.

The sharp scalar lower bound for the projection estimator in Theorem 3.3
of the cited article is an external mathematical result, **not** a Lean
axiom or a proved Lean declaration here. The written proof combines it with
the new comparison. The matching upper bound similarly uses Theorem 3.2.
Thus the new argument is kernel-checked to the boundary described above,
but the entire original conjecture is not formally verified. The catalog
retains **Solution claimed** status pending full independent review.

## Reproduction

Use the existing pinned `lean-statements` Lake project in this repository:
Lean 4.33.1, Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`, and its committed manifest.
In a clean checkout:

```sh
cd lean-statements
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace Mathlib.LinearAlgebra.Matrix.Rank \
  Mathlib.LinearAlgebra.UnitaryGroup Mathlib.MeasureTheory.Group.Measure \
  Mathlib.MeasureTheory.Integral.Prod Mathlib.Tactic
lake env lean -DwarningAsError=true ../references/ra22-reflection-2026-12-30/Reflection.lean
```

See [local replay log](verification.log). All eight printed theorem axiom
closures contain only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, custom axioms or native decision procedure. This is a local
Lean kernel check, not a replay with the isolated Comparator harness or an
independent statement review.
