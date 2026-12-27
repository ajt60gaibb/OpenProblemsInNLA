# TR-10 — Border Comon's conjecture over the complex numbers

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Rating rationale:** Extreme because equality of two secant-rank notions for all symmetric tensors remains a foundational tensor-geometry barrier; community importance concerns whether symmetry can be imposed without an approximation-rank penalty.  
**Last checked:** 2026-12-27  
**Status:** Lean verified  

## Statement

For every integer order $`d\ge3`$, dimension $`n\ge2`$, and symmetric tensor $`T\in\mathop{\mathrm{Sym}}\nolimits^d(\mathbb C^n)`$, is

```math
\underline R(T)=\underline R_{\mathrm{sym}}(T)?
```

Here $`R(T)`$ is the least number of summands in a decomposition $`T=\sum_{j=1}^r v_{j,1}\otimes\cdots\otimes v_{j,d}`$, with complex vectors. Symmetric rank restricts each summand to $`c_jv_j^{\otimes d}`$. The border rank $`\underline R(T)`$ is the least $`r`$ for which a sequence of tensors of rank at most $`r`$ converges to $`T`$ in the entrywise Euclidean topology. Symmetric border rank instead uses symmetric tensors of symmetric rank at most $`r`$.

## Relevance

This asks whether exploiting symmetry can increase the number of rank-one terms required for arbitrarily accurate approximation. It concerns the attainable accuracy of symmetric low-rank tensor models.

## References

1. T. Mańdziuk and E. Ventura, *Symmetrization maps and minimal border rank Comon's conjecture*, arXiv:2411.05721v2, 2026. [Full text](https://arxiv.org/html/2411.05721v2), §1, opening discussion and Conjecture 1.1; the general conjecture precedes the minimal-border-rank specialization. [Version record](https://arxiv.org/abs/2411.05721).
2. J. M. Landsberg, *Geometry and Complexity Theory*, Cambridge University Press, 2017. [Author text](https://people.tamu.edu/~jml/simonsclass.pdf), Conjecture 5.6.1.5, a three-factor formulation.

## Lean proof and verification evidence — 2026-12-27

**Negative resolution.** Minrui Xu constructs a concise symmetric cubic with rational entries in each dimension $`m\ge9215`$. Its ordinary complex border rank equals $`m`$, and its symmetric complex border rank is strictly greater than $`m`$ and at most $`4m`$. The example at $`m=9215`$ refutes the original equality and the minimal-border-rank specialization. Pullagurla’s earlier preprint reports counterexamples with ordinary border rank one above the flattening rank. [Xu, Theorem 1.1](https://doi.org/10.5281/zenodo.25659580) · [Pullagurla, Theorems 1 and 27](https://doi.org/10.5281/zenodo.25287230) · [Submission #484](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/484).

`TensorFrontiers.TR10.answer` negates the displayed universal equality. It takes the least natural budgets for entrywise convergence over the complex numbers. The ordinary factors vary by slot, and the symmetric approximants have arbitrary complex coefficients multiplying symmetric powers. Each sequence must converge in every coordinate. `TensorFrontiers.TR10.Concrete.ranks` gives the fixed rational example, and `TensorFrontiers.TR10.Stability.every_dimension` extends the separation to all the stated dimensions. [Pinned statement](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Lean/TensorFrontiers/TR10/Entrywise.lean) · [Scope review](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification/scope.md).

The catalog reviewed the statement and the public verification record. The Zenodo archive’s 223 source-file hashes match its manifest, and its target source and replay records match the pinned GitHub files. The author’s 26 December 2026 checks used Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All 206 project modules passed the regular and fresh kernel replays. The three declarations above use only `propext`, `Classical.choice`, and `Quot.sound`. [Pinned project](https://github.com/nuodeng33/open-math-lean-studies/tree/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers) · [Build](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification/build.txt) · [Kernel replay](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification/replay.txt) · [Fresh replay](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification/fresh.txt) · [Axioms](https://github.com/nuodeng33/open-math-lean-studies/blob/5426d63df8a6c18c9a47e2b3f93296ef161102e6/TensorFrontiers/Verification/axioms.txt).

To reproduce, start at the root of the pinned checkout with Python 3.11 or later and run

```
python3 -B TensorFrontiers/Verification/check_record.py
cd TensorFrontiers/Lean
lake exe cache get
python3 -B verify.py --fresh
```

## Status check — 2026-09-10

Rechecked [Mańdziuk–Ventura v2, §1 and the main theorems](https://arxiv.org/html/2411.05721v2), and searched for 2025–2026 proofs or counterexamples. The September 2026 revision explicitly leaves the general border conjecture open while proving minimal-border-rank subfamilies. Those are genuine portions of this universal target; Shitov’s counterexample to ordinary exact-rank Comon is a different statement. No full border-rank resolution was located.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
