# IE-43 — Conjugate gradients as the inner solver in SPIR

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Least squares  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Separate triangular solves perturb the effective operator at each step, complicating conjugacy estimates. A bound would support a simple inner iteration for stable sketched least squares.

## Problem statement

Let $`A`$ have full column rank with $`\kappa_2(A)u\ll1`$, where $`u`$ is roundoff. Let $`\widehat R`$ come from Householder QR of $`SA`$, with stable sketch application and distortion at most $`0.9`$ on $`\mathop{\mathrm{range}}\nolimits(A)`$. For $`M=\widehat R^{-\top}A^\top A\widehat R^{-1}`$, does ordinary floating-point CG from zero, applying the four factors separately, deliver $`\|\widehat y-M^{-1}c\|_2\lesssim\kappa_2(A)u\|c\|_2`$ for every $`c`$ within $`O(\log(1/u))`$ steps, with the dimension factors of §6?

## Relevance

The bound would justify a parameter-free least-squares solver with two refinement steps.

**Possible first step.** Track the residual gap when the four factors of the preconditioned matrix are applied separately in finite precision. The Lanczos result gives a benchmark.

## References and status check

Epperly, Meier & Nakatsukasa (2025 revision), Algorithm 3, §4.4 and (6.2). [*Fast randomized least-squares solvers can be just as accurate and stable as classical direct solvers*](https://arxiv.org/abs/2406.03468).

The authors prove stability for a Lanczos inner solver and leave the CG version as a conjecture. The target is forward accuracy of a well-conditioned preconditioned system under inexact applications, distinct from [IE-20](../../linear-systems-and-elimination/IE-20/README.md).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Proposed resolution — 30 December 2026

**Author:** Nima Sahraneshinsamani

A self-contained Telescoping-Lyapunov proof with explicit constants establishes forward accuracy of ordinary floating-point Hestenes–Stiefel CG from zero as the inner solver in SPIR across the full distortion range $`\eta\le0.9`$ ($`\mu=1/4`$, $`L=105`$, $`K=L/\mu=420`$), with no Greenbaum–Strakoš or `[MMS18]` dependency. Under the Theorem 8.2 hypothesis $`n\ge\log(1/(\kappa_2(A)u))`$, the $`k_* u`$ term is absorbed into the polynomial dimension factor, yielding $`\|\widehat x_{k_*}-M^{-1}c\|_2\lesssim\kappa_2(A)u\|c\|_2`$ within $`k_*=O(\log(1/u))`$ steps. Without $`n\ge\log(1/(\kappa_2(A)u))`$, the bound carries an explicit single logarithm in the $`u`$ term: $`O(\kappa_2(A)u+u\log(1/u))`$.

- **Repository (pinned commit):** [snima/ie43-spir-cg](https://github.com/snima/ie43-spir-cg/tree/62e63c0f633cea596f7af71b9de2d0d61300ca01)
- **Preprint / DOI:** [10.5281/zenodo.25800898](https://doi.org/10.5281/zenodo.25800898)
- **PDF paper:** [paper/ie43_spir_cg.pdf](https://github.com/snima/ie43-spir-cg/blob/62e63c0f633cea596f7af71b9de2d0d61300ca01/paper/ie43_spir_cg.pdf)
- **Lean 4 formalization:** `lean-ie43/` (`leanprover/lean4:v4.35.0`, Mathlib-only `Challenge.lean`, 3,641 lines, zero `sorry`, axioms `Classical.choice`, `Quot.sound`, `propext`). `lake build` exits `0` (`3327 jobs`); `scripts/check_boundary.py` and `scripts/negative_control.sh` pass.
