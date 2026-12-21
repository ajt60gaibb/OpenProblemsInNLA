# TR-09 — Subquadratic overparameterization for iterative decomposition of smoothed tensors

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Rating rationale:** Extreme because a uniform convergence guarantee must handle arbitrary smoothed factors, random initialization and near-exact recovery below quadratic overparameterization; broad importance includes nonconvex optimization and machine learning.  
**Status:** Lean verified

**Last checked:** 2026-12-21

## Resolution — 20 December 2026

**Lean verified.** Ezzeri Esa, [*Finite termination of block alternating least squares for smoothed tensors at linear width*](../../references/esa-tr09-2026-12-20/preprint.pdf),
Theorem 1 (p. 1; proof pp. 3–16), answers the question for arbitrary base factors. For every $`r\ge2`$,
$`n\ge r+1`$ and $`\rho>0`$, a block ALS of width $`k=11r`$, started from a fixed axis frame with fair random
signs, returns $`k`$ summands with zero residual after exactly $`66r-4`$ block solves; for $`r=1`$ width one and
three solves suffice. One null set of smoothed draws serves every sign string: the smoothing event has probability
one, and the conditional success probability on it is one. Each solve minimizes the full squared residual over every
entry of the selected columns of one mode, with an injective design, a unique minimizer and a strictly smaller
residual; there are no restarts. Every execution, on every input tensor and sign string and including failed runs,
uses at most $`10^7(n+1)^5(r+1)^4`$ exact real operations and comparisons, independent of $`\varepsilon`$ and
$`\rho`$. So $`k(r)=11r=o(r^2)`$ and $`n_0(r)=r+1`$, and the same run meets every $`0<\varepsilon<1`$; Section 9
(p. 16) takes the conditions one at a time.

A column moving in one plane of the tensor forces other columns of its block to compensate on a third slice
(Sections 4 and 6). Two cycles return the moving factors to their start but leave the compensating columns behind
(Section 5, Lemma 8); their products sample a matrix polynomial of degree $`2r-2`$, and the last block fits every
residual slice in their span (Section 7, Lemmas 10–12). Genericity reduces to finitely many polynomial conditions,
each shown not identically zero, those along the trajectory by one explicit witness input (Section 8, Lemmas 13–14).
The theorem is about exact real arithmetic: it gives no
bit-complexity or finite-precision guarantee, and for $`r\ge2`$ the $`11r`$ returned summands need not be the
hidden ones (Section 10).

The written argument passed two informal AI audits. A line-by-line review of the source manuscript found one error,
in the genericity witness; the corrected witness was re-checked and found correct. A line-by-line referee review of
the paper found no issue. There has been no external human peer review. The ratings shown are historical.
[Preprint, audits, source files and AI disclosure](../../references/esa-tr09-2026-12-20/README.md).

Aditya Reddy Pullagurla, [*Four alternating least-squares updates almost surely fit tensors with Gaussian-perturbed
factors*](https://doi.org/10.5281/zenodo.25313256) (Zenodo, 17 December 2026), reports a separate answer for arbitrary
bases under Gaussian smoothing: four ALS updates of whole factor matrices at width $`8r-1`$, for $`r\ge1`$ and
$`n\ge\max(2,r)`$, from specified input-independent coordinate starts, with a prescribed choice among tied
least-squares minimizers (Theorems 1 and 11). For $`r\ge2`$ and $`n\ge r`$, Theorem 9 gives three whole-factor
updates at width $`2r-1`$ with a residual-dependent first tie choice. In the four-update method the third update
leaves the fitted tensor unchanged; in Esa's theorem every block solve has a unique minimizer and strictly lowers
the loss. Section 1 of Esa's preprint discusses these results and related December preprints by
[512 Lab](https://doi.org/10.5281/zenodo.25391194) and [Xiang Li](https://doi.org/10.5281/zenodo.25108136).

## Lean proof and verification evidence

Added 20 December 2026. The public Lean repository is
[`savarin/NLA-TR-09-smoothed-tensor-decomposition`, revision `c9898e4`](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/tree/c9898e4531edc568fda0b044603ca318f0f9f03d),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/blob/c9898e4531edc568fda0b044603ca318f0f9f03d/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/blob/c9898e4531edc568fda0b044603ca318f0f9f03d/lake-manifest.json).

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/blob/c9898e4531edc568fda0b044603ca318f0f9f03d/lean/Challenge.lean), which imports only mathlib.
The result declaration, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/blob/c9898e4531edc568fda0b044603ca318f0f9f03d/lean/Solution.lean), is

- `Result.main_theorem`

Its correspondence with the original target:

- **Input.** For every $`r\ge1`$, $`n\ge r+1`$, real base factors `base` and $`\rho>0`$, `smoothedLaw base rho`
  is the product (`Measure.pi`) of mathlib's `gaussianReal` at each base entry with variance $`\rho^2/n`$, and
  `inputTensor` forms $`T=\sum_j a_j\otimes b_j\otimes c_j`$ from the draw. Every $`\rho>0`$ is allowed, in
  particular $`\rho=r^{-q}`$.
- **Algorithm.** `execute r T s` is the whole method as a program. The initializer `initial r s` uses only $`n`$,
  $`r`$ and the sign bits `s`, and the schedule `schedule r` only $`r`$; the input enters only through $`T`$. Each
  block forms the normal equations of the full squared residual over every entry of its selected columns and solves
  them by Gauss–Jordan elimination with the first nonzero pivot. The run stops at zero residual and fails on a
  missing pivot, on a step that does not lower the residual, or on a positive residual at the end; there are no
  restarts.
- **Cost.** A counter rises by one at every real addition, subtraction, multiplication, division, equality test
  and order test; `arithmeticBound n r` is $`10^7(n+1)^5(r+1)^4`$.
- **Assertion.** `main_theorem`: every execution, on every tensor and sign string, costs at most
  `arithmeticBound n r`; and some measurable `N` has `smoothedLaw base rho N = 0`, such that for every draw outside
  `N` and every sign string the run succeeds with `solveCount r + 1` states, from `initial r s` to residual zero,
  each step the scheduled block with an injective design (`designInjective`), its unique minimizer
  (`uniqueMinimizer`) and a strictly smaller residual. Here `width r` is $`11r`$ and `solveCount r` is $`66r-4`$
  for $`r\ge2`$; both are $`1`$ and $`3`$ for $`r=1`$.

The question's probability $`1-o_r(1)`$ and inverse-polynomial conditional success are both strengthened to one,
and relative accuracy $`\varepsilon`$ to exact recovery; the dimension threshold is $`n_0(r)=r+1`$. No assumption
beyond the original target's is added. Claude Opus 5.5 compared these definitions and quantifiers with the
question in two statement reviews before the proof began.

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `uv run scripts/check_boundary.py`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels; `LOCAL=1` outside Linux)
- `bash scripts/negative_control.sh` (must reject the statement with a final residual of 1 in place of 0)

The local verification record is
[`verification/2026-12-20-0f05ac2/`](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/tree/c9898e4531edc568fda0b044603ca318f0f9f03d/verification/2026-12-20-0f05ac2)
in the repository: on 20 December 2026, on macOS, a build with the project's outputs removed first (8,155 jobs),
the boundary check, Comparator with both kernels and the negative control all passed; the Lean sources, Lake files, toolchain, Comparator configuration and proof-check scripts are unchanged between
`0f05ac2` and the cited `c9898e4`. The public verification
record is GitHub Actions run [50909449549](https://github.com/savarin/NLA-TR-09-smoothed-tensor-decomposition/actions/runs/50909449549) on revision `c9898e4`,
21 December 2026, 22:00:49–22:08:30 UTC: the build completed (8,155 jobs), the boundary check passed all five checks,
and the transitive axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for the declaration.
No `sorry`, custom axiom or native execution supports the theorem. This update relies on those records; the
catalog did not rerun the checks. The repository is queued for submission to the Palomar registry.
[AI disclosure](../../references/esa-tr09-2026-12-20/README.md#ai-disclosure).

## Partial resolution — 29 November 2026

For $`n\ge r^{72}`$, take three arbitrary unknown orthonormal frames in
$`\mathbb R^n`$. In each mode the base matrix may be an arbitrary
nonnegative scalar multiple of that frame with a columnwise perturbation
of norm at most $`r^{-35}`$ before scaling. The scales may differ by mode,
and the class includes zero bases. Under the stated Gaussian smoothing
for any fixed $`q>0`$, random-start ALS with $`k=r`$ achieves every requested
relative accuracy in polynomial arithmetic time. For all sufficiently
large $`r`$, the smoothing event has probability at least $`1-240r^{-10}`$,
and the conditional success probability on that event is at least
$`1-r\exp(-r^5)`$. The initializer and updates are independent of the unknown
orientations and scales except through the input tensor in the updates.

The procedure uses polynomially many random single-slot trials on each
successive residual, then full-mode cyclic ALS on the retained slots.
Each trial begins from a zero term, so its initial pair can be installed
by two flat least-squares blocks. The updates of a retained slot are
least-squares minimizers of the full-width residual. The proof covers
the nearly orthogonal subclass above. Arbitrary base matrices remain open.
[Algorithm, convergence proof, and prior work](random-start-orthogonal.md).

## Supporting results — 2026-09-13

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) gives [local ALS rates and a separate algebraic comparator](../../references/holden-tr09-2026-09-13/report.pdf). Theorem 4.1 and Corollary 4.2 prove a derivative bound and pointwise local convergence for a specified mixed-block ALS cycle when two normalized factor Gram matrices are close to identity. Theorem 5.1 supplies a smoothing event for two orthogonal base modes. Theorem 7.1 gives exact $`2r-1`$-term algebraic recovery under its stated rank and noncollinearity assumptions.

The September submission supplies local convergence results and an algebraic comparator. Its local results do not quantify entry from an input-independent random start, and the comparator uses a different algorithmic model. The supporting proofs passed a separate [independent informal Codex AI-agent review](../../references/holden-tr09-2026-09-13/independent-review.md). [Authorship, verified affiliation and provenance](../../references/holden-tr09-2026-09-13/README.md).

## Problem statement

Given $`n\ge r`$, take arbitrary base factors $`\bar A,\bar B,\bar C\in\mathbb R^{n\times r}`$, and form $`A,B,C`$ by adding independent Gaussian entries of variance $`\rho^2/n`$, where $`\rho=r^{-q}`$ and $`q>0`$ is fixed. The input is

```math
T=\sum_{j=1}^{r}a_j\otimes b_j\otimes c_j.
```

Does there exist $`k(r)=o(r^2)`$, a polynomial lower bound $`n_0(r)`$, and an explicitly specified ALS or gradient-descent method, initialized randomly, such that for every $`n\ge n_0(r)`$ and $`0<\varepsilon<1`$ it returns $`k`$ summands with

```math
\left\|T-\sum_{i=1}^{k}x_i\otimes y_i\otimes z_i\right\|_F
\le\varepsilon\|T\|_F
```

using polynomially many exact real arithmetic operations in $`n,r,\log(1/\varepsilon)`$, with probability $`1-o_r(1)`$ over the once-drawn smoothed input and at least inverse-polynomial conditional success over initialization? Update rules, initialization, and permitted restarts must be specified. Initial factors must be sampled independently of the input and its unknown factors, apart from an explicitly specified scalar scale normalization and dependence on $`n,r,\rho,\varepsilon`$. The method must optimize the squared residual by alternating block least squares or gradient steps; substituting an algebraic tensor-recovery algorithm does not answer the question. The base-factor quantifier must be preserved rather than replaced by assumptions about the successful trajectory.

## References

Dionysis Arvanitakis, Vaidehi Srinivas, and Aravindan Vijayaraghavan, [*Open Problem: How Much Overparametrization Is Needed for ALS in Tensor Decomposition?*](https://proceedings.mlr.press/v336/arvanitakis26a.html), COLT 2026, PMLR 336, 7105–7110, §2, Open Problem 2 and the following probability clarification. Zhang et al., [*VALG: An Agentic System for ML Theory Research and Demonstrations on COLT 2026 Open Problems*](https://arxiv.org/html/2608.13060v1), §4.1.1, Theorem 4.1 and Discussion.

## Status check — 2026-09-10

Rechecked the [COLT 2026 problem](https://proceedings.mlr.press/v336/arvanitakis26a.html) and [VALG, §4.1.1](https://arxiv.org/html/2608.13060v1), and searched for subquadratic ALS resolutions. VALG explicitly reports only partial progress, with $`k=\Theta(r^{5/3}(\log r)^{5/2})`$, adding scale, interference, balance, smoothing and dimension assumptions and using a proposal/landing/ALS pipeline. It is not a verified solution under every initialization and update convention displayed here; arbitrary base factors remain the decisive unresolved quantifier. No full resolution was located. The source informally motivates well-conditioned factors, but its displayed smoothed model permits arbitrary base factors; this entry preserves that quantifier.

