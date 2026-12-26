# MI-02 — Bourin's crossed-Heinz inequality

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2026-12-21

**Rating rationale:** A longstanding sharp bound for all unitarily invariant norms remains beyond the known interpolation range; it would strengthen matrix-power and matrix-mean estimates.

## Resolution — 20 December 2026

**Lean verified.** Ezzeri Esa, [*A crossed power inequality for all unitarily invariant norms*](../../references/esa-mi02-2026-12-20/paper.pdf),
Theorem 1 (p. 1; proof pp. 2–7), proves the inequality for positive definite matrices of every order, every
$`t\in[0,1]`$ and every unitarily invariant norm. With $`q=\max(t,1-t)`$, Esa's preprint also proves the stronger
chain of weak majorizations

```math
s\Bigl(\frac{A^tB^{1-t}+B^tA^{1-t}}{2}\Bigr)\prec_w\lambda\Bigl(\Bigl(\frac{A^q+B^q}{2}\Bigr)^{1/q}\Bigr)\prec_w\lambda\Bigl(\frac{A+B}{2}\Bigr),
```

and extends both conclusions to positive semidefinite inputs for $`0< t<1`$. The main step is a rational inequality
(Section 2). A dilation writes its left side as a product with a Hermitian factor; a convex function whose
derivative matches the remaining weights (Section 4) turns a trace inequality, proved through a sign symmetry of a
logarithm (Section 3), into every Ky Fan sum (Section 5).

The written argument passed two informal AI audits of an earlier draft: a line-by-line referee review and a
mathematics check that re-derived five steps; neither found an issue. There has been no external human peer review.
The ratings shown are historical.
[Paper, audits, source files and AI disclosure](../../references/esa-mi02-2026-12-20/README.md).

Yulong Tian and Jinli Xu give a separate proof in
[*A proof of Bourin's crossed-Heinz conjecture*, Theorem 1.1](https://arxiv.org/html/2611.35532v3#S1)
(arXiv:2611.35532, first submitted 26 November 2026, revised 12 December 2026). Their result covers positive
semidefinite complex matrices of every order, every unitarily invariant norm and every $`0< t<1`$; for positive
definite inputs the two endpoints give equality. The Lean proof below accompanies Esa's preprint.

## Lean proof and verification evidence

Added 20 December 2026. The public Lean repository is
[`savarin/NLA-MI-02-crossed-heinz-inequality`, revision `da48e53`](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/tree/da48e53bc7c28fc2ebb409d1218fc8960aeefd29),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/blob/da48e53bc7c28fc2ebb409d1218fc8960aeefd29/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/blob/da48e53bc7c28fc2ebb409d1218fc8960aeefd29/lake-manifest.json).

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/blob/da48e53bc7c28fc2ebb409d1218fc8960aeefd29/lean/Challenge.lean), which imports only mathlib.
The result declaration, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/blob/da48e53bc7c28fc2ebb409d1218fc8960aeefd29/lean/Solution.lean), is

- `Result.main_theorem`

Its correspondence with the original target:

- **Matrices.** Complex $`n\times n`$ matrices for every $`n\ge1`$, positive definite in mathlib's sense
  (`Matrix.PosDef`), and every real $`t`$ in the closed interval $`[0,1]`$.
- **Powers.** `CFC.rpow A t` is mathlib's continuous functional calculus: it applies $`x\mapsto x^t`$ to the
  eigenvalues of a positive definite matrix, and exponent zero gives the identity.
- **Norms.** `UnitarilyInvariantNorm n` is any real function on complex $`n\times n`$ matrices that is
  nonnegative, zero exactly at zero, subadditive, absolutely homogeneous over the complex scalars and unchanged by
  left and right multiplication by unitary matrices. No normalization or submultiplicativity is assumed, and the
  theorem holds for every such norm.
- **Assertion.** `main_theorem`: $`N(A^tB^{1-t}+B^tA^{1-t})\le N(A+B)`$. This is the original question as
  stated, answered yes.

The weak-majorization chain for the full interval and the semidefinite extension are paper results. Neither is
part of `Result.main_theorem`. No assumption beyond the original target's is added. Claude Opus 5.5 compared these definitions and quantifiers with the question.

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `uv run scripts/check_boundary.py`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels; `LOCAL=1` outside Linux)
- `bash scripts/negative_control.sh` (must reject the statement with its right side halved)

The local verification record is
[`verification/2026-12-19-e33bb36/`](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/tree/da48e53bc7c28fc2ebb409d1218fc8960aeefd29/verification/2026-12-19-e33bb36)
in the repository: on 19 December 2026, on macOS, a build with the project's outputs removed first (6,963 jobs),
the boundary check, Comparator with both kernels and the negative control all passed; the Lean sources, Lake
files, toolchain, Comparator configuration and check scripts are unchanged between `e33bb36` and the cited
`da48e53`. The public verification
record is GitHub Actions run [50712419668](https://github.com/savarin/NLA-MI-02-crossed-heinz-inequality/actions/runs/50712419668) on revision `da48e53`,
21 December 2026, 02:10–02:16 UTC: the build completed (6,963 jobs), the boundary check passed all five checks,
and the transitive axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for the declaration.
No `sorry`, custom axiom or native execution supports the theorem. This update relies on those records; the
catalog did not rerun the checks. The repository is queued for submission to the Palomar registry.
[AI disclosure](../../references/esa-mi02-2026-12-20/README.md#ai-disclosure).

## Problem statement

For every integer $`n\ge1`$, positive definite $`A,B\in\mathbb C^{n\times n}`$, real $`t\in[0,1]`$, and unitarily invariant norm $`|||\cdot|||`$, is

```math
|||A^tB^{1-t}+B^tA^{1-t}|||\le|||A+B|||?
```

Powers use the spectral functional calculus. A norm is unitarily invariant when $`|||UXV|||=|||X|||`$ for all unitary $`U,V`$. The positive definite formulation avoids ambiguity at exponent zero; for $`0< t<1`$ it includes the positive semidefinite case by continuity.

## Why it matters

This asks for a sharp bound on noncommuting products of fractional matrix powers. Bounds of this kind support analysis of positive definite matrix computations and the comparison of matrix means.

## References

1. J.-C. Bourin, *Matrix subadditivity inequalities and block-matrices*, International Journal of Mathematics 20(6) (2009), 679–691; the crossed-Heinz question. [Preprint](https://arxiv.org/abs/0805.1954), [DOI](https://doi.org/10.1142/S0129167X09005509).
2. F. Kittaneh and É. Ricard, *On a question of Bourin*, Linear Algebra and its Applications 710 (2025), 356–362; central parameter interval. [DOI](https://doi.org/10.1016/j.laa.2025.02.004).
3. T. Zhang, *Bourin-type inequalities for $`\tau`$-measurable operators in fully symmetric spaces*.  
   arXiv:2602.00358v1 (30 January 2026), §1, equation (1.3), Theorem 1.3. [Primary text](https://arxiv.org/html/2602.00358).

## Status check — 2026-09-10

The bound with constant one is proved for $`t\in[1/4,3/4]`$; the endpoints $`0,1`$ are immediate for positive definite matrices. The displayed assertion remains unresolved in the two outer open intervals. The latest 2026 source gives a larger explicit constant there. Searches included `Bourin crossed Heinz conjecture 2026`, `On a question of Bourin Kittaneh Ricard`, and `Bourin inequality proof counterexample 2025 2026`. No resolution of the remaining norm inequality was found. The stronger assertion for individual singular values has counterexamples and is not the present problem.

**Audit update (2026-09-10):** Rechecked Zhang’s Theorem 1.3 and searched for a later crossed-Heinz proof or counterexample. Constant one is established on $`[1/4,3/4]`$; the larger constant on the outer intervals leaves the stated question there unresolved. This is a bounded literature check, not a proof that no solution exists.

## Literature update — 2026-11-29

Sababheh and Bourin prove the inequality for $`2\times2`$ positive
semidefinite matrices, all $`0< t<1`$ and every unitarily invariant norm.
Their proof compares the two Ky Fan sums of the crossed expression
with those of the ordinary Heinz expression. It also recalls the
all-order trace-norm bound. Both cases apply to the positive definite
matrices and the full parameter interval of the statement above, since
the endpoints are immediate. [Theorem 3.6 and Proposition 2.1](https://arxiv.org/html/2610.04567v2).

Tian and Xu prove the operator- and Frobenius-norm cases in every
dimension and for all $`0< t<1`$. The operator-norm proof decomposes the
normalized sum into a product of contractions plus a contraction.
Their Frobenius result includes the stronger estimate

```math
\|A^tB^{1-t}+B^tA^{1-t}\|_{F}^{2}
+4t(1-t)\|A-B\|_{F}^{2}\le\|A+B\|_{F}^{2}.
```

These theorems leave the general unitarily invariant norm assertion
in higher dimensions for the outer parameter intervals open.
[Theorems 1.1–1.2, with proofs in Sections 2–3](https://arxiv.org/html/2611.22363v2).

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
