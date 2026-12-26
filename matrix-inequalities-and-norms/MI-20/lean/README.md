# MI-20 Lean 4 Formalization — Finite-Matrix Hadamard Three-Lines Bounds and Self-Adjoint Barrier

This pinned Lean 4.33.1 + Mathlib project formally proves the finite-matrix Hadamard Three-Lines interpolation bounds, the $`p = 1`$ and sharp $`p = 2`$ endpoint Schatten inequalities (in $`m`$, $`n`$, and $`\min(m, n)`$), and the $`p \ge 1`$ self-adjoint barrier directly from raw complex matrices `Matrix (Fin n) (Fin n) ℂ`, with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Attribution

The finite-matrix complex-interpolation log-convexity of $`1/p \mapsto \ln c_p(m, n)`$ via Hadamard's three-lines lemma and the resulting upper bounds

```math
c_p(m, n) \le \left(\frac{1 + \sqrt{\min(m, n)}}{2}\right)^{1 - 1/p}, \qquad
c_p(m) \le \left(\frac{1 + \sqrt{m}}{2}\right)^{1 - 1/p}
```

were proved earlier in the [Evidence Press candidate manuscript](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex) (*Sharp constants for sums of matrix moduli when $`1 < p < 2`$: The square case, an interpolation bound for Lee's problem, and certified failure of rank-one extremisers*, Version 0.1.0-candidate, 15 November 2026, DOI `10.5281/zenodo.24237738`, Theorem 2.3, Corollary 2.4, and Section 7), which cites Lin–Zhang, Tang–Zhang, and Zhang (Theorem 6.2) for the $`p = 2`$ endpoint constants. This package mechanizes a self-contained finite-matrix proof of those bounds and the companion $`p \ge 1`$ Hermitian barrier in Lean 4 / Mathlib.

## Scope

All 15 exported theorems in `Solution.lean` (checked against `Challenge.lean` via `comparator.json`) are finite-matrix results on `Matrix (Fin n) (Fin n) ℂ`. Determining the exact dimension-independent constants $`C_p(m)`$ on $`1 < p < 2`$ remains open, so MI-20's catalog status remains **Partially resolved**.

## Exported Theorems (`comparator.json`)

| Declaration (`NLA.MI20.*`) | Formal Finite-Matrix Statement |
| :--- | :--- |
| `matrixAbs_posSemidef` | $`\lvert A \rvert \succeq 0`$ for every $`A \in M_n(\mathbb{C})`$ |
| `matrixAbs_mul_self` | $`\lvert A \rvert^2 = A^* A`$ for every $`A \in M_n(\mathbb{C})`$ |
| `posSemidef_eq_of_sq_eq` | Uniqueness of PSD square root: $`P, Q \succeq 0 \land P^2 = Q^2 \implies P = Q`$ |
| `schattenNorm_one_eq_trace_matrixAbs` | $`\lVert A \rVert_1 = \mathrm{Re}\,\mathrm{tr}(\lvert A \rvert)`$ |
| `schattenNorm_two_sq` | $`\lVert A \rVert_2^2 = \mathrm{Re}\,\mathrm{tr}(A^* A)`$ |
| `exists_unitary_mul_matrixAbs` | Polar decomposition: $`\exists U \in U(n),\; A = U \lvert A \rvert`$ |
| `norm_trace_mul_le_schattenHolder` | Schatten Hölder: $`\lvert \mathrm{tr}(X Y) \rvert \le \lVert X \rVert_q \lVert Y \rVert_p`$ ($`1/p + 1/q = 1`$) |
| `schattenNorm_one_sum_le` | $`p = 1`$ bound: $`\lVert \sum_k A_k \rVert_1 \le \lVert \sum_k \lvert A_k \rvert \rVert_1`$ |
| `schattenNorm_two_sum_le` | $`p = 2`$ summand bound ($`m \ge 1`$): $`\lVert \sum_k A_k \rVert_2 \le \sqrt{(1 + \sqrt{m})/2}\,\lVert \sum_k \lvert A_k \rvert \rVert_2`$ |
| `schattenNorm_two_sum_le_dim` | $`p = 2`$ dimension bound ($`n \ge 1`$): $`\lVert \sum_k A_k \rVert_2 \le \sqrt{(1 + \sqrt{n})/2}\,\lVert \sum_k \lvert A_k \rvert \rVert_2`$ |
| `schattenNorm_two_sum_le_min` | Combined sharp $`p = 2`$ bound ($`n, m \ge 1`$): $`\lVert \sum_k A_k \rVert_2 \le \sqrt{(1 + \sqrt{\min(m, n)})/2}\,\lVert \sum_k \lvert A_k \rvert \rVert_2`$ |
| `schattenNorm_hadamard_three_lines` | Log-convexity of $`1/p \mapsto \ln c_p(m, n)`$ for all $`1 \le p_0 < p < p_1 < \infty`$ |
| `mi20_hadamard_bound_min` | Interpolation bound ($`n, m \ge 1,\; 1 < p < 2`$): $`\lVert \sum_k A_k \rVert_p \le ((1 + \sqrt{\min(m, n)})/2)^{1 - 1/p}\,\lVert \sum_k \lvert A_k \rvert \rVert_p`$ |
| `mi20_global_hadamard_bound` | Dimension-free bound ($`m \ge 1,\; 1 < p < 2`$, all $`n`$): $`\lVert \sum_k A_k \rVert_p \le ((1 + \sqrt{m})/2)^{1 - 1/p}\,\lVert \sum_k \lvert A_k \rvert \rVert_p`$ |
| `schattenNorm_sum_le_of_isHermitian` | Self-adjoint barrier ($`p \ge 1`$): every Hermitian tuple satisfies $`\lVert \sum_k A_k \rVert_p \le \lVert \sum_k \lvert A_k \rvert \rVert_p`$ |

## Structure and Local Build

- `NLA/MI20/Definitions.lean` — proof-independent definitions (`spectralFun`, `singularValue`, `matrixAbs`, `schattenNorm`).
- `Challenge.lean` — target theorem signatures with deliberate `sorry` placeholders for Comparator (never imported by `Solution`).
- `NLA/MI20/Proof.lean` — complete Mathlib proofs in `namespace NLA.MI20.Internal`.
- `Solution.lean` — public theorem exports matching `Challenge.lean`, plus `#print axioms` checks.
- `comparator.json` & `formalization.yaml` — Comparator selection and v0.4 metadata manifest.

To build locally:

```bash
cd matrix-inequalities-and-norms/MI-20/lean
lake exe cache get
lake build Challenge Solution
```
