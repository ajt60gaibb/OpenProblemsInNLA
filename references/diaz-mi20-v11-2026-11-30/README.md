# MI-20 Version 11 Archive — Publication-Grade Journal Paper, End-to-End Mathlib Lean 4 Proof, and Verified V12 Operator-Theory Packages

**Author:** Marcio Diaz (Space AI)  
**Date:** 30 November 2026  
**Zenodo Version 11 DOI:** [10.5281/zenodo.24684860](https://doi.org/10.5281/zenodo.24684860)  
**Zenodo Concept DOI:** [10.5281/zenodo.24625176](https://doi.org/10.5281/zenodo.24625176)

## Contents

- `MI20_V11_Subquadratic_Lee_Constants_Journal_Paper_Diaz_2026.pdf` — 19-page publication-ready journal/conference manuscript (883 native MathML expressions, 0 unknown LaTeX commands).
- `v11_journal_paper.md` — Markdown + LaTeX source of the Version 11 paper.
- `HadamardGlobalBound.lean` — `2,073`-line end-to-end Mathlib Lean 4 formalization (`leanprover/lean4:v4.33.1`, mirrored at `lean-statements/NLA/Proofs/MI20/HadamardGlobalBound.lean`), proving `mi20_global_hadamard_bound` and all 5 supporting theorems (`exists_unitary_mul_matrixAbs`, `norm_trace_mul_le_schattenHolder`, `schattenNorm_one_sum_le`, `schattenNorm_two_sum_le`, `schattenNorm_hadamard_three_lines`) directly from raw `Matrix (Fin n) (Fin n) ℂ` with `0` errors, `0` warnings, `0` `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `MI20_V11_FormalProof_Bare.lean` — `15,991`-line standalone zero-dependency bare Lean 4.36.0 formalization (`751` total theorem/lemma declarations, `267` `#print axioms`-audited flagship theorems, `0` `sorry`, `0` `native_decide`).
- **5 Newly Audited V12 Operator-Theory & Interval-Arithmetic Packages** (each verified `EXIT 0`, `0` stderr, AST hygiene `0/0/0/0`, 100% verbatim token sync):
  1. `v12_wall1a_sym_split_and_n3_proof.{py,md}` — 100% closure of complex $`2 \times 2`$ Wall 1A across all $`p \in (1, 2)`$ (including Regime III) + 10-line scalar *Book* proof of $`\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+) > 0`$.
  2. `v12_wall1b_capped_b2_and_inf_b1.{py,md}` — Regime III $`[6/5, 4/3]`$ $`e_0`$-cyclicity & strip normality + exact all-$`p`$ averaged-branching trace law + 4-line $`p = 4/3`$ right-edge `(B1)` law.
  3. `v12_wall2_r3_h1_and_r4_blowup.{py,md}` — 100% unconditional rank-3 closure ($`d_3(\Lambda, p) \equiv -1`$, `148`-tile / `19,297`-box zero-float `mpmath.iv` proof of $`\mathrm{numC}'(d_1) > 0`$) across all $`p \in [4/3, 2)`$.
  4. `v12_regime3_n2_polar_duality.{py,md}` — 100% closure of global complex $`2 \times 2`$ capped duality across supercritical Regime III ($`p \in (1, 4/3]`$, `17`-piece gap-free atlas, `342,292` zero-float `mpmath.iv` evaluations, `0` remaining boxes).
  5. `v12_w2_wall1a_n3_breakthrough.{py,md}` — All-$`n`$, all-$`p`$ inverse-free variational sandwich $`\mathcal{S}_{\kappa/2}^{\mathrm{sym}} \ge Q_{\mathrm{mid}} \ge Q_{\mathrm{avg}}`$, exact $`\kappa = 2`$ Schur's Lemma strict positivity + open-neighborhood $`n \ge 3`$ persistence, Bochner–Bhatia–Kosaki / Polar Equivalence, and all-$`n`$ Kantorovich–Wielandt closure of $`\mathcal{I}_\kappa \succeq 0`$.
- `PACKAGE_SHA256SUMS.txt` — SHA-256 manifest of all archived files.

## Audit Notes {#audit-notes}

- **Machine-checked end-to-end (Mathlib Lean 4.33.1):** `lean-statements/NLA/Proofs/MI20/HadamardGlobalBound.lean` (`lake build NLA.Proofs.MI20.HadamardGlobalBound`, `EXIT 0`, `0` errors, `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Machine-checked algebraic pillars (bare Lean 4.36.0):** `MI20_V11_FormalProof_Bare.lean` (`751` declarations, `0` `sorry`, `0` `native_decide`, zero external dependencies).
- **Zero-float outward-rounded interval arithmetic (`mpmath.iv`):** All certified bounds and atlases are independently audited with zero floating-point operations inside certified enclosures.
- **Open frontier:** Exact 0%-gap equality $`C_p(m) = C_{\mathrm{RG}, \infty}^{(p)}(m)`$ for arbitrary non-anchor $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ remains open at the three explicit walls recorded in Section 8 of the paper.
