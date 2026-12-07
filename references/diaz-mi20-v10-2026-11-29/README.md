# MI-20 Journal Paper & Verification Archive (Version 10 — 29 November 2026)

**Author:** Marcio Diaz (Space AI)  
**Zenodo Concept DOI (always resolves to latest version):** [10.5281/zenodo.24625176](https://doi.org/10.5281/zenodo.24625176)

## Contents

- `MI20_V10_Subquadratic_Lee_Constants_Journal_Paper_Diaz_2026.pdf` — Self-contained 17-page journal manuscript (842 native MathML expressions, 0 unknown LaTeX commands) presenting the repaired Proposition 2.2 proof, expanded Section 3 proofs of the complete unconditional resolution and explicit compact attainment at both $p = 3/2$ and $p = 4/3$, the unconditional all-$p \in [4/3, 2)$ operator theory and $\mathcal{S}_{2\kappa}(\ell^2)$ compactness theorem, global complex $2\times 2$ capped duality, all-$p \in (1, 2)$ bounds and symmetric-split/fidelity duals, and the remaining open frontier on $(1, 2) \setminus \{4/3, 3/2\}$.
- `MI20_V10_FormalProof.lean` — Standalone zero-dependency bare Lean 4 formalization (`15,991` lines, `751` total theorems/lemmas, `267` `#print axioms`-audited (including `v10_lean_module.lean` / `namespace MI20V10`) flagship theorems, zero Mathlib, zero `sorry`, zero `native_decide`, verified on Lean `v4.35.0` and `v4.36.0`).
- `v11_*.{py,md}` (10 packages, 20 files) — Self-contained verification scripts and technical proof reports covering:
  1. Complete unconditional closure of both $p = 4/3$ boundary-phase and right-edge decay proofs (`v11_p43_boundary_phase_lemma`);
  2. Universal power-gap domination & unconditional all-$p \in [4/3, 2)$ $\mathcal{S}_{2\kappa}(\ell^2)$ compactness, all-$p \in (1, 2)$ polar/symmetric-split theory, and Wall 2 $r = 3$/all-$r$ closure (`v11_all_p_compactness_polar_and_wall2_closure`);
  3. Global complex $2\times 2$ capped duality across all $p \in [4/3, 2)$ and $\Lambda > 2^{2\kappa - 1}$ via zero-float `mpmath.iv` (`v11_all_p_n2_capped_duality_and_flux`);
  4. Unconditional all-$[4/3, 2)$ $e_0$-cyclicity, strip normality, large-$m$ contraction, $2\times 2$ Wall 1A closure, $3\times 3$/$4\times 4$ Zero-Bargmann-Flux symmetry, and $r = 3$ `(H2)` uniqueness (`v11_continuum_convergence_and_cyclicity`, `v11_condB_and_strip_normality`, `v11_regime1_condB_spectral_closure`, `v11_wall1a_qbeta_and_polar_proof`, `v11_n3_type2_and_alln_flux_proof`, `v11_wall2_all_p_h2b_and_r3_frontier`, `v11_wall2_r3_h2a_and_h1_attack`).

## Audit Notes

- Every `.py` verification script executes cleanly under `python3 -B -u -W default` with `EXIT 0` and `0` stderr warnings.
- Status of MI-20 remains **Open** for arbitrary non-anchor $p \in (1, 2) \setminus \{4/3, 3/2\}$ (both $p = 3/2$ and $p = 4/3$ are completely solved unconditionally for every $m \ge 2$ with explicit compact attainment). No external human peer review has yet been performed.
