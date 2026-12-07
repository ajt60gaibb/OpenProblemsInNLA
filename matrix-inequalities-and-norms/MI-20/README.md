# MI-20 — Sharp subquadratic Lee constants for sums of matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-07

**Rating rationale:** Determining a sharp two-parameter function after the proposed formula failed is challenging; matrix-sum bounds affect norm estimates used across NLA.

## Lean 4 formalization — finite-matrix Hadamard Three-Lines bounds and self-adjoint barrier

**Author:** Marcio Diaz (Space AI). [Pinned Lean 4.33.1 + Mathlib project](lean/README.md) · [Target signatures (`Challenge.lean`)](lean/Challenge.lean) · [Proof exports (`Solution.lean`)](lean/Solution.lean) · [Comparator config](lean/comparator.json) · [Metadata manifest](lean/formalization.yaml).

The pinned project [`matrix-inequalities-and-norms/MI-20/lean`](lean/) mechanizes 15 finite-matrix theorems on finite square matrices over the complex numbers in Lean 4.33.1 + Mathlib with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only, as checked by the [isolated Linux Lean verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/46837531463/job/143309806276). Specifically, starting from raw complex matrices, it proves:

1. **Modulus characterization, polar decomposition, and Schatten Hölder:** $`|A| \succeq 0`$, $`|A|^2 = A^* A`$, uniqueness of the PSD square root, $`\|A\|_1 = \mathop{\mathrm{Re}}\nolimits(\mathop{\mathrm{tr}}\nolimits|A|)`$, $`\|A\|_2^2 = \mathop{\mathrm{Re}}\nolimits(\mathop{\mathrm{tr}}\nolimits(A^* A))`$, polar decomposition $`A = U|A|`$, and $`|\mathop{\mathrm{tr}}\nolimits(X Y)| \le \|X\|_q \|Y\|_p`$.
2. **Endpoint bounds ($`p = 1`$ and sharp $`p = 2`$):** The $`p = 1`$ triangle inequality $`\|\sum_k A_k\|_1 \le \|\sum_k |A_k|\|_1`$, the $`p = 2`$ summand-count and matrix-order bounds $`\sqrt{(1 + \sqrt{m})/2}`$ and $`\sqrt{(1 + \sqrt{n})/2}`$, and their combined sharp form $`\|\sum_k A_k\|_2 \le \sqrt{(1 + \sqrt{\min(m, n)})/2}\,\|\sum_k |A_k|\|_2`$.
3. **Hadamard Three-Lines log-convexity and finite-matrix interpolation bounds ($`1 < p < 2`$):** Log-convexity of $`1/p \mapsto \ln c_p(m, n)`$ for all $`1 \le p_0 < p < p_1 < \infty`$, yielding for every $`n \ge 1`$, $`m \ge 1`$, and $`1 < p < 2`$:

```math
\left\|\sum_{k=1}^m A_k\right\|_p
\le \left(\frac{1 + \sqrt{\min(m, n)}}{2}\right)^{1 - 1/p} \left\|\sum_{k=1}^m |A_k|\right\|_p
\le \left(\frac{1 + \sqrt{m}}{2}\right)^{1 - 1/p} \left\|\sum_{k=1}^m |A_k|\right\|_p.
```

4. **Finite-matrix self-adjoint barrier ($`p \ge 1`$):** Every Hermitian tuple $`A_1, \dots, A_m \in \mathbb{C}^{n\times n}`$ satisfies $`\|\sum_k A_k\|_p \le \|\sum_k |A_k|\|_p`$.

**Attribution and scope:** The finite-matrix complex-interpolation convexity in $`1/p`$ and the resulting bounds above were proved earlier in the [Evidence Press candidate (Version 0.1.0-candidate, 15 November 2026, DOI 10.5281/zenodo.24237738, Theorem 2.3, Corollary 2.4, and Section 7)](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex), citing Lin–Zhang, Tang–Zhang, and Zhang (Theorem 6.2) for the $`p = 2`$ endpoint constants. All 15 declarations are finite-matrix bounds; determining the exact constants $`C_p(m)`$ on $`1 < p < 2`$ remains open, so status remains **Partially resolved**.

## Publication-grade journal edition, end-to-end Mathlib Lean 4 proof of Theorem 7.1, 100% all-$`p \in (1, 2)`$ complex $`2 \times 2`$ closure, and complete rank-3 closure on $`[4/3, 2)`$ (Version 11) — 30 November 2026 (revised 7 December 2026)

**Author:** Marcio Diaz (Space AI). [Version 11 Journal Paper PDF](../../references/diaz-mi20-v11-2026-11-30/MI20_V11_Subquadratic_Lee_Constants_Journal_Paper_Diaz_2026.pdf) · [Zenodo Version 11 DOI 10.5281/zenodo.24684860](https://doi.org/10.5281/zenodo.24684860) · [Zenodo Concept DOI 10.5281/zenodo.24625176](https://doi.org/10.5281/zenodo.24625176) · [Reproducible zero-float $`C_{3/2}(2)`$ enclosure verifier](../../references/diaz-mi20-v11-2026-11-30/verify_p32_m2_enclosure.py) · [End-to-end Mathlib Lean 4 proof](../../lean-statements/NLA/Proofs/MI20/HadamardGlobalBound.lean) · [V11 archive and audit notes](../../references/diaz-mi20-v11-2026-11-30/README.md).

Version 11 expands the journal manuscript to 31 pages with full self-contained proofs (including the right-polar/Schatten-duality proof of Proposition 2.2, the complete finite-matrix-to-subcritical-RG-tree bridge in Proposition 3.3, and complete line-by-line proofs of the analytic prerequisites of the replayed $`C_{3/2}(2)`$ enclosure, the all-$`m`$ upper bound, all-$`r`$ RG existence/convergence, and compact attainment in Section 3) and adds five newly audited operator-theory packages, a standalone zero-float `mpmath.iv` enclosure verifier (`verify_p32_m2_enclosure.py`, ~10 s), and a **complete, zero-`sorry`, end-to-end finite-matrix Mathlib Lean 4 proof** (`lean-statements/NLA/Proofs/MI20/HadamardGlobalBound.lean`, 2,455 lines, `leanprover/lean4:v4.33.1`, standard axioms `[propext, Classical.choice, Quot.sound]` only; 10 top-level `#print axioms`-audited declarations, with the 15-theorem finite-matrix core also packaged and independently Linux-verified under [`matrix-inequalities-and-norms/MI-20/lean`](lean/)):

1. **End-to-End Finite-Matrix Mathlib Lean 4 Proof of All-$`(p, m, n)`$ Global Bounds (Theorem 7.1), Hermitian Barrier & Tree-Summand Identities:** Completely independent of Holden's reduction, `HadamardGlobalBound.lean` mechanizes the finite-matrix complex-interpolation bound proved earlier in the [Evidence Press candidate (Theorem 2.3, Corollary 2.4, and Section 7; Version 0.1.0-candidate, 15 November 2026, DOI 10.5281/zenodo.24237738)](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex): directly from raw complex matrices `Matrix (Fin n) (Fin n) ℂ`, it proves polar decomposition, Schatten Hölder, $`p = 1`$, exact $`p = 2`$ ($`C_2(m) = \sqrt{(1 + \sqrt{m})/2}`$), Hadamard Three-Lines log-convexity in $`1/p`$, and the dimension-independent inequality $`\lVert \sum_{k=1}^m A_k \rVert_p \le ((1 + \sqrt{m})/2)^{1 - 1/p} \lVert \sum_{k=1}^m |A_k| \rVert_p`$ for every $`n \ge 1`$, $`m \ge 1`$, and $`p \in (1, 2)`$. It additionally proves on finite matrices `schattenNorm_sum_le_of_isHermitian` (every Hermitian tuple has Lee ratio at most $`1`$ for all $`p \ge 1`$), `tree_summand_identities` (finite-matrix algebraic sum and modulus identities for $`A_k = T_1 P_k T_0`$ under supplied balance hypotheses), and `tree_summand_isHermitian_iff` / `tree_summand_isHermitian_iff_comm_of_posDef` (exact Hermiticity criteria showing $`T_1 P_k T_0`$ is Hermitian iff $`T_0 P_k T_1 = T_1 P_k T_0`$, and for distinct commuting powers $`T_1 = T T_0`$ with $`T_0 \succ 0`$ it is non-Hermitian iff $`[T, P_k] \ne 0`$). Existence of infinite-dimensional compact extremizers in $`(\mathcal{S}_p(\ell^2))^m`$ and evaluation of the sharp anchor constants $`C_{3/2}(m)`$ and $`C_{4/3}(m)`$ are proved in the manuscript rather than formalized in `HadamardGlobalBound.lean`. Interpolating across the four manuscript anchors $`\{1, 4/3, 3/2, 2\}`$ encloses $`C_p(2)`$ within $`0.09\%`$–$`0.48\%`$ across all $`p \in (1, 2)`$ (and within $`\le 2.4041 \times 10^{-3}`$ uniformly / $`1.39 \times 10^{-7}`$ at $`p = 5/3`$ via 8-anchor certification).
2. **Reconciled Zero-Float $`C_{3/2}(2)`$ Enclosure:** Running `python3 references/diaz-mi20-v11-2026-11-30/verify_p32_m2_enclosure.py` (pure stdlib + `mpmath.iv`, AST-audited zero floats) certifies both V9's finite-rank $`r = 8`$ lower bound ($`C_{\mathrm{RG},8}^{(3/2)}(2) = 1.03643716806972617209367965635880827\ldots`$) and V7's certified rank-$`12`$ lower bound ($`C_{\mathrm{RG},12}^{(3/2)}(2) = 1.03643716806972618749994684739190597\ldots`$) together with V7's global all-$`n`$ upper bound (`409` 1D Taylor-jet boxes), proving $`1.036437168069726187499946847391 < C_{3/2}(2) \le 1.036437168069746188`$ (18-digit form matching V7: $`1.036437168069726187 < C_{3/2}(2) \le 1.036437168069746188`$, gap $`\le 2.001 \times 10^{-14}`$; continuum value $`1.036437168069726187500366\ldots`$).
3. **100% Closure of Complex $`2 \times 2`$ Capped Duality and Wall 1A Across All $`p \in (1, 2)`$ (Theorem 6.1):** Closes supercritical Regime III ($`p \in (1, 4/3]`$, $`\kappa \in [2, \infty)`$) via universal Kubo–Ando polar domination, a 10-line *Book* proof of scalar $`\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+) > 0`$, and a gap-free `17`-piece zero-float `mpmath.iv` atlas (`342,292` evaluations, `0` remaining boxes), completing complex $`2 \times 2`$ closure across 100% of $`(1, 2)`$.
4. **100% Closure of Rank-$`3`$ Existence and Uniqueness on $`[4/3, 2)`$ (Theorem 6.3):** Pure analytic tails paired with a `148`-tile / `19,297`-box zero-float `mpmath.iv` proof establish $`\mathrm{numC}'(d_1) > 0`$ across all $`p \in [4/3, 2)`$ and $`\Lambda > 2^{2\kappa - 1}`$, fixing exact Brouwer degree $`d_3(\Lambda, p) \equiv -1`$ and unconditional Whyburn attainment of $`\mathrm{RG}_3(m)`$ for every $`m > 1`$.
5. **Regime III $`e_0`$-Cyclicity, Exact All-$`p`$ Averaged-Branching Trace Law, and $`n \ge 3`$ Variational Sandwich (Theorems 5.1–5.3, 6.2):** Extends $`e_0`$-cyclicity and strip normality to $`[6/5, 4/3]`$; proves the exact all-$`p \in (1, 2)`$ trace law $`\frac{\sigma_+}{m - 1}(1 - \rho_r) = \frac{1}{\Lambda}\mathop{\mathrm{Tr}}\nolimits((D_r - H_r) M_r^{2\kappa - 1})`$ resolving pointwise `(B2) > 1` in Regime III; establishes the all-$`n`$, all-$`p`$ inverse-free sandwich $`\mathcal{S}_{\kappa/2}^{\mathrm{sym}} \ge Q_{\mathrm{mid}} \ge Q_{\mathrm{avg}}`$ with exact $`\kappa = 2`$ Schur's Lemma strict positivity and open-neighborhood $`n \ge 3`$ persistence around $`p = 4/3`$; and proves Bochner–Bhatia–Kosaki / Polar Equivalence with all-$`n`$ Kantorovich–Wielandt closure of $`\mathcal{I}_\kappa \succeq 0`$.

Status remains **Partially resolved** (exact 0%-gap equality at arbitrary non-anchor $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ remains open, while $`p = 3/2`$ and $`p = 4/3`$ are completely solved for all $`m \ge 2, n \ge 1`$ with explicit non-self-adjoint compact attainment in $`(\mathcal{S}_p(\ell^2))^m`$); the [audit and reproduction notes](../../references/diaz-mi20-v11-2026-11-30/README.md#audit-notes) record the exact epistemic scope. No external human peer review has yet been performed.

## Journal-grade unification, unconditional all-$`p \in [4/3, 2)`$ compactness & $`2 \times 2`$ capped duality, and erratum-free $`p = 4/3`$ & $`p = 3/2`$ closure (Version 10) — 29 November 2026

**Author:** Marcio Diaz (Space AI). [Version 10 Journal Paper PDF](../../references/diaz-mi20-v10-2026-11-29/MI20_V10_Subquadratic_Lee_Constants_Journal_Paper_Diaz_2026.pdf) · [Zenodo DOI 10.5281/zenodo.24664155](https://doi.org/10.5281/zenodo.24664155) · [10 verified V11 packages and 751-theorem bare Lean 4 archive](../../references/diaz-mi20-v10-2026-11-29/README.md).

Version 10 reorganizes the complete theory into a self-contained journal manuscript and incorporates ten newly verified proof packages. Both rational anchors $`p = 3/2`$ and $`p = 4/3`$ are completely solved unconditionally for every $`m \ge 2`$ with explicit compact attainment in $`(\mathcal{S}_p(\ell^2))^m`$ and zero remaining caveats (including unconditional $`H^\infty(\mathbb{D})`$ boundary-phase uniqueness, exact zero-log right-edge decay $`\rho_*^{(4/3)}(x) = O((a - x)^{\pi/\alpha_a})`$, and an elementary 5-line proof of right-edge `(B2)(a) < 1` at $`p = 4/3`$).

Across the entire interval $`p \in [4/3, 2)`$ ($`\kappa \in (1, 2]`$), Version 10 proves: (1) a universal power-gap operator domination inequality $`I_n - D^{-\alpha} G^\alpha D^{-\alpha} \preceq \frac{2}{\sin(\pi\alpha)}(I_n - D^{-1/2} G^{1/2} D^{-1/2})`$ yielding the uniform trace bound $`\mathop{\mathrm{Tr}}\nolimits(D_r^{2\kappa - 1}) \le C(\kappa)\frac{x_+}{x_+ - 1}`$ and unconditional strong $`\mathcal{S}_{2\kappa}(\ell^2)`$ compactness with zero mass escape; (2) full $`e_0`$-cyclicity of both $`Q_r`$ and $`X_r`$, global $`\delta > 0`$ strip normality, and large-$`m`$ spectral contraction `(B2) < 1`; (3) unconditional global complex $`2 \times 2`$ capped duality across all $`p \in [4/3, 2)`$ and $`\Lambda > 2^{2\kappa - 1}`$ (certified gap-free via zero-float `mpmath.iv`) together with complex $`2 \times 2`$ Wall 1A closure; (4) global $`4 \times 4`$ Zero-Bargmann-Flux symmetry and $`3 \times 3`$ Type-II exclusion at $`p \in \{4/3, 3/2\}`$; and (5) unconditional rank-$`3`$ large-$`\Lambda`$ uniqueness (`(H2)`). Across all $`p \in (1, 2)`$, Version 10 further proves all-rank ($`r \ge 2`$) exclusion of sub-macroscopic blowup, reduces $`r = 3`$ finite-$`\Lambda`$ `(H1)` to the single scalar inequality $`\mathrm{numC}'(d_1) > 0`$ via an all-9-signed Laguerre–Descartes theorem, establishes universal polar domination and a quantum-fidelity dual representation, and introduces the unified symmetric-split Schur form $`\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)`$.

Status remains **Open** for arbitrary non-anchor $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ (enclosed unconditionally within $`0.09\%`$–$`0.48\%`$ at $`m = 2`$); the [audit and reproduction notes](../../references/diaz-mi20-v10-2026-11-29/README.md#audit-notes) record the exact epistemic scope. No external human peer review has yet been performed.

## Complete unconditional resolution and compact attainment at $`p = 3/2`$ and $`p = 4/3`$, exact genus-0 conformal solutions, universal all-$`p \in (1, 2)`$ theory, 38–42 digit certification, and 702-theorem bare Lean 4 formalization (Version 9) — 29 November 2026

**Author:** Marcio Diaz (Space AI). [Version 9 PDF](../../references/diaz-mi20-v9-2026-11-29/MI20_V9_Complete_p32_p43_Attainment_All_p_Lean702_Diaz_2026.pdf) · [Zenodo DOI 10.5281/zenodo.24643188](https://doi.org/10.5281/zenodo.24643188) · [19 audited suites and 702-theorem bare Lean 4 package](../../references/diaz-mi20-v9-2026-11-29/README.md).

Building on Sidney Holden's extremal operator reduction (Theorem 3.1, September 2026) and preserving all Version 1, 5, 6, 7, and 8 deliverables below completely intact, Version 9 **completely closes Gap 1A at $`p = 3/2`$ with zero remaining gaps** (Theorem 37): for every integer $`m \ge 2`$ and every dimension $`n \ge 1`$, $`C_{3/2}^{\mathbb{R}}(m) = C_{3/2}^{\mathbb{C}}(m) = C_{\mathrm{cont}}^{(3/2)}(m) = (\Lambda_{\mathrm{cont}}^{(3/2)}(m)/4)^{1/3}`$, proved via three independent end-to-end proofs (excised Brouwer degree $`d_r(\Lambda) = (-1)^{\binom{r}{2}} \ne 0`$ on the global transverse $`Q`$-Lanczos Palais slice $`\Sigma_r`$, complete 4-boundary exclusion, TWO independent uniform spectral bounds — effective complex-residue winding-number bound $`\Lambda\|Q_r\|_{\mathrm{op}} < 10000\,r^2(160\,r)^r`$ and Cauchy-contour + normal polar rigidity + real-root interlacing — Stein–Lyapunov uniqueness $`|\det J_0^{(r)}| = 2^{r-1} \ne 0`$, unconditional $`T_r(\Lambda) \to M(\Lambda)`$, and 7-line Whyburn/IVT closure), plus Route B all-$`n`$ complex $`D = I_n`$, $`n = 2`$ `GOLD-1`, and 5-line standalone `(MIRACLE-3)` rigidity. Theorem 38 establishes **exact twin genus-0 conformal solutions and unconditional explicit compact attainment** in $`(\mathcal{S}_p(\ell^2))^m`$ at both $`p = 3/2`$ and $`p = 4/3`$: at $`p = 3/2`$, 16-digit disk Riemann maps (`||S_inf - P_inf|| = 2.545e-15`) and Route A $`\implies`$ Route C ($`S_\infty = P_\infty`$); at $`p = 4/3`$, the first-ever exact single-angle genus-0 uniformization $`\alpha_a = 2\arcsin(\frac{1}{2a})`$ sharing the **exact same Golden Ratio threshold** $`a_1 = \varphi = \frac{1+\sqrt{5}}{2}`$ ($`m_{\mathrm{crit}}^{(4/3)} = 9.802771310361253752`$), 29+ exact digits of $`C_{4/3}(2) = 1.018371576060222775567405936821526`$ from one closed-form Schwarz integral, first closed-form equilibrium density $`\rho_*^{(4/3)}(x)`$, effective $`\|X_r\|_{\mathrm{op}} < 2^{r+4} r \implies d_r(\Lambda, 4/3) = (-1)^{\binom{r}{2}} \ne 0`$, universal contraction $`\rho_\infty^{(4/3)}(m) \le 0.5788571392 < 1`$, Route-C closure $`D_\infty^2 = T_*^{(4/3)}`$, and explicit compact $`(\mathcal{S}_{4/3}(\ell^2))^m`$ attainment for every $`m \ge 2`$.

Across all $`1 < p < 2`$, Theorem 39 proves by an exact $`\sinh`$-ratio pitchfork that 1-variable scalar balayage collapses exclusively at $`p \in \{4/3, 3/2\}`$, establishes 6-line Hadamard Three-Lines log-convexity + 4-line $`C_2(m) = \sqrt{(1+\sqrt{m})/2}`$ (bounding 100% of $`(1, 2)`$ unconditionally within `0.09%`–`0.48%` at $`m = 2`$), proves 3-line Kubo–Ando polar domain positivity + Furuta cubic barrier ($`C_p(m) \le C_{\mathrm{NLH}}(p, m)`$ on all $`[5/4, 2]`$), and proves the 3-line Regime III $`L`$-block tensor No-Go theorem past $`\kappa = 2`$. Theorem 40 introduces the continuous Transposed-Tensor Master Kernel $`\mathcal{K}_\alpha`$ ($`\mathcal{D}_\beta \succeq \frac{1}{1+x_+}\mathcal{D}_\beta^{(M)}`$) with inverse-free completion-of-square $`\mathcal{Q}_\beta(Y, \widetilde{Z}_{\mathrm{A1}}) \ge 0`$ (proved for all scalars, commuting/normal blocks, and $`t \in \{0, 1\}`$; `0/678` complex $`4\times 4`$ violations) + 5-line Sherman–Morrison Condition (B) reduction, Exact Spectral Sum Rule, and Bhatia–Davis `(B2) < 1` (`m <= 50,000` verified). Theorems 41–42 establish complete unconditional $`r = 2`$ global existence $`d_2(\Lambda, p) = -1`$ for all $`1 < p < 2`$, universal QHO large-$`\Lambda`$ Jacobians, a 5-line inequality-only all-$`p`$ tree lower bound + Two-Case LH/ALT ratio cap, unconditional $`Q_s^{(\kappa)} \succ 0`$ on all $`[4/3, 2)`$ (`1,120`-box zero-float `iv` + analytic bands) and universal degree-$`(2r, 2r)`$ pencil, exact closed-form $`2\times 2`$ hyperbolic connectedness + 4-line Langevin $`\mathop{\mathrm{Tr}}\nolimits(D^{2\kappa}\widehat{E}) < 0`$ + two 5-line *Book* proofs of global complex $`n = 2`$ Capped Duality at $`p = 3/2`$ and $`p = 4/3`$, the **3-line Genocchi–Hermite $`3\times 3`$ Zero-Bargmann-Flux real-symmetry theorem** on $`[4/3, 2)`$, and the all-$`n`$ Gibbs–Duhem $`(1, n-1)`$ classification.

Zero-float `mpmath.iv` `ONE-BLOCK-TAU` and pure-polynomial Interval-Krawczyk certification (Theorem 43, AST-audited `0` floats, all $`n \ge 1`$, $`\mathbb{C}^n`$) certifies **38–42+ exact digits** and strict separation $`C_p(m) \ge C_{\mathrm{LB}}(6) > C_{\mathrm{RG},2}(m) > C_{1\times 1}(m)`$ across all 18 non-collapse pairs $`\{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\} \times \{2, 3, 4\}`$, 38–40 digits at $`p = 3/2`$ (`r = 2..8`: $`C_{3/2}(2) \ge 1.03643716806972617209367965635880828`$, gap to $`C_{\mathrm{RG},8}`$ $`\le 1.036\times 10^{-38}`$; `m = 2..50`), and integer-$`\kappa = 3`$ ($`p = 6/5`$) polynomial algebra + `alg = Z` parallel sums (`0` violations). A unified zero-dependency bare Lean 4 formalization (`MI20_V9_FormalProof.lean`, 15,467 lines, 797,735 bytes, **702 total theorem/lemma declarations** [`593` public + `109` private across `MI20`, `MI20AllM`, `MI20V7`, `MI20V8`, and new `MI20V9` with `129` declarations mechanizing the complete $`p = 3/2`$ proof], **251 `#print axioms`-audited crown-jewel theorems**, 0 `sorry`, 0 `native_decide`, 0 warnings on both Lean `v4.35.0` and `v4.36.0`) mechanizes all core Version 1–9 theorems.

Status remains **Open**: while both $`p = 4/3`$ and $`p = 3/2`$ are now completely resolved unconditionally for every $`m \ge 2`$ with explicit compact attainment, exact 0%-gap equality for arbitrary non-anchor $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ remains open at Walls 1 & 2 (Section 12). The [audit and reproduction notes](../../references/diaz-mi20-v9-2026-11-29/README.md#audit-notes) record the epistemic scope; no external human peer review has yet been performed.

## Complete all-$`1 < p < 2`$ large-$`m`$ tree closure, Three-Route Gap 1A theory at $`p = 3/2`$, 12 new zero-float world records & 8-anchor hybrid envelope, asymmetric Option-B closure, and 573-theorem bare Lean 4 formalization (Version 8) — 28 November 2026

**Author:** Marcio Diaz (Space AI). [Version 8 PDF](../../references/diaz-mi20-v8-2026-11-28/MI20_V8_All_p_Closure_Gap1A_8Anchor_Lean573_Diaz_2026.pdf) · [Zenodo DOI 10.5281/zenodo.24637389](https://doi.org/10.5281/zenodo.24637389) · [Zero-float `mpmath.iv` and 573-theorem bare Lean 4 package](../../references/diaz-mi20-v8-2026-11-28/README.md).

Building on Sidney Holden's extremal operator reduction (Theorem 3.1, September 2026) and preserving all Version 1, 5, 6, and 7 deliverables below completely intact, Version 8 extends purely analytic large-$`m`$ absolute tree closure from Regime I to **100% of the entire subquadratic interval** $`(1, 2)`$ (Theorem 32): pairing the exact Triple-Contact Regime II closed-form bound $`C_{\mathrm{TC}}(p, m)`$ on $`[4/3, 3/2]`$ (`K_Jen(3/2) = 1/8` and `K_Jen(2) = 2/(3*sqrt(3))` literally exact, crushing Version 7's $`C_{\mathrm{4L}}`$ by $`\ge 9.46\times`$–$`4{,}851\times`$ across `46/46` pure 45-digit `mpmath.iv` rows) with Theorems 17 and 18 proves $`0 \le C_p(m) - C_{\mathrm{tree}}(p, m) \le A_p m^{-\beta(p)}(1+o(1)) \to 0`$ for every $`1 < p < 2`$ with $`\beta(p) = \frac{(p-1)(3p-2)}{2p(2-p)} > 0`$ ($`5\times`$–$`13\times`$ faster than Version 7 on Regime I). At $`p = 3/2`$, Version 8 establishes the **Three-Route Gap 1A Structural Theory** (Theorem 31): Route C proves all 5 continuum Hilbert–Schmidt integral-operator identities for $`(\mathcal{S}, \mathcal{T}): L^2(\mu_*) \to L^2(\nu_*)`$ with trivial kernels $`\ker\mathcal{S} = \ker\mathcal{S}^* = \{0\}`$ and a 3-line unconditional all-$`m`$ branching proof $`\rho_\infty(m) = (m-1)(\|\mathcal{S}\|_{\mathrm{HS}}^2 - 1) < 1`$; Route B proves `(E1)+(E2)` equivalence, 6-line all-$`n`$ non-commuting-$`D`$ commuting-Hermitian $`(M, A)`$ global rigidity, $`M_X = M_Q`$ rigidity, universal $`D = I_n`$ polar commutator $`[H(R, U), R^2] \equiv R U^* E U R - R^2 E`$, 6-line complex $`D = I_2`$ rigidity, and an unconditional non-symmetric 1-square identity; and Route A solves the exact all-$`r`$ large-$`\Lambda`$ Laguerre–Hardy asymptotics ($`\Lambda Q_r \to L_r L_r^T`$, spectral edge $`1/4`$, exact integer $`\det J_0^{(r)} < 0`$ for all $`r \ge 2`$, real-analytic IFT existence of symmetric branches for all $`r \ge 2`$, and 2-line $`\ker(Q - aI)`$ squeeze), reinforced by `0/2,290` deflated LM non-symmetric hits, `0/168` adversarial `(MIRACLE-3)` deformations, and direct-`(G2'')` balanced Jacobian non-bifurcation ($`\sigma_{\min}(J_{\mathrm{full}}) \in [0.1600, 0.9992]`$).

Across all $`1 < p < 2`$, Theorem 33 proves 5-line irreducible $`2 \times 2`$ Hessian inertia via $`\tanh`$-concavity across 100% of $`(1, 2)`$ (plus exact $`(s-1)`$-dimensional diagonal gauge kernel for all $`s \ge 2`$), the exact off-manifold KKT Lagrangian $`\Omega = \frac{2}{\Lambda} H`$, the universal Primal/Dual branching identity $`\rho_{2\kappa}(s)`$, operator concavity of $`\Psi_{D,\Lambda}(H)`$ on $`[4/3, 2)`$, and fixed-tuple Schatten-$`p`$ curvature obstructions; Theorem 34 closes asymmetric non-zero-flux multi-color tuples ($`m \in \{3, 4, 5\}`$) and extreme exponents $`p \in [1.02, 1.95]`$ (exact flux-splitting drop $`m_{\mathrm{eff}} < m`$, `0/320` complex mixed-rank L-BFGS-B runs beat 60-dps $`C_{\mathrm{RG},2}(p, m)`$, and `48/48` asymmetric envelope Hessians strictly negative definite with `nPos = 0`).

Zero-float 50-digit `mpmath.iv` certification (Section 9, AST zero-float audited, all $`n \ge 1`$, $`\mathbb{C}^n`$, outward-rounded, 0 gaps) adds **12 new world records** across $`p \in \{5/3, 7/4, 5/4, 6/5\}`$: Theorem 35's Universal Polar Löwner–Heinz Families A & B and first-ever zero-float 2-atom $`\widetilde{M}_{2a}`$ proof (`m = 4`) tighten $`p = 5/3`$ to $`1.057348913859 \le C_{5/3}(2) \le 1.057349052106`$ (`<= 1.39e-07`, $`\ge 1.55\times`$ vs Version 7, $`\ge 42.35\times`$ vs Version 6), $`1.098935623593 \le C_{5/3}(3) \le 1.098935884003`$ (`<= 2.61e-07`, $`\ge 1.23\times`$), and $`1.132421930734 \le C_{5/3}(4) \le 1.132422196612`$ (`<= 2.66e-07`, $`\ge 1.88\times`$, `M2a-2Atom`); Theorem 36's parameter-free Kubo–Ando/Hansen weights, zero-inverse $`2 \times 2`$ Schur complements, and exact $`\sigma_+(\Lambda)`$ convexity tangent upgrade add the brand-new 8th anchor $`p = 7/4`$ — $`1.068134903889 < C_{7/4}(2) \le 1.068135154168`$ (`<= 2.51e-07`, $`\ge 3{,}437.93\times`$ vs Version 7), $`1.117213846958 < C_{7/4}(3) \le 1.117214087090`$ (`<= 2.41e-07`, $`\ge 5{,}136.37\times`$), and $`1.156602904866 < C_{7/4}(4) \le 1.156603108556`$ (`<= 2.04e-07`, $`\ge 7{,}172.77\times`$) — and sharpen all $`p = 6/5`$ (`<= 6.63e-06, 3.15e-05, 5.00e-05`) and $`p = 5/4`$ (`<= 1.27e-05, 2.79e-05, 4.02e-05`) records. The refreshed whole-file AST-audited 8-anchor global complex-interpolation envelope (`rigorous_iv_global_interpolation_v8.py`, `705` crack-free `iv`-boxes) strictly dominates Holden/Classical Prior, Version 6, and Version 7 (`[1, 2]` uniform gap $`\le 2.4041\times 10^{-3}`$ for $`m = 2`$; `[5/3, 2]` gap slashed $`\ge 1.61\times`$–$`1.72\times`$ vs Version 7 to $`\le 7.5043\times 10^{-4}`$) and certifies the first analytic-beats-interpolation crossover (`G5b`) where $`C_{\mathrm{TC}} < U_{\mathrm{V8}}`$ inside $`(4/3, 3/2)`$ for $`m = 3, 4`$ (up to $`-4.00\times 10^{-4}`$ at $`p = 1.45, m = 4`$). A unified zero-dependency bare Lean 4 formalization (`MI20_FormalProof.lean`, 12,330 lines, 573 total theorem/lemma declarations across disjoint namespaces `MI20`, `MI20AllM`, `MI20V7`, and `MI20V8` [`132` new], 207 `#print axioms`-audited crown-jewel theorems plus exhaustive standard-axioms-only audit, 0 `sorry`, 0 `native_decide`, 0 warnings on both Lean `v4.35.0` and `v4.36.0`) mechanizes all core Version 1–8 theorems.

Status remains **Open**: exact evaluation of $`C_p(m)`$ for $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ and the sole remaining Gap 1A lower-equality step (Route A, B, or C) at $`p = 3/2`$ remain open. The [audit and reproduction notes](../../references/diaz-mi20-v8-2026-11-28/README.md#audit-notes) record the epistemic scope; no external human peer review has yet been performed.

## Operator-antitone resolution and 14–15 digit certification at $`p = 3/2`$, universal all-$`p`$ operator architecture and large-$`m`$ closure, zero-float multi-$`p`$ world records, and 441-theorem bare Lean 4 formalization (Version 7) — 28 November 2026

**Author:** Marcio Diaz (Space AI). [Version 7 PDF](../../references/diaz-mi20-v7-2026-11-28/MI20_V7_Exact_p43_p32_Universal_Closure_Diaz_2026.pdf) · [Zenodo DOI 10.5281/zenodo.24633784](https://doi.org/10.5281/zenodo.24633784) · [Zero-float `mpmath.iv` and 441-theorem bare Lean 4 package](../../references/diaz-mi20-v7-2026-11-28/README.md).

Building on Sidney Holden's extremal operator reduction (Theorem 3.1, September 2026) and preserving all Version 5 and Version 6 deliverables below intact, Version 7 establishes a 6-line operator-antitone resolution at $`p = 3/2`$ (Theorems 22–26): combining a 3-line one-square operator identity, a 3-line all-$`\delta`$ operator-antitone bridge, exact $`\mathbb{Z}_{>0}`$ global Möbius monotonicity (`282/367` positive monomials), universal all-$`m`$ strict convexity (`1,126` positive monomials), and unconditional all-$`\Lambda > 4`$ continuum balayage existence (via Hopf Umlaufsatz zero-winding and supercritical pole-sweeping), it proves $`C_{3/2}(m) \le C_{\mathrm{cont}}^{(3/2)}(m)`$ unconditionally for every integer $`m \ge 2`$ and every dimension $`n \ge 1`$, determines the primal spectral edge in closed form $`q_{\mathrm{edge}}(a) = \frac{1}{a(\sqrt{a^2+1}+a)^2}`$ ($`0.1350355994098512352\dots`$ at $`m = 2`$), discovers an exact Golden-Ratio balayage phase transition at $`q_{\mathrm{crit}} = \varphi = \frac{1+\sqrt{5}}{2}`$ ($`\Lambda_{\mathrm{crit}} = 5\varphi`$, $`m_{\mathrm{crit}} \approx 21.8440`$), proves unconditional all-$`m`$/all-$`r`$ subcritical branching $`\rho_r < 1`$ (`1,245` positive monomials) and an exact 4-term large-$`m`$ continuum excess over $`\mathbb{Q}(s)`$, and crushes certified zero-float $`p = 3/2`$ enclosures by $`> 2.1\times 10^7\times`$–$`5.7\times 10^8\times`$ over Version 6 down to 14–15 exact digits across $`m \in \{2, 3, 4, 5, 10\}`$ — including $`1.036437168069726187 \le C_{3/2}(2) \le 1.036437168069746188`$ (gap $`\le 2.001\times 10^{-14}`$), $`1.063114500999618562 \le C_{3/2}(3) \le 1.063114500999623563`$ (gap $`\le 5.002\times 10^{-15}`$), and $`1.084719139290542318 \le C_{3/2}(4) \le 1.084719139290543319`$ (gap $`\le 1.002\times 10^{-15}`$) — while the unified 4-line twin tightens $`p = 4/3, m = 2`$ by $`62.01\times`$ to $`1.018371575517000 \le C_{4/3}(2) \le 1.018371580069016`$ (gap $`\le 4.553\times 10^{-9}`$). Gap 1A global $`Y = Q`$ rigidity at $`p = 3/2`$ is reduced to `(MIRACLE-3)` and isolated (with an explicit $`2\times 2`$ non-commuting no-go theorem) as the sole remaining sub-lemma for all-$`m`$ lower equality.

Across all $`1 < p < 2`$ and $`m \ge 2`$, Version 7 constructs universal Primal $`X`$-Family and Dual Master $`P`$-Cone $`Q`$-Family one-square identities, proves 100% all-$`p`$ unconditional domain positivity (Kubo–Ando + Hansen + $`\kappa`$-free Unitary Polar $`M \succeq \frac{1+x_+}{x_+^{1/2}}\widetilde{Q}`$), proves by a mode-spread no-go theorem why an exact 2-Piece Primal/Dual Dichotomy splitting at $`p = 3/2`$ is uniquely forced (surviving $`> 5{,}700`$ adversarial Holden tests up to $`8\times 8`$ and $`m = 200`$ plus $`> 11{,}000`$ complex domain/Furuta tests with 0 violations), proves purely analytically exact absolute large-$`m`$ tree closure across all Regime I $`[3/2, 2)`$ ($`0 \le C_p(m) - C_{\mathrm{tree}}(p, m) \le \frac{p-1}{2p\cdot 2^{1/p}} m^{-\frac{p-1}{2p}}(1+o(1)) \to 0`$) plus the first closed-form Regime II analytic bound $`x_+ \le m^{1/3}`$ on $`[6/5, 3/2]`$ (Theorem 27), establishes the universal all-$`p`$ large-$`m`$ RG excess law $`\propto m^{-\frac{3\kappa+1}{4\kappa(\kappa-1)}}`$ (120-dps verified across 8 exponents, Theorem 28), closes Option-B non-tree/loopy counterexamples (Theorem 30: flat-$`D`$ impossibility, universal $`W_M = m\Lambda^{1-p} I_N`$ stationarity, 0 counterexamples across 19 topologies and 28 rings, and 50-dps strictly negative-definite full non-gauge loop Hessians across all 5 rational exponents), and maps all six Second-Use-of-Holden obstructions (including $`\cos^2 = 0.999978`$ non-commutative eigenvector alignment at $`p = 5/3`$).

Zero-float `mpmath.iv` certification (Section 9, AST zero-float audited, all $`n \ge 1`$, outward-rounded, 0 gaps) adds new 50-digit world records at $`p = 5/3`$ via a degree-3 exactly-affine $`(A, B, C)`$ lift and parameter-free Kubo–Ando weight $`A\widetilde{B}A - \widetilde{C}^3 \succeq 0`$ — $`1.057348913859 \le C_{5/3}(2) \le 1.057349130150`$ (gap $`\le 2.17\times 10^{-7}`$, $`\ge 27.13\times`$ vs Version 6), $`1.098935623593 \le C_{5/3}(3) \le 1.098935945383`$ (gap $`\le 3.22\times 10^{-7}`$, $`\ge 14.72\times`$), and $`1.132421930734 \le C_{5/3}(4) \le 1.132422431322`$ (gap $`\le 5.01\times 10^{-7}`$, $`\ge 8.72\times`$) — delivers the first zero-float 2-Matrix Joint NC-SOS proof `J2_AFF` at $`p = 6/5, m = 2`$ ($`1.007397668918 \le C_{6/5}(2) \le 1.007407300775`$, gap $`\le 9.64\times 10^{-6}`$, $`1.88\times`$ vs Version 6, breaking the Stage-1 floor), upgrades $`p = 5/4`$ across $`m \in \{2, 3, 4\}`$ by $`1.54\times`$–$`1.74\times`$ (`1.57e-5..4.41e-5`), certifies 45-digit irrational-$`p`$ enclosures at $`p = \sqrt{2}`$ ($`1.026601755454 \le C_{\sqrt{2}}(2) \le 1.027630597394`$) and $`p = 7/5`$, and upgrades the 7-anchor global complex-interpolation envelope (`604` crack-free `iv`-boxes, uniform $`[1, 2]`$ gap $`\le 2.4057\times 10^{-3}`$ for $`m = 2`$, strictly dominating both Holden and Version 6). A unified zero-dependency bare Lean 4 formalization (`MI20_FormalProof.lean`, 9,077 lines, 441 theorems across disjoint namespaces `MI20`, `MI20AllM`, and `MI20V7`, 157 `#print axioms`-audited flagship theorems plus exhaustive 441/441 standard-axioms-only audit, 0 `sorry`, 0 `native_decide`, 0 warnings, compiling cleanly on both Lean `v4.35.0` and `v4.36.0`) mechanizes all core v1–v7 algebraic, $`*`$-algebra, positive-monomial, unfolded free-monoid `WordTrie`, 13-square `LDL^T`, Golden-Ratio, and affine-lift theorems.

Status remains **Open**: exact evaluation of $`C_p(m)`$ for $`p \in (1, 2) \setminus \{4/3, 3/2\}`$ and Gap 1A global $`Y = Q`$ lower-equality rigidity at $`p = 3/2`$ remain open. The [audit and reproduction notes](../../references/diaz-mi20-v7-2026-11-28/README.md#audit-notes) record the epistemic scope; no external human peer review has yet been performed.

## Exact all-$`m`$ resolution at $`p = 4/3`$, universal global asymptotics, zero-float multi-$`p`$ enclosures, scalar-kernel obstruction, and 131-theorem bare Lean 4.35.0 formalization (Version 6) — 28 November 2026

**Author:** Marcio Diaz (Space AI). [Version 6 PDF](../../references/diaz-mi20-v6-exact-p43-2026-11-28/MI20_Exact_p43_Global_Asymptotics_Diaz_2026.pdf) · [Zenodo DOI 10.5281/zenodo.24625177](https://doi.org/10.5281/zenodo.24625177) · [Zero-float `mpmath.iv` and bare Lean 4.35.0 package](../../references/diaz-mi20-v6-exact-p43-2026-11-28/README.md).

Building on Sidney Holden's extremal operator reduction (Theorem 3.1, September 2026) and preserving all Version 5 deliverables below intact, Version 6 resolves Problem MI-20 exactly at $`p = 4/3`$ for every integer $`m \ge 2`$ and every dimension $`n \ge 1`$ (Theorem 14): $`C_{4/3}^{\mathbb{R}}(m) = C_{4/3}^{\mathbb{C}}(m) = (\Lambda_*(m)/8)^{1/4}`$, where $`\Lambda_*(m) > 8.5999`$ is the unique root of $`T_0(\Lambda) = \frac{m}{m-1}\sigma_+(\Lambda)`$ for the unique nonnegative equilibrium measure $`\nu_0 \ge 0`$ of the continuum RKHS kernel $`M_{0,\Lambda}(x,y) = (\frac{(1+x)(1+y)}{\Lambda-(1+x)(1+y)} + \sigma_+(\Lambda) - xy)^{-1}`$ on $`[0, x_+(\Lambda))`$. The proof combines a purely analytic Gap 1A lower bound (conic Fekete maximizer, 4-line Trace Killer, equilibrium positivity $`\nu_0 \ge 0`$, $`g_0 \equiv 1`$, and algebraic all-$`m`$/all-$`r`$ branching $`\rho_r < 1`$), a 4-line uninverted operator bridge handling arbitrary top, non-top, and degenerate eigenvalues, and zero-float `mpmath.iv` Part 1 & Part 2 certification (`rigorous_iv_p43_all_m_part1.py` & `part2.py`, 630,000+ pure-interval boxes, AST zero-float audited).

Across the entire subquadratic plane $`(p, m) \in (1, 2) \times \{2, 3, \dots\}`$, Version 6 establishes purely analytic, zero-computer proofs of unconditional real–complex equality $`C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m)`$ (Theorem 8), $`0 < H_j \le x_+(\Lambda) D`$ and Universal Positivity Rigidity for all $`\kappa > 1`$ (Theorems 11–12), the Universal Exact Two-Term Large-$`m`$ Law $`C_p(m) = 2^{-1/p} m^{\frac{1}{2}(1-1/p)}\bigl(1 + \frac{1}{2} m^{-(1-1/p)} + O_p(m^{-\min(2(1-1/p),\,\frac{p-1}{2-p})})\bigr)`$ for every $`1 < p < 2`$ (beating Riesz–Thorin complex interpolation by the exact factor $`2^{2/p-1} > 1`$) together with the exact 5-term expansion and continuum excess $`C_{4/3}(m) - C_{1\times 1}(4/3, m) = \frac{1}{8\cdot 2^{3/4}} m^{-7/8} + O(m^{-9/8})`$ (Theorems 15 and 18), the exact quadratic $`p \to 1^+`$ Lambert-$`W`$ curvature law $`\Theta((\log m)^2)(p-1)^2`$ (Theorem 16), and super-exponential $`p \to 2^-`$ collapse $`0 \le C_p(m) - C_{1\times 1}(p,m) = O_m((2-p)(1+\sqrt{m})^{-\frac{2(p-1)}{2-p}})`$ with infinite-order contact for every $`m \ge 2`$ (Theorem 17). Theorem 19 proves via the exact Diagonal Row-Variance Identity why $`p = 4/3`$ ($`\kappa = 2`$) is the unique exponent admitting a solution-independent scalar Hadamard kernel (explicitly disproving it at $`p = 3/2, 6/5`$), isolating the non-convex Schur-complement and Stage-1 $`U = L_{\mathrm{cs}}`$ obstructions separating $`p \neq 4/3`$ from exact closure.

Zero-float `mpmath.iv` certification (Section 7, all $`n \ge 1`$, outward-rounded) sharpens every multi-summand upper bound of Version 5 by $`2.47\times`$ to $`646\times`$ — including $`1.018371575517 < C_{4/3}(2) \le 1.018371857816`$, $`1.031863848072 < C_{4/3}(3) \le 1.031864665403`$, $`1.042812616134 < C_{4/3}(4) \le 1.042814769284`$, $`1.036437168065 < C_{3/2}(2) \le 1.036437592480`$ (gap $`4.24\times 10^{-7}`$), $`1.063114500990 < C_{3/2}(3) \le 1.063115168558`$, $`1.084719139101 < C_{3/2}(4) \le 1.084719713538`$, and $`1.011065979791 < C_{5/4}(2) \le 1.011092421533`$ — adds the first zero-float two-sided enclosures at $`p = 6/5`$ and $`p = 5/3`$ ($`m \in \{2, 3, 4\}`$), establishes a 7-anchor global complex-interpolation envelope strictly dominating Holden's prior curve for every real $`p \in (1, 2)`$ ($`\ge 3.54\times`$ smaller uniform global error for $`m = 2`$, $`\ge 11.6\times`$ for $`m = 4`$), certifies 36 rational and irrational universal-dual bounds (gaps down to $`2.07\times 10^{-9}`$ at $`p = 1.95`$) with explicit $`8\times 8`$ matrix proofs of $`C_p(2) > C_{1\times 1}(p,2)`$ at irrational $`p = \sqrt{2}, \phi`$, and provides a 267-box continuous 2D envelope beating complex interpolation on every real $`p \in [1.50, 1.99]`$. A companion zero-dependency bare Lean 4.35.0 formalization (`MI20_FormalProof.lean`, 2,910 lines, 131 theorems, 57 `#print axioms`-audited top-level theorems, 0 `sorry`, standard axioms only) mechanizes the universal conservation laws, 4-line Trace Killer, exact SOS identities, realification, and finite-dimensional certificates.

Status remains **Open**: exact evaluation of $`C_p(m)`$ for $`p \in (1, 2) \setminus \{4/3\}`$ remains an open conjecture. The [audit and reproduction notes](../../references/diaz-mi20-v6-exact-p43-2026-11-28/README.md#audit-notes) record the epistemic scope; no external human peer review has yet been performed.

## Spectral-pencil trace-class proofs, Bogomolny identities, Hirota solitons, zero-float multi-summand enclosures, BCH record, and 73-theorem Lean 4 formalization — 28 November 2026

**Author:** Marcio Díaz (Space Research AI). [Version 5 PDF](../../references/diaz-mi20-v5-2026-11-28/mi20_subquadratic_lee_whitepaper.pdf) · [Zenodo DOI 10.5281/zenodo.24621394](https://doi.org/10.5281/zenodo.24621394) · [GitHub repository](https://github.com/spaceresearchai/mi20-subquadratic-lee) · [Submission, Lean 4 project, and zero-float certificates](../../references/diaz-mi20-v5-2026-11-28/README.md).

Expanding the structural non-attainment manuscript below (and fixing the singular-vector direction slip in Theorem 2, Step 1), Version 5 develops a complete 22-theorem structural, variational, integrable-operator, and formally verified framework for Problem MI-20. Theorems 5–8 prove fixed-dimension unitary-free PSD/POVM reformulations via Same-Dimension Lemma 2' (Theorem 5), formalize Holden's complex-interpolation log-convexity at fixed finite dimension $`n`$ (Theorem 6), establish a concentration-compactness dichotomy ruling out mass splitting in $`(\mathcal{S}_p(\ell^2))^m`$ (Theorem 7) and the exact two-term $`p \to 1^+`$ quadratic law in dimension $`2`$ (Proposition 8), and prove unconditionally that any attaining tuple in $`(\mathcal{S}_p(\mathcal{H}))^m`$ satisfies $`\ker(S) \cap \overline{\mathop{\mathrm{ran}}\nolimits(H)} = \{0\}`$, onto-isometric polar factors $`U_k U_k^* = I_{\overline{\mathop{\mathrm{ran}}\nolimits(H)}}`$, and $`0 \in \sigma(H^{-1/2}|A_k|H^{-1/2})`$ (Theorem 8).

On Holden's positive power system $`(D + H_j)^{2\kappa-1} = \Lambda D^{1/2} G_j^{\kappa-1} D^{1/2}`$ ($`\kappa = \frac{p}{2(p-1)}`$, $`\Phi_j = G_j^\kappa - D G_j^{\kappa-1} D`$), Theorems 9 and 10–10C (all Lean 4 verified) establish the commutator identity $`[D, \Phi_j] = 0`$, the Power-Variance Lemma, the Top-Eigenspace Spectral Dichotomy, and four progressively sharper pure-algebraic universal upper bounds across all $`1 < p < 2`$ and $`m \ge 2`$: the dimension-free quadratic log bound $`\ln C_{p,m}(\infty) \le \frac{m^2-1}{2p^2}(p-1)^2`$, the Frobenius-exact one-line bound, the $`C^\infty`$-flat super-exponential collapse law $`0 < C_{p,2}(\infty) - C_{p,2}(2) = O\bigl((1+\sqrt{2})^{-\frac{2(p-1)}{2-p}}\bigr)`$ (pinning $`C_{1.95,2}(\infty)`$ to 14 digits and beating Holden by $`471\times`$ at $`p = 7/4`$), and a two-line Bessel bound at $`p = 4/3`$. Theorems 11–13 deliver zero-float certified $`42\times 42`$ self-similar tree lower bounds ($`C_{4/3,2}(\infty) > 1.0183715755`$, $`C_{3/2,2}(\infty) > 1.03643716806`$), Two-State Pinch convex-trapezoid upper bounds ($`C_{4/3,2}(\infty) \le (21511/20000)^{1/4} \approx 1.0183748167`$, $`52.1\times`$ tighter than Holden; $`C_{3/2,2}(\infty) \le (890677/800000)^{1/3} \approx 1.0364382131`$, $`7{,}795\times`$ tighter, gap $`1.05\times 10^{-6}`$), and the exact $`p \to 1^+`$ Baker–Campbell–Hausdorff (BCH) operator limit $`\mathop{\mathrm{Dexp}}\nolimits_{-M_j}[U_j^2] = 4a_L e^{-M_j} - 2\Phi_{\lim,j}`$.

New in Version 5, Theorems 14–16 establish the Quantitative Power-Variance Lemma, the Universal Spectral-Gap Operator Inequality $`\Phi \preceq D^\kappa(I-D)`$ (with infinite-dimensional Weyl-sequence proof), exact rational 2-vector spectral-gap certificates, Action-Ray Convexity, exact Action-Functional and Bogomolny/SOS identities at $`p \in \{4/3, 3/2\}`$ with Universal Vacuum Positivity $`\mathcal{W}_\Lambda \ge 0`$ across $`1 < p \le 2`$, and a 12-line pure-algebraic Spectral-Pencil Trace-Class Theorem proving $`\rho_{2\kappa}(s) < 1/2`$ and unconditional $`(\mathcal{S}_p(\ell^2))^m`$ attainment of $`\Lambda_{\mathrm{tree}}(\infty)`$ for all $`m \ge 2`$ at $`p \in \{4/3, 3/2\}`$ (alongside Single-Root GNS Limit and Polar Reconstruction). Theorem 17 proves a 3-line Grassmann Single-Block Master Trace Reduction and supplies four unconditional continuous-interval zero-float Bernstein multi-summand world records (Suite 5, `0/1` exact residuals): $`C_{4/3,3}(\infty) \le 1.0320685149`$ ($`4.26\times`$ tighter than V4 Thm 10C), $`C_{4/3,4}(\infty) \le 1.0430768362`$ ($`4.06\times`$), $`C_{3/2,3}(\infty) \le 1.0633400433`$ ($`5.91\times`$ tighter than V4 Thm 10B), and $`C_{3/2,4}(\infty) \le 1.0850902727`$ ($`4.36\times`$). Theorems 18–22 construct the exact Universal Hirota $`\tau`$-function soliton on $`L^2(\mathbb{R})`$ (17–22 digit benchmarks and negative PSLQ transcendence evidence); prove the 5th Universal Quadratic Moment Identity ($`C_{5/4,2}(\infty) \le 1.0125295904`$, $`2.55\times`$ tighter than Holden) and elementary analytic $`2\times 2`$ Master Trace proofs across $`p = 4/3, 3/2`$ and BCH for all $`m \ge 2`$; tighten the $`\mathcal{S}_{4/3}`$ tree contraction $`4\times`$ to $`\rho_4(s) < 1/8`$ via a Third-Root Hyperbolic Spectral Pencil; establish exact BCH Bogomolny SOS, a universal a priori norm cap $`\|V\|_{\mathrm{op}} \le 13.412`$, and the sharp unconditional BCH record $`K_2^{\mathrm{BCH}} < 0.3145`$ ($`348.4\times`$ larger breach of Theorem 10 than Theorem 19(b)'s Furuta-free $`0.31722794`$, certified by 35-digit outward-rounded `mpmath.iv`); and prove the Second-Order Sylvester Inertia Law, the $`m = 2`$ Euler–Betti root identity, zero-float full-V4-enclosure non-compact top-band exact splitting $`P_{\mathrm{top}} = P_1 \oplus P_2`$ (Suite 6), and explicit irreducible $`\mathbb{Z}/2N\mathbb{Z}`$-ring and $`\mathbb{Z}`$-lattice total-vanishing counterexamples with universal second-order refutation $`n_+(H_{\mathrm{full}}|_{\mathbb{S}^{6N}}) \ge 2N^2 + N - 1`$.

The accompanying Lean 4.33.1 + Mathlib formalization comprises 13 proof modules (15 `.lean` files, 23,947 lines, 73 audited top-level theorems across Theorems 1, 3–6, 9–10C, 14–17, 19, 20, and 22) with zero `sorry`, zero warnings, and standard axioms only. All numerical rational/interval bounds in Theorems 4, 11, 12, 17, and 22(c) are checked without floats in 84.9 s by `python3 -B -S verify_all_exact_certificates.py` (Suites 1–6), complemented by standalone pure-`mpmath` BCH verifiers `verify_bch_theorems_iv.py` and `verify_bch_closed_form.py`.

Status remains **Open**: proving exact global optimality of the infinite-tree fixed point for $`s \ge 3`$ across $`1 < p < 2`$ and $`m \ge 2`$, evaluating $`C_{p,m}(\infty)`$ in closed form, and ruling out total spectral vanishing for exact global maximizers remain open. The [audit and reproduction notes](../../references/diaz-mi20-v5-2026-11-28/README.md#audit-notes) record the Lean-verified vs. paper-only scope; no external human peer review or catalog-side independent Lean Comparator run has yet been performed.

## Partial resolution — a prescribed sum of moduli

Fix $`1< p<2`$ and a nonzero positive semidefinite matrix $`B`$.
Write $`q=p/(2-p)`$. For matrices satisfying $`\sum_j |A_j|=B`$,
the following bound is attained for every $`B`$ when
$`m\ge\mathop{\mathrm{rank}}\nolimits(B)`$:

```math
\left\|\sum_{j=1}^m A_j\right\|_p
\le (\mathop{\mathrm{tr}}\nolimits B)^{1/2}
    (\mathop{\mathrm{tr}}\nolimits B^q)^{1/(2q)}.
```

This gives an exact fixed-dimension constant when $`m\ge n`$.
For two summands the bound is attained precisely when the nonzero
eigenvalues of

```math
H=B-\frac{\mathop{\mathrm{tr}}\nolimits B}{\mathop{\mathrm{tr}}\nolimits B^q}\,B^q
```

come in opposite pairs, including multiplicities. This criterion
also applies to prescribed sums of moduli of arbitrarily large rank.
The dimension-independent constant $`C_p(m)`$ still requires controlling
unrestricted $`B`$ of rank greater than $`m`$.

The [Evidence Press candidate, Theorem 2.1 and Lemma 5.1](https://github.com/ipitchford/schatten-sum-of-moduli-constants/blob/v0.1.0-candidate/manuscript.tex)
gives the spectral bound, its rectangular Hölder equality condition,
and the exact constant when $`m\ge n`$. The argument below uses
that condition to test attainability for each prescribed $`B`$.
The source credits Pang's extremal construction and Zhang's
Frobenius argument.

### Equality for a prescribed spectrum

Set $`P_j=|A_j|`$ and write $`A_j=U_jP_j`$ by polar decomposition,
extending each polar factor to a unitary. Form the block rows
$`X=[U_jP_j^{1/2}]_{j=1}^m`$ and $`Y=[P_j^{1/2}]_{j=1}^m`$.
Then $`XY^*=\sum_j A_j`$, $`YY^*=B`$, and
$`\|X\|_2^2=\mathop{\mathrm{tr}}\nolimits B`$. Schatten Hölder with exponents
$`2,2q`$ gives the bound.

Put $`k=(\mathop{\mathrm{tr}}\nolimits B/\mathop{\mathrm{tr}}\nolimits B^q)^{1/2}`$.
Equality forces $`X=kWB^{(q-1)/2}Y`$ for an isometry $`W`$
on the support of $`B`$. To see the equality requirement, take a
dual maximizer $`Z`$ with $`\|Z\|_{p'}=1`$,
$`p'=p/(p-1)`$. The Hölder proof bounds
$`|\mathop{\mathrm{tr}}\nolimits(ZY)^*X|`$ by $`\|X\|_2\|ZY\|_2`$, then
bounds $`\|ZY\|_2^2=\mathop{\mathrm{tr}}\nolimits(Z^*Z B)`$ by
$`\|Z^*Z\|_{p'/2}\|B\|_q`$. Equality in positive trace Hölder
gives $`Z^*Z`$ proportional to $`B^{q-1}`$. Equality in
Hilbert–Schmidt Cauchy–Schwarz makes $`X`$ proportional to
$`ZY`$. The Frobenius norm of $`X`$ fixes $`k`$, with the
phase absorbed into $`W`$.

Work on the support of $`B`$ and define
$`E_j=B^{-1/2}P_j B^{-1/2}`$. The equality requirement gives
$`A_j=kWB^{(q-1)/2}P_j`$. Comparing $`A_j^*A_j`$ with $`P_j^2`$
therefore yields

```math
E_jHE_j=0,\qquad E_j\succeq0,\qquad \sum_j E_j=I.
```

Conversely, any such $`E_j`$ yield
$`A_j=kB^{q/2}E_jB^{1/2}`$. Directly,
$`A_j^*A_j=(B^{1/2}E_jB^{1/2})^2`$, so their moduli sum to
$`B`$. Their sum is $`kB^{(q+1)/2}`$, which attains the bound
because $`p(q+1)/2=q`$. This proves the criterion.

The matrix $`H`$ is traceless. Any traceless Hermitian matrix
has an orthonormal basis on which its quadratic form has zero
diagonal. Choose a unit vector of quadratic form zero by taking a
linear combination of eigenvectors with opposite eigenvalue signs
unless the matrix is zero. Its orthogonal compression is again
traceless, so induction constructs the basis. The rank-one
projections on these vectors satisfy the criterion. Extra summands
can be zero. Maximizing the resulting exact expression over the
eigenvalues $`\lambda_i\ge0`$ of $`B`$ gives the fixed-order
constant for $`m\ge n`$:

```math
\max_{\substack{\lambda_i\ge0\\\sum_i\lambda_i=1}}
\frac{(\sum_i\lambda_i^q)^{1/(2q)}}{(\sum_i\lambda_i^p)^{1/p}}.
```

The source's Lemma 3.1 further reduces this maximum to a single
eigenvalue ratio. The construction also gives this constant for
the class $`\mathop{\mathrm{rank}}\nolimits(B)\le m`$ in arbitrary ambient
dimensions, with $`n=m`$ in the displayed scalar problem.

For two summands write $`E=E_1`$ and $`E_2=I-E`$. The form of
$`H`$ vanishes between any two vectors in the range of either
effect. Any vector in both ranges is in the kernel of $`H`$,
since the two ranges together span the support of $`B`$.
In particular the eigenspaces of $`E`$ for eigenvalues in $`(0,1)`$
lie in that kernel. On the remaining orthogonal sum of the
$`0`$ and $`1`$ eigenspaces, both diagonal blocks of $`H`$ vanish.
Changing the sign of one of these blocks' subspaces conjugates
$`H`$ to $`-H`$, so the spectrum has the claimed symmetry.
Conversely, pair orthonormal eigenvectors $`u,v`$ of $`H`$ for
opposite nonzero eigenvalues. The vectors $`(u+v)/\sqrt2`$ span
one subspace on which the form vanishes and $`(u-v)/\sqrt2`$ span
its orthogonal counterpart. Assign the kernel to either subspace.
Their projections are the two required effects. In the nonsymmetric
case the bound is strict because the set of tuples with fixed modulus
sum is closed and bounded in finite dimensions.

The same criterion gives an exact summand threshold when $`H`$ has
only one positive or only one negative eigenvalue. Compress all the
effects to the support of $`H`$, of dimension $`d=\mathop{\mathrm{rank}}\nolimits(H)`$.
Their ranges still carry the zero form of $`H`$. A subspace on which
this form vanishes projects injectively to each of the positive and
negative eigenspaces, so each compressed effect has rank at most one
under the stated hypothesis. They sum to identity there, giving
$`m\ge d`$. Conversely a neutral orthonormal basis on that support
gives $`d`$ effects, with the kernel of $`H`$ assigned to one of them.
Thus the spectral bound is attained exactly when $`m\ge d`$ in this
case.

## Structural non-attainment and exact 2×2 collapse — 27 November 2026

**Author:** Marcio Diaz (Space AI). [Preprint PDF](../../references/diaz-mi20-2026-11-27/mi20_subquadratic_lee_whitepaper.pdf) · [Zenodo DOI 10.5281/zenodo.24591861](https://doi.org/10.5281/zenodo.24591861) · [Submission and reproduction scripts](../../references/diaz-mi20-2026-11-27/README.md).

For every $`1 < p < 2`$ and $`m \ge 2`$, the optimal constants increase
strictly with matrix dimension over both the real and complex fields
(Theorem 1). This confirms the dimensional growth suggested in Qiu's §5.
Corollary 1 transfers the result to concave-function Lee constants using
Xing Li's Theorem 1.1. On an infinite-dimensional separable Hilbert space,
every summand of an attaining tuple would have to have infinite rank
(Theorem 2).

Theorem 3 determines the same $`2\times 2`$ constant over both fields
for every $`p > 1`$ and $`m \ge 2`$. It is independent of the number of
summands and gives $`C_{3/2,m}(2) = ((107 + 51\sqrt{17})/256)^{1/6}`$
and $`C_{4/3,m}(2) \approx 1.0183023754`$. Theorem 4 supplies explicit
integer $`2\times 3`$ witnesses above the $`2\times 2`$ optimum for
$`p \in \{3/2, 4/3, 5/4\}`$, with exact rational certificates.
Proposition 5 gives a rank obstruction for a finite tuple attaining the
dimension-independent constant at $`p \ge 2`$.

The dimension-independent constant $`C_p(m) = C_{p,m}(\infty)`$
remains undetermined across the requested range. The
[audit and reproduction notes](../../references/diaz-mi20-2026-11-27/README.md#audit-notes)
record the scope of the informal review.

## Reviewed continuation — 13 September 2026

Sidney Holden (Center for Computational Biology, Flatiron Institute, Simons Foundation) supplies the uniform bound $`C_{4/3}(2)\le(861/800)^{1/4}`$ and interpolated two-summand bounds in the [corrected fourth-round report](../../references/holden-continuations-2026-09-13/MI-20/report.pdf), interval certificate and interpolation sections. Exact rational certificates cover a full parameter interval in every matrix order; numerical optimizers are not the proof. The independent review identified and corrected the conjugation in the cyclic-reduction construction before accepting the publication version.

The September report gives different upper and lower bounds. The exact function for every $`m\ge2`$ and $`1< p<2`$ remains undetermined. The report characterizes the constant by a positive power system.

The [independent informal Codex AI-agent review](../../references/holden-continuations-2026-09-13/verification/MI-20/review.md) records its accepted scope and checks. [Submission, original package, reproduction and verified affiliation](../../references/holden-continuations-2026-09-13/README.md). This is not external human peer review or formal verification; no Lean verification was performed.


## Audited dual and projective reductions — 12 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation. [Submission and verified affiliation](../../references/holden-matrix-2026-09-12/README.md).

[Sections 1–4](../../references/holden-matrix-2026-09-12/MI-20/result.md) give the known positive dual formulation (Qiu, Proposition 3.1), a fixed-dimension binary projection reduction, and an all-summands projective dilation preserving the supremum over dimensions. These lemmas leave the dimension-independent constant undetermined.

A separate [independent Codex AI-agent audit](../../references/holden-matrix-2026-09-12/verification/MI-20-MI-27-review.md) passed this limited scope. This is informal automated review; no complete resolution, historical novelty, external human peer review or formal verification is claimed. No Lean verification was performed.

## Problem statement

For a complex square matrix $`X`$, write $`|X|=(X^*X)^{1/2}`$ and $`\|X\|_p=(\mathop{\mathrm{tr}}\nolimits|X|^p)^{1/p}`$. For every integer $`m\ge2`$ and real $`1< p<2`$, determine exactly the dimension-independent constant

```math
C_p(m)=\sup_{n\ge1}\ \sup_{A_1,\ldots,A_m\in\mathbb C^{n\times n},\,\sum_j|A_j|\ne0}
\frac{\|\sum_{j=1}^m A_j\|_p}{\|\sum_{j=1}^m|A_j|\|_p}.
```

Thus the requested answer is the optimal constant, as a function of both $`p`$ and $`m`$, in the corresponding Schatten norm inequality. An upper bound alone does not settle the problem. All matrix orders are included in the same supremum.

These constants quantify the loss when replacing a matrix sum by the sum of its positive semidefinite moduli, an operation common in norm estimates for matrix computations. This is distinct from constants comparing the arithmetic and symmetric moduli of one matrix (catalog MI-09).

## References

1. X. Li, *Sharp Concave-Function Transfer for Lee-Type Schatten Norm Inequalities*, arXiv:2608.25989v1 (2026), §1, equations defining the linear constants, and §4, Problem 4.2. [Full text](https://arxiv.org/html/2608.25989).
2. Q. Tang and S. Zhang, *Generalizing Lee's conjecture on the sum of absolute values of matrices*, Linear Algebra Appl. 731 (2026), 196–204, original candidate and endpoint results. [Preprint](https://arxiv.org/abs/2510.16846).
3. H. Qiu, *Sharp quasi-reverse Minkowski inequality for Schatten norms* (2026), the two-matrix sharp result for $`p\ge2`$ and counterexamples in the subquadratic interval. [Preprint](https://arxiv.org/abs/2608.17565).

Status check (2026-09-10): Li's current v1, dated August 26, explicitly retains this problem after proving equality of the sharp linear and concave-function constants. Its §4 records failure of the Tang–Zhang candidate throughout $`1< p<2`$. Searches for the exact title, “Lee sharp Schatten constants”, and “Tang Zhang conjecture” with 2025/2026 found no later determination of this entire function. This is a bounded literature check, not a guarantee against an unindexed solution.
