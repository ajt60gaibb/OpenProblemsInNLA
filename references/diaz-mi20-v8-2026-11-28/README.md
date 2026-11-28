# MI-20 Version 8 — 100% All-$(1 < p < 2)$ Large-$m$ Tree Closure, Three-Route Gap 1A Theory at $p = 3/2$, 12 New Zero-Float World Records & 8-Anchor Hybrid Envelope, Asymmetric Option-B Closure, and 573-Theorem Bare Lean 4 Formalization

- **Author:** Marcio Diaz (*Space AI*, https://spaceresearch.ai, `marcio.diaz@gmail.com`)
- **Date:** 28 November 2026
- **Problem:** [MI-20](../../matrix-inequalities-and-norms/MI-20/README.md) — Sharp subquadratic Lee constants for sums of matrices (**Status remains Open** for exact evaluation at $p \notin \{4/3, 3/2\}$ and the sole remaining Gap 1A lower-equality step at $p = 3/2$)
- **Version 8 Zenodo DOI:** [`10.5281/zenodo.24637389`](https://doi.org/10.5281/zenodo.24637389) (Concept DOI [`10.5281/zenodo.24625176`](https://doi.org/10.5281/zenodo.24625176))
- **Prior Releases (all preserved intact alongside Version 8):**
  - Version 7: [`references/diaz-mi20-v7-2026-11-28/`](../diaz-mi20-v7-2026-11-28/README.md) (DOI [`10.5281/zenodo.24633784`](https://doi.org/10.5281/zenodo.24633784), 6-line operator-antitone $p = 3/2$ resolution & 14–15 digit certification, universal all-$p$ architecture, 441-theorem bare Lean 4)
  - Version 6: [`references/diaz-mi20-v6-exact-p43-2026-11-28/`](../diaz-mi20-v6-exact-p43-2026-11-28/README.md) (DOI [`10.5281/zenodo.24625177`](https://doi.org/10.5281/zenodo.24625177), exact all-$m$ $p = 4/3$ theorem, 131-theorem bare Lean 4.35.0, V6 multi-$p$ & universal dual certifiers)
  - Version 5: [`references/diaz-mi20-v5-2026-11-28/`](../diaz-mi20-v5-2026-11-28/README.md) (DOI [`10.5281/zenodo.24621394`](https://doi.org/10.5281/zenodo.24621394), 73-theorem Lean 4.33.1 + Mathlib formalization, BCH $K_2^{\mathrm{BCH}} < 0.3145$, Hirota solitons, Suites 1–6)
  - Version 1: [`references/diaz-mi20-2026-11-27/`](../diaz-mi20-2026-11-27/README.md) (PR #397, DOI [`10.5281/zenodo.24591861`](https://doi.org/10.5281/zenodo.24591861))
- **Foundational Attribution:** Builds on Eun-Young Lee (2010) and **Sidney Holden** (September 12–13, 2026: complex interpolation, cyclic reduction, Theorem 3.1, and prior $p = 4/3, m = 2$ record $1.018371575 < C_{4/3}(2) \le 1.01854047$).

## Scope and New Results (Building on Versions 5–7)

All Version 1, 5, 6, and 7 deliverables in `references/diaz-mi20-{2026-11-27,v5-2026-11-28,v6-exact-p43-2026-11-28,v7-2026-11-28}/` remain completely intact. This companion **Version 8** flagship monograph ([`MI20_V8_All_p_Closure_Gap1A_8Anchor_Lean573_Diaz_2026.pdf`](MI20_V8_All_p_Closure_Gap1A_8Anchor_Lean573_Diaz_2026.pdf), 54 pages, 3 figures, 36 theorems, 79 equation tags) establishes:

1. **Three-Route Gap 1A Structural Theory & Local Non-Bifurcation at $p = 3/2$ (Theorem 31, Section 6.6; `v8_p32_gap1a_closure.{py,md}`, `v8_asymmetric_sbec_test.{py,md}`):**
   - **Route C (Continuum Hilbert–Schmidt Operators):** Proves all 5 exact continuum integral-operator identities for $(\mathcal{S}, \mathcal{T}): L^2(\mu_*) \to L^2(\nu_*)$, proves trivial kernels $\ker\mathcal{S} = \ker\mathcal{S}^* = \{0\}$, delivers a **3-line unconditional all-$m$ branching proof** $\rho_\infty(m) = (m - 1)(\|\mathcal{S}\|_{\mathrm{HS}}^2 - 1) < 1$ for every $m \ge 2$, and shows $S_\infty = P_\infty$ immediately yields both $C_{3/2}(m) = C_{\mathrm{cont}}^{(3/2)}(m)$ and an explicit compact extremizer in $(\mathcal{S}_{3/2}(\ell^2))^m$.
   - **Route B (Algebraic & Polar Rigidity):** Proves exact `(E1)+(E2)` equivalence, **6-line all-$n$ non-commuting-$D$ commuting-Hermitian $(M, A)$ global rigidity**, $M_X = M_Q$ rigidity, universal $D = I_n$ polar commutator $[H(R, U), R^2] \equiv R U^* E U R - R^2 E$, **6-line complex $D = I_2$ global rigidity** ($\operatorname{Tr}(H) = -(r_1 \mp r_2)^{-2} < 0$), and an unconditional non-symmetric 1-square identity (zero $Y = Q$ assumed).
   - **Route A (All-$r$ Laguerre–Hardy Asymptotics & Non-Bifurcation):** Derives the exact all-$r$ large-$\Lambda$ Laguerre–Hardy closed-form solution ($\Lambda Q_r \to L_r L_r^T$, spectral edge $\frac{1}{4}$), proves exact block-lower-triangular integer $\det J_0^{(r)} < 0$ for every $r \ge 2$ (`-2`, `-16384`, `-4565043429507072`, ...) yielding unique real-analytic symmetric rank-$r$ branches on $(\Lambda_0(r), \infty)$ by the real-analytic IFT, constructs the exact 1-block potential $\Phi_\Lambda$, and proves the 2-line $\ker(Q - aI)$ squeeze — reinforced by `0/2,290` deflated LM non-symmetric hits, `0/168` adversarial `(MIRACLE-3)` deformations, and direct-`(G2'')` balanced Jacobian non-bifurcation ($\sigma_{\min}(J_{\mathrm{full}}) \in [0.1600, 0.9992]$).
2. **Unified Triple-Contact Regime II Closed-Form Bound & 100% All-$(1 < p < 2)$ Large-$m$ Tree Closure (Theorem 32, Section 7.6; `v8_all_p_master_attack.{py,md}`):**
   - Establishes the closed-form Triple-Contact Regime II bound $C_{\mathrm{TC}}(p, m)$ across $[4/3, 3/2]$ (`K_Jen(3/2) = 1/8` and `K_Jen(2) = 2/(3*sqrt(3))` literally exact, beating V7 $C_{\mathrm{4L}}$ by **`>= 9.46x`–`4,851x`** across `46/46` AST-audited 45-digit `mpmath.iv` rows), extending purely analytic absolute large-$m$ tree closure $0 \le C_p(m) - C_{\mathrm{tree}}(p, m) \le A_p m^{-\beta(p)} \to 0$ with $\beta(p) = \frac{(p-1)(3p-2)}{2p(2-p)} > 0$ to **100% of ALL $1 < p < 2$** (`5x`–`13x` faster than V7 Theorem 27(2) on Regime I).
3. **All-$(1 < p < 2)$ 5-Line $2 \times 2$ $\tanh$-Inertia, Off-Manifold KKT, & Asymmetric Option-B Closure (Theorems 33–34, Sections 8.5–8.6; `v8_all_p_master_attack.{py,md}`, `v8_asymmetric_sbec_test.{py,md}`):**
   - Proves 5-line irreducible $2 \times 2$ Hessian inertia via $\tanh$-concavity across **100% of $(1, 2)$** (plus exact $(s-1)$-dimensional diagonal gauge kernel for all $s \ge 2$), exact off-manifold KKT Lagrangian $\Omega = \frac{2}{\Lambda} H$, universal Primal/Dual branching identity $\rho_{2\kappa}(s)$, operator concavity of $\Psi_{D,\Lambda}(H)$ on $[4/3, 2)$, and direct Schatten-$p$ curvature obstructions (Theorem 33).
   - Closes asymmetric non-zero-flux multi-color tuples ($m \in \{3, 4, 5\}$) and extreme exponents $p \in [1.02, 1.95]$: exact flux-splitting penalty $m_{\mathrm{eff}} < m$, `0/320` complex mixed-rank L-BFGS-B runs beat 60-dps $C_{\mathrm{RG},2}(p, m)$, and `48/48` asymmetric envelope Hessians strictly negative definite (`nPos = 0`) (Theorem 34).
4. **12 New 50-Digit Zero-Float World Records & 8-Anchor Global + Hybrid Envelope (Theorems 35–36 & Section 9.3, all $n \ge 1$, $\mathbb{C}^n$, 0 gaps):**
   - **$p = 5/3$ (`v8_p53_deg6_ncsos.{py,md}`, `25/25` AST-audited `iv.dps = 50` functions):** Universal Polar Löwner–Heinz Families A & B + first-ever zero-float 50-digit 2-atom $\widetilde{M}_{2a}$ proof (`m = 4`):
     - `m = 2`: `1.057348913859 <= C_{5/3}(2) <= 1.057349052106` (gap `<= 1.39e-07`, `>= 1.55x` vs V7, `>= 42.35x` vs V6)
     - `m = 3`: `1.098935623593 <= C_{5/3}(3) <= 1.098935884003` (gap `<= 2.61e-07`, `>= 1.23x` vs V7, `>= 18.16x` vs V6)
     - `m = 4`: `1.132421930734 <= C_{5/3}(4) <= 1.132422196612` (gap `<= 2.66e-07`, `>= 1.88x` vs V7, `>= 16.44x` vs V6; `M2a-2Atom`)
   - **$p \in \{7/4, 5/4, 6/5\}$ (`v8_multi_p_breakthrough.{py,md}`, `38/38` AST-audited `iv.dps = 50` functions):** Parameter-free Kubo–Ando / Opposite-Direction & Dual Hansen weights + exact zero-inverse $2 \times 2$ Schur complements + exact $\sigma_+(\Lambda)$ convexity tangent upgrade:
     - **`p = 7/4` (NEW 8th anchor):** `m = 2`: `[1.068134903889, 1.068135154168]` (`<= 2.51e-07`, **`>= 3,437.93x`** vs V7); `m = 3`: `[1.117213846958, 1.117214087090]` (`<= 2.41e-07`, **`>= 5,136.37x`**); `m = 4`: `[1.156602904866, 1.156603108556]` (`<= 2.04e-07`, **`>= 7,172.77x`**).
     - **`p = 6/5`:** `m = 2`: `[1.007397668918, 1.007404288963]` (`<= 6.63e-06`, `>= 1.45x` V7); `m = 3`: `<= 3.15e-05` (`>= 1.19x`); `m = 4`: `<= 5.00e-05` (`>= 1.08x`).
     - **`p = 5/4`:** `m = 2`: `[1.011065979791, 1.011078666671]` (`<= 1.27e-05`, `>= 1.23x` V7); `m = 3`: `<= 2.79e-05` (`>= 1.06x`); `m = 4`: `<= 4.02e-05` (`>= 1.09x`).
   - **8-Anchor Global & Hybrid Envelope (`rigorous_iv_global_interpolation_v8.py`, whole-file AST zero-float audited: `42` functions, `15,799` nodes, `705` crack-free `iv`-boxes):** Strictly dominates Holden/Classical Prior, V6, and V7 (`[1, 2]` uniform gap `<= 2.4041e-03 / 4.1365e-03 / 5.5202e-03`; `[5/3, 2]` gap `<= 7.5043e-04 / 1.1727e-03 / 1.4754e-03`, **`>= 1.61x`–`1.72x`** vs V7), AND certifies the **first analytic-beats-interpolation crossover (`G5b`)** where $C_{\mathrm{TC}} < U_{\mathrm{V8}}$ inside $(4/3, 3/2)$ for $m = 3$ (`-3.57e-5`, `-1.24e-4`) and $m = 4$ (`-9.85e-5`, `-3.59e-4`, `-4.00e-4`).
5. **Unified Flagship Bare Lean 4 Formalization (`MI20_FormalProof.lean` & `v8_lean_module.lean`, Section 10):**
   - `12,330` lines, `632,951` bytes, **`573` total `theorem`/`lemma` declarations** (`472` public + `101` private across disjoint namespaces `MI20` [`35`], `MI20AllM` [`96`], `MI20V7` [`310`], `MI20V8` [`132`]), **`207` `#print axioms`-audited crown-jewel theorems** (`157` V1–V7 + `50` `MI20V8`; plus exhaustive standard-axioms-only audit of `115/115` public `MI20V8` theorems and `441/441` V1–V7 theorems), **zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, zero custom axioms**, compiling with EXIT CODE 0 and 0 warnings on both **Lean `v4.35.0`** and **Lean `v4.36.0`**.

## Reproduction

```bash
# 1. Unified 573-theorem (207-audited) bare Lean 4 formalization check (v4.35.0 or v4.36.0, 0 warnings):
lean references/diaz-mi20-v8-2026-11-28/MI20_FormalProof.lean
lean references/diaz-mi20-v8-2026-11-28/v8_lean_module.lean

# 2. Zero-float mpmath.iv Version 8 world-record & 8-anchor global certifiers (AST zero-float audited):
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/rigorous_iv_global_interpolation_v8.py
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/v8_all_p_master_attack.py
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/v8_p53_deg6_ncsos.py
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/v8_multi_p_breakthrough.py

# 3. Symbolic (SymPy), 50/60/80-dps analytic, and adversarial verification suites:
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/v8_p32_gap1a_closure.py
python3 -B -u -W default references/diaz-mi20-v8-2026-11-28/v8_asymmetric_sbec_test.py

# 4. Integrity check of all Version 8 artifacts in this directory:
(cd references/diaz-mi20-v8-2026-11-28 && shasum -a 256 -c SHA256SUMS.txt)
```

*(Version 1, 5, 6, and 7 deliverables remain preserved intact in `references/diaz-mi20-{2026-11-27,v5-2026-11-28,v6-exact-p43-2026-11-28,v7-2026-11-28}/`.)*

## Audit Notes

- **Epistemic transparency:** Every theorem in `MI20_V8_All_p_Closure_Gap1A_8Anchor_Lean573_Diaz_2026.pdf` is explicitly classified in the Executive Epistemic Status Ledger as *Purely Analytic*, *Exact $\mathbb{Z}_{>0}/\mathbb{Q}(s)$ Symbolic*, *Zero-Float `mpmath.iv` Certified*, *Bare Lean 4 Machine-Checked*, *Adversarial / High-Precision Verified*, or *Open*. All upper bounds in Sections 4–9 rely on Sidney Holden's Theorem 3.1 (September 2026); all finite-dimensional hierarchy, realification, and lower-bound constructions are independent of Holden's theorem.
- **Review status:** Author submission with local zero-float `mpmath.iv` AST audits, symbolic/high-precision checks, independent multi-agent adversarial review, and dual-compiler bare Lean 4 (`v4.35.0` & `v4.36.0`) compilation; no external human peer review or catalog-side independent verification has yet been performed. Problem **MI-20** remains strictly **Open** for exact evaluation at $p \in (1, 2) \setminus \{4/3, 3/2\}$ and the sole remaining Gap 1A lower-equality step at $p = 3/2$.
