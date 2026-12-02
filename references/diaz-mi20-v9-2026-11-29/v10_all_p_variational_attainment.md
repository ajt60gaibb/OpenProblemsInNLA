# All-$p \in (1, 2)$ Variational Attainment, Exact Envelope Law, $O(r)$ Minimax Phase Transition, Exact Closed-Form Hyperbolic $n = 2$ Reduction, & All-$n$ Gibbs–Duhem 2-Level Classification

**Deliverable Package (V10 Track — Variational Attainment & Global Capped Duality):**
- **Verification Script:** [v10_all_p_variational_attainment.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_all_p_variational_attainment.py) (`1304` lines, `60113` bytes, `40` functions, `15977` AST nodes, `0` AST unused locals, `0` unused imports, `0` forbidden references; 100% self-contained stdlib + `numpy` + `scipy` + `mpmath` only; SHA-256 `5f62dbcf922428a9123333d69935d178d77276e918a8b1fb1c791215ce515975`)
- **Fresh Execution (`python3 -B -u -W default`):** **EXIT CODE `0`** in `12.06s`, `0` stderr bytes (`0` warnings), **Suites 0–4 ALL PASS with `0` violations**.
- **Scope Compliance:** Zero edits to `/Users/marcio/Downloads/Core Rank`, zero edits to frozen V1–V9 or peer V10 files, zero external file I/O.

---

## Executive Summary & Epistemic Status Ledger

Fix any Schatten exponent $p \in (1, 2)$ and set the dual/Holden exponents
$$\kappa \;:=\; \frac{p}{2(p - 1)} \;\in\; (1, \infty), \qquad s \;:=\; \frac{p}{2 - p} \;=\; \frac{\kappa}{\kappa - 1} \;\in\; (1, \infty), \qquad p' \;=\; \frac{p}{p - 1} \;=\; 2\kappa.$$
For an integer $m \ge 2$, the Schatten-$p$ Lee constant over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ is
$$C_p^{\mathbb{F}}(m) \;:=\; \sup_{N \ge 1}\;\sup_{A_1, \dots, A_m \in M_N(\mathbb{F})} \frac{\left\|\sum_{k=1}^m A_k\right\|_p}{\left\|\sum_{k=1}^m |A_k|\right\|_p}.$$
For $\Lambda > 2^{2\kappa - 1}$, the scalar Holden equation $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ has two roots $0 < x_-(\Lambda) < 1 < x_+(\Lambda)$ with $\sigma_+(\Lambda) := x_+^{\kappa - 1}(x_+ - 1) > 0$ and $\sigma_-(\Lambda) := x_-^{\kappa - 1}(1 - x_-) > 0$. On the complex Hermitian Holden manifold
$$\mathcal{H}_p^{(n)}(\Lambda) \;:=\; \Big\{(D, H) \in \operatorname{Diag}_{++}(n) \times \mathbb{H}_{++}^n \;:\; E_{\mathrm{H}}^{(\kappa)}(D, H) := M^{2\kappa - 1} - \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} = 0\Big\}$$
(where $M := D + H$, $G := D^{1/2} H D^{1/2}$), the charge matrix $E := D^{-1/2} G^\kappa D^{-1/2} - \Lambda^{-1} M^{2\kappa - 1}$ automatically commutes with $D$, so $\widehat{E} := D^{1 - 2\kappa} E$ is block-diagonal on the eigenspaces of $D$ (strictly diagonal $\widehat{E} = \operatorname{diag}(\hat e_0, \dots, \hat e_{n-1})$ whenever $d_0, \dots, d_{n-1}$ are pairwise distinct, and diagonalizable at any single point by a $D$-commuting unitary), defining the capped duality ratio
$$\mathcal{R}_p^{\mathrm{cap}}(D, H) \;:=\; 1 - \frac{\lambda_{\min}(\widehat{E})}{\max\!\big(\sigma_+(\Lambda),\, \lambda_{\max}(\widehat{E})\big)}.$$

This deliverable establishes **five self-contained analytic theorems** spanning the entire interval $1 < p < 2$ (Regimes I, II, and III) together with one sharp structural phase-transition discovery on $O(r)$-minimax:

### Strict 4-Category Epistemic Status Ledger

| Category | Claims & Exact Scope | Verification Anchor |
|---|---|---|
| **1. Proved Analytically (Unconditional, Zero Gaps)** | **(a) Theorem 1:** Complete all-$1 < p < 2$ 4-line inequality-only $m$-ary tree lower bound $C_p^{\mathbb{R}}(m)^p = C_p^{\mathbb{C}}(m)^p \ge J_{p,m}(d, S; \sigma)$ (zero Holden equality required), exact `RG_r` match $J_{p,m}^{1/p} = C_{\mathrm{RG}, r}^{(p)}(m)$, 3-line Löwner–Heinz enclosure $S \preceq a_\sigma D^{2(\kappa-1)}$, Two-Case Löwner–Heinz ($\kappa \ge 3/2$) / Araki–Lieb–Thirring ($1 < \kappa < 3/2$) ratio cap $J_{p,m} \le a_\sigma^{s-p}$, 2-line spectral Jensen $\sigma$-cap $\sigma \le \frac{m-1}{\kappa-1}(\frac{\kappa-1}{\kappa})^\kappa$, and compact variational attainment on $\mathcal{K}_r^{(\bar\rho)}(p, m)$ for all $1 < p < 2, m \ge 2, r \ge 1$.<br>**(b) Theorem 2(1)–(2):** Exact all-$p$, all-$r$ on-shell potential identity $2\Lambda\operatorname{Tr}(G^\kappa) - \operatorname{Tr}(M^{2\kappa}) = \Lambda\operatorname{Tr}(D^{2\kappa}\widehat{E})$, exact Envelope Law $\dot T = \sum_{k=1}^{r-1} d_k^{2\kappa}\dot\phi_k$, and exact $O(r)$-stationarity $[D^{-1/2} M^{2\kappa-1} D^{-1/2}, G] = 0$ on every Holden block.<br>**(c) Theorem 3:** 2-line all-$p$ No-Bifurcation Theorem for $(x_+, x_+)$ and $(x_+, x_-)$ on $(0, 1)$, and 4-line Löwner–Heinz spectral enclosure $H \preceq x_+ D$ on $p \in [4/3, 2)$ ($1 < \kappa \le 2$).<br>**(d) Theorem 4:** Exact closed-form hyperbolic reduction of the entire irreducible complex $2\times 2$ Holden moduli space $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ to $F_M(y_M) = \Lambda F_G(y_G)$ (with 1-line Langevin proof that $F_M, F_G$ are strictly increasing $C^\infty$ diffeomorphisms); 4-line Langevin proof of $M_{00} > M_{11}$, $\hat e_0 < -\frac{\mu}{\Lambda} < 0$, and $\Lambda\operatorname{Tr}(D^{2\kappa}\widehat{E}) = -2\mu[1 + \kappa(S_M - S_G)] < -2\mu < 0$ for **all** $1 < p < 2, \Lambda > 2^{2\kappa-1}$; instant corollaries: **zero Type II ($\Phi = 0$) stationary points** on $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$, **unconditional tree contraction $\rho_2(p, m) < 1$**, and **strict Clarke KKT maximality $R_{\mathrm{GD}}(\mathrm{RG}_2) > 1$** for all $1 < p < 2, m > 1$.<br>**(e) Theorem 5:** Exact all-$n$, all-$p$ Gibbs–Duhem $(1, n - 1)$ 2-Level Classification of regular Clarke stationary points of $\mathcal{R}_p^{\mathrm{cap}}$ at pairwise distinct $d_0, \dots, d_{n-1}$ (excluding all $|I_-| \ge 2$ multi-negative regular points and restricting Type I exclusively to `RG_n` blocks vs Type II $|I_-| = 1, \Phi = 0$ surface vs Type III fold walls), exact equivalence $R_{\mathrm{GD}}(\mathrm{RG}_n) = 1/\rho_n$ at the $m$-ary threshold, and strict Clarke KKT negativity for every tangent with $\delta\widehat{E}(v) \neq 0$ iff $\rho_n < 1$. | Complete proofs in §§1–5; audited in Suites 1A–4B |
| **2. Certified Numerically (50-dps `mpmath` & Machine-Precision Float64)** | **(a)** Exact `RG_r` match $J_{p,m}^{1/p} = C_{\mathrm{RG}, r}^{(p)}(m)$, strict non-RG feasible witnesses (`min_slack > 0`, `||Holden|| >= 3.383e-03`) with explicit depth-$L = 6, 8$ finite-dimensional tree matrices beating $J_{\mathrm{nonRG}}^{1/p}$, and `120/120` complex non-commuting ALT checks (`0` violations).<br>**(b)** On-shell potential residual `<= 7.216e-16`, Envelope Law FD check `|err| <= 1.113e-10`, and exact full-slice Morse inertia `(3, 1)`, `(5, 3)`, `(7, 6)` across `p in {5/3, 3/2, 7/5, 4/3, 6/5}`.<br>**(c)** 50-dps certification across `28` $n = 2$ arches (`1058` points, $\kappa \in [1.10, 5.00]$, $x_+ \in [1.05, 10.0]$): `max_Holden_res=2.24e-41`, `max_level_res=5.15e-44`, `max_GD_supercrit_rel_err=1.26e-20`, `0` violations.<br>**(d)** `RG_n` ($n = 2, 3, 4$) full tangent regularity (`rank(dE) = n-1`), `rel||D^{2k}dE|| <= 5.919e-10`, and `|R_GD - 1/rho| <= 5.039e-11`. | Suites 0, 1A–1C, 2A–2B, 3A–3B, 4A |
| **3. Empirically Observed / Discovered Phenomena (Not Proved Globally)** | **(a) $r$-Dependent $O(r)$-Minimax Phase Transition (Suite 2B):** On fixed-$(D, \Gamma)$ orbits $G = U\Gamma U^T$, `RG_r` is a strict global minimum of $f_p(U)$ across all Regime I tested (`5/3, 3/2`, $r = 2, 3, 4$) and at $r = 2$ across all regimes (`7/5, 4/3, 6/5`), **but transitions to a strict $O(r)$-saddle** (`min_eig(H_O) < 0`, `min(f - f_RG) < 0`) at $p = 7/5, r = 4$ and at $p \in \{4/3, 6/5\}, r \in \{3, 4\}$ while full-slice inertia remains `(2r-1, r(r-1)/2)`.<br>**(b) Unimodality of $\hat e_1(y_G)$ & Uniqueness of `RG2` (Suite 3A):** Across all `28` arches (`1058` 50-dps points), $\hat e_1(y_G)$ exhibits `1` peak (`> \sigma_+`), `0` troughs, `1` `RG2` crossing, and $\max \mathcal{R}_p^{\mathrm{cap}} = T_{\mathrm{RG},2}/\sigma_+$.<br>**(c) Complex $n = 3$ Irreducible Island & $n = 4$ Multi-Negative Audit (Suite 4B):** Across `128` irreducible complex $n = 3$ blocks (`32 x 4` exponents) and `32` multi-negative complex $n = 4$ blocks (`8 x 4` exponents), `0` violations of $\operatorname{Tr}(D^{2\kappa}\widehat{E}) < 0$ or $\mathcal{R}_p^{\mathrm{cap}} \le R_{\mathrm{RG}, n}$. | Suites 2B, 3A, 4B |
| **4. Open Frontiers & Explicitly Excluded Claims** | **(a)** An analytic proof of unimodality of $\hat e_1(y_G)$ (ruling out any subcritical fold maximum $\dot{\hat e}_1 = 0$ with $\hat e_1 < \sigma_+$ and proving global uniqueness of `RG2`) remains open; once closed, Theorem 4 immediately completes unconditional global complex $n = 2$ Capped Duality for all $1 < p < 2$.<br>**(b)** Global exclusion of Type II ($|I_-| = 1, \Phi = 0$), Type III (fold), and repeated-$d_k$ degenerate maxima on $\mathcal{H}_p^{(n)}(\Lambda)$ for general $n \ge 3$ remains open (Theorem 5 classifies all regular pairwise-distinct-$d_k$ stationary points and rules out ALL $|I_-| \ge 2$ and all non-RG Type I regular points, while Suite 4B probes local $n = 3, 4$ neighborhoods rather than global $n \ge 3$ moduli space).<br>**(c)** Naive fixed-$(D, \Gamma)$ $O(r)$-minimization of $f_p(U)$ **cannot** characterize `RG_r` globally for $p < 3/2$ and large $r$ (refuted explicitly by Suite 2B). | Explicitly scoped in §§2, 4, 5 |

---

## 1. Theorem 1: All-$p \in (1, 2)$ Inequality-Only Tree Lower Bound, Two-Case Löwner–Heinz / Araki–Lieb–Thirring Ratio Cap, Jensen $\sigma$-Cap, & Compact Attainment

Fix $p \in (1, 2)$ ($\kappa = \frac{p}{2(p-1)} \in (1, \infty)$, $s = \frac{p}{2-p} = \frac{\kappa}{\kappa - 1} \in (1, \infty)$), an integer $m \ge 2$, rank $r \ge 1$, and branching cap $\bar\rho \in (0, 1)$. For $\sigma \ge 0$, let $a_\sigma \in [1, \infty)$ denote the unique root of $a_\sigma^s - a_\sigma = \sigma$ on $[1, \infty)$. With $D := \operatorname{diag}(1, d_1, \dots, d_{r-1})$ and $\rho_p(d) := (m - 1)\sum_{k=1}^{r-1} d_k^{2\kappa}$, define the **all-$p$ inequality-only symmetric tree feasible set**
$$\mathcal{K}_r^{(\bar\rho)}(p, m) \;:=\; \left\{(d, S, \sigma) \in \mathbb{R}_{\ge 0}^{r-1} \times \mathbb{S}_+^r \times \mathbb{R}_{\ge 0} \;:\; \rho_p(d) \le \bar\rho,\;\; S \preceq a_\sigma D^{2(\kappa - 1)},\;\; S^s - D S D \preceq \sigma\operatorname{diag}\!\Big(-\tfrac{1}{m-1}, d_1^{2\kappa}, \dots, d_{r-1}^{2\kappa}\Big)\right\} \tag{1.1}$$
and the **all-$p$ tree Kubo–Ando ratio functional**
$$J_{p, m}(d, S; \sigma) \;:=\; \frac{a_\sigma^s + \dfrac{m - 1}{1 - \rho_p(d)}\operatorname{Tr}(S^s)}{a_\sigma^p + \dfrac{m - 1}{1 - \rho_p(d)}\operatorname{Tr}\!\big((D^{1/2} S D^{1/2})^p\big)}. \tag{1.2}$$

> **Theorem 1 (All-$p \in (1, 2)$ Inequality-Only Tree Lower Bound, Two-Case LH/ALT Ratio Cap, Jensen $\sigma$-Cap, & Compact Attainment — PROVED ANALYTICALLY, Suites 1A–1C).**
> 1. **(4-Line Inequality-Only Tree Lower Bound & Exact `RG_r` Match):** For **every** $(d, S, \sigma) \in \mathcal{K}_r^{(\bar\rho)}(p, m)$ (requiring **neither** Holden's equation $E_{\mathrm{H}}^{(\kappa)} = 0$ **nor** equality in $S^s - D S D$),
>    $$C_p^{\mathbb{R}}(m)^p \;=\; C_p^{\mathbb{C}}(m)^p \;\ge\; J_{p, m}(d, S; \sigma). \tag{1.3}$$
>    When $(D, H)$ is any irreducible symmetric rank-$r$ RG block at $\Lambda > 2^{2\kappa - 1}$ solving $T_r(\Lambda) = \frac{m}{m-1}\sigma_+(\Lambda)$ with $\rho_p(d) < 1$, setting $S := G^{\kappa - 1}$ ($G = D^{1/2} H D^{1/2}$) and $\sigma := \sigma_+$ satisfies (1.1) with equality ($a_{\sigma_+} = x_+^{\kappa - 1}$) and evaluates $J_{p, m}(d, G^{\kappa - 1}; \sigma_+)^{1/p} = C_{\mathrm{RG}, r}^{(p)}(m) = (\Lambda / 2^{2\kappa - 1})^{\frac{1}{2\kappa}}$ identically.
> 2. **(3-Line Löwner–Heinz Enclosure, Two-Case LH/ALT Universal Ratio Cap, 2-Line Jensen $\sigma$-Cap, & Compact Attainment):** For any $D \succ 0$ and $S \in \mathbb{S}_+^r$, the single PSD inequality $S^s - D S D \preceq \sigma\operatorname{diag}(-\frac{1}{m-1}, d_1^{2\kappa}, \dots, d_{r-1}^{2\kappa})$ **automatically implies** ALL THREE bounds:
>    $$S \;\preceq\; a_\sigma D^{2(\kappa - 1)}, \qquad J_{p, m}(d, S; \sigma) \;\le\; a_\sigma^{s - p}, \qquad 0 \;\le\; \sigma \;\le\; \sigma_{\max}(p, m) \;:=\; \frac{m - 1}{\kappa - 1}\!\left(\frac{\kappa - 1}{\kappa}\right)^{\!\kappa}. \tag{1.4}$$
>    Consequently, $\mathcal{K}_r^{(\bar\rho)}(p, m)$ is non-empty and compact for every $p \in (1, 2)$, $m \ge 2$, $r \ge 1$, $\bar\rho \in (0, 1)$, and $J_{p, m}$ attains its global maximum on $\mathcal{K}_r^{(\bar\rho)}(p, m)$.

### 1.1 Complete Proof of Theorem 1

1. **Proof of (1) (4-line inequality-only tree lower bound & exact `RG_r` match):**
   Dropping any coordinate $k \ge 1$ with $d_k = 0$ (as $0 \preceq S \preceq a_\sigma D^{2(\kappa - 1)}$ forces the $k$-th row and column of $S$ to vanish), assume without loss of generality $D \succ 0$ ($r' \le r$). Let $V_{\mathrm{tree}} := \bigcup_{L=0}^\infty (\{1, \dots, m - 1\} \times \{1, \dots, r' - 1\})^L$ be the infinite $m$-ary tree of words $w$ with root $\emptyset$, scalar weights $\alpha_w := \prod_{t=1}^L d_{i_t} \in (0, 1]$ ($\alpha_\emptyset = 1$), and diagonal operator $D_{\mathrm{tree}} e_w := \alpha_w e_w$ on $\ell^2(V_{\mathrm{tree}})$. Define the $m$ block-diagonal PSD operators $S_1, \dots, S_m \ge 0$ on $\ell^2(V_{\mathrm{tree}})$ by placing the $1\times 1$ block $a_\sigma$ on $\operatorname{span}\{e_\emptyset\}$ in $S_1$, placing $(m - 1)$ copies of $S$ on $\operatorname{span}\{e_\emptyset, e_{(j,1)}, \dots, e_{(j,r'-1)}\}$ in $S_j$ ($j = 2, \dots, m$), and recursively at each depth-$L$ vertex $w$ ($L \ge 1$) of color $j_L$ placing $(m - 1)$ copies of the scaled $r'\times r'$ block $S_w := \alpha_w^{2(\kappa - 1)} S$ in the remaining $m - 1$ operators $S_j$ ($j \neq j_L$) on $e_w$ and its $r' - 1$ children of color $j$.
   - *Exact $\alpha_w^{2\kappa}$ homogeneity & telescoping PSD sum:* Since $2(\kappa - 1) s = 2(\kappa - 1)\frac{\kappa}{\kappa - 1} = 2\kappa$ and $2 + 2(\kappa - 1) = 2\kappa$, every scaled block $D_w := \alpha_w D$, $S_w := \alpha_w^{2(\kappa - 1)} S$ obeys
     $$S_w^s - D_w S_w D_w \;=\; \alpha_w^{2\kappa}(S^s - D S D) \;\preceq\; \sigma\,\alpha_w^{2\kappa}\operatorname{diag}\!\Big(-\tfrac{1}{m-1}, d_1^{2\kappa}, \dots, d_{r'-1}^{2\kappa}\Big).$$
     Summing over all child blocks together with the root equality $a_\sigma^s - a_\sigma = +\sigma$ cancels each vertex's parent diagonal $+\sigma\alpha_w^{2\kappa}$ identically against its $(m - 1)$ child blocks' $(m - 1)(-\frac{\sigma}{m-1}\alpha_w^{2\kappa})$, giving the single global operator inequality on $\ell^2(V_{\mathrm{tree}})$:
     $$M_{\mathrm{KA}} \;:=\; \frac{1}{m}\sum_{j=1}^m S_j^s \;\preceq\; D_{\mathrm{tree}}\!\left(\frac{1}{m}\sum_{j=1}^m S_j\right)\!D_{\mathrm{tree}} \;=:\; D_{\mathrm{tree}} N_{\mathrm{KA}} D_{\mathrm{tree}}.$$
   - *4-line Löwner–Heinz ($t^{1/2}$) operator bound (zero inverses):* On $\mathcal{H} := \mathbb{C}^m \otimes \ell^2(V_{\mathrm{tree}})$, set $T := \operatorname{diag}(S_1, \dots, S_m) \ge 0$, let $\{f_1, \dots, f_m\}$ be the discrete Fourier orthonormal basis of $\mathbb{C}^m$ ($|(f_k)_j|^2 = 1/m$), and let $P_k := (f_k f_k^*) \otimes I_{\ell^2}$. Define
     $$A_k^{(\infty)} \;:=\; T^{s/2} P_k T^{1/2}, \qquad Y_k^{(\infty)} \;:=\; T^{1/2} P_k (I_m \otimes D_{\mathrm{tree}}) P_k T^{1/2} \;\ge\; 0.$$
     Since $P_k T^s P_k = P_k(I_m \otimes M_{\mathrm{KA}})P_k$, $P_k T P_k = P_k(I_m \otimes N_{\mathrm{KA}})P_k$, and $P_k$ commutes with $I_m \otimes D_{\mathrm{tree}}$, direct multiplication yields
     $$|A_k^{(\infty)}|^2 \;=\; T^{1/2} P_k (I_m \otimes M_{\mathrm{KA}}) P_k T^{1/2} \;\preceq\; T^{1/2} P_k (I_m \otimes D_{\mathrm{tree}} N_{\mathrm{KA}} D_{\mathrm{tree}}) P_k T^{1/2} \;=\; (Y_k^{(\infty)})^2.$$
     By the Löwner–Heinz inequality ($t \mapsto t^{1/2}$ is operator monotone on $[0, \infty)$), $|A_k^{(\infty)}| \preceq Y_k^{(\infty)}$ for every $k = 1, \dots, m$. Summing over $k$ ($\sum_k P_k = I$) yields
     $$\sum_{k=1}^m A_k^{(\infty)} \;=\; T^{\frac{s+1}{2}}, \qquad \sum_{k=1}^m |A_k^{(\infty)}| \;\preceq\; \sum_{k=1}^m Y_k^{(\infty)} \;=\; T^{1/2}(I_m \otimes D_{\mathrm{tree}}) T^{1/2}.$$
   - *Exact trace evaluation, finite-rank truncation, & realification:* Observe $\frac{s+1}{2} p = \frac{1}{2 - p}\cdot p = s$ and $(2\kappa - 1) p = (2\kappa - 1)\frac{2\kappa}{2\kappa - 1} = 2\kappa$. Since $\sum_{L=0}^\infty \sum_{|w|=L}\alpha_w^{2\kappa} = \sum_{L=0}^\infty \rho_p(d)^L = \frac{1}{1 - \rho_p(d)} < \infty$ and every block obeys $0 \preceq S_w \preceq a_\sigma D_w^{2(\kappa - 1)}$, we have
     $$\left\|\sum_{k=1}^m A_k^{(\infty)}\right\|_p^p \;=\; \operatorname{Tr}(T^s) \;=\; a_\sigma^s + \frac{m - 1}{1 - \rho_p(d)}\operatorname{Tr}(S^s) \;<\; \infty,$$
     $$\left\|\sum_{k=1}^m |A_k^{(\infty)}|\right\|_p^p \;\le\; \operatorname{Tr}\!\Big(\big(T^{1/2}(I_m \otimes D_{\mathrm{tree}}) T^{1/2}\big)^p\Big) \;=\; a_\sigma^p + \frac{m - 1}{1 - \rho_p(d)}\operatorname{Tr}\!\big((D^{1/2} S D^{1/2})^p\big) \;<\; \infty$$
     (using Weyl eigenvalue monotonicity on $0 \preceq \sum |A_k^{(\infty)}| \preceq \sum Y_k^{(\infty)}$). Thus $0 \preceq |A_k^{(\infty)}| \preceq Y_k^{(\infty)} \in \mathcal{S}_p(\mathcal{H})$ forces $A_k^{(\infty)} \in \mathcal{S}_p(\mathcal{H})$ with $\|\sum_k A_k^{(\infty)}\|_p^p / \|\sum_k |A_k^{(\infty)}|\|_p^p \ge J_{p,m}(d, S; \sigma)$. Truncating by the finite-rank depth-$\le L$ orthogonal projections $Q_L \uparrow I$ gives $A_k^{(L)} := Q_L A_k^{(\infty)} Q_L \to A_k^{(\infty)}$ in $\mathcal{S}_p$; by $\mathcal{S}_p$-norm continuity of $A \mapsto |A|$ for $1 < p < \infty$ (Kosaki 1984 / Davies 1988), $\|\sum_k |A_k^{(L)}|\|_p \to \|\sum_k |A_k^{(\infty)}|\|_p$, proving $C_p^{\mathbb{C}}(m)^p \ge J_{p, m}(d, S; \sigma)$. Realification $\Phi(A) = \begin{pmatrix}\operatorname{Re} A & -\operatorname{Im} A \\ \operatorname{Im} A & \operatorname{Re} A\end{pmatrix}$ preserves $|\Phi(A)| = \Phi(|A|)$ and scales $\|\Phi(A)\|_p^p = 2\|A\|_p^p$, giving $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m) \ge J_{p, m}(d, S; \sigma)^{1/p}$.
   - *Exact `RG_r` equality:* On an `RG_r` block $(D, H)$ solving $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ and $\widehat{E} = \operatorname{diag}(-\frac{\sigma_+}{m-1}, \sigma_+, \dots, \sigma_+)$, set $S := G^{\kappa - 1}$ and $\sigma := \sigma_+$. Then $S^s = G^\kappa$, $D S D = D G^{\kappa - 1} D = D^{1/2}(\Lambda^{-1} M^{2\kappa - 1})D^{1/2}$, and
     $$S^s - D S D \;=\; D^{1/2}\!\big(D^{-1/2} G^\kappa D^{-1/2} - \Lambda^{-1} M^{2\kappa - 1}\big) D^{1/2} \;=\; D^{2\kappa}\widehat{E} \;=\; \sigma_+\operatorname{diag}\!\Big(-\tfrac{1}{m-1}, d_1^{2\kappa}, \dots, d_{r-1}^{2\kappa}\Big)$$
     with exact equality, and $a_{\sigma_+} = x_+^{\kappa - 1}$ satisfies $a_{\sigma_+}^s - a_{\sigma_+} = x_+^\kappa - x_+^{\kappa - 1} = \sigma_+$. Moreover, $(D^{1/2} S D^{1/2})^p = \Lambda^{-p} M^{(2\kappa - 1)p} = \Lambda^{-p} M^{2\kappa}$ and $a_{\sigma_+}^p = x_+^{(\kappa - 1)p} = \Lambda^{-p}(1 + x_+)^{2\kappa}$. By unshifted Euler homogeneity (Theorem 2(1) below), $\operatorname{Tr}(M^{2\kappa}) = 2\Lambda\operatorname{Tr}(G^\kappa) - \Lambda\operatorname{Tr}(D^{2\kappa}\widehat{E}) = 2\Lambda\operatorname{Tr}(G^\kappa) + \frac{\Lambda\sigma_+}{m-1}(1 - \rho_p(d))$. Since $(1 + x_+)^{2\kappa} + \Lambda\sigma_+ = (1 + x_+)^{2\kappa - 1}(1 + x_+ + x_+ - 1) = 2\Lambda x_+^\kappa$, the denominator of (1.2) collapses identically to
     $$a_{\sigma_+}^p + \frac{m - 1}{1 - \rho_p(d)}\Lambda^{-p}\operatorname{Tr}(M^{2\kappa}) \;=\; 2\Lambda^{1 - p}\!\left(x_+^\kappa + \frac{m - 1}{1 - \rho_p(d)}\operatorname{Tr}(G^\kappa)\right),$$
     yielding $J_{p, m}(d, G^{\kappa - 1}; \sigma_+) = \frac{\Lambda^{p - 1}}{2}$ and hence $J_{p, m}(d, G^{\kappa - 1}; \sigma_+)^{1/p} = (\Lambda / 2^{2\kappa - 1})^{\frac{1}{2\kappa}} = C_{\mathrm{RG}, r}^{(p)}(m)$.

2. **Proof of (2) (3-line Löwner–Heinz enclosure, Two-Case LH/ALT ratio cap, 2-line Jensen $\sigma$-cap, & compact attainment):**
   - *3-line Löwner–Heinz enclosure $S \preceq a_\sigma D^{2(\kappa - 1)}$:* For $D \succ 0$, let $t := \lambda_{\max}(D^{-(\kappa - 1)} S D^{-(\kappa - 1)}) \ge 0$, so $S \preceq t D^{2(\kappa - 1)}$. Since $D S D \preceq t D^{2\kappa}$ and $\operatorname{diag}(-\frac{1}{m-1}, d_1^{2\kappa}, \dots) \preceq D^{2\kappa}$, the PSD inequality gives $S^s \preceq (t + \sigma) D^{2\kappa}$. Because $1/s = \frac{\kappa - 1}{\kappa} \in (0, 1)$, applying the operator-monotone power $u \mapsto u^{1/s}$ gives $S \preceq (t + \sigma)^{1/s} D^{2(\kappa - 1)}$, forcing $t \le (t + \sigma)^{1/s} \implies t^s - t \le \sigma = a_\sigma^s - a_\sigma \implies t \le a_\sigma$, i.e., $S \preceq a_\sigma D^{2(\kappa - 1)}$.
   - *Two-Case universal ratio cap $J_{p, m}(d, S; \sigma) \le a_\sigma^{s - p}$ (ALL $1 < p < 2$):* It suffices to prove $\operatorname{Tr}(S^s) \le a_\sigma^{s - p}\operatorname{Tr}((D^{1/2} S D^{1/2})^p) = a_\sigma^{s - p}\operatorname{Tr}((S^{1/2} D S^{1/2})^p)$ whenever $0 \preceq S \preceq a_\sigma D^{2(\kappa - 1)}$.
     - **Case 1 ($1 < p \le 3/2$, i.e. $\kappa \ge 3/2$):** Set $r_0 := \frac{1}{2(\kappa - 1)} \in (0, 1]$. By Löwner–Heinz ($u \mapsto u^{r_0}$ is operator monotone), $S^{r_0} \preceq a_\sigma^{r_0} D$. Conjugating by $S^{1/2}$ gives $S^{1 + r_0} \preceq a_\sigma^{r_0} S^{1/2} D S^{1/2}$. By Weyl eigenvalue monotonicity, raising eigenvalues to power $p$ and summing yields $\operatorname{Tr}(S^{(1 + r_0)p}) \le a_\sigma^{r_0 p}\operatorname{Tr}((S^{1/2} D S^{1/2})^p)$. Since $(1 + r_0) p = \frac{2\kappa - 1}{2(\kappa - 1)}\cdot\frac{2\kappa}{2\kappa - 1} = \frac{\kappa}{\kappa - 1} = s$ and $r_0 p = s - p$, we obtain $\operatorname{Tr}(S^s) \le a_\sigma^{s - p}\operatorname{Tr}((D^{1/2} S D^{1/2})^p)$.
     - **Case 2 ($3/2 < p < 2$, i.e. $1 < \kappa < 3/2$):** Set $\alpha := 2(\kappa - 1) \in (0, 1)$. By the **Araki–Lieb–Thirring inequality** ($\operatorname{Tr}((A^{\alpha/2} B^\alpha A^{\alpha/2})^q) \le \operatorname{Tr}((A^{1/2} B A^{1/2})^{\alpha q})$ for all $A, B \succeq 0$, $q > 0$, and $\alpha \in (0, 1]$), applied with $A = S$, $B = D$, and $q = p/\alpha > 0$, combined with $D^\alpha \succeq a_\sigma^{-1} S \implies S^{\alpha/2} D^\alpha S^{\alpha/2} \succeq a_\sigma^{-1} S^{1 + \alpha}$ and Weyl monotonicity:
       $$\operatorname{Tr}\!\big((S^{1/2} D S^{1/2})^p\big) \;\ge\; \operatorname{Tr}\!\big((S^{\alpha/2} D^\alpha S^{\alpha/2})^{p/\alpha}\big) \;\ge\; a_\sigma^{-p/\alpha}\operatorname{Tr}\!\big(S^{(1 + \alpha)p/\alpha}\big) \;=\; a_\sigma^{-(s - p)}\operatorname{Tr}(S^s),$$
       using $\frac{p}{\alpha} = \frac{p}{2(\kappa - 1)} = s - p$ and $\frac{(1 + \alpha)p}{\alpha} = \frac{2\kappa - 1}{2(\kappa - 1)}\cdot\frac{2\kappa}{2\kappa - 1} = s$.
     In both cases $\operatorname{Tr}(S^s) \le a_\sigma^{s - p}\operatorname{Tr}((D^{1/2} S D^{1/2})^p)$, and since $a_\sigma^s / a_\sigma^p = a_\sigma^{s - p}$, mediant comparison immediately gives $J_{p, m}(d, S; \sigma) \le a_\sigma^{s - p}$.
   - *2-line spectral Jensen $\sigma$-cap & compact attainment:* Reading the $(0, 0)$ entry of $S^s - D S D \preceq \sigma\operatorname{diag}(-\frac{1}{m-1}, d_1^{2\kappa}, \dots)$ yields $(S^s)_{00} - S_{00} \le -\frac{\sigma}{m - 1}$. Because $s > 1$, $u \mapsto u^s$ is convex on $[0, \infty)$, so by spectral Jensen's inequality $(S^s)_{00} = \langle e_0, S^s e_0 \rangle \ge \langle e_0, S e_0 \rangle^s = S_{00}^s$, whence
     $$\frac{\sigma}{m - 1} \;\le\; S_{00} - S_{00}^s \;\le\; \max_{u \ge 0}(u - u^s) \;=\; s^{-\frac{1}{s - 1}}\!\left(1 - \frac{1}{s}\right) \;=\; \frac{1}{\kappa - 1}\!\left(\frac{\kappa - 1}{\kappa}\right)^{\!\kappa}.$$
     Hence every $(d, S, \sigma) \in \mathcal{K}_r^{(\bar\rho)}(p, m)$ is uniformly bounded ($0 \le d_k \le (\bar\rho / (m - 1))^{\frac{1}{2\kappa}}$, $0 \le \sigma \le \sigma_{\max}(p, m)$, $1 \le a_\sigma \le a_{\sigma_{\max}}$, $0 \preceq S \preceq a_{\sigma_{\max}} I_r$) by closed inequalities, and $\mathcal{K}_r^{(\bar\rho)}(p, m)$ is non-empty (containing $(0, 0, 0)$ and the rank-1 block). Continuity of $J_{p, m}$ (denominator $\ge a_\sigma^p \ge 1$) yields global compact attainment. $\square$

### 1.2 Verification Tables (Suites 1A–1C)

**Table 1A** (`Suite 1A`, All-$p$ `RG_r` exact equality, Löwner–Heinz $S \preceq a_\sigma D^{2(\kappa-1)}$, Two-Case LH/ALT ratio cap, & Jensen $\sigma$-cap):

| `p` | `kap` | `m` | `r` | `rho_p` | `sig/J_cap` | `lam_max/a` | `ratio/a^(s-p)` | `J^(1/p)` | `C_RG(r)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `1.167` | `2` | `2` | `4.580e-07` | `0.549358` | `0.471120` | `0.00276545` | `1.068134904` | `1.068134904` |
| `7/4` | `1.167` | `2` | `3` | `4.581e-07` | `0.549358` | `0.577969` | `0.00276545` | `1.068134904` | `1.068134904` |
| `7/4` | `1.167` | `10` | `2` | `3.851e-09` | `0.340914` | `0.307511` | `0.00012299` | `1.310204713` | `1.310204713` |
| `5/3` | `1.250` | `2` | `2` | `1.363e-05` | `0.577537` | `0.444556` | `0.01689797` | `1.057348913` | `1.057348913` |
| `5/3` | `1.250` | `2` | `3` | `1.365e-05` | `0.577537` | `0.577315` | `0.01689824` | `1.057348914` | `1.057348914` |
| `5/3` | `1.250` | `10` | `3` | `9.814e-07` | `0.368580` | `0.391133` | `0.00215343` | `1.263462139` | `1.263462139` |
| `3/2` | `1.500` | `2` | `2` | `4.241e-04` | `0.619067` | `0.427841` | `0.11588615` | `1.036437096` | `1.036437096` |
| `3/2` | `1.500` | `2` | `3` | `4.291e-04` | `0.619068` | `0.597050` | `0.11594058` | `1.036437167` | `1.036437167` |
| `3/2` | `1.500` | `10` | `3` | `2.242e-04` | `0.416356` | `0.432554` | `0.04063221` | `1.169974680` | `1.169974680` |
| `4/3` | `2.000` | `2` | `2` | `2.613e-03` | `0.646887` | `0.430348` | `0.33335194` | `1.018370821` | `1.018370821` |
| `4/3` | `2.000` | `2` | `3` | `2.708e-03` | `0.646916` | `0.623097` | `0.33409732` | `1.018371559` | `1.018371559` |
| `4/3` | `2.000` | `10` | `3` | `3.407e-03` | `0.452031` | `0.508854` | `0.19617907` | `1.086170302` | `1.086170302` |
| `5/4` | `2.500` | `2` | `2` | `4.969e-03` | `0.657566` | `0.433895` | `0.48176219` | `1.011064636` | `1.011064636` |
| `5/4` | `2.500` | `2` | `3` | `5.242e-03` | `0.657651` | `0.635223` | `0.48336203` | `1.011065937` | `1.011065937` |
| `5/4` | `2.500` | `10` | `3` | `8.643e-03` | `0.465853` | `0.549872` | `0.33979938` | `1.051890888` | `1.051890888` |
| `6/5` | `3.000` | `2` | `2` | `6.926e-03` | `0.663272` | `0.436373` | `0.57993859` | `1.007396091` | `1.007396091` |
| `6/5` | `3.000` | `2` | `3` | `7.399e-03` | `0.663421` | `0.641914` | `0.58211423` | `1.007397608` | `1.007397608` |
| `6/5` | `3.000` | `10` | `3` | `1.390e-02` | `0.473176` | `0.573905` | `0.44820768` | `1.034670737` | `1.034670737` |

**Table 1B** (`Suite 1B`, strict non-RG feasible witnesses with zero Holden equality & explicit finite-depth $m = 2$ real tree truncations at $L = 6, 8$):

| `p` | `min_slack` | `\|\|Holden\|\|` | `lam_max/a` | `J_nonRG^(1/p)` | `C_tree(L=6)` | `C_tree(L=8)` | `n_v(L=8)` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `4.497e-09` | `3.959e-03` | `0.469854` | `1.064335322` | `1.06813453` | `1.06813453` | `9` |
| `5/3` | `8.208e-08` | `3.829e-03` | `0.443346` | `1.054995098` | `1.05734861` | `1.05734861` | `9` |
| `3/2` | `1.043e-06` | `3.419e-03` | `0.426652` | `1.035403069` | `1.03643693` | `1.03643693` | `9` |
| `4/3` | `2.557e-06` | `3.383e-03` | `0.429138` | `1.017897781` | `1.01837075` | `1.01837075` | `9` |
| `5/4` | `2.908e-06` | `4.181e-03` | `0.432670` | `1.010757876` | `1.01106460` | `1.01106460` | `9` |
| `6/5` | `2.868e-06` | `5.867e-03` | `0.435139` | `1.007168575` | `1.00739607` | `1.00739607` | `9` |

- **Suite 1C (Direct Non-Commuting ALT Adversarial Audit, $1 < \kappa < 3/2$):** `120/120` random complex non-commuting PD pairs (dimensions `2..5` across $\kappa \in \{1.08, 7/6, 1.25, 1.40\}$) passed with `0` violations, `min_rel(ALT)=+6.076e-05` and `min_rel(cap)=+6.787e-03`.

---

## 2. Theorem 2: All-$p$ Exact Envelope Law, $O(r)$ Stationarity, & Discovery of the Fixed-$(D, \Gamma)$ $O(r)$-Minimax Phase Transition

For $D = \operatorname{diag}(1, d_1, \dots, d_{r-1}) \succ 0$ and $H \in \mathbb{S}_{++}^r$ ($M = D + H$, $G = D^{1/2} H D^{1/2}$), define the unshifted and shifted potentials
$$\Phi_{\Lambda, \kappa}^{(0)}(D, H) \;:=\; \frac{\Lambda}{\kappa}\operatorname{Tr}(G^\kappa) - \frac{1}{2\kappa}\operatorname{Tr}(M^{2\kappa}), \qquad \Phi_{\Lambda, \kappa}(D, H) \;:=\; \Phi_{\Lambda, \kappa}^{(0)}(D, H) - \frac{\Lambda\sigma_+}{2\kappa}\sum_{k=1}^{r-1} d_k^{2\kappa}. \tag{2.1}$$

> **Theorem 2 (Exact All-$p$ On-Shell Potential, All-$r$ Envelope Law, & Exact $O(r)$ Stationarity — PROVED ANALYTICALLY, Suites 2A–2B).**
> 1. **(Exact On-Shell Potential & All-$r$ Envelope Law):** On the Holden locus $\{E_{\mathrm{H}}^{(\kappa)}(D, H) = 0\}$,
>    $$2\Lambda\operatorname{Tr}(G^\kappa) - \operatorname{Tr}(M^{2\kappa}) \;=\; \Lambda\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big), \qquad \Phi_{\Lambda, \kappa}(D, H) \;=\; \frac{\Lambda}{2\kappa}\!\left(\sigma_+ - T + \sum_{k=1}^{r-1} d_k^{2\kappa}\phi_k\right), \tag{2.2}$$
>    where $T := \sigma_+ - \hat e_0$ and $\phi_k := \hat e_k - \sigma_+$ ($1 \le k \le r - 1$). Along any smooth curve $t \mapsto (D(t), H(t))$ on $\{E_{\mathrm{H}}^{(\kappa)} = 0\}$ with $d_0(t) \equiv 1$,
>    $$\dot T(t) \;=\; \sum_{k=1}^{r-1} d_k(t)^{2\kappa}\,\dot\phi_k(t) \qquad \Longleftrightarrow \qquad \operatorname{Tr}\!\big(D(t)^{2\kappa}\,\dot{\widehat{E}}(t)\big) \;=\; 0. \tag{2.3}$$
> 2. **(Exact $O(r)$ Stationarity):** For fixed $(D, \Gamma)$ ($\Gamma = \operatorname{diag}(\gamma_1, \dots, \gamma_r) \succ 0$) and $U \in O(r)$, setting $G(U) := U \Gamma U^T$ and $H(U) := D^{-1/2} G(U) D^{-1/2}$ reduces maximizing $\Phi_{\Lambda, \kappa}(D, H(U))$ over $O(r)$ to minimizing $f_p(U) := \operatorname{Tr}((D + D^{-1/2} U \Gamma U^T D^{-1/2})^{2\kappa})$. Its Riemannian gradient on $O(r)$ is $\operatorname{grad}_{O(r)} f_p(U) = 2\kappa[D^{-1/2} M^{2\kappa - 1} D^{-1/2}, G(U)]\, U$, which vanishes identically on every Holden block ($D^{-1/2} M^{2\kappa - 1} D^{-1/2} = \Lambda G^{\kappa - 1}$).

### 2.1 Complete Proof of Theorem 2

1. **Proof of (1):** Multiplying $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ on the right by $M = D + H$ gives $M^{2\kappa} = M^{2\kappa - 1} D + \Lambda D^{1/2} G^\kappa D^{-1/2}$, and subtracting $D M^{2\kappa - 1}$ from both sides yields the exact all-$n$ matrix identity
   $$M^{2\kappa} - (D M^{2\kappa - 1} + M^{2\kappa - 1} D) \;=\; \Lambda D\big(D^{-1/2} G^\kappa D^{-1/2} - \Lambda^{-1} M^{2\kappa - 1}\big) \;=\; \Lambda D E \;=\; \Lambda D^{2\kappa}\widehat{E}. \tag{2.4}$$
   Since both the LHS and $E$ are Hermitian, $D E = (D E)^* = E D$, proving $[E, D] \equiv 0$ automatically. Taking the trace of $M^{2\kappa} = M^{2\kappa - 1} D + \Lambda D^{1/2} G^\kappa D^{-1/2}$ gives $\operatorname{Tr}(D M^{2\kappa - 1}) = \operatorname{Tr}(M^{2\kappa}) - \Lambda\operatorname{Tr}(G^\kappa)$; substituting into the trace of (2.4) yields $2\Lambda\operatorname{Tr}(G^\kappa) - \operatorname{Tr}(M^{2\kappa}) = \Lambda\operatorname{Tr}(D^{2\kappa}\widehat{E})$, and dividing by $2\kappa$ then subtracting $\frac{\Lambda\sigma_+}{2\kappa}\sum_{k=1}^{r-1} d_k^{2\kappa}$ gives (2.2). For the Envelope Law (2.3), along any smooth curve on $\{E_{\mathrm{H}}^{(\kappa)} = 0\}$ with $d_0 \equiv 1$, the ambient differentials $\nabla_H \Phi_{\Lambda, \kappa} = -E_{\mathrm{H}}^{(\kappa)} = 0$ and $\partial_{d_k}\Phi_{\Lambda, \kappa} = \Lambda d_k^{2\kappa - 1}(\hat e_k - \sigma_+) = \Lambda d_k^{2\kappa - 1}\phi_k$ yield $\frac{d}{dt}\Phi_{\Lambda, \kappa} = \Lambda\sum_{k=1}^{r-1} d_k^{2\kappa - 1}\phi_k \dot d_k$. Substituting this into the time derivative of the RHS of (2.2) cancels $\Lambda\sum_{k=1}^{r-1} d_k^{2\kappa - 1}\phi_k \dot d_k$ identically and leaves $\frac{\Lambda}{2\kappa}(-\dot T + \sum_{k=1}^{r-1} d_k^{2\kappa}\dot\phi_k) = 0$, proving (2.3).
2. **Proof of (2):** For $dU = K U$ ($K^T = -K \in \mathfrak{so}(r)$), $dG = [K, G]$ and $dM = D^{-1/2}[K, G] D^{-1/2}$. Letting $A := D^{-1/2} M^{2\kappa - 1} D^{-1/2} \in \mathbb{S}_{++}^r$, trace cyclicity gives $df_p(K U) = 2\kappa\operatorname{Tr}(A(K G - G K)) = 2\kappa\operatorname{Tr}([G, A] K) = 2\kappa\langle [A, G], K\rangle_F$, proving $\operatorname{grad}_{O(r)} f_p(U) = 2\kappa [A, G]\, U$. On any Holden block, $A = \Lambda G^{\kappa - 1}$ commutes with $G$, so $\operatorname{grad}_{O(r)} f_p(U) \equiv 0$. $\square$

### 2.2 Verification Tables & Discovery of the $O(r)$-Minimax Phase Transition (Suites 2A–2B)

**Table 2A** (`Suite 2A`, Exact On-Shell Potential Identity & Envelope Law Verification at $r = 3, m = 2$):

| `p` | `kap` | `\|Phi - on_shell\|` | `dT_FD` | `sum d^{2k} v_k` | `\|err\|` |
|---:|---:|---:|---:|---:|---:|
| `7/4` | `1.167` | `2.776e-16` | `4.5802250881e-07` | `4.5801900642e-07` | `3.502e-12` |
| `5/3` | `1.250` | `0.000e+00` | `1.3640810703e-05` | `1.3640792699e-05` | `1.800e-11` |
| `3/2` | `1.500` | `1.665e-16` | `4.2624936913e-04` | `4.2624926638e-04` | `1.028e-10` |
| `4/3` | `2.000` | `3.331e-16` | `2.6468352787e-03` | `2.6468351860e-03` | `9.270e-11` |
| `5/4` | `2.500` | `7.216e-16` | `5.0571909438e-03` | `5.0571910193e-03` | `7.552e-11` |
| `6/5` | `3.000` | `6.661e-16` | `7.0713376404e-03` | `7.0713377518e-03` | `1.113e-10` |

**Table 2B** (`Suite 2B`, Exact $O(r)$ Stationarity, Fixed-$(D, \Gamma)$ $O(r)$-Hessian Phase Transition, & Invariant Full-Slice Morse Inertia across Regimes I–III, `8` random Cayley `L-BFGS-B` starts per row):

| `p` | `r` | `\|\|[A,G]\|\|_F` | `min_eig(H_O)` | `min(f-f_RG)` | `O(r)_type` | `Hess_inertia` |
|---:|---:|---:|---:|---:|:---:|:---:|
| `5/3` | `2` | `1.533e-19` | `+1.6993e-02` | `-1.1102e-15` | `GLOB-MIN` | `(3, 1)` |
| `5/3` | `3` | `4.608e-19` | `+2.9106e-06` | `-4.4409e-16` | `GLOB-MIN` | `(5, 3)` |
| `5/3` | `4` | `5.424e-19` | `+3.4030e-09` | `+5.5622e-13` | `GLOB-MIN` | `(7, 6)` |
| `3/2` | `2` | `4.907e-18` | `+8.3983e-02` | `-1.1102e-15` | `GLOB-MIN` | `(3, 1)` |
| `3/2` | `3` | `4.943e-18` | `+1.9043e-04` | `-8.8818e-16` | `GLOB-MIN` | `(5, 3)` |
| `3/2` | `4` | `1.229e-17` | `+1.2543e-06` | `-1.7764e-15` | `GLOB-MIN` | `(7, 6)` |
| `7/5` | `2` | `1.963e-17` | `+1.4165e-01` | `-1.5543e-15` | `GLOB-MIN` | `(3, 1)` |
| `7/5` | `3` | `1.475e-17` | `+4.7300e-04` | `-1.1102e-15` | `GLOB-MIN` | `(5, 3)` |
| `7/5` | `4` | `5.152e-18` | `-1.3886e-05` | `-5.8251e-06` | `O(r)-SADL` | `(7, 6)` |
| `4/3` | `2` | `1.399e-17` | `+1.9016e-01` | `-1.7764e-15` | `GLOB-MIN` | `(3, 1)` |
| `4/3` | `3` | `1.571e-18` | `-3.7770e-04` | `-1.9516e-04` | `O(r)-SADL` | `(5, 3)` |
| `4/3` | `4` | `1.965e-17` | `-7.8162e-04` | `-1.3847e-03` | `O(r)-SADL` | `(7, 6)` |
| `6/5` | `2` | `0.000e+00` | `+4.3455e-01` | `-1.4211e-14` | `GLOB-MIN` | `(3, 1)` |
| `6/5` | `3` | `8.024e-17` | `-6.0097e-02` | `-6.3523e-02` | `O(r)-SADL` | `(5, 3)` |
| `6/5` | `4` | `7.878e-16` | `-7.0328e-02` | `-1.0900e-01` | `O(r)-SADL` | `(7, 6)` |

> **Key Structural Discovery (`Suite 2B`):** While the **full slice Morse inertia** of $\Phi_{\Lambda, \kappa}(D_\perp, H)$ at `RG_r` remains rigidly `(2r - 1, \binom{r}{2})` (`(3, 1), (5, 3), (7, 6)`) across **all** Regimes I–III and exact $O(r)$-stationarity holds everywhere (`||[A,G]||_F <= 7.878e-16`), the pure fixed-$(D, \Gamma)$ $O(r)$-orbit Hessian $\operatorname{Hess}_{O(r)} f_p(U_{\mathrm{RG}})$ exhibits an **$r$-dependent phase transition above $\kappa = 3/2$** ($p < 3/2$): `RG_r` is a strict global minimum of $f_p$ across Regime I ($5/3, 3/2$, $r = 2..4$) and at $r = 2$ for all $1 < p < 2$, but becomes a strict $O(r)$-saddle at `p = 7/5, r = 4` (`min_eig(H_O) = -1.3886e-05`, `min(f-f_RG) = -5.8251e-06`) and at `p in {4/3, 6/5}, r in {3, 4}` (`-3.7770e-04` to `-7.0328e-02`). Thus fixed-$(D, \Gamma)$ $O(r)$-minimization characterizes `RG_r` on Regime I and $r = 2$, whereas Regime II–III higher ranks require the full coupled $(D_\perp, H)$ Morse slice.

---

## 3. Theorem 3: Exact 2-Line All-$p$ No-Bifurcation Theorem & 4-Line Spectral Enclosure on $p \in [4/3, 2)$

> **Theorem 3 (All-$p$ No-Bifurcation Theorem & Löwner–Heinz Spectral Enclosure — PROVED ANALYTICALLY, Suite 3B).**
> 1. **(2-Line All-$p$ No-Bifurcation Theorem for $(x_+, x_+)$ and $(x_+, x_-)$):** For **every** $\kappa > 1$, $\Lambda > 2^{2\kappa - 1}$, and $d \in (0, 1)$, the exact Daleckii–Krein $2\times 2$ off-diagonal linearization around a reducible block $\operatorname{diag}(1, d)$, $\operatorname{diag}(x_a, d x_b)$ ($x_a, x_b \in \{x_-, x_+\}$),
>    $$\frac{(1 + x_a)^{2\kappa - 1} - d^{2\kappa - 1}(1 + x_b)^{2\kappa - 1}}{(1 + x_a) - d(1 + x_b)} \;=\; \Lambda d\,\frac{x_a^{\kappa - 1} - d^{2\kappa - 2} x_b^{\kappa - 1}}{x_a - d^2 x_b} \;\Longleftrightarrow\; \frac{x_a^{\kappa - 1} - d^{2\kappa - 1} x_b^{\kappa - 1}}{(1 + x_a) - d(1 + x_b)} \;=\; d\,\frac{x_a^{\kappa - 1} - d^{2\kappa - 2} x_b^{\kappa - 1}}{x_a - d^2 x_b}, \tag{3.1}$$
>    has **ZERO roots** $d \in (0, 1)$ for BOTH $(x_a, x_b) = (x_+, x_+)$ and $(x_a, x_b) = (x_+, x_-)$.
> 2. **(4-Line Löwner–Heinz Spectral Enclosure on $p \in [4/3, 2)$):** For every $p \in [4/3, 2)$ ($1 < \kappa \le 2$), $\Lambda > 2^{2\kappa - 1}$, and every $n\times n$ complex Hermitian Holden solution $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ with $X := D^{-1/2} H D^{-1/2}$, we have $x_-(\Lambda) \le \lambda_{\max}(X) \le x_+(\Lambda)$ (in particular $H \preceq x_+(\Lambda) D$), and either $X = x_+ I_n$ or $\lambda_{\min}(X) \le x_-(\Lambda)$.

### 3.1 Complete Proof of Theorem 3

1. **Proof of (1):** Using $(1 + x_a)^{2\kappa - 1} = \Lambda x_a^{\kappa - 1}$ and $(1 + x_b)^{2\kappa - 1} = \Lambda x_b^{\kappa - 1}$ yields the second form of (3.1).
   - **Case $(x_+, x_+)$:** Cancelling $x_+^{\kappa - 1} > 0$, (3.1) reduces to $\frac{x_+}{1 + x_+} = \frac{d(1 - d^{2\kappa - 2})}{(1 + d)(1 - d^{2\kappa - 1})}$. For every $d \in (0, 1)$ and $\kappa > 1$, $(1 - d^{2\kappa - 2}) < (1 - d^{2\kappa - 1})$ and $\frac{d}{1 + d} < \frac{1}{2}$, whereas $x_+ > 1 \implies \frac{x_+}{1 + x_+} > \frac{1}{2}$, so $\frac{x_+}{1+x_+} - \frac{d(1-d^{2\kappa-2})}{(1+d)(1-d^{2\kappa-1})} > 0$ strictly!
   - **Case $(x_+, x_-)$:** Since $x_+ > 1 > x_- > 0$ and $d \in (0, 1)$, both denominators in (3.1) are strictly positive, and $x_+^{\kappa - 1} > x_-^{\kappa - 1} > d^{2\kappa - 2} x_-^{\kappa - 1} > d^{2\kappa - 1} x_-^{\kappa - 1} > 0$. Therefore
     $$\frac{x_+^{\kappa - 1} - d^{2\kappa - 1} x_-^{\kappa - 1}}{x_+^{\kappa - 1} - d^{2\kappa - 2} x_-^{\kappa - 1}} \;>\; 1 \;>\; \frac{d\big((1 + x_+) - d(1 + x_-)\big)}{x_+ - d^2 x_-},$$
     where the right inequality is $(x_+ - d^2 x_-) - d(1 + x_+ - d - d x_-) = (1 - d)(x_+ - d) > 0$ (as $x_+ > 1 > d > 0$)!
2. **Proof of (2):** Set $\lambda_{\max} := \lambda_{\max}(X)$ and $\lambda_{\min} := \lambda_{\min}(X) > 0$. Since $G = D^{1/2} H D^{1/2} = D X D \preceq \lambda_{\max} D^2$ and $\kappa - 1 \in (0, 1]$ is operator monotone on $[0, \infty)$ for $1 < \kappa \le 2$, Löwner–Heinz gives $G^{\kappa - 1} \preceq \lambda_{\max}^{\kappa - 1} D^{2\kappa - 2}$, so $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} \preceq \Lambda \lambda_{\max}^{\kappa - 1} D^{2\kappa - 1}$. Applying the operator-monotone power $u \mapsto u^{\frac{1}{2\kappa - 1}}$ ($\frac{1}{2\kappa - 1} \in (0, 1)$) gives $D + H = M \preceq (\Lambda \lambda_{\max}^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$, hence $1 + \lambda_{\max} \le (\Lambda\lambda_{\max}^{\kappa - 1})^{\frac{1}{2\kappa - 1}}$, i.e., $(1 + \lambda_{\max})^{2\kappa - 1} \le \Lambda \lambda_{\max}^{\kappa - 1}$, forcing $\lambda_{\max} \in [x_-, x_+]$. Identically, $G \succeq \lambda_{\min} D^2$ yields $(1 + \lambda_{\min})^{2\kappa - 1} \ge \Lambda\lambda_{\min}^{\kappa - 1}$, forcing $\lambda_{\min} \le x_-$ or $\lambda_{\min} \ge x_+$ (the latter with $\lambda_{\max} \le x_+$ forces $X = x_+ I_n$). $\square$

- **Suite 3B Certification (`18` $(\kappa, x_+)$ pairs $\times$ `250` points $d \in (0, 1)$):** `min_gap(x_+,x_+)=+6.775068e-02 > 0`, `min_gap(x_+,x_-)=+2.396778e-05 > 0` (`ZERO roots!`).

---

## 4. Theorem 4: Exact Closed-Form Hyperbolic Reduction of $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ & 4-Line Langevin Proof of $\operatorname{Tr}(D^{2\kappa}\widehat{E}) < 0$ for ALL $1 < p < 2$

Consider any irreducible complex $2\times 2$ Hermitian Holden solution $(D, H) \in \mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ for **arbitrary** $p \in (1, 2)$ ($\kappa > 1$) and $\Lambda > 2^{2\kappa - 1}$. By scaling and permutation symmetry, normalize $D = \operatorname{diag}(1, d)$ with $0 < d < 1$ (at $d = 1$, $M$ and $G$ commute, forcing every solution to be unitarily reducible with $H \sim \operatorname{diag}(x_i)$ and $\mathcal{R}_p^{\mathrm{cap}} \le T_{\mathrm{RG},1}/\sigma_+$) and write $H = \begin{pmatrix} a & z \\ \bar z & b \end{pmatrix} \succ 0$ with $z \neq 0$. Let $0 < m_1 < m_2$ and $0 < g_1 < g_2$ denote the eigenvalues of $M = D + H$ and $G = D^{1/2} H D^{1/2}$, and define the **Langevin function** and **hyperbolic profile functions**:
$$L(t) \;:=\; \coth(t) - \frac{1}{t}, \qquad \Psi(r, y) \;:=\; \frac{r\sinh\!\left(\frac{y}{r - 1}\right)}{\sinh\!\left(\frac{r y}{r - 1}\right)} \qquad (r > 1,\; y > 0), \tag{4.1}$$
$$F_M(y_M) \;:=\; \left(\frac{\sinh(y_M)}{\sinh\!\left(\frac{y_M}{2\kappa - 1}\right)}\right)^{\!2\kappa - 1}, \qquad F_G(y_G) \;:=\; \frac{\sinh(y_G)^{\kappa - 1}\,\sinh\!\left(\frac{\kappa y_G}{\kappa - 1}\right)^{\!\kappa}}{\sinh\!\left(\frac{y_G}{\kappa - 1}\right)^{\!2\kappa - 1}}. \tag{4.2}$$

> **Theorem 4 (Exact Closed-Form Hyperbolic Reduction of $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ & 4-Line Langevin Theorem — PROVED ANALYTICALLY, Suite 3A).**
> For **every** $p \in (1, 2)$ ($\kappa > 1$), **every** $\Lambda > 2^{2\kappa - 1}$, and **every** irreducible complex $2\times 2$ Holden block $(D, H) \in \mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ normalized to $D = \operatorname{diag}(1, d)$, $0 < d < 1$:
> 1. **(Exact Matrix Level-Set Identities & Eigenvalue Bracketing):** There exist unique constants $\mu, \gamma > 0$ with $\mu = \Lambda \gamma$ such that
>    $$M^{2\kappa} - (1 + d) M^{2\kappa - 1} \;=\; -\mu I_2, \qquad G^\kappa - d G^{\kappa - 1} \;=\; -\gamma I_2, \tag{4.3}$$
>    forcing $0 < m_1 < \frac{2\kappa - 1}{2\kappa}(1 + d) < m_2 < 1 + d$, $0 < g_1 < \frac{\kappa - 1}{\kappa} d < g_2 < d$, $a < d$, $b < 1$, and $\Delta_M := \frac{m_2^{2\kappa - 1} - m_1^{2\kappa - 1}}{m_2 - m_1} = \frac{\mu}{(1 + d - m_1)(1 + d - m_2)} = \Lambda d\,\Delta_G$.
> 2. **(Exact Hyperbolic Parametrization Eliminating $d$ Completely):** Defining $\xi_1 := 1 - \frac{m_2}{1 + d} < \frac{1}{2\kappa} < \xi_2 := 1 - \frac{m_1}{1 + d}$ in $(0, 1)$, $\eta_1 := 1 - \frac{g_2}{d} < \frac{1}{\kappa} < \eta_2 := 1 - \frac{g_1}{d}$ in $(0, 1)$, $y_M := \frac{2\kappa - 1}{2}\ln(\xi_2 / \xi_1) > 0$, and $y_G := \frac{\kappa - 1}{2}\ln(\eta_2 / \eta_1) > 0$, the exact $2\times 2$ determinant identity $(1 + d - m_1)(1 + d - m_2) = \frac{1}{d}(d - g_1)(d - g_2)$ yields
>    $$\frac{2\sqrt{d}}{1 + d} \;=\; \frac{\Psi(2\kappa, y_M)}{\Psi(\kappa, y_G)} \;\in\; (0, 1), \qquad F_M(y_M) \;=\; \Lambda\, F_G(y_G). \tag{4.4}$$
>    Both $F_M : (0, \infty) \to ((2\kappa - 1)^{2\kappa - 1}, \infty)$ and $F_G : (0, \infty) \to ((\kappa - 1)^{\kappa - 1}\kappa^\kappa, \infty)$ are **strictly increasing $C^\infty$ diffeomorphisms**. Consequently, every point of $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda) / (U(1) \times \mathbb{R}_{>0})$ is uniquely determined by the single scalar $y_G > 0$ (within the open feasibility locus where $\Psi(2\kappa, y_M) < \Psi(\kappa, y_G)$ and $|z|^2 = a b - g_1 g_2 / d > 0$).
> 3. **(4-Line Langevin Proof of $M_{00} > M_{11}$, $\hat e_0 < 0$, & $\operatorname{Tr}(D^{2\kappa}\widehat{E}) < 0$):** Setting $S_M := \frac{2\cosh(y_M)}{\Psi(2\kappa, y_M)}$ and $S_G := \frac{2\cosh(y_G)}{\Psi(\kappa, y_G)}$, we have unconditionally $y_M > y_G > 0$, $S_M > S_G > 2$, and the exact closed-form identities:
>    $$(1 - d)(M_{00} - M_{11}) \;=\; 2\kappa (1 + d)^2 \xi_1 \xi_2 (S_M - S_G) \;>\; 0 \quad (\Longrightarrow M_{00} > M_{11}), \tag{4.5}$$
>    $$\Lambda \hat e_0 \;=\; -\mu\!\left[1 + \kappa\!\left(\frac{2}{1 + d} S_M - S_G\right)\right] \;<\; -\mu \;<\; 0, \qquad \Lambda\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big) \;=\; -2\mu\big[1 + \kappa(S_M - S_G)\big] \;<\; -2\mu \;<\; 0. \tag{4.6}$$
> 4. **(Instant Corollaries for ALL $1 < p < 2$):**
>    - **(Zero Type II Regular Maxima on $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$):** Along the supercritical locus $\{\hat e_1 > \sigma_+\}$, Gibbs–Duhem $d\hat e_0 = -d^{2\kappa} d\hat e_1$ yields
>      $$\frac{d}{dy_G}\!\left(1 - \frac{\hat e_0}{\hat e_1}\right) \;=\; \frac{\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big)}{\hat e_1^2}\,\frac{d\hat e_1}{dy_G}, \tag{4.7}$$
>      with strictly negative prefactor everywhere. Hence **zero** Type II ($\Phi = 0$) stationary points exist on $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ for any $p \in (1, 2)$.
>    - **(Unconditional Tree Contraction & Strict Clarke KKT Maximality of `RG2`):** Evaluating (4.6) at any `RG2` block ($\hat e_0 = -\psi$, $\hat e_1 = \sigma_+$, $m - 1 = \sigma_+ / \psi$) yields $-\psi + d_1^{2\kappa}\sigma_+ < 0$, i.e., **$\rho_2(p, m) = (m - 1) d_1^{2\kappa} < 1$** and **$R_{\mathrm{GD}}(\mathrm{RG}_2) = 1/\rho_2 > 1$** unconditionally for **every** $p \in (1, 2)$ and **every** $m > 1$.

### 4.1 Complete Proof of Theorem 4

1. **Proof of (1):** From (2.4), $M^{2\kappa} - (D M^{2\kappa - 1} + M^{2\kappa - 1} D) = \Lambda D E$ is diagonal, and $\Lambda E = \Lambda D^{-1/2}(G^\kappa - D G^{\kappa - 1} D) D^{-1/2}$ is diagonal. Since $d_0 = 1 > d_1 = d > 0$, their $(0, 1)$ off-diagonal entries vanish:
   $$\big(M^{2\kappa} - (1 + d) M^{2\kappa - 1}\big)_{01} \;=\; 0, \qquad \big(G^\kappa - d G^{\kappa - 1}\big)_{01} \;=\; 0.$$
   Because $z \neq 0$, $M$ and $G$ have simple spectra $0 < m_1 < m_2$ and $0 < g_1 < g_2$, and their eigenbasis matrix products $u_{10}\bar u_{11} = -u_{20}\bar u_{21} \neq 0$ and $v_{10}\bar v_{11} = -v_{20}\bar v_{21} \neq 0$ are nonzero. Dividing out these factors gives $m_1^{2\kappa - 1}(1 + d - m_1) = m_2^{2\kappa - 1}(1 + d - m_2) =: \mu$ and $g_1^{\kappa - 1}(d - g_1) = g_2^{\kappa - 1}(d - g_2) =: \gamma$. Since $f_M(m) := m^{2\kappa - 1}(1 + d - m)$ is strictly unimodal on $(0, 1 + d)$ with unique peak at $\frac{2\kappa - 1}{2\kappa}(1 + d)$ and $f_M \le 0$ on $[1 + d, \infty)$, two distinct positive roots force $0 < m_1 < \frac{2\kappa - 1}{2\kappa}(1 + d) < m_2 < 1 + d$ and $\mu > 0$; identically $0 < g_1 < \frac{\kappa - 1}{\kappa} d < g_2 < d$ and $\gamma > 0$. Because both eigenvalues of $M^{2\kappa} - (1 + d) M^{2\kappa - 1}$ equal $-\mu$ (resp. $-\gamma$ for $G^\kappa - d G^{\kappa - 1}$), the $2\times 2$ matrix identities (4.3) hold. Reading the $(0, 0)$ entry of (2.4) via both (4.3) identities yields
   $$\Lambda \hat e_0 \;=\; -\mu - (1 - d)(M^{2\kappa - 1})_{00} \;=\; -\Lambda\gamma - (1 - d)\Lambda (G^{\kappa - 1})_{00};$$
   since $(M^{2\kappa - 1})_{00} = \Lambda (G^{\kappa - 1})_{00}$ from $E_{\mathrm{H}}^{(\kappa)} = 0$, we conclude $\mu = \Lambda \gamma$ identically! Similarly, the $(1, 1)$ entry gives $\Lambda d^{2\kappa}\hat e_1 = -\mu + (1 - d)(M^{2\kappa - 1})_{11}$. By $2\times 2$ functional calculus $M^{2\kappa - 1} = \Delta_M M + \beta_M I_2$ with $\beta_M := \frac{m_2 m_1^{2\kappa - 1} - m_1 m_2^{2\kappa - 1}}{m_2 - m_1}$, subtracting $m_2^{2\kappa - 1} = \frac{\mu}{1 + d - m_2}$ and $m_1^{2\kappa - 1} = \frac{\mu}{1 + d - m_1}$ gives $\Delta_M = \frac{\mu}{(1 + d - m_1)(1 + d - m_2)}$ (and $\Delta_G = \frac{\gamma}{(d - g_1)(d - g_2)}$), while the $(0, 1)$ entry of $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ gives $\Delta_M z = \Lambda d\Delta_G z \implies \Delta_M = \Lambda d\Delta_G$. Furthermore, from $m_2^{2\kappa} - m_1^{2\kappa} = (1 + d)(m_2^{2\kappa - 1} - m_1^{2\kappa - 1})$, we have
   $$(m_2 - m_1)\big(\Delta_M(1 + d - m_1 - m_2) - \beta_M\big) \;=\; (1 + d)(m_2^{2\kappa - 1} - m_1^{2\kappa - 1}) - (m_2^{2\kappa} - m_1^{2\kappa}) \;=\; 0,$$
   so $\beta_M = \Delta_M(1 + d - M_{00} - M_{11})$, giving $(M^{2\kappa - 1})_{00} = \Delta_M(1 + d - M_{11}) = \Delta_M(1 - b)$ and $(M^{2\kappa - 1})_{11} = \Delta_M(1 + d - M_{00}) = \Delta_M(d - a)$! Finally, $G \prec d I_2 \implies a = G_{00} < d$ and $d b = G_{11} < d \implies b < 1$.
2. **Proof of (2):** Direct expansion of $\det(M) = (1 + a)(d + b) - |z|^2$ and $\det(G) = d(ab - |z|^2)$ eliminates $|z|^2$ identically:
   $$(1 + d - m_1)(1 + d - m_2) \;=\; (1 + d)^2 - (1 + d)(1 + d + a + b) + (d + d a + b + a b - |z|^2) \;=\; \frac{d^2 - d(a + d b) + d(ab - |z|^2)}{d} \;=\; \frac{(d - g_1)(d - g_2)}{d}.$$
   In the ordered scaled variables $0 < \xi_1 := 1 - \frac{m_2}{1 + d} < \frac{1}{2\kappa} < \xi_2 := 1 - \frac{m_1}{1 + d} < 1$ and $0 < \eta_1 := 1 - \frac{g_2}{d} < \frac{1}{\kappa} < \eta_2 := 1 - \frac{g_1}{d} < 1$, the product identity reads $(1 + d)^2 \xi_1 \xi_2 = d\,\eta_1 \eta_2$. For any $r > 1$, setting $u := (\alpha_2 / \alpha_1)^{\frac{1}{r - 1}} = e^{2 w} > 1$ ($w = \frac{y}{r - 1} > 0$) turns the level-set equation $\alpha_1(1 - \alpha_1 / r)^{r - 1} = \alpha_2(1 - \alpha_2 / r)^{r - 1}$ into the linear equation $1 - \frac{\alpha_1}{r} = u(1 - \frac{u^{r - 1}\alpha_1}{r})$, yielding closed forms
   $$\alpha_1 \;=\; r\,\frac{u - 1}{u^r - 1} \;=\; e^{-y}\Psi(r, y), \qquad \alpha_2 \;=\; u^{r - 1}\alpha_1 \;=\; e^{+y}\Psi(r, y),$$
   $$\sqrt{\alpha_1 \alpha_2} \;=\; \Psi(r, y), \qquad \frac{1}{\alpha_1} + \frac{1}{\alpha_2} \;=\; \frac{2\cosh(y)}{\Psi(r, y)}, \qquad \frac{\alpha_1}{r}\!\left(1 - \frac{\alpha_1}{r}\right)^{\!r - 1} \;=\; \frac{\Psi(r, y)^r}{r^r}\!\left(\frac{\sinh(y)}{\sinh\!\left(\frac{y}{r - 1}\right)}\right)^{\!r - 1}$$
   (since $1 - \frac{\alpha_1}{r} = u\frac{u^{r - 1} - 1}{u^r - 1} = \frac{e^w\sinh(y)}{r\sinh(w)}\Psi(r, y)$ and $e^{-y}(e^w)^{r - 1} = 1$). Applying these to $\alpha_{M, i} := 2\kappa\xi_i$ ($r = 2\kappa$) and $\alpha_{G, i} := \kappa\eta_i$ ($r = \kappa$) converts $(1 + d)^2\xi_1\xi_2 = d\eta_1\eta_2$ into $\frac{2\sqrt{d}}{1 + d} = \frac{\Psi(2\kappa, y_M)}{\Psi(\kappa, y_G)}$. Substituting $\left(\frac{(1 + d)^2}{d}\right)^\kappa = 2^{2\kappa}\left(\frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)}\right)^{2\kappa}$ into $\mu = \Lambda \gamma$ cancels $\kappa^{-2\kappa}$ and eliminates $d$ completely into $F_M(y_M) = \Lambda F_G(y_G)$ (4.4).
   - *1-line diffeomorphism proofs:* Since $\sinh(t) > t > 0$ on $(0, \infty)$, the Langevin function $L(t) = \coth(t) - \frac{1}{t} > 0$ satisfies $L'(t) = \frac{1}{t^2} - \frac{1}{\sinh^2 t} > 0$ (strictly increasing) and $(t\coth t)' = \frac{\sinh(2t) - 2t}{2\sinh^2 t} > 0$. Hence:
     $$\frac{d}{dy}\ln F_M(y) \;=\; \frac{2\kappa - 1}{y}\!\left(y\coth(y) - \frac{y}{2\kappa - 1}\coth\!\left(\frac{y}{2\kappa - 1}\right)\right) \;>\; 0 \quad (\text{as } 2\kappa - 1 > 1),$$
     and with $w := \frac{y}{\kappa - 1} > 0$, using $\frac{(\kappa - 1)^2}{(\kappa - 1)w} + \frac{\kappa^2}{\kappa w} - \frac{2\kappa - 1}{w} = 0$, $L(\kappa w) > L(w) > 0$, and $\kappa^2 - (2\kappa - 1) = (\kappa - 1)^2 > 0$:
     $$\frac{d}{dw}\ln F_G\big((\kappa - 1)w\big) \;=\; (\kappa - 1)^2 L\big((\kappa - 1)w\big) + \kappa^2 L(\kappa w) - (2\kappa - 1) L(w) \;>\; (\kappa - 1)^2 L(w) \;>\; 0.$$
   Thus both $F_M, F_G$ are strictly increasing $C^\infty$ diffeomorphisms onto their stated ranges.
3. **Proof of (3) (4-line Langevin proof):** For any $r > 1$ and $y > 0$ ($w = \frac{y}{r - 1} > 0$), direct differentiation of $\ln\Psi(r, y) = \ln r + \ln\sinh(w) - \ln\sinh(r w)$ gives
   $$\partial_y\ln\Psi(r, y) \;=\; -\frac{1}{(r - 1)w}\Big((r w)\coth(r w) - w\coth(w)\Big) \;<\; 0,$$
   $$\partial_r\ln\Psi(r, y) \;=\; \frac{1}{r} + \frac{w}{r - 1}\big(\coth(r w) - \coth(w)\big) \;=\; \frac{w}{r - 1}\big(L(r w) - L(w)\big) \;>\; 0!$$
   Because $0 < d < 1 \implies \frac{2\sqrt{d}}{1 + d} < 1$ and $2\kappa > \kappa > 1$,
   $$\Psi(2\kappa, y_M) \;=\; \frac{2\sqrt{d}}{1 + d}\,\Psi(\kappa, y_G) \;<\; \Psi(\kappa, y_G) \;<\; \Psi(2\kappa, y_G).$$
   Strict decrease of $\Psi(2\kappa, \cdot)$ forces **$y_M > y_G > 0$**, hence $\cosh(y_M) > \cosh(y_G) > 1$ and therefore $S_M = \frac{2\cosh(y_M)}{\Psi(2\kappa, y_M)} > \frac{2\cosh(y_G)}{\Psi(\kappa, y_G)} = S_G > 2$. Now solving $a + b = m_1 + m_2 - (1 + d)$ and $a + d b = g_1 + g_2$ gives $(1 - d)(1 - b) = (1 + d)(\xi_1 + \xi_2) - d(\eta_1 + \eta_2)$ and $(1 - d)(d - a) = d(\eta_1 + \eta_2) - d(1 + d)(\xi_1 + \xi_2)$. Dividing by $(1 + d)^2 \xi_1 \xi_2 = d\,\eta_1\eta_2$ and multiplying by $\Delta_M = \frac{\mu}{(1 + d)^2 \xi_1 \xi_2}$ yields
   $$(1 - d)(M_{00} - M_{11}) \;=\; (1 - d)\big((1 - b) - (d - a)\big) \;=\; 2\kappa (1 + d)^2 \xi_1 \xi_2 (S_M - S_G) \;>\; 0,$$
   $$\Lambda \hat e_0 \;=\; -\mu - (1 - d)\Delta_M(1 - b) \;=\; -\mu\!\left[1 + \kappa\!\left(\frac{2}{1 + d} S_M - S_G\right)\right] \;<\; -\mu \;<\; 0$$
   (as $\frac{2}{1 + d} S_M > S_M > S_G$), and adding $\Lambda d^{2\kappa}\hat e_1 = -\mu + (1 - d)\Delta_M(d - a)$ yields
   $$\Lambda\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big) \;=\; -2\mu - (1 - d)\Delta_M\big((1 - b) - (d - a)\big) \;=\; -2\mu\big[1 + \kappa(S_M - S_G)\big] \;<\; -2\mu \;<\; 0.$$
4. **Proof of (4):** By Gibbs–Duhem (Theorem 2(1)), $\dot{\hat e}_0 = -d^{2\kappa}\dot{\hat e}_1$; differentiating $1 - \frac{\hat e_0}{\hat e_1}$ immediately yields (4.7) with strictly negative prefactor $\operatorname{Tr}(D^{2\kappa}\widehat{E}) / \hat e_1^2 < 0$. Finally, at any `RG2` block ($\hat e_0 = -\psi$, $\hat e_1 = \sigma_+$, $m - 1 = \sigma_+/\psi$), (4.6) reads $-\psi + d_1^{2\kappa}\sigma_+ < 0 \iff \rho_2(p, m) = \frac{\sigma_+}{\psi} d_1^{2\kappa} < 1 \iff R_{\mathrm{GD}}(\mathrm{RG}_2) = 1/\rho_2 > 1$. $\square$

### 4.2 50-dps Certification Table (Suite 3A)

**Table 3A** (`Suite 3A`, 50-dps certification across `28` arches / `1058` points, representative `15`-row slice):

| `kap` | `xp` | `n_pts` | `max_H_res` | `max_lvl_res` | `min(yM-yG)` | `min(SM-SG)` | `max_TrD2kE` | `peaks/tr` | `cross` | `maxR/RG2` |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|
| `1.10` | `1.05` | `21` | `6.68e-50` | `1.79e-50` | `3.952e+00` | `2.545e+03` | `-4.246e-01` | `1/0` | `1` | `1.0000000` |
| `1.10` | `1.50` | `20` | `2.82e-48` | `6.39e-49` | `5.044e+00` | `2.769e+04` | `-3.468e-01` | `1/0` | `1` | `1.0000000` |
| `1.10` | `10.0` | `19` | `2.24e-41` | `5.15e-44` | `1.319e+01` | `1.558e+12` | `-7.085e-02` | `1/0` | `1` | `1.0000000` |
| `1.50` | `1.05` | `33` | `2.92e-51` | `2.26e-51` | `9.596e-01` | `4.024e+00` | `-2.617e-01` | `1/0` | `1` | `0.9999847` |
| `1.50` | `1.50` | `30` | `1.07e-50` | `4.22e-51` | `1.308e+00` | `1.121e+01` | `-2.043e-01` | `1/0` | `1` | `0.9999818` |
| `1.50` | `10.0` | `27` | `5.75e-49` | `4.64e-51` | `3.598e+00` | `5.337e+03` | `-2.615e-02` | `1/0` | `1` | `1.0000000` |
| `2.00` | `1.05` | `42` | `2.14e-50` | `1.10e-50` | `5.018e-01` | `9.598e-01` | `-1.724e-01` | `1/0` | `1` | `0.9995962` |
| `2.00` | `1.50` | `39` | `2.98e-50` | `5.85e-51` | `7.624e-01` | `2.736e+00` | `-1.215e-01` | `1/0` | `1` | `0.9999902` |
| `2.00` | `10.0` | `34` | `6.95e-50` | `9.21e-51` | `2.376e+00` | `3.807e+02` | `-7.628e-03` | `1/0` | `1` | `1.0000000` |
| `3.00` | `1.05` | `54` | `1.69e-49` | `5.61e-50` | `2.408e-01` | `2.725e-01` | `-9.950e-02` | `1/0` | `1` | `0.9988917` |
| `3.00` | `1.50` | `50` | `8.57e-50` | `4.74e-50` | `4.395e-01` | `1.012e+00` | `-5.466e-02` | `1/0` | `1` | `0.9999050` |
| `3.00` | `10.0` | `45` | `8.04e-50` | `3.57e-51` | `1.690e+00` | `8.535e+01` | `-6.887e-04` | `1/0` | `1` | `1.0000000` |
| `5.00` | `1.05` | `67` | `1.73e-48` | `2.37e-48` | `1.090e-01` | `8.503e-02` | `-5.062e-02` | `1/0` | `1` | `0.9989962` |
| `5.00` | `1.50` | `62` | `1.87e-48` | `5.05e-49` | `2.586e-01` | `5.010e-01` | `-1.594e-02` | `1/0` | `1` | `0.9999734` |
| `5.00` | `10.0` | `57` | `1.13e-49` | `5.49e-51` | `1.280e+00` | `4.033e+01` | `-6.265e-06` | `1/0` | `1` | `1.0000000` |

- **Global 50-dps Summary (`28` arches, `1058` points):** `max_Holden_res=2.24e-41`, `max_level_res=5.15e-44`, `max_GD_supercrit_rel_err=1.26e-20`, `0` violations across every proven inequality and every empirical unimodality/uniqueness check!

---

## 5. Theorem 5: All-$n$, All-$p$ Gibbs–Duhem $(1, n - 1)$ 2-Level Classification of $\mathcal{R}_p^{\mathrm{cap}}$ Local Maxima & Exact $R_{\mathrm{GD}} = 1/\rho_n$ Identity

Let $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ be any $n\times n$ complex Hermitian Holden block ($n \ge 2$, $D = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$) with **pairwise distinct** weights $d_0, \dots, d_{n-1}$, so $[E, D] = 0$ forces $\widehat{E} = \operatorname{diag}(\hat e_0, \dots, \hat e_{n-1})$ and every tangent $\delta\widehat{E}$ to be strictly diagonal (matching Suites 4A–4B). Set $w_k := d_k^{2\kappa} > 0$, $\mathcal{T}_{\mathrm{GD}} := \{v \in \mathbb{R}^n : \sum_{k=0}^{n-1} w_k v_k = 0\}$, and denote by $d\widehat{E} : T_{(D, H)}\mathcal{H}_p^{(n)}(\Lambda) \to \mathcal{T}_{\mathrm{GD}}$ the differential of the charge map (which maps into $\mathcal{T}_{\mathrm{GD}}$ by Theorem 2(1), with scaling $(dD, dH) = (D, H)$ and diagonal-preserving unitary symmetries $(0, [K, H])$ lying in $\ker d\widehat{E}$). Call $(D, H)$ a **regular point** of the charge map if $\operatorname{im}(d\widehat{E}) = \mathcal{T}_{\mathrm{GD}}$ (i.e., $\operatorname{rank}(d\widehat{E}) = n - 1$).

> **Theorem 5 (All-$n$, All-$p$ Gibbs–Duhem $(1, n - 1)$ 2-Level Classification & Exact $R_{\mathrm{GD}} = 1/\rho_n$ Equivalence — PROVED ANALYTICALLY, Suites 4A–4B).**
> 1. **(Exact $(1, n - 1)$ 2-Level Classification at Regular Points):** Let $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ be a regular point with pairwise distinct $d_0, \dots, d_{n-1}$ and $\lambda_{\min}(\widehat{E}) =: -\psi < 0$. Set $e_{\max} := \max(\sigma_+, \lambda_{\max}(\widehat{E})) > 0$, $I_- := \{k : \hat e_k = -\psi\}$, and $I_+ := \{k : \hat e_k = e_{\max}\}$. Then $(D, H)$ is a Clarke stationary point of $\mathcal{R}_p^{\mathrm{cap}}$ (i.e., $D_v\mathcal{R}_p^{\mathrm{cap}} \le 0$ for all $v \in T_{(D, H)}\mathcal{H}_p^{(n)}(\Lambda)$; a necessary condition for local maximality) **if and only if** $\widehat{E}$ has an exact **$(1, n - 1)$ 2-level spectrum** with **$|I_-| = 1$** and **$I_+ = \{0, \dots, n - 1\} \setminus I_-$** belonging to one of two classes:
>    - **Type I ($\sigma_+$-corner, $e_{\max} = \sigma_+$):** $|I_-| = 1$ and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = -\psi W_- + \sigma_+ W_+ \le 0$ (where $W_\pm := \sum_{k \in I_\pm} d_k^{2\kappa}$) — i.e., **exclusively `RG_n` blocks** (up to coordinate permutation)!
>    - **Type II ($\Phi = 0$ zero-potential surface, $e_{\max} > \sigma_+$):** $|I_-| = 1$ and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = -\psi W_- + e_{\max} W_+ = 0 \iff 2\Lambda\operatorname{Tr}(G^\kappa) = \operatorname{Tr}(M^{2\kappa})$.
>    In particular, **every** regular multi-negative point ($|I_-| \ge 2$) is strictly non-stationary, and every non-regular local maximum lies on a **Type III fold wall** where $\operatorname{rank}(d\widehat{E}) < n - 1$.
> 2. **(Strict Clarke KKT Maximality of `RG_n` & Exact $R_{\mathrm{GD}} = 1/\rho_n$ Identity):** At any regular `RG_n` block ($I_- = \{0\}$, $I_+ = \{1, \dots, n - 1\}$, $d_0 = 1$, $\hat e_0 = -\psi$, $\hat e_k = \sigma_+$ for $k \ge 1$) with pairwise distinct $d_0, \dots, d_{n-1}$, the Clarke directional derivative $D_v\mathcal{R}_p^{\mathrm{cap}}$ is **strictly negative for every tangent $v \in T_{\mathrm{RG}_n}\mathcal{H}_p^{(n)}(\Lambda)$ with $\delta\widehat{E}(v) \neq 0$** (in particular transverse to scaling and diagonal-preserving unitary symmetries, which span $\ker d\widehat{E}$ at smooth points of generic dimension $2n - 1$ as verified in Suite 4A) **if and only if**
>    $$\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big) \;=\; -\psi + \sigma_+\sum_{k=1}^{n-1} d_k^{2\kappa} \;<\; 0 \;\Longleftrightarrow\; R_{\mathrm{GD}}(\mathrm{RG}_n) \;:=\; \frac{\psi}{\sigma_+\sum_{k=1}^{n-1} d_k^{2\kappa}} \;>\; 1.$$
>    *(Remark: the sufficiency direction $R_{\mathrm{GD}}(\mathrm{RG}_n) > 1 \implies D_v\mathcal{R}_p^{\mathrm{cap}} < 0$ for all $\delta\widehat{E}(v) \neq 0$ continues to hold even if $d_1, \dots, d_{n-1}$ repeat, provided $d_0 \notin \{d_1, \dots, d_{n-1}\}$, since $[E, D] = 0$ splits $\delta\widehat{E} = \delta\widehat{E}_{00} \oplus \delta\widehat{E}_\perp$ with $\lambda_{\max}(\delta\widehat{E}_\perp) \ge \max_{j \ge 1}(\delta\widehat{E})_{jj}$.)*
>    At the $m$-ary threshold ($\frac{c_n}{\sigma_+} = \frac{\sigma_+ + \psi}{\sigma_+} = \frac{m}{m - 1}$, so $\psi = \frac{\sigma_+}{m - 1}$), we have the exact identities
>    $$\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big) \;=\; -\frac{\sigma_+}{m - 1}\big(1 - \rho_n\big), \qquad R_{\mathrm{GD}}(\mathrm{RG}_n) \;=\; \frac{1}{\rho_n}. \tag{5.1}$$

### 5.1 Complete Proof of Theorem 5

1. **Proof of (1):** For any tangent charge vector $\delta = (\delta_0, \dots, \delta_{n-1}) \in \mathcal{T}_{\mathrm{GD}}$, the one-sided directional derivative of $\mathcal{R}_p^{\mathrm{cap}} = 1 - \frac{\min_k \hat e_k}{\max(\sigma_+, \max_k \hat e_k)}$ is
   $$D_\delta \mathcal{R}_p^{\mathrm{cap}} \;=\; \frac{1}{e_{\max}}\!\left(-\min_{i \in I_-} \delta_i \;-\; \frac{\psi}{e_{\max}}\, M_+(\delta)\right), \qquad M_+(\delta) \;:=\; \begin{cases} \max(0, \max_{j \in I_+} \delta_j), & e_{\max} = \sigma_+, \\ \max_{j \in I_+} \delta_j, & e_{\max} > \sigma_+, \end{cases}$$
   with the convention $\max_\emptyset = -\infty$ so $M_+(\delta) = 0$ if $I_+ = \emptyset$ (which can occur only when $e_{\max} = \sigma_+$). At a regular point, $\delta$ ranges over all of $\mathcal{T}_{\mathrm{GD}}$.
   - *Exclusion of intermediate levels:* Suppose there exists an intermediate index $k_0 \notin I_- \cup I_+$ ($-\psi < \hat e_{k_0} < e_{\max}$). Pick $\delta_i = -1$ for all $i \in I_-$, $\delta_j = 0$ for all $j \in I_+$, and $\delta_{k_0} = W_- / w_{k_0} > 0$ (all other entries $0$). Then $\delta \in \mathcal{T}_{\mathrm{GD}}$, $\min_{i \in I_-} \delta_i = -1$, and $M_+(\delta) = 0$, giving $D_\delta \mathcal{R}_p^{\mathrm{cap}} = +1 / e_{\max} > 0$! Hence stationarity forces $I_- \cup I_+ = \{0, \dots, n - 1\}$.
   - *1-line exclusion of multi-negative levels ($|I_-| \ge 2$):* Suppose $|I_-| \ge 2$ (which also covers $I_+ = \emptyset$ since $n \ge 2$ and $I_- \cup I_+ = \{0, \dots, n - 1\}$). Pick two distinct indices $i_1, i_2 \in I_-$ and set $\delta_{i_1} = -1$, $\delta_{i_2} = +w_{i_1} / w_{i_2} > 0$, and $\delta_k = 0$ for all $k \notin \{i_1, i_2\}$. Then $\delta \in \mathcal{T}_{\mathrm{GD}}$, $\min_{i \in I_-}\delta_i = -1$, and $M_+(\delta) = 0$ (in BOTH Type I and Type II!), giving $D_\delta \mathcal{R}_p^{\mathrm{cap}} = +1 / e_{\max} > 0$! Hence stationarity forces **$|I_-| = 1$** (say $I_- = \{i_0\}$, $W_- = w_{i_0}$) and **$I_+ = \{0, \dots, n - 1\} \setminus \{i_0\} \neq \emptyset$**.
   - *Exact Gibbs–Duhem bound when $|I_-| = 1$:* Setting $\mu_- := \delta_{i_0}$ and $\mu_+ := \max_{j \in I_+}\delta_j$, the constraint $w_{i_0}\delta_{i_0} + \sum_{j \in I_+} w_j \delta_j = 0$ gives **identically**
     $$W_- \mu_- \;=\; w_{i_0}\delta_{i_0} \;=\; -\sum_{j \in I_+} w_j \delta_j \;\ge\; -W_+ \mu_+ \quad \Longleftrightarrow \quad W_- \mu_- + W_+ \mu_+ \;\ge\; 0,$$
     with equality attainable on $\mathcal{T}_{\mathrm{GD}}$ by choosing $\delta_{i_0} = \mu_-$ and $\delta_j \equiv \mu_+$ for all $j \in I_+$.
   - *Type I ($e_{\max} = \sigma_+$, $|I_-| = 1$, $I_+ = \{0, \dots, n - 1\} \setminus \{i_0\}$):*
     - If $\mu_+ \le 0$: then $\mu_- \ge -\frac{W_+}{W_-}\mu_+ \ge 0$, so $D_\delta \mathcal{R}_p^{\mathrm{cap}} = -\mu_- / \sigma_+ \le 0$ automatically.
     - If $\mu_+ > 0$: then $-\mu_- \le \frac{W_+}{W_-}\mu_+$, so
       $$\sigma_+ D_\delta \mathcal{R}_p^{\mathrm{cap}} \;=\; -\mu_- - \frac{\psi}{\sigma_+}\mu_+ \;\le\; \left(\frac{W_+}{W_-} - \frac{\psi}{\sigma_+}\right)\mu_+ \;=\; \frac{\operatorname{Tr}(D^{2\kappa}\widehat{E})}{\sigma_+ W_-}\,\mu_+,$$
       with equality for $\delta_{i_0} = -\frac{W_+}{W_-}, \delta_j \equiv +1$. Thus $D_\delta \mathcal{R}_p^{\mathrm{cap}} \le 0$ on all of $\mathcal{T}_{\mathrm{GD}}$ iff $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \le 0$.
   - *Type II ($e_{\max} > \sigma_+$, $|I_-| = 1$, $I_+ = \{0, \dots, n - 1\} \setminus \{i_0\}$):* Here $M_+(\delta) = \mu_+$ (without clamping at $0$), so testing BOTH $\delta^{(+)} = (-W_+/W_-, +1, \dots, +1)$ and $\delta^{(-)} = (+W_+/W_-, -1, \dots, -1)$ in $\mathcal{T}_{\mathrm{GD}}$ gives $e_{\max} D_{\delta^{(\pm)}} \mathcal{R}_p^{\mathrm{cap}} = \pm\frac{\operatorname{Tr}(D^{2\kappa}\widehat{E})}{e_{\max} W_-}$. Both are $\le 0$ iff $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = 0$, which by Theorem 2(1) is $2\Lambda\operatorname{Tr}(G^\kappa) = \operatorname{Tr}(M^{2\kappa})$. Conversely, when $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = 0$ ($\frac{\psi}{e_{\max}} = \frac{W_+}{W_-}$), $W_- \mu_- + W_+ \mu_+ \ge 0$ yields $-\mu_- - \frac{\psi}{e_{\max}}\mu_+ = -\frac{1}{W_-}(W_-\mu_- + W_+\mu_+) \le 0$ for all $\delta \in \mathcal{T}_{\mathrm{GD}}$.
2. **Proof of (2):** On a regular `RG_n` block ($I_- = \{0\}$, $W_- = 1$, $W_+ = \sum_{k=1}^{n-1} d_k^{2\kappa}$), for any $\delta \in \mathcal{T}_{\mathrm{GD}} \setminus \{0\}$:
   - If $\mu_+ = \max_{j \ge 1}\delta_j \le 0$, then $\delta \neq 0$ implies at least one $\delta_j < 0$, so $\delta_0 = -\sum_{j \ge 1} w_j \delta_j > 0$ strictly, giving $\sigma_+ D_\delta \mathcal{R}_p^{\mathrm{cap}} = -\delta_0 < 0$ strictly!
   - If $\mu_+ > 0$, then $-\delta_0 = \sum_{j \ge 1} w_j \delta_j \le W_+ \mu_+$, so $\sigma_+ D_\delta \mathcal{R}_p^{\mathrm{cap}} \le (W_+ - \frac{\psi}{\sigma_+})\mu_+ = \frac{\operatorname{Tr}(D^{2\kappa}\widehat{E})}{\sigma_+}\mu_+ < 0$ strictly iff $\operatorname{Tr}(D^{2\kappa}\widehat{E}) < 0 \iff R_{\mathrm{GD}}(\mathrm{RG}_n) > 1$ (with equality on $\delta = (-W_+, 1, \dots, 1)$).
   If $d_1, \dots, d_{n-1}$ repeat while $d_0 \notin \{d_1, \dots, d_{n-1}\}$, then $\delta\widehat{E} = \delta_0 \oplus \delta\widehat{E}_\perp$ satisfies $\delta_0 + \sum_{j=1}^{n-1} w_j(\delta\widehat{E})_{jj} = 0$ and $\lambda_{\max}(\delta\widehat{E}_\perp) \ge \max_{j \ge 1}(\delta\widehat{E})_{jj}$, so the identical bound holds for $D_v\mathcal{R}_p^{\mathrm{cap}}$ (and if $\delta\widehat{E}_\perp \neq 0$ has zero diagonal, $\lambda_{\max}(\delta\widehat{E}_\perp) > 0$ gives strict negativity $-\frac{\psi}{\sigma_+^2}\lambda_{\max}(\delta\widehat{E}_\perp) < 0$). Finally, at the $m$-ary threshold $\psi = \frac{\sigma_+}{m - 1}$ and $W_+ = \frac{\rho_n}{m - 1}$, immediately giving (5.1). $\square$

### 5.2 Verification Tables (Suites 4A–4B)

**Table 4A** (`Suite 4A`, Tangent Gibbs–Duhem Regularity & Exact $R_{\mathrm{GD}} = 1/\rho_n$ Identity on `RG_n`, $m = 2$):

| `p` | `n` | `rank(dE)` | `rel\|\|D^{2k}dE\|\|` | `Tr(D^{2k} E_hat)` | `R_GD` | `1/rho_n` | `\|R_GD - 1/rho\|` |
|---:|---:|:---:|---:|---:|---:|---:|---:|
| `5/3` | `2` | `1/1` | `1.973e-11` | `-3.08973400e-01` | `73372.8685` | `73372.8685` | `1.455e-11` |
| `5/3` | `3` | `2/2` | `3.352e-10` | `-3.08973395e-01` | `73258.4377` | `73258.4377` | `1.455e-11` |
| `5/3` | `4` | `3/3` | `1.169e-10` | `-3.08973395e-01` | `73257.9544` | `73257.9544` | `1.455e-11` |
| `3/2` | `2` | `1/1` | `9.007e-11` | `-2.38177979e-01` | `2358.0649` | `2358.0649` | `1.819e-12` |
| `3/2` | `3` | `2/2` | `8.552e-11` | `-2.38177295e-01` | `2330.6151` | `2330.6151` | `4.547e-13` |
| `3/2` | `4` | `3/3` | `5.919e-10` | `-2.38177270e-01` | `2329.9420` | `2329.9420` | `2.728e-12` |
| `4/3` | `2` | `1/1` | `9.892e-13` | `-1.61299260e-01` | `382.7039` | `382.7039` | `5.684e-14` |
| `4/3` | `3` | `2/2` | `2.279e-10` | `-1.61290914e-01` | `369.2377` | `369.2377` | `2.274e-13` |
| `4/3` | `4` | `3/3` | `5.710e-10` | `-1.61290014e-01` | `368.3449` | `368.3449` | `5.684e-14` |
| `6/5` | `2` | `1/1` | `1.102e-10` | `-9.75818610e-02` | `144.3778` | `144.3778` | `5.039e-11` |
| `6/5` | `3` | `2/2` | `6.092e-11` | `-9.75574019e-02` | `135.1612` | `135.1612` | `4.593e-11` |
| `6/5` | `4` | `3/3` | `5.299e-10` | `-9.75526287e-02` | `134.1182` | `134.1182` | `4.584e-11` |

**Table 4B** (`Suite 4B`, Strictly Irreducible Complex $n = 3$ Island around `RG3` [`|X_{01}|, |X_{12}| > 10^{-2}`, diagonal-phase-gauged non-RG perturbations] & Multi-Negative Complex $n = 4$ Audit near `RG2 (+) scale_b * RG2`):

| `p` | `n` | `samples` | `max\|H_res\|` | `max_GD_err` | `max_TrD2kE` | `max_Rcap` | `R_RGn` | `viol` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `5/3` | `3` | `32` | `1.110e-15` | `2.553e-10` | `-3.0897e-01` | `1.9997696` | `2.0000000` | `0` |
| `5/3` | `4` | `8` | `7.181e-15` | `5.773e-10` | `-4.5949e-01` | `1.8850316` | `2.0000000` | `0` |
| `3/2` | `3` | `32` | `8.899e-16` | `2.232e-09` | `-2.3817e-01` | `1.9989109` | `2.0000000` | `0` |
| `3/2` | `4` | `8` | `2.649e-15` | `5.403e-10` | `-3.3865e-01` | `1.9006161` | `2.0000000` | `0` |
| `4/3` | `3` | `32` | `2.451e-15` | `1.130e-09` | `-1.6127e-01` | `1.9972544` | `2.0000000` | `0` |
| `4/3` | `4` | `8` | `4.819e-15` | `1.103e-09` | `-2.1229e-01` | `1.9009539` | `2.0000000` | `0` |
| `6/5` | `3` | `32` | `8.197e-15` | `2.070e-09` | `-9.7508e-02` | `1.9942729` | `2.0000000` | `0` |
| `6/5` | `4` | `8` | `1.077e-14` | `6.439e-09` | `-1.1482e-01` | `1.8804422` | `2.0000000` | `0` |

---

## 6. Reproducibility & Verification Audit Summary

Running
```bash
python3 -B -u -W default "/Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_all_p_variational_attainment.py"
```
reproduces all five suites (`Suite 0` through `Suite 4B`) deterministically in `12.06s` with `EXIT=0`, `0` stderr bytes (`0` warnings), `AST audit PASS: lines=1304, bytes=60113, functions=40, ast_nodes=15977, unused_locals=0, unused_imports=0, forbidden_refs=0`, and `ALL SUITES 0-4 PASSED WITH 0 VIOLATIONS`.
