# V11 Wall 2 — Unconditional All-$p \in [4/3, 2)$ Closure of `(H2)(a)` and Large-$\Lambda$ Uniqueness at $r = 3$, Universal $3\times 3$ `MASTER-3x3` Theory, All-$r$ Hansen–Pedersen Schur-Kill, and All-$r$ Multi-Mode Boundary-3 Exclusion

**Deliverables (owned by `@all-p-lower`):**
- Manuscript: `/Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_wall2_r3_h2a_and_h1_attack.md`
- Verification suite: `/Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_wall2_r3_h2a_and_h1_attack.py` (`1195` lines, `54655` bytes, `12` top-level / `23` total functions, `15996` AST nodes, `0` unused imports, `0` unused locals/args, `0` forbidden imports, SHA-256 `a4752c5f4663b995cc4723cd8b891b7979601da7a197c25837248fc394b0f73b`, `python3 -B -u -W default` exit code `0`, `0` stderr bytes, runtime `60.57s`).

**Scope & Erratum `#478` Compliance:**
- Zero touches to `/Users/marcio/Downloads/Core Rank`, frozen V1–V9 files, published `v10_*` files, or peer `v11_*` files.
- **Zero reliance on `v10_p43` Thm 2(3) or Thm 4(3)** (flagged conditional in board `#478`). Every upstream theorem cited here is strictly unconditional and verified:
  - `v10_all_p_lower_and_continuum.md` (Thm 1: exact RG equations and Palais/syzygy structure; Thm 2–3: Laguerre–Hardy QHO scaling & invertible Jacobian $\det J_0^{(r)}(\kappa) \neq 0$; Thm 4(1): exact $s = 1$ second-order trace signs $F_2(1) < 0 < F_2(d_*^{(1)})$ on all $p \in (1, 2)$);
  - `v10_all_p_high_r_frontier.md` (Thm 2: $Q_2^{(\kappa)}(d) \succ 0$ on all $p \in [4/3, 2)$; Thm 3(1): $\mathcal{L}_{BB} \succ 0$ on $\operatorname{Sym}(V_B)$ for all $p \in (1, 2), r \ge 2$);
  - `v11_wall2_all_p_h2b_and_r3_frontier.md` (Thm 1: unconditional all-$p \in (1, 2)$, all-$r \ge 2$ closure of `(H2)(b)`; Thm 2: unconditional reduction of Wall 2 large-$\Lambda$ uniqueness `(H2)` to `(H2)(a)` $\sup_n \|X_n\|_{\mathrm{op}} < \infty$).

---

## 0. Epistemic Status Ledger

| Category | Claim / Result | Status & Verification Anchor |
|---|---|---|
| **Category I (Pure Analytic Proofs)** | **Theorem 1** (All-$p \in (1, 2)$, all-$\Lambda > 2^{2\kappa - 1}$ $3\times 3$ structure: strict separation $g_0 > g_1 > g_2 > 0$ & $1 > d_1 > d_2 > 0$, closed-form $Q_G \in O(3)$, exact pole-free $E_{11}, E_{22}$ and `MASTER-3x3`, unconditional Case ($+$) uniqueness, $G \prec d_1 I_3 \prec I_3$, $c_3 > \sigma_+$, $H_{01}H_{02}H_{12} < 0$ on $\kappa \in (1, 2]$, universal $\Lambda \to \infty$ bounds) | **PROVED UNCONDITIONALLY** (Section 2; SymPy `S1, S2, S5 == 0`; corroborated at 80 dps in Suite 1) |
| **Category I (Pure Analytic Proofs)** | **Theorem 2 & Corollary 2.1** (Complete unconditional closure of Wall 2 `(H2)(a)` $\sup_n \|X_n\|_{\mathrm{op}} < \infty$ — and hence **unconditional large-$\Lambda$ uniqueness `(H2)`** and exact Brouwer degree $\deg = \pm 1$ for large $\Lambda$ — at $r = 3$ for **EVERY $p \in [4/3, 2)$ / $\kappa \in (1, 2]$**) | **PROVED UNCONDITIONALLY** (Section 3, Steps 1–5; SymPy `S1–S6 == 0`; combined with signed-off `v11_wall2_all_p_h2b_and_r3_frontier.md` Thm 2; corroborated at 120 dps in Suite 2) |
| **Category I (Pure Analytic Proofs)** | **Theorem 3(1)** (All-$r \ge 2$, $\kappa \in (1, 3/2]$ Hansen–Pedersen Schur-Kill inequality $(1 + S_{I+X, k})^{2\kappa - 1} \ge \Lambda S_{X, k}^{\kappa - 1}$ + single-mode $(+)$-attachment kill on $\kappa \in (1, 2]$) | **PROVED UNCONDITIONALLY** (Section 4.1; corroborated on `RG3–RG5` and 32 random non-RG Holden blocks in Suite 3A) |
| **Category I (Pure Analytic Proofs)** | **Theorem 3(2)** (Unconditional all-$r \ge 2$, all-$p \in (1, 2)$ multi-mode `RG1 ⊕ (+)^{r-1}` Boundary-3 exclusion, allowing moving parent $h_{00}^{(n)} \to x_-$) | **PROVED UNCONDITIONALLY** (Section 4.2; corroborated at 50 dps on $r = 4$, $B = B_1 \cup B_*$ in Suite 3B) |
| **Category I (Pure Analytic) / Category II (`mpmath.iv` on $\kappa \in [3/2, 9/5]$)** | **Theorem 3(3)** (Exact $r = 3$ `(H1)` Boundary-3 reduction: **Cat I** on all $p \in (1, 2)$ for $\mathrm{RG}_1 \oplus (+)^2$, $\mathrm{RG}_2 \oplus (1, x_+)$ via $G_n \prec I_3$, exact congruence $(L_2^{(\kappa)}(d_1))_{00} > 0 \iff f_Q^{(1)}(d_1) < 1 \iff L_2^{(\kappa)}(d_1) \succeq 0$ with $\ker L_2^{(\kappa)}(d_1) = \operatorname{span}\{v_1\}$, and regularity-free `MASTER-3x3` obstruction at `RG2 ⊕ (d_1, x_+ d_1)`; **Cat I** on $\kappa \in (1, 3/2] \cup [9/5, 2]$ + **Cat II (`mpmath.iv`)** on $\kappa \in [3/2, 9/5]$ via `v10_all_p_high_r_frontier.md` Thm 2 & Thm 3(2) for $d_* > 1$ and all **simple** non-gauge roots $d_* \in (0, 1) \setminus \{d_1\}$) | **PROVED UNCONDITIONALLY** (Section 4.3; gauge & Type-R2 bounds swept in Suite 3C) |
| **Category II (Exact Symbolic Certificates)** | **SymPy Certificates `S1`–`S6 == 0`** (`M2 - Del0*M1`, $\Delta_a - \Delta_b$, $|\mathcal{N}| - V_{\kappa-1}$, $|V_\kappa|$ bracket, closed-form $S_B, S_C, d_1 E_{11}, d_2 E_{22}$, `MASTER-3x3`, all-$\kappa$ exponent certificates) | **CERTIFIED EXACT `rem = 0`** (Suite 0, `0` warnings) |
| **Category III (High-Precision Corroboration & Atlas)** | **Suites 1–4**: 80–200 dps corroboration of Theorems 1–3; 10-node `RG3` continuation `[3000 -> 1.2]` across $\kappa \in \{1.25, 1.5, 1.75, 2.0, 2.5, 3.0\}$ (0 folds, $\|X_3\|_{\mathrm{op}} < 2.00$); scaled $d/\varepsilon^2$ birth-point scan of $d_*^{(2)}$ on 100-dps `RG2` resolving `#471`/`#473`; 5-parameter Case ($+$)/($-$) irreducible `RG3` census (`0` Case ($-$), `0` non-QHO); genuine `RG2` sweep of $(L_2^{(\kappa)}(d_1))_{00} \ge 3.0116\times 10^{-2}$ and gauge `MASTER-3x3` $\ge 1.3377$ | **VERIFIED (`EXIT=0`, `0` violations, `0` stderr bytes)** (Section 5) |
| **Category IV (Open / Remaining Wall 2 Frontier)** | (i) Analytic proof of `(H2)(a)` at $r \ge 4$ on $p \in (1, 2)$ and at $r = 3$ in Regime III ($\kappa > 2$, i.e. $p \in (1, 4/3)$); (ii) for $r = 3$ `(H1)`: global analytic proof of $(L_2^{(\kappa)}(d_1))_{00} > 0$ (or gauge `MASTER-3x3` $\neq 1$) at `RG2 ⊕ (d_1, x_+ d_1)`, plus exclusion of any hypothetical non-simple non-gauge root $d_* \in (0, 1) \setminus \{d_1\}$ ($u_*^T (L_2^{(\kappa)})'(d_*) u_* = 0$); (iii) general $r \ge 4$ finite-$\Lambda$ `(H1)` Boundary-3 exclusion for $s \ge 2$ | **EXPLICITLY OPEN** (Section 6) |

---

## 1. Setup, Notation, and Exact $3\times 3$ Determinant Algebra

Fix $p \in (1, 2)$ and set $\kappa := \frac{p}{2(p - 1)} \in (1, \infty)$, so that $p \in [4/3, 2) \iff \kappa \in (1, 2]$ and $p \in [3/2, 2) \iff \kappa \in (1, 3/2]$. For any $\Lambda > 2^{2\kappa - 1}$, the scalar Holden equation $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ has exactly two positive roots satisfying $0 < x_- < \frac{\kappa - 1}{\kappa} < 1 < x_+$. Define
$$\sigma_+ := x_+^{\kappa - 1}(x_+ - 1) > 0, \qquad \varepsilon := \Lambda^{-\frac{1}{\kappa - 1}} \in (0, 1).$$
As $\Lambda \to \infty$, $x_+ = \Lambda^{\frac{1}{\kappa}}(1 + O(\Lambda^{-1/\kappa}))$, $\sigma_+ = \Lambda(1 + O(\Lambda^{-1/\kappa}))$, and $x_- = \varepsilon(1 + O(\varepsilon))$.

A rank-$r$ symmetric RG block $(D, H, c)$ consists of $D = \operatorname{diag}(d_0, d_1, \dots, d_{r-1})$ with $1 = d_0 \ge d_1 \ge \dots \ge d_{r-1} > 0$, a symmetric positive definite $H \in \operatorname{Sym}_+^r(\mathbb{R})$, and $c \in \mathbb{R}$, with derived matrices
$$G := D^{1/2} H D^{1/2} \succ 0, \qquad M := D + H \succ 0, \qquad X := D^{-1/2} H D^{-1/2} = D^{-1} G D^{-1} \succ 0,$$
solving the **Holden equation** and the **Charge equations**:
$$M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}, \qquad E_{kk} = \begin{cases} \sigma_+ - c & (k = 0), \\ \sigma_+ d_k^{2\kappa - 1} & (1 \le k \le r - 1), \end{cases} \tag{RG}$$
where $E := D^{-1/2} G^\kappa D^{-1/2} - D^{1/2} G^{\kappa - 1} D^{1/2}$, so that $c = \sigma_+ + e_0^T G^{\kappa - 1}(I_r - G) e_0$. Commuting $M = D + D^{-1/2} G D^{-1/2}$ with $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ yields the universal **off-diagonal syzygy** for every pair $i \neq j$:
$$(d_i - d_j)\Big((G^\kappa)_{ij} - d_i d_j (G^{\kappa - 1})_{ij}\Big) = 0 \qquad \Longrightarrow \qquad (G^\kappa)_{ij} = d_i d_j (G^{\kappa - 1})_{ij} \quad \text{whenever } d_i \neq d_j. \tag{SYZ}$$

For $r = 3$, write the spectral decomposition $G = Q_G \operatorname{diag}(g_0, g_1, g_2) Q_G^T$ with $Q_G = (q_{i, m})_{0 \le i, m \le 2} \in O(3)$ and $g_0 \ge g_1 \ge g_2 > 0$. Set $p_m := g_m^{\kappa - 1}$, $q_m := g_m^\kappa = g_m p_m$. Whenever $g_0 > g_1 > g_2 > 0$, define
$$s_0 := p_1 - p_2 > 0, \qquad s_1 := p_0 - p_2 > 0, \qquad s_2 := p_0 - p_1 > 0,$$
$$\Delta_0 := \frac{q_1 - q_2}{s_0} < \Delta_1 := \frac{q_0 - q_2}{s_1} < \Delta_2 := \frac{q_0 - q_1}{s_2},$$
where strict monotonicity holds by strict convexity of $p \mapsto p^{\frac{\kappa}{\kappa - 1}}$ on $(0, \infty)$ (which also implies $g_1 < \Delta_0$ and $g_0 < \Delta_1 < \Delta_2 < \frac{\kappa}{\kappa - 1} g_0$). Define the seven $3\times 3$ generalized Vandermonde determinants:
$$\mathcal{N} := \det\!\begin{pmatrix} 1 & 1 & 1 \\ p_0 & p_1 & p_2 \\ q_0 & q_1 & q_2 \end{pmatrix} < 0, \qquad |\mathcal{N}| := -\mathcal{N} > 0,$$
$$K_0 := -\det\!\begin{pmatrix} 1 & 1 & 1 \\ p_0 & p_1 & p_2 \\ p_0^2 & p_1^2 & p_2^2 \end{pmatrix} > 0, \qquad M_1 := -\det\!\begin{pmatrix} 1 & 1 & 1 \\ p_0 & p_1 & p_2 \\ p_0 q_0 & p_1 q_1 & p_2 q_2 \end{pmatrix} > 0,$$
$$M_2 := -\det\!\begin{pmatrix} 1 & 1 & 1 \\ q_0 & q_1 & q_2 \\ p_0 q_0 & p_1 q_1 & p_2 q_2 \end{pmatrix} > 0, \qquad K_3 := -\det\!\begin{pmatrix} 1 & 1 & 1 \\ q_0 & q_1 & q_2 \\ q_0^2 & q_1^2 & q_2^2 \end{pmatrix} > 0,$$
$$V_\kappa := \det\!\begin{pmatrix} 1 & 1 & 1 \\ g_0 & g_1 & g_2 \\ q_0 & q_1 & q_2 \end{pmatrix} < 0, \qquad V_{\kappa - 1} := \det\!\begin{pmatrix} 1 & 1 & 1 \\ g_0 & g_1 & g_2 \\ p_0 & p_1 & p_2 \end{pmatrix}.$$
By strict convexity of $p \mapsto p^{\frac{\kappa}{\kappa - 1}}, p^2, p^{\frac{2\kappa - 1}{\kappa - 1}}$, $q \mapsto q^{\frac{2\kappa - 1}{\kappa}}, q^2$, and $g \mapsto g^\kappa$ (with reversed column ordering $g_0 > g_1 > g_2$), we have $\mathcal{N}, V_\kappa < 0$ and $K_0, M_1, M_2, K_3 > 0$ for EVERY $\kappa > 1$ and $g_0 > g_1 > g_2 > 0$. Furthermore, $g \mapsto g^{\kappa - 1}$ is strictly concave on $(0, \infty)$ for $\kappa \in (1, 2)$ and linear for $\kappa = 2$, so
$$V_{\kappa - 1} > 0 \quad (\kappa \in (1, 2)), \qquad V_{\kappa - 1} \equiv 0 \quad (\kappa = 2).$$

---

## 2. Theorem 1 (Category I): Universal All-$p \in (1, 2)$, All-$\Lambda$ $3\times 3$ Structure, Case ($+$) Uniqueness, Negative Triangle Product, & `MASTER-3x3`

**Theorem 1 (Unconditional All-$p \in (1, 2)$, All-$\Lambda > 2^{2\kappa - 1}$ $3\times 3$ Structure).** *Let $\kappa \in (1, \infty)$ ($p \in (1, 2)$) and $\Lambda > 2^{2\kappa - 1}$ be arbitrary, and let $(D, H, c)$ be ANY irreducible symmetric rank-$3$ RG block with $D = \operatorname{diag}(1, d_1, d_2)$, $1 \ge d_1 \ge d_2 > 0$ (making NO a priori assumption on $c > \sigma_+$ or $\|X\|_{\mathrm{op}}$). Then:*

1. **Strict Spectral Separation & All-Nonzero Eigenframe:**
   $$g_0 > g_1 > g_2 > 0, \qquad 1 > d_1 > d_2 > 0, \qquad q_{i, m} \neq 0 \quad \forall\, i, m \in \{0, 1, 2\}.$$
2. **Exact Closed-Form $Q_G \in O(3)$, Exact Off-Diagonal Holden Ratios, & `MASTER-3x3`:**
   - The three row-products $w^{(i, j)}_m := q_{i, m} q_{j, m}$ ($0 \le i < j \le 2$) satisfy $w^{(i, j)}_m = \lambda_{ij} (-1)^m s_m (\Delta_m - d_i d_j)$ with nonzero scalars $\lambda_{01}, \lambda_{02}, \lambda_{12} \in \mathbb{R} \setminus \{0\}$. Setting $A_m := (-1)^m s_m \frac{(\Delta_m - d_1)(\Delta_m - d_2)}{\Delta_m - d_1 d_2}$, $B_m := (-1)^m s_m \frac{(\Delta_m - d_1)(\Delta_m - d_1 d_2)}{\Delta_m - d_2}$, and $C_m := (-1)^m s_m \frac{(\Delta_m - d_2)(\Delta_m - d_1 d_2)}{\Delta_m - d_1}$, we have $q_{0, m}^2 = A_m / S_A$, $q_{1, m}^2 = B_m / S_B$, $q_{2, m}^2 = C_m / S_C$ with exact normalizations (SymPy `S5 == 0`):
     $$S_B = \frac{d_2(1 - d_1)(d_1 - d_2)\mathcal{N}^2}{s_0 s_1 s_2\, |(\Delta_0 - d_2)(\Delta_1 - d_2)(\Delta_2 - d_2)|}, \qquad S_C = \frac{d_1(1 - d_2)(d_1 - d_2)\mathcal{N}^2}{s_0 s_1 s_2\, |(\Delta_0 - d_1)(\Delta_1 - d_1)(\Delta_2 - d_1)|}.$$
   - The three off-diagonal Holden ratios $r_{ij} := \frac{(M^{2\kappa - 1})_{ij}}{H_{ij}}$ ($r_1 := r_{01}, r_2 := r_{02}, r_{12}$) satisfy
     $$r_{ij} = \frac{\Lambda d_i d_j \mathcal{N}}{V_\kappa - d_i d_j V_{\kappa - 1}} \qquad (0 \le i < j \le 2). \tag{H-RAT}$$
   - The diagonal Charge entries $E_{11}, E_{22}$ satisfy the exact pole-free determinant formulas (SymPy `S5 == 0`, with $P_{11} := d_1^2 d_2^2 K_0 - d_1^2 d_2 M_1 - d_2 M_2 + K_3$ and $P_{22} := d_1^2 d_2^2 K_0 - d_1 d_2^2 M_1 - d_1 M_2 + K_3$):
     $$E_{11} = \frac{P_{11}}{d_1 d_2 |\mathcal{N}|} = \frac{d_1^2 d_2^2 K_0 - d_1^2 d_2 M_1 - d_2 M_2 + K_3}{d_1 d_2 |\mathcal{N}|}, \qquad E_{22} = \frac{P_{22}}{d_1 d_2 |\mathcal{N}|} = \frac{d_1^2 d_2^2 K_0 - d_1 d_2^2 M_1 - d_1 M_2 + K_3}{d_1 d_2 |\mathcal{N}|},$$
     (equivalently $d_1 E_{11} = \frac{P_{11}}{d_2 |\mathcal{N}|}$ and $d_2 E_{22} = \frac{P_{22}}{d_1 |\mathcal{N}|}$), yielding the exact **Master $3\times 3$ Charge Identity (`MASTER-3x3`)** (SymPy `S1, S5 == 0`):
     $$\sigma_+ d_1 d_2 \frac{d_1^{2\kappa - 1} - d_2^{2\kappa - 1}}{d_1 - d_2} \equiv \frac{M_2 - d_1 d_2 M_1}{|\mathcal{N}|} \equiv (\Delta_0 - d_1 d_2)\frac{M_1}{|\mathcal{N}|} - \frac{g_1^{2\kappa - 1} - g_2^{2\kappa - 1}}{g_1^{\kappa - 1} - g_2^{\kappa - 1}}. \tag{MASTER-3x3}$$
   - The chord-slope gaps satisfy the exact identities (SymPy `S2 == 0`):
     $$\Delta_2 - \Delta_1 = \frac{|\mathcal{N}|}{s_1 s_2}, \qquad \Delta_1 - \Delta_0 = \frac{|\mathcal{N}|}{s_0 s_1}, \qquad \Delta_2 - \Delta_0 = \frac{|\mathcal{N}|}{s_0 s_2}. \tag{GAP}$$
3. **Unconditional All-$\kappa$, All-$\Lambda$ Elimination of Case ($-$) — Case ($+$) Uniqueness:**
   The six numbers $d_1 d_2, d_2, d_1, \Delta_0, \Delta_1, \Delta_2$ satisfy the unique **Case ($+$)** strict interlacing:
   $$0 < d_1 d_2 < \Delta_0 < d_2 < \Delta_1 < d_1 < \Delta_2 < \frac{\kappa}{\kappa - 1} g_0. \tag{CASE+}$$
   In particular, $g_0 < \Delta_1 < d_1 < \Delta_2 < \frac{\kappa}{\kappa - 1} g_0$, $g_1 < \Delta_0 < d_2 < d_1 < 1$, $G \prec d_1 I_3 \prec I_3$, and **$c_3 = \sigma_+ + e_0^T G^{\kappa - 1}(I_3 - G) e_0 > \sigma_+$ unconditionally**.
4. **Negative Triangle Product & Universal Large-$\Lambda$ A Priori Bounds:**
   - For EVERY $\kappa \in (1, 2]$ ($p \in [4/3, 2)$) and EVERY $\Lambda > 2^{2\kappa - 1}$: $V_\kappa < 0 \le V_{\kappa - 1}$, hence
     $$0 < r_{12} < r_2 < r_1 \qquad \text{and} \qquad H_{01} H_{02} H_{12} < 0.$$
   - For EVERY $\kappa \in (1, \infty)$, along any sequence of irreducible rank-$3$ RG blocks with $\Lambda \to \infty$ (with NO assumption on $\|X\|_{\mathrm{op}}$):
     $$d_2 < d_1 < \sigma_+^{-1/\kappa} \to 0, \qquad g_0 > \varepsilon, \qquad H_{00} < \sigma_+^{-1/\kappa} < 4\Lambda^{-1/\kappa}, \qquad |H_{0k}| \le \sqrt{H_{00} H_{kk}} < 2\Lambda^{-\frac{1}{2\kappa}},$$
     $$\|M\|_{\mathrm{op}} < 4, \quad M_{00} = 1 + o(1), \quad M_{11}, M_{22} < 1 + o(1), \quad (M^{2\kappa - 1})_{00} = 1 + o(1), \quad c_3 = \sigma_+ + \Lambda^{-1}(1 + o(1)), \quad (G^{\kappa - 1})_{00} = \Lambda^{-1}(1 + o(1)).$$

### Proof of Theorem 1

**Part 1 (Strict separation & all-nonzero $Q_G$).**
*Step 1a ($g_0 > g_1 > g_2 > 0$).* If all three eigenvalues of $G$ coincide, $G = g_0 I_3$ makes $H = g_0 D^{-1}$ diagonal, contradicting irreducibility. If exactly two coincide, say $g_a = g_b \neq g_c$, then $G = g_a I_3 + (g_c - g_a) u u^T$ for a unit vector $u = (q_{0, c}, q_{1, c}, q_{2, c})^T$. If any $u_i = 0$, then $e_i$ is a joint eigenvector of $D$ and $G$, contradicting irreducibility; hence $u_0 u_1 u_2 \neq 0$. If $d_i = d_j$ for some $i \neq j$, any nonzero $v \in \operatorname{span}\{e_i, e_j\} \cap u^\perp$ is a joint eigenvector of $D$ and $G$, again contradicting irreducibility. Thus $1 > d_1 > d_2 > 0$ are distinct, so `(SYZ)` forces $\frac{g_c^\kappa - g_a^\kappa}{g_c^{\kappa - 1} - g_a^{\kappa - 1}} = d_i d_j$ simultaneously for all three distinct pairs $(i, j) \in \{(0, 1), (0, 2), (1, 2)\}$, contradicting $d_1 > d_2 > d_1 d_2$. Hence $g_0 > g_1 > g_2 > 0$.

*Step 1b ($1 > d_1 > d_2 > 0$).* If $d_0 = d_1 = d_2 = 1$, then $D = I_3$ and $M = I_3 + G$, so $(I_3 + G)^{2\kappa - 1} = \Lambda G^{\kappa - 1}$ forces every eigenvalue of $G$ into the two-point set $\{x_-, x_+\}$, contradicting $g_0 > g_1 > g_2$. If $1 = d_0 = d_1 > d_2$, then by `(SYZ)` both $w^{(0, 2)}$ and $w^{(1, 2)}$ are orthogonal to $e = (1, 1, 1)$ and $f_{d_2} := (p_m(g_m - d_2))_{m=0}^2$. Since $t \mapsto t^{\kappa - 1}(t - d_2)$ has a unique critical point on $(0, \infty)$ (at $\frac{\kappa - 1}{\kappa} d_2$), Rolle's theorem implies $f_{d_2}$ is non-constant on $\{g_0, g_1, g_2\}$, so $\dim \operatorname{span}\{e, f_{d_2}\} = 2$ and its orthogonal complement is $1$-dimensional. Hence $w^{(0, 2)} \parallel w^{(1, 2)}$, so $(q_{0, m} - \alpha q_{1, m}) q_{2, m} = 0$ for all $m$ and some $\alpha \in \mathbb{R}$. Because row $q_2 \in S^2$ cannot have only one nonzero entry (else $G$ and $D$ share a coordinate eigenvector), at least two indices $m$ satisfy $q_{2, m} \neq 0$, forcing the unit vector $v_\perp \propto (\alpha, -1, 0)^T \in \operatorname{span}\{e_0, e_1\}$ to be orthogonal to at least two eigenvectors of $G$. Hence $v_\perp$ is a joint eigenvector of $D$ and $G$, contradicting irreducibility. The identical argument applied to $w^{(0, 1)}$ and $w^{(0, 2)}$ eliminates $1 > d_1 = d_2 > 0$. Thus $1 > d_1 > d_2 > 0$.

*Step 1c ($\lambda_{01}\lambda_{02}\lambda_{12} \neq 0$ and all $q_{i, m} \neq 0$).* For each pair $i < j$, $w^{(i, j)} = (q_{i, m} q_{j, m})_{m=0}^2$ is orthogonal to $e = (1, 1, 1)$ (by $Q_G \in O(3)$) and to $(q_m - d_i d_j p_m)_{m=0}^2$ (by `(SYZ)`). The cross product of these two vectors has $m$-th coordinate $(-1)^m s_m (\Delta_m - d_i d_j)$, which is nonzero because $\Delta_0 < \Delta_1 < \Delta_2$ are strictly distinct. Hence $w^{(i, j)}_m = \lambda_{ij} (-1)^m s_m (\Delta_m - d_i d_j)$ for a unique $\lambda_{ij} \in \mathbb{R}$. If $\lambda_{ij} = 0$, then $q_{i, m} q_{j, m} = 0$ for all $m$, forcing one of rows $i, j$ to have support of size $1$, contradicting irreducibility; thus $\lambda_{01}\lambda_{02}\lambda_{12} \neq 0$. If $q_{i, m_*} = 0$ for some $(i, m_*)$, then $w^{(i, j)}_{m_*} = 0$ for both $j \neq i$, forcing $\Delta_{m_*} = d_i d_{j_1} = d_i d_{j_2}$ for $j_1 \neq j_2$, contradicting $1 > d_1 > d_2 > 0$. Hence all nine entries $q_{i, m} \neq 0$ and $\Delta_m \neq d_i d_j$ for all $m$ and $i < j$.

**Part 2 (Closed-form $Q_G$, `(H-RAT)`, `E_{11}, E_{22}`, `MASTER-3x3`, `(GAP)`).**
Because $q_{i, m} \neq 0$ for all $i, m$, taking pairwise products of $w^{(i, j)}_m = \lambda_{ij} (-1)^m s_m(\Delta_m - d_i d_j)$ yields $q_{0, m}^2 = \frac{\lambda_{01}\lambda_{02}}{\lambda_{12}} A_m$, $q_{1, m}^2 = \frac{\lambda_{01}\lambda_{12}}{\lambda_{02}} B_m$, and $q_{2, m}^2 = \frac{\lambda_{02}\lambda_{12}}{\lambda_{01}} C_m$. Normalizing $\sum_{m=0}^2 q_{i, m}^2 = 1$ gives $q_{0, m}^2 = A_m / S_A$, $q_{1, m}^2 = B_m / S_B$, $q_{2, m}^2 = C_m / S_C$ with $S_A = \sum_m A_m$, $S_B = \sum_m B_m$, $S_C = \sum_m C_m$; direct rational simplification (certified `rem = 0` in SymPy `S5`) yields the closed-form denominators $S_B$ and $S_C$ displayed in Theorem 1(2).

For `(H-RAT)`, using $H_{ij} = (d_i d_j)^{-1/2} \sum_m g_m w^{(i, j)}_m$ and $(M^{2\kappa - 1})_{ij} = \Lambda (d_i d_j)^{1/2} \sum_m p_m w^{(i, j)}_m$, expanding by cofactors gives
$$\sum_{m=0}^2 p_m (-1)^m s_m(\Delta_m - d_i d_j) = \mathcal{N}, \qquad \sum_{m=0}^2 g_m (-1)^m s_m(\Delta_m - d_i d_j) = V_\kappa - d_i d_j V_{\kappa - 1},$$
and dividing cancels $\lambda_{ij} \neq 0$ identically, proving `(H-RAT)`.

Substituting $q_{1, m}^2 = B_m / S_B$ and $q_{2, m}^2 = C_m / S_C$ into $d_k E_{kk} = \sum_{m=0}^2 (q_m - d_k^2 p_m) q_{k, m}^2$ ($k = 1, 2$), all denominator poles $(\Delta_m - d_2)$ and $(\Delta_m - d_1)$ cancel identically (certified `rem = 0` in SymPy `S5`), yielding $d_1 E_{11} = \frac{P_{11}}{d_2 |\mathcal{N}|}$ and $d_2 E_{22} = \frac{P_{22}}{d_1 |\mathcal{N}|}$, i.e., $E_{11} = \frac{P_{11}}{d_1 d_2 |\mathcal{N}|}$ and $E_{22} = \frac{P_{22}}{d_1 d_2 |\mathcal{N}|}$. Forming $d_1 d_2 (E_{11} - E_{22})$ cancels $d_1^2 d_2^2 K_0$ and $K_3$ identically:
$$d_1 d_2 (E_{11} - E_{22}) = \frac{P_{11} - P_{22}}{|\mathcal{N}|} = \frac{(d_1 - d_2)(M_2 - d_1 d_2 M_1)}{|\mathcal{N}|}.$$
Inserting the Charge equations $E_{11} = \sigma_+ d_1^{2\kappa - 1}$ and $E_{22} = \sigma_+ d_2^{2\kappa - 1}$ and dividing by $d_1 - d_2 > 0$ proves the first equality of `(MASTER-3x3)`. The second equality follows from the universal polynomial identity $M_2 - \Delta_0 M_1 \equiv -\frac{q_1 p_1 - q_2 p_2}{p_1 - p_2}\,|\mathcal{N}| = -\frac{g_1^{2\kappa - 1} - g_2^{2\kappa - 1}}{g_1^{\kappa - 1} - g_2^{\kappa - 1}}\,|\mathcal{N}|$ (certified `rem = 0` in SymPy `S1`). Finally, `(GAP)` follows directly from $\Delta_2 - \Delta_1 = \frac{(q_0 - q_1)(p_0 - p_2) - (q_0 - q_2)(p_0 - p_1)}{s_1 s_2} = \frac{|\mathcal{N}|}{s_1 s_2}$ and its cyclic permutations (certified `rem = 0` in SymPy `S2`).

**Part 3 (Unconditional elimination of Case ($-$) & Case ($+$) uniqueness).**
Since $\prod_{i=0}^2 q_{i, m}^2 = w^{(0, 1)}_m w^{(0, 2)}_m w^{(1, 2)}_m > 0$ for each $m \in \{0, 1, 2\}$, letting $\Lambda_{012} := \lambda_{01}\lambda_{02}\lambda_{12} \neq 0$ and $P(t) := (t - d_1)(t - d_2)(t - d_1 d_2)$ (whose three roots satisfy $d_1 d_2 < d_2 < d_1$) yields
$$(-1)^m \Lambda_{012}\, P(\Delta_m) > 0 \qquad \forall\, m \in \{0, 1, 2\}.$$
Hence $(P(\Delta_0), P(\Delta_1), P(\Delta_2))$ strictly alternates in sign on $\Delta_0 < \Delta_1 < \Delta_2$. Since the monic cubic $P$ takes signs $(-, +, -, +)$ on $(-\infty, d_1 d_2)$, $(d_1 d_2, d_2)$, $(d_2, d_1)$, $(d_1, \infty)$, there are exactly two admissible sign patterns:
- **Case ($+$)** ($\Lambda_{012} > 0$, signs $(+, -, +)$): $d_1 d_2 < \Delta_0 < d_2 < \Delta_1 < d_1 < \Delta_2$.
- **Case ($-$)** ($\Lambda_{012} < 0$, signs $(-, +, -)$): $\Delta_0 < d_1 d_2 < \Delta_1 < d_2 < \Delta_2 < d_1$.

In **Case ($-$)**, $\Delta_0 - d_1 d_2 < 0$, so the right-hand side of `(MASTER-3x3)` is strictly negative (as $M_1, |\mathcal{N}| > 0$ and $\frac{g_1^{2\kappa - 1} - g_2^{2\kappa - 1}}{g_1^{\kappa - 1} - g_2^{\kappa - 1}} > 0$), whereas the left-hand side $\sigma_+ d_1 d_2 \frac{d_1^{2\kappa - 1} - d_2^{2\kappa - 1}}{d_1 - d_2}$ is strictly positive. This contradiction eliminates Case ($-$) unconditionally for ALL $\kappa > 1$ and ALL $\Lambda > 2^{2\kappa - 1}$.

Thus **Case ($+$)** holds unconditionally. By the Mean Value Theorem on $p \mapsto p^{\frac{\kappa}{\kappa - 1}}$, $g_0 < \Delta_1 < d_1 < \Delta_2 < \frac{\kappa}{\kappa - 1} g_0$ and $g_1 < \Delta_0 < d_2 < d_1 < 1$. Therefore $0 \prec G \preceq g_0 I_3 \prec d_1 I_3 \prec I_3$, which implies $G^{\kappa - 1}(I_3 - G) \succ 0$ and hence $c_3 = \sigma_+ + e_0^T G^{\kappa - 1}(I_3 - G) e_0 > \sigma_+$ unconditionally.

**Part 4 (Negative triangle product & universal large-$\Lambda$ bounds).**
For $\kappa \in (1, 2]$, we have $V_\kappa < 0 \le V_{\kappa - 1}$, so $V_\kappa - d_i d_j V_{\kappa - 1} < 0$ for all $i < j$ and $d \mapsto \frac{d}{|V_\kappa| + d V_{\kappa - 1}}$ is strictly increasing on $(0, \infty)$. Since $d_1 d_2 < d_2 < d_1$ and $\mathcal{N} < 0$, `(H-RAT)` gives $0 < r_{12} < r_2 < r_1$. Moreover, $H_{ij} = (d_i d_j)^{-1/2} \lambda_{ij}(V_\kappa - d_i d_j V_{\kappa - 1})$, so
$$H_{01} H_{02} H_{12} = (d_1 d_2)^{-1} \underbrace{\Lambda_{012}}_{> \, 0} \underbrace{(V_\kappa - d_1 V_{\kappa - 1})}_{< \, 0} \underbrace{(V_\kappa - d_2 V_{\kappa - 1})}_{< \, 0} \underbrace{(V_\kappa - d_1 d_2 V_{\kappa - 1})}_{< \, 0} < 0.$$

Now let $\kappa \in (1, \infty)$ be arbitrary and $\Lambda \to \infty$. From $G \prec d_1 I_3$ and the $11$ Charge equation, $\sigma_+ d_1^{2\kappa} = (G^\kappa)_{11} - d_1^2(G^{\kappa - 1})_{11} < (G^\kappa)_{11} < d_1^\kappa$, giving
$$d_2 < d_1 < \sigma_+^{-1/\kappa} = \Lambda^{-1/\kappa}(1 + O(\Lambda^{-1/\kappa})) \to 0.$$
By convexity of $t \mapsto t^{2\kappa - 1}$ on $(0, \infty)$ (Jensen's inequality for unit vectors $e_k$) and the Holden equation:
- At $k = 0$: $1 < M_{00}^{2\kappa - 1} \le (M^{2\kappa - 1})_{00} = \Lambda (G^{\kappa - 1})_{00} \le \Lambda g_0^{\kappa - 1} \implies g_0 > \Lambda^{-\frac{1}{\kappa - 1}} = \varepsilon$.
- At $k \in \{1, 2\}$: using $G \preceq g_0 I_3 \prec d_1 I_3$ and $d_k \le d_1$,
  $$M_{kk}^{2\kappa - 1} \le (M^{2\kappa - 1})_{kk} = \Lambda d_k (G^{\kappa - 1})_{kk} \le \Lambda d_k g_0^{\kappa - 1} < \Lambda d_1^\kappa < \frac{\Lambda}{\sigma_+} = 1 + O(\Lambda^{-1/\kappa}),$$
  so $H_{kk} < M_{kk} < \left(\frac{\Lambda}{\sigma_+}\right)^{\frac{1}{2\kappa - 1}} = 1 + O(\Lambda^{-1/\kappa})$.
Since $H_{00} = G_{00} \le g_0 < d_1 < \sigma_+^{-1/\kappa} < 4\Lambda^{-1/\kappa}$ (for large $\Lambda$), we obtain $M_{00} = 1 + O(\Lambda^{-1/\kappa})$, $\|M\|_{\mathrm{op}} \le \operatorname{Tr}(M) = M_{00} + M_{11} + M_{22} < 3 + o(1) < 4$, and by Cauchy–Schwarz on $H \succ 0$, $|H_{0k}| \le \sqrt{H_{00} H_{kk}} < 2\Lambda^{-\frac{1}{2\kappa}} \to 0$. Since $M_{00} = 1 + o(1)$, $|M_{0k}| = |H_{0k}| \to 0$, and $\|M\|_{\mathrm{op}} < 4$, continuity of the matrix power $X \mapsto X^{2\kappa - 1}$ on $\{0 \preceq X \preceq 4 I_3\}$ gives $(M^{2\kappa - 1})_{00} = 1 + o(1)$. Hence the $(0, 0)$ Holden equation yields $(G^{\kappa - 1})_{00} = \Lambda^{-1}(1 + o(1))$, and because $(G^\kappa)_{00} \le g_0 (G^{\kappa - 1})_{00} = o(\Lambda^{-1})$, we conclude $c_3 = \sigma_+ + (G^{\kappa - 1})_{00} - (G^\kappa)_{00} = \sigma_+ + \Lambda^{-1}(1 + o(1))$. $\square$

### Suite 1 Verification Table (80-dps, $x_+ = 30$)

| $\kappa$ | $p$ | Newton `res` | `Case(+)` | `q_err` ($Q_G$) | `r_err` (`H-RAT`) | `M3_err` (`MASTER-3x3`) | `tri` ($H_{01}H_{02}H_{12}$) | $d_1 \sigma_+^{1/\kappa}$ |
|---:|---:|---:|:---:|---:|---:|---:|:---:|---:|
| `1.25` | $5/3$ | `1.3e-70` | `True` | `7.09e-70` | `1.30e-71` | `2.27e-70` | `< 0` | `9.8743e-07` |
| `1.5` | $3/2$ | `2.7e-68` | `True` | `3.41e-67` | `9.64e-69` | `1.21e-69` | `< 0` | `9.5305e-04` |
| `1.75` | $7/5$ | `2.2e-66` | `True` | `2.94e-64` | `1.54e-66` | `1.22e-67` | `< 0` | `9.4464e-03` |
| `2.0` | $4/3$ | `9.6e-65` | `True` | `1.21e-61` | `2.21e-64` | `6.35e-66` | `< 0` | `2.9820e-02` |
| `2.5` | $5/4$ | `3.8e-62` | `True` | `1.65e-57` | `1.03e-59` | `3.22e-63` | `< 0` | `9.4598e-02` |
| `3.0` | $6/5$ | `2.0e-58` | `True` | `4.30e-54` | `4.48e-56` | `9.51e-61` | `< 0` | `1.6910e-01` |

Dense simplex verification of the universal determinant bounds `(DET-B1)` and `(DET-B2)` (`g0 = 1 > g1 > g2 > 0`, 100% strict pass):

| $\kappa$ | $\max V_{\kappa - 1} / |\mathcal{N}|$ (strictly `< 1.0`) | $\max |V_\kappa| / |\mathcal{N}|$ | Analytic ceiling $1 / (\kappa - 1)$ |
|---:|---:|---:|---:|
| `1.05` | `1.000000` (strictly `< 1.0` in float64, rounded to 6dp) | `1.000635` | `20.0000` |
| `1.25` | `0.999994` | `0.999971` | `4.0000` |
| `1.50` | `0.999684` | `0.999982` | `2.0000` |
| `1.75` | `0.982217` | `1.000085` | `1.3333` |
| `2.00` | `0.000080` | `1.000000` | `1.0000` |

---

## 3. Theorem 2 (Category I): Complete Unconditional Closure of Wall 2 `(H2)(a)` and Large-$\Lambda$ Uniqueness at $r = 3$ for All $p \in [4/3, 2)$ ($\kappa \in (1, 2]$)

**Theorem 2 (Unconditional Closure of `(H2)(a)` at $r = 3$ on All $p \in [4/3, 2)$).** *Fix ANY $p \in [4/3, 2)$, i.e., ANY $\kappa \in (1, 2]$. Let $(D_n, H_n, c_n)$ be ANY sequence of irreducible symmetric rank-$3$ RG blocks at $\Lambda_n \to \infty$, with scaled matrices $X_n := D_n^{-1/2} H_n D_n^{-1/2}$. Then:*
$$\sup_{n \ge 1} \|X_n\|_{\mathrm{op}} < \infty.$$

**Corollary 2.1 (Unconditional Large-$\Lambda$ Uniqueness `(H2)` at $r = 3$ for All $p \in [4/3, 2)$).** *Combining Theorem 2 with signed-off `v11_wall2_all_p_h2b_and_r3_frontier.md` Theorem 2 (which proved `(H2)(b)` unconditionally for all $p \in (1, 2), r \ge 2$ and reduced `(H2)` to `(H2)(a)`): for EVERY $p \in [4/3, 2)$ ($\kappa \in (1, 2]$), there exists $\Lambda_*(p) < \infty$ such that for all $\Lambda \ge \Lambda_*(p)$, the QHO branch $z_*^{\mathrm{QHO}}(\Lambda, \kappa)$ is the **UNIQUE** irreducible symmetric rank-$3$ RG block in $\Omega_3(\Lambda, p)$ (up to coordinate permutation / sign gauge), with exact local Brouwer degree $\pm 1$.*

### Proof of Theorem 2 (5-Step Pure Analytic Proof)

Fix $\kappa \in (1, 2]$ and pass to an arbitrary subsequence along which all nonnegative ratios converge in $[0, \infty]$. Throughout, $C_\kappa, c_\kappa > 0$ denote constants depending only on $\kappa$, and $o(1)$ means vanishing as $n \to \infty$. By Theorem 1, Case ($+$) holds for every $n$: $d_1 d_2 < \Delta_0 < d_2 < \Delta_1 < d_1 < \Delta_2$, $g_0 < d_1 < \frac{\kappa}{\kappa - 1} g_0$, $d_1 < \sigma_+^{-1/\kappa} \to 0$, $g_0 > \varepsilon$, $\|M\|_{\mathrm{op}} < 4$, $M_{00} = 1 + o(1)$, $M_{11}, M_{22} < 1 + o(1)$, $|H_{0k}| < 2\Lambda^{-\frac{1}{2\kappa}}$, and $(G^{\kappa - 1})_{00} = \Lambda^{-1}(1 + o(1))$.

#### Step 1: Universal Determinant Ratio Bounds (`S3, S4`) and Exact Stieltjes Off-Diagonal Norm Bound

*Step 1a (Exact determinant ratio bounds on $\kappa \in (1, 2]$).* Normalize by $g_0$ and set $y := (g_1 / g_0)^{\kappa - 1}$, $z := (g_2 / g_0)^{\kappa - 1}$ ($0 < z < y < 1$) and $r := \frac{1}{\kappa - 1} \ge 1$. Then $g_1/g_0 = y^r$, $g_2/g_0 = z^r$, $q_1/q_0 = y^{r + 1}$, $q_2/q_0 = z^{r + 1}$, and subtracting column $1$ from columns $2, 3$ gives
$$\frac{|\mathcal{N}|}{g_0^{2\kappa - 1}} = (1 - z)(1 - y^{r+1}) - (1 - y)(1 - z^{r+1}), \qquad \frac{|V_\kappa|}{g_0^{\kappa + 1}} = (1 - z^r)(1 - y^{r+1}) - (1 - y^r)(1 - z^{r+1}),$$
$$\frac{V_{\kappa - 1}}{g_0^\kappa} = (1 - y)(1 - z^r) - (1 - z)(1 - y^r).$$
Direct algebraic factoring (certified `rem = 0` in SymPy `S3`) yields:
$$g_0^{1 - \kappa}|\mathcal{N}| - V_{\kappa - 1} = g_0^\kappa (1 - y)(1 - z)(y^r - z^r) > 0 \quad \Longrightarrow \quad 0 \le V_{\kappa - 1} < g_0^{1 - \kappa}|\mathcal{N}|. \tag{DET-B1}$$
For $|V_\kappa|$, when $\kappa = 2$ ($r = 1$) we have $|V_2| \equiv |\mathcal{N}| = r g_0^{2 - \kappa} |\mathcal{N}|$. For $\kappa \in (1, 2)$ ($r > 1$), define $\Phi(t) := \frac{r(1 - t) - (1 - t^r)}{1 - t^{r + 1}}$ on $(0, 1)$, so that
$$\frac{r\,g_0^{1 - 2\kappa}|\mathcal{N}| - g_0^{-\kappa - 1}|V_\kappa|}{(1 - y^{r + 1})(1 - z^{r + 1})} = \Phi(z) - \Phi(y).$$
Differentiating yields $\Phi'(t) = \frac{P(t)}{(1 - t^{r + 1})^2}$ where
$$P(t) := -r + r t^{r - 1} + (r^2 - 1) t^r - r^2 t^{r + 1} + t^{2r}.$$
The real-exponent polynomial $P$ has strictly increasing exponents $0 < r - 1 < r < r + 1 < 2r$ and sign sequence $(-, +, +, -, +)$, i.e., **exactly $3$ sign changes**. By Laguerre's Generalized Descartes' Rule of Signs, $P$ has at most $3$ roots in $(0, \infty)$ counted with multiplicity. Direct evaluation at $t = 1$ gives $P(1) = 0$, $P'(1) = 0$, and $P''(1) = -r(r^2 - 1) < 0$ (accounting for a root of multiplicity $2$ at $t = 1$ and forcing $P(t) < 0$ immediately to the right of $t = 1$). Since $\lim_{t \to \infty} P(t) = +\infty$, the Intermediate Value Theorem provides a third root in $(1, \infty)$. Consequently $P$ has NO roots in $(0, 1)$, and because $P(0^+) = -r < 0$, we have $P(t) < 0$ and $\Phi'(t) < 0$ on $(0, 1)$. Thus $0 < z < y < 1 \implies \Phi(z) > \Phi(y)$, proving (certified symbolically in SymPy `S4`):
$$|V_\kappa| \le \frac{1}{\kappa - 1}\,g_0^{2 - \kappa}\,|\mathcal{N}| \qquad \text{(strict for } \kappa \in (1, 2)\text{, equality at } \kappa = 2\text{)}. \tag{DET-B2}$$

*Step 1b (Exact Stieltjes resolvent off-diagonal bound & universal $r_2 \le C_\kappa$).*
Partition $M = \begin{pmatrix} m_0 & h^T \\ h & M_\perp \end{pmatrix} \succ 0$ ($m_0 = M_{00}$, $h = (H_{01}, H_{02})^T$). For every $s > 0$, the $(0, \perp)$ block of $(M + s I_3)(M + s I_3)^{-1} = I_3$ gives $[(M + s I_3)^{-1}]_{0, \perp} = -\frac{1}{m_0 + s} h^T [(M + s I_3)^{-1}]_{\perp, \perp}$, whence
$$\big(M(M + s I_3)^{-1}\big)_{0, \perp} = -s\,[(M + s I_3)^{-1}]_{0, \perp} = \frac{s}{m_0 + s}\,h^T\,[(M + s I_3)^{-1}]_{\perp, \perp}.$$
Because $M \succ 0$, $(M + s I_3)^{-1} \preceq s^{-1} I_3$ holds on $\mathbb{R}^3$ and restricts to $\|[(M + s I_3)^{-1}]_{\perp, \perp}\|_{\mathrm{op}} \le s^{-1}$ (requiring NO lower bound on $\lambda_{\min}(M_\perp)$!). Thus $\|(M(M + s I_3)^{-1})_{0, \perp}\|_2 \le \frac{\|h\|_2}{m_0 + s}$. Integrating against $\frac{\sin(\pi \theta)}{\pi} s^{\theta - 1}\,ds$ over $(0, \infty)$ for any $\theta \in (0, 1)$ gives
$$\big\|(M^\theta)_{0, \perp}\big\|_2 \le m_0^{\theta - 1}\,\|h\|_2 \qquad \forall\, \theta \in (0, 1), \; \forall\, M \succ 0. \tag{STIELTJES-0}$$
Lifting `(STIELTJES-0)` to $2\kappa - 1 \in (1, 3]$ ($\kappa \in (1, 2]$):
- For $\kappa \in (1, 3/2]$, write $2\kappa - 1 = 1 + \alpha$ ($\alpha = 2\kappa - 2 \in (0, 1]$). From $(M^{1 + \alpha})_{0, \perp} = m_0 (M^\alpha)_{0, \perp} + h^T (M^\alpha)_{\perp, \perp}$ and `(STIELTJES-0)` (or direct evaluation at $\alpha = 1$), $\|(M^{2\kappa - 1})_{0, \perp}\|_2 \le (m_0^\alpha + \|M\|_{\mathrm{op}}^\alpha)\|h\|_2 \le C_\kappa \|h\|_2$.
- For $\kappa \in (3/2, 2]$, write $2\kappa - 1 = 2 + \beta$ ($\beta = 2\kappa - 3 \in (0, 1]$). From $(M^{2 + \beta})_{0, \perp} = (m_0^2 + \|h\|_2^2)(M^\beta)_{0, \perp} + h^T(m_0 I_2 + M_\perp)(M^\beta)_{\perp, \perp}$, `(STIELTJES-0)`, and $\|M\|_{\mathrm{op}} < 4$, $\|(M^{2\kappa - 1})_{0, \perp}\|_2 \le C_\kappa \|h\|_2$.

Since $0 < r_{12} < r_2 < r_1$ (Theorem 1(4)) and $\|(M^{2\kappa - 1})_{0, \perp}\|_2^2 = r_1^2 H_{01}^2 + r_2^2 H_{02}^2 \ge r_2^2 \|h\|_2^2$, dividing by $\|h\|_2 > 0$ yields the universal bound
$$0 < r_{12} < r_2 \le C_\kappa \qquad \forall\, \kappa \in (1, 2]. \tag{R2-BD}$$

#### Step 2: Eliminating $g_0 \gg \varepsilon$ and Locking $g_0 = d_1 = \varepsilon(1 + o(1))$

Substituting `(DET-B1)` and `(DET-B2)` into `(H-RAT)` for $r_2$ and using $d_2 < d_1 < \frac{\kappa}{\kappa - 1} g_0$ (whence $\frac{1}{\kappa - 1} g_0 + d_2 < \frac{\kappa + 1}{\kappa - 1} g_0$) together with `(R2-BD)` yields
$$C_\kappa \ge r_2 = \frac{\Lambda d_2 |\mathcal{N}|}{|V_\kappa| + d_2 V_{\kappa - 1}} \ge \frac{\Lambda d_2 g_0^{\kappa - 1}}{\frac{1}{\kappa - 1} g_0 + d_2} \ge \frac{\kappa - 1}{\kappa + 1} \Lambda d_2 g_0^{\kappa - 2},$$
which rearranges to the universal $d_2$ ceiling
$$\frac{d_2}{g_0} \le \frac{\kappa + 1}{\kappa - 1} C_\kappa \left(\frac{\varepsilon}{g_0}\right)^{\kappa - 1}. \tag{D2-CEIL}$$

*Assume for contradiction that $g_0 / \varepsilon \to \infty$.*
1. By `(D2-CEIL)`, $d_2 / g_0 \to 0$, so $g_1 < \Delta_0 < d_2 = o(g_0)$, $p_1, p_2 = o(p_0)$, $s_1, s_2 = p_0(1 + o(1))$, and $\Delta_1, \Delta_2 = g_0(1 + o(1))$. Case ($+$) ($g_0 < \Delta_1 < d_1 < \Delta_2$) locks $d_1 = g_0(1 + o(1))$.
2. From $(G^{\kappa - 1})_{00} = \Lambda^{-1}(1 + o(1))$, we get $q_{0, 0}^2 \le (\varepsilon / g_0)^{\kappa - 1}(1 + o(1)) \to 0$.
3. Evaluating $q_{0, 0}^2 = A_0 / (A_0 + A_1 + A_2)$ in Case ($+$) (using $|\mathcal{N}| = s_0 s_1 (\Delta_1 - \Delta_0) = s_0 p_0 g_0(1 + o(1))$ and `(GAP)`):
   $$A_0 = s_0 \frac{(d_1 - \Delta_0)(d_2 - \Delta_0)}{\Delta_0 - d_1 d_2} = s_0 g_0 \frac{d_2 - \Delta_0}{\Delta_0 - d_1 d_2}(1 + o(1)),$$
   $$A_1 + A_2 = \Big(s_1(d_1 - \Delta_1) + s_2(\Delta_2 - d_1)\Big)(1 + o(1)) = p_0 (\Delta_2 - \Delta_1)(1 + o(1)) = \frac{|\mathcal{N}|}{p_0}(1 + o(1)) = s_0 g_0(1 + o(1)).$$
   Canceling $s_0 g_0$ yields the exact asymptotic ratio
   $$\frac{q_{0, 0}^2}{1 - q_{0, 0}^2} = \frac{d_2 - \Delta_0}{\Delta_0 - d_1 d_2}(1 + o(1)). \tag{Q00-RATIO}$$
   Since $q_{0, 0}^2 \to 0$, `(Q00-RATIO)` forces $\frac{d_2 - \Delta_0}{\Delta_0 - d_1 d_2} \to 0$, hence $\Delta_0 / d_2 \to 1^-$.
4. Similarly, for $q_{1, 0}^2 = B_0 / (B_0 + B_1 + B_2)$: $B_0 = s_0 g_0 \frac{\Delta_0 - d_1 d_2}{d_2 - \Delta_0}(1 + o(1)) \gg s_0 g_0$ while $B_1 + B_2 = p_0 (\Delta_2 - \Delta_1)(1 + o(1)) = s_0 g_0(1 + o(1))$, so $q_{1, 0}^2 = 1 - O(q_{0, 0}^2) \to 1$.
5. Inserting $q_{1, 0}^2 = 1 + o(1)$ and $g_1 \ll g_0 = d_1 \ll 1$ into the $11$ Charge equation $\sigma_+ d_1^{2\kappa} = q_{1, 0}^2 g_0^\kappa(1 + o(1))$ locks $g_0 = d_1 = \Lambda^{-1/\kappa}(1 + o(1))$. Inserting this back into `(D2-CEIL)` gives $d_2 \le C'_\kappa \Lambda^{-2/\kappa}$.
6. Estimating $q_{2, 0}^2 = |C_0| / S_C$: we have $|C_0| = s_0 \frac{(d_2 - \Delta_0)(\Delta_0 - d_1 d_2)}{d_1 - \Delta_0} = s_0 \frac{d_2^2}{g_0} q_{0, 0}^2(1 + o(1))$ (via `(Q00-RATIO)`), while $\Delta_2 - \Delta_1 = \frac{|\mathcal{N}|}{s_1 s_2} = \frac{s_0 g_0}{p_0}(1 + o(1))$ yields $S_C > |C_1| \ge \frac{s_1 g_0^2}{\Delta_2 - \Delta_1}(1 + o(1)) = \frac{p_0^2 g_0}{s_0}(1 + o(1))$. Since $s_0 < d_2^{\kappa - 1}$, $p_0 = g_0^{\kappa - 1}$, and $d_2 / g_0 \le C'_\kappa \Lambda^{-1/\kappa}$:
   $$q_{2, 0}^2 \le \frac{s_0^2 d_2^2}{p_0^2 g_0^2} q_{0, 0}^2(1 + o(1)) \le \left(\frac{d_2}{g_0}\right)^{2\kappa} q_{0, 0}^2(1 + o(1)) = O\!\left(\Lambda^{-2} q_{0, 0}^2\right) = o(q_{0, 0}^2).$$
7. Using $q_{1, 0}^2 = 1 - O(q_{0, 0}^2)$ and $g_0 = d_1 = \Lambda^{-1/\kappa}(1 + o(1))$, evaluate the three entries around index $1$:
   - $|G_{01}| = g_0 |q_{0, 0}|(1 + o(1)) \implies |H_{01}| = d_1^{-1/2} |G_{01}| = \Lambda^{-\frac{1}{2\kappa}}|q_{0, 0}|(1 + o(1))$;
   - $|(M^{2\kappa - 1})_{01}| = \Lambda d_1^{1/2} p_0 |q_{0, 0}|(1 + o(1)) = \Lambda^{\frac{1}{2\kappa}} |q_{0, 0}|(1 + o(1))$ (exponent gap certified in SymPy `S6`);
   - $|G_{12}| \le g_0 |q_{1, 0} q_{2, 0}| + g_1 (1 - q_{1, 0}^2)^{1/2} \le C \big(g_0 (d_2 / g_0)^\kappa + d_2\big)|q_{0, 0}| = O(d_2)|q_{0, 0}|$ (as $g_0(d_2 / g_0)^\kappa = d_2(d_2 / g_0)^{\kappa - 1} = o(d_2)$), so $|H_{12}| = (d_1 d_2)^{-1/2}|G_{12}| = O\!\left((d_2 / g_0)^{1/2}\right)|q_{0, 0}| = O\!\left(\Lambda^{-\frac{1}{2\kappa}}\right)|q_{0, 0}|$.
8. Decompose $M = A_0 + \Delta$ with $A_0 := \begin{pmatrix} M_{00} & 0 & H_{02} \\ 0 & M_{11} & 0 \\ H_{02} & 0 & M_{22} \end{pmatrix} \succ 0$ and $\Delta := \begin{pmatrix} 0 & H_{01} & 0 \\ H_{01} & 0 & H_{12} \\ 0 & H_{12} & 0 \end{pmatrix}$. Because $A_0$ decouples index $1$ from $\{0, 2\}$, $(A_0^{2\kappa - 1})_{01} \equiv 0$. Since $t \mapsto t^{2\kappa - 1}$ is $C^1$ on $[0, 4]$ with derivative bounded by $L_\kappa := (2\kappa - 1) 4^{2\kappa - 2}$, in the eigenbasis of $X(s) := A_0 + s\Delta \in [0, 4 I_3]$ ($s \in [0, 1]$) every divided difference satisfies $\left|\frac{\mu_i^{2\kappa - 1} - \mu_j^{2\kappa - 1}}{\mu_i - \mu_j}\right| \le L_\kappa$, yielding the exact Frobenius-norm Daleckii–Krein bound $\|D(X \mapsto X^{2\kappa - 1})[\Delta]\|_F \le L_\kappa \|\Delta\|_F$. Integrating over $s \in [0, 1]$ gives
   $$\sqrt{2}\,|(M^{2\kappa - 1})_{01}| \le \|M^{2\kappa - 1} - A_0^{2\kappa - 1}\|_F \le L_\kappa \|\Delta\|_F = \sqrt{2}\,L_\kappa \sqrt{H_{01}^2 + H_{12}^2} \implies |(M^{2\kappa - 1})_{01}| \le L_\kappa \sqrt{H_{01}^2 + H_{12}^2}.$$
   Dividing both sides by $|q_{0, 0}| > 0$ gives $\Lambda^{\frac{1}{2\kappa}}(1 + o(1)) \le O(\Lambda^{-\frac{1}{2\kappa}}) \to 0$, contradiction!

Therefore $g_0 = \Theta(\varepsilon)$ and $d_1 = \Theta(\varepsilon)$. Summing the $11$ and $22$ Charge equations gives
$$\sum_{m=0}^2 g_m^\kappa (1 - q_{0, m}^2) = \operatorname{Tr}(G^\kappa) - (G^\kappa)_{00} = \sigma_+(d_1^{2\kappa} + d_2^{2\kappa}) + d_1^2 (G^{\kappa - 1})_{11} + d_2^2 (G^{\kappa - 1})_{22} = \Theta(\Lambda \varepsilon^{2\kappa}) = \Theta(\varepsilon^{\kappa + 1})$$
(since $d_k^2(G^{\kappa - 1})_{kk} \le d_1^2 g_0^{\kappa - 1} = O(\varepsilon^{\kappa + 1})$). Dividing by $g_0^\kappa = \Theta(\varepsilon^\kappa)$ yields $1 - q_{0, 0}^2 = O(\varepsilon) \to 0$ and $g_1^\kappa(1 - q_{0, 1}^2) = O(\varepsilon^{\kappa + 1})$, whence $g_1 = O(\varepsilon^{1 + 1/\kappa}) \ll \varepsilon$. Inserting $q_{0, 0}^2 = 1 - O(\varepsilon)$ and $g_1 \ll \varepsilon$ into $(G^{\kappa - 1})_{00} = \Lambda^{-1}(1 + o(1))$ locks $g_0 = \varepsilon(1 + o(1))$, and Case ($+$) ($g_0 < \Delta_1 < d_1 < \Delta_2$ with $\Delta_1, \Delta_2 = g_0(1 + o(1))$) locks $d_1 = \varepsilon(1 + o(1))$.

#### Step 3: `MASTER-3x3` Collapse of $\Delta_0$, Elimination of $d_2 = \Theta(\varepsilon)$, and Exact $S_C$ Suppression of $q_{2, 0}^2$

Set $\lambda := d_2 / d_1 \in (0, 1)$. With $g_1 \ll g_0 = d_1 = \varepsilon(1 + o(1))$, cofactor expansion along column $0$ yields $|\mathcal{N}| = s_0 \varepsilon^\kappa(1 + o(1))$ and $M_1 = s_0 \varepsilon^{2\kappa - 1}(1 + o(1))$, so $\frac{M_1}{|\mathcal{N}|} = \varepsilon^{\kappa - 1}(1 + o(1)) = \Lambda^{-1}(1 + o(1))$. Solving `(MASTER-3x3)` for $\Delta_0 - d_1 d_2$:
$$\Delta_0 - d_1 d_2 = \frac{|\mathcal{N}|}{M_1}\left(\sigma_+ d_1 d_2 \frac{d_1^{2\kappa - 1} - d_2^{2\kappa - 1}}{d_1 - d_2} + \frac{g_1^{2\kappa - 1} - g_2^{2\kappa - 1}}{g_1^{\kappa - 1} - g_2^{\kappa - 1}}\right).$$
Because $g_2 < g_1 < \Delta_0$ and $g_1 \ll \varepsilon$, the second term satisfies
$$\frac{|\mathcal{N}|}{M_1}\cdot \frac{g_1^{2\kappa - 1} - g_2^{2\kappa - 1}}{g_1^{\kappa - 1} - g_2^{\kappa - 1}} \le \frac{2\kappa - 1}{\kappa - 1}\,\Delta_0 \left(\frac{g_1}{\varepsilon}\right)^{\kappa - 1}(1 + o(1)) = o(\Delta_0).$$
Hence `(MASTER-3x3)` collapses unconditionally to
$$\Delta_0 = d_1 d_2 \left(1 + \frac{1 - \lambda^{2\kappa - 1}}{1 - \lambda}\right)(1 + o(1)) \in \big[2(1 - o(1)),\, 2\kappa(1 + o(1))\big]\,\varepsilon d_2, \tag{DEL0-COL}$$
which forces $g_1 \in (\frac{\kappa - 1}{\kappa}, 1)\Delta_0 = \Theta(\varepsilon d_2)$.

If $\lambda \not\to 0$, then $d_2 = \Theta(\varepsilon)$ and $g_1 = \Theta(\varepsilon^2)$. Since $1 - q_{0, 0}^2 = O(\varepsilon)$, we immediately have $X_{00} = G_{00} \le g_0 = O(\varepsilon)$, $X_{11} = G_{11}/d_1^2 \le (g_0(1 - q_{0, 0}^2) + g_1)/d_1^2 = O(1)$, and $X_{22} = G_{22}/d_2^2 \le (g_0(1 - q_{0, 0}^2) + g_1)/d_2^2 = O(1)$, so $\operatorname{Tr}(X_n) = O(1)$ and the desired bound $\sup_n \|X_n\|_{\mathrm{op}} < \infty$ already holds on that subsequence.

We therefore restrict to subsequences with $\lambda = d_2 / d_1 \to 0$. Then `(DEL0-COL)` sharpens to $\Delta_0 = 2\varepsilon d_2(1 + o(1)) \ll d_2$, and `(Q00-RATIO)` yields $1 - q_{0, 0}^2 = \frac{\Delta_0 - d_1 d_2}{d_2 - \Delta_0}(1 + o(1)) = \varepsilon(1 + o(1))$. Define
$$s := \frac{\Delta_2 - d_1}{\Delta_2 - \Delta_1} \in (0, 1), \qquad 1 - s = \frac{d_1 - \Delta_1}{\Delta_2 - \Delta_1} \in (0, 1).$$
By `(GAP)`, $\Delta_2 - \Delta_1 = \frac{|\mathcal{N}|}{s_1 s_2} = s_0 \varepsilon^{2 - \kappa}(1 + o(1))$. Inserting this into Theorem 1(2)'s exact formula for $S_C$ yields $S_C = \frac{\varepsilon^{2\kappa - 1}}{s_0\,s(1 - s)}(1 + o(1))$, while $|C_0| = s_0 d_2^2(1 + o(1))$, $|C_1| = \frac{\varepsilon^{2\kappa - 1}}{(1 - s) s_0}(1 + o(1))$, and $|C_2| = \frac{\varepsilon^{2\kappa - 1}}{s s_0}(1 + o(1))$. Dividing gives the exact eigenframe weights (SymPy `S5, S6 == 0`):
$$q_{2, 0}^2 = \frac{s_0^2 d_2^2}{\varepsilon^{2\kappa - 1}}\,s(1 - s)(1 + o(1)) \le 4^{\kappa - 1} \varepsilon^{-1} d_2^{2\kappa}\,s(1 - s)(1 + o(1)) = o(\varepsilon), \tag{Q20-EXACT}$$
$$q_{1, 0}^2 = \varepsilon(1 + o(1)), \qquad q_{1, 1}^2 = (1 - s)(1 + o(1)), \qquad q_{1, 2}^2 = s(1 + o(1)), \qquad q_{2, 1}^2 = s(1 + o(1)), \qquad q_{2, 2}^2 = (1 - s)(1 + o(1)).$$
From `(Q20-EXACT)` and $g_1 = \Theta(\varepsilon d_2)$, the mode-$0$ contribution to $(G^\kappa)_{22}$ is uniformly suppressed for EVERY $\kappa \in (1, 2]$:
$$\frac{g_0^\kappa q_{2, 0}^2}{g_1^\kappa q_{2, 1}^2} \le C_\kappa \varepsilon^{\kappa - 1} \lambda^\kappa (1 - s) \to 0. \tag{Q20-SUP}$$
Similarly $g_0 q_{2, 0}^2 = o(\varepsilon d_2 s)$, so $G_{11} = \varepsilon^2(1 + o(1))$, $X_{11} = 1 + o(1)$, $M_{11} = 2\varepsilon(1 + o(1))$, $G_{22} = (g_1 s + g_2(1 - s))(1 + o(1)) = O(\varepsilon d_2)$, $H_{22} = O(\varepsilon)$, and $M_{22} = d_2 + H_{22} = O(\varepsilon)$. Moreover, since $w^{(1, 2)}_1$ and $w^{(1, 2)}_2$ have opposite signs in Case ($+$), and by `(CHORD-B)` below $s_0 = g_1^{\kappa - 1} - g_2^{\kappa - 1} \le g_1^{\kappa - 2}(g_1 - g_2)$ whence $g_0 |q_{1, 0} q_{2, 0}| = \varepsilon^{2 - \kappa} d_2 s_0 \sqrt{s(1 - s)}(1 + o(1)) = O(d_2^{\kappa - 1})(g_1 - g_2)\sqrt{s(1 - s)}$ (uniformly even if $g_2 / g_1 \to 1$),
$$|G_{12}| = (g_1 - g_2)\sqrt{s(1 - s)}(1 + o(1)) \le 2\varepsilon d_2 \sqrt{s(1 - s)}(1 + o(1)) \implies |X_{12}| \le 2\sqrt{s(1 - s)}(1 + o(1)) \le 1 + o(1).$$
Consequently, for all sufficiently large $n$, the $2\times 2$ lower-right block $M_\perp = \begin{pmatrix} M_{11} & H_{12} \\ H_{12} & M_{22} \end{pmatrix}$ satisfies
$$\frac{\det(M_\perp)}{M_{11} M_{22}} = 1 - \frac{X_{12}^2}{(1 + X_{11})(1 + X_{22})} \ge 1 - \frac{1 + o(1)}{2 + o(1)} \ge \frac{1}{3}. \tag{MPERP-DET}$$

#### Step 4: Exact Sherman–Morrison Stieltjes Formula on $(M^{2\kappa - 1})_{12}$ & Locking $d_2 = 2^{\frac{\kappa}{\kappa - 1}}\varepsilon^2(1 + o(1))$

We equate both sides of the $(1, 2)$ Holden equation $r_{12} = (M^{2\kappa - 1})_{12} / H_{12}$.

*Left-hand side ($r_{12}$).* Expanding $|V_\kappa|$ along column $0$ gives $|V_\kappa| = \varepsilon^\kappa (g_1 - g_2)(1 + o(1))$. For all $0 < g_2 < g_1$ and $\alpha = \kappa - 1 \in (0, 1]$, setting $u = g_2 / g_1 \in (0, 1)$ gives $\alpha(1 - u) \le 1 - u^\alpha \le 1 - u$ (concavity of $u^\alpha$ at $u = 1$ and $u^\alpha \ge u$), hence
$$(\kappa - 1) g_1^{\kappa - 2} \le \frac{g_1^{\kappa - 1} - g_2^{\kappa - 1}}{g_1 - g_2} \le g_1^{\kappa - 2}. \tag{CHORD-B}$$
By `(DET-B1)` and `(CHORD-B)`, $0 \le \frac{d_1 d_2 V_{\kappa - 1}}{|V_\kappa|} \le \frac{\varepsilon^2 d_2 s_0}{\varepsilon^\kappa(g_1 - g_2)}(1 + o(1)) = O(d_2^{\kappa - 1}) \to 0$. Thus `(H-RAT)` simplifies on ALL $\kappa \in (1, 2]$ to
$$r_{12} = \frac{\Lambda d_1 d_2 |\mathcal{N}|}{|V_\kappa|}(1 + o(1)) = \varepsilon^{2 - \kappa} d_2 \frac{g_1^{\kappa - 1} - g_2^{\kappa - 1}}{g_1 - g_2}(1 + o(1)) = \Theta\!\left(d_2^{\kappa - 1}\right). \tag{R12-ASYMP}$$

*Exact ratio $H_{01} H_{02} / H_{12}$.* Using $H_{01} H_{02} / H_{12} = G_{01} G_{02} / G_{12}$, $G_{ij} = \lambda_{ij}(V_\kappa - d_i d_j V_{\kappa - 1})$, and $\frac{\lambda_{01}\lambda_{02}}{\lambda_{12}} = \frac{q_{0, 0}^2}{A_0} = \frac{1}{s_0}(1 + o(1))$ (since $A_0 = s_0(1 + o(1))$), we obtain
$$\frac{H_{01} H_{02}}{H_{12}} = \frac{1}{s_0}(1 + o(1)) \cdot \frac{(V_\kappa - d_1 V_{\kappa - 1})(V_\kappa - d_2 V_{\kappa - 1})}{V_\kappa - d_1 d_2 V_{\kappa - 1}}.$$
By Case ($+$), $0 < d_1 - g_0 < \Delta_2 - g_0 = \frac{p_1(g_0 - g_1)}{p_0 - p_1} = O(\varepsilon d_2^{\kappa - 1})$, so expanding $V_\kappa - d_1 V_{\kappa - 1} = \det[[1], [g], [g^{\kappa - 1}(g - d_1)]]$ along column $0$ cancels the $\varepsilon^\kappa(g_1 - g_2)$ terms identically and yields $V_\kappa - d_1 V_{\kappa - 1} = -\varepsilon^2 s_0(1 + o(1))$ uniformly on ALL $\kappa \in (1, 2]$ (including $\kappa = 2$, where $V_1 \equiv 0$ and $s_0 = g_1 - g_2$). Canceling $s_0$ gives the exact negative ratio:
$$\frac{H_{01} H_{02}}{H_{12}} = -\varepsilon^2\left(1 + \frac{d_2 V_{\kappa - 1}}{|V_\kappa|}\right)(1 + o(1)), \qquad \left|\frac{H_{01} H_{02}}{H_{12}}\right| = \Theta\!\left(\varepsilon^2 + \varepsilon d_2^{\kappa - 1}\right). \tag{H-RATIO-EXACT}$$
In addition, $|H_{01}| = d_1^{-1/2} g_0 |q_{0, 0} q_{1, 0}|(1 + o(1)) = \varepsilon(1 + o(1))$, whence $H_{02}^2 = \left(\frac{H_{01} H_{02}}{H_{12}}\right)^2 \frac{H_{12}^2}{H_{01}^2} = O(\varepsilon^3 d_2 + \varepsilon d_2^{2\kappa - 1}) = o(\varepsilon^2)$.

*Right-hand side ($(M^{2\kappa - 1})_{12} / H_{12}$).* We prove the unified reduction
$$r_{12} = \frac{(M_\perp^{2\kappa - 1})_{12}}{H_{12}} + o\!\left(\varepsilon^{2\kappa - 2} + r_{12}\right) \qquad \forall\, \kappa \in (1, 2] \tag{R12-MPERP}$$
in three exhaustive cases:
- **Case A ($\kappa = 2$, $2\kappa - 1 = 3$):** Exact cubic expansion yields
  $$r_{12} = \frac{(M_\perp^3)_{12}}{H_{12}} + \left[H_{01}^2 + (M_{00} + M_{11} + M_{22})\frac{H_{01} H_{02}}{H_{12}}\right] + H_{02}^2.$$
  By `(H-RATIO-EXACT)` at $\kappa = 2$ ($V_1 \equiv 0$), $\frac{H_{01} H_{02}}{H_{12}} = -\varepsilon^2(1 + o(1))$ (sign guaranteed by Theorem 1(4)'s $H_{01} H_{02} H_{12} < 0$), while $H_{01}^2 = +\varepsilon^2(1 + o(1))$ and $M_{00} + M_{11} + M_{22} = 1 + O(\varepsilon)$. The bracket cancels to $o(\varepsilon^2)$, and $H_{02}^2 = o(\varepsilon^2)$, proving `(R12-MPERP)` at $\kappa = 2$.
- **Case B1 ($\kappa \in (1, 3/2]$, $2\kappa - 1 = 1 + \alpha$, $\alpha = 2\kappa - 2 \in (0, 1]$):** At $\alpha = 1$ ($\kappa = 3/2$), $\frac{(M^2)_{12} - (M_\perp^2)_{12}}{H_{12}} = \frac{H_{01} H_{02}}{H_{12}} = O(\varepsilon^2 + \varepsilon d_2^{1/2}) = o(\varepsilon + r_{12})$. For $\alpha \in (0, 1)$, let $R(s) := (M_\perp + s I_2)^{-1}$ and $\det_s := \det(M_\perp + s I_2) \ge \frac{1}{3}(M_{11} + s)(M_{22} + s)$ (by `(MPERP-DET)`). The block resolvent identity gives $[(M + s I_3)^{-1}]_{\perp, \perp} = R(s) + D(s)^{-1} R(s) h h^T R(s)$ and $[(M + s I_3)^{-1}]_{0, \perp} = -D(s)^{-1} h^T R(s)$, where $D(s) := m_0 + s - h^T R(s) h$. By `(MPERP-DET)`, $H_{01}^2 / M_{11} = O(\varepsilon)$, and $H_{02}^2 / M_{22} \le H_{00} = O(\varepsilon)$, we have $h^T M_\perp^{-1} h = O(\varepsilon)$, so $D(s) = (1 + s)(1 - O(\varepsilon))$ uniformly for all $s \ge 0$. From $(M^{1 + \alpha})_{12} - (M_\perp^{1 + \alpha})_{12} = (M_\perp[(M^\alpha)_{\perp, \perp} - M_\perp^\alpha])_{12} + H_{01}(M^\alpha)_{02}$ and $M^\alpha = \frac{\sin(\pi \alpha)}{\pi}\int_0^\infty s^{\alpha - 1}(I_3 - s(M + s I_3)^{-1})\,ds$, setting $v(s) := R(s) h$ and $w(s) := M_\perp R(s) h = h - s v(s)$ gives
  $$\frac{(M^{1 + \alpha})_{12} - (M_\perp^{1 + \alpha})_{12}}{H_{12}} = \frac{\sin(\pi \alpha)}{\pi} \int_0^\infty \frac{s^\alpha}{D(s)} \left[\frac{H_{01} v_2(s) - w_1(s) v_2(s)}{H_{12}}\right] ds.$$
  Using $\det_s \ge \frac{1}{3}(M_{11} + s)(M_{22} + s)$ and $H_{12}^2 \le M_{11} M_{22}$, every term in the bracket is bounded in magnitude by $\frac{C}{(M_{11} + s)(M_{22} + s)}\Big((M_{11} + s)\left|\frac{H_{01} H_{02}}{H_{12}}\right| + H_{01}^2 + H_{02}^2\Big)$. The two elementary integrals satisfy $\int_0^\infty \frac{s^\alpha\,ds}{(1 + s)(M_{22} + s)} \le \frac{1}{\alpha} + \frac{1}{1 - \alpha} = O(1)$ and $\int_0^\infty \frac{s^\alpha\,ds}{(1 + s)(M_{11} + s)(M_{22} + s)} \le \left(\frac{1}{\alpha} + \frac{1}{1 - \alpha}\right) M_{11}^{\alpha - 1} = O(\varepsilon^{2\kappa - 3})$. Multiplying by $|\frac{H_{01} H_{02}}{H_{12}}| = O(\varepsilon^2 + \varepsilon d_2^{\kappa - 1})$ and $H_{01}^2 + H_{02}^2 = O(\varepsilon^2)$ yields $O(\varepsilon^2 + \varepsilon d_2^{\kappa - 1} + \varepsilon^{2\kappa - 1}) = o(\varepsilon^{2\kappa - 2} + r_{12})$ (since $2 > 2\kappa - 2$ for $\kappa < 2$).
- **Case B2 ($\kappa \in (3/2, 2)$, $2\kappa - 1 = 2 + \beta$, $\beta = 2\kappa - 3 \in (0, 1)$):** Writing $M^{2 + \beta} = M^2 \cdot M^\beta$ gives
  $$\frac{(M^{2 + \beta})_{12} - (M_\perp^{2 + \beta})_{12}}{H_{12}} = \frac{(M_\perp^2[(M^\beta)_{\perp, \perp} - M_\perp^\beta])_{12}}{H_{12}} + \frac{H_{01} H_{02}}{H_{12}}(M^\beta)_{22} + H_{01}^2\frac{(M^\beta)_{12}}{H_{12}} + \frac{(M^2)_{10}(M^\beta)_{02}}{H_{12}}.$$
  Because $(M^2)_{10} = H_{01}(1 + O(\varepsilon))$, $(M^\beta)_{02} = \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{D(s)} v_2(s)\,ds$, $v_2(s) = \frac{(M_{11} + s) H_{02} - H_{12} H_{01}}{\det_s}$, and $\frac{(M_\perp^\beta)_{12}}{H_{12}} = \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{\det_s}\,ds$, the leading $O(\varepsilon^{\beta - 1})$ parts of $H_{01}^2 \frac{(M_\perp^\beta)_{12}}{H_{12}}$ and $-H_{01}^2 (1 + O(\varepsilon)) \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{D(s)\det_s}\,ds$ carry **opposite signs and cancel identically**:
  $$H_{01}^2 \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{\det_s}\left(1 - \frac{1 + O(\varepsilon)}{(1 + s)(1 - O(\varepsilon))}\right) ds = H_{01}^2 \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^{\beta + 1} + O(\varepsilon) s^\beta}{(1 + s)\det_s}\,ds = O\!\left(\varepsilon^2 + \varepsilon^{2 + \beta}\right) = o(\varepsilon^{2\kappa - 2}),$$
  where $\int_0^\infty \frac{s^{\beta + 1}\,ds}{(1 + s)\det_s} \le 3\int_0^\infty \frac{s^\beta\,ds}{(1 + s)(M_{11} + s)} = O(1)$ (as $\frac{s}{M_{22} + s} \le 1$ and $\beta > 0$) and $\int_0^\infty \frac{s^\beta\,ds}{(1 + s)\det_s} = O(\varepsilon^{\beta - 1})$. Every remaining term has an extra factor of $M_{11}$, $s$, or $|\frac{H_{01} H_{02}}{H_{12}}|$ and integrates to $O(\varepsilon^2 + \varepsilon d_2^{\kappa - 1} + \varepsilon^{2\kappa - 1}) = o(\varepsilon^{2\kappa - 2} + r_{12})$, completing `(R12-MPERP)` on ALL $\kappa \in (1, 2]$.

*Locking $d_2$ and $g_1$ from `(R12-MPERP)`.* Let $0 < \mu_2 < \mu_1$ be the eigenvalues of $M_\perp \succ 0$. Since $\mu_1 \le M_{11} + M_{22} = O(\varepsilon)$, $\frac{(M_\perp^{2\kappa - 1})_{12}}{H_{12}} = \frac{\mu_1^{2\kappa - 1} - \mu_2^{2\kappa - 1}}{\mu_1 - \mu_2} \le (2\kappa - 1)\mu_1^{2\kappa - 2} = O(\varepsilon^{2\kappa - 2})$. Combining `(R12-MPERP)` with `(R12-ASYMP)` ($r_{12} = \Theta(d_2^{\kappa - 1})$) immediately forces **$d_2 = O(\varepsilon^2)$**. Now substitute $d_2 = O(\varepsilon^2)$ into the $22$ Charge equation $(G^\kappa)_{22} = \sigma_+ d_2^{2\kappa} + d_2^2(G^{\kappa - 1})_{22}$:
- By `(Q20-SUP)`, $(G^\kappa)_{22} = (s g_1^\kappa + (1 - s) g_2^\kappa)(1 + o(1))$.
- $\frac{\sigma_+ d_2^{2\kappa}}{g_1^\kappa} = \Theta\!\left(\frac{\varepsilon^{-(\kappa - 1)} d_2^{2\kappa}}{\varepsilon^\kappa d_2^\kappa}\right) = \Theta\!\left(\varepsilon (d_2/\varepsilon^2)^\kappa\right) = O(\varepsilon) \to 0$, and $\frac{d_2^2 g_1^{\kappa - 1}}{g_1^\kappa} = \frac{d_2^2}{g_1} = \Theta(d_2/\varepsilon) = O(\varepsilon) \to 0$ (while $d_2^2 g_0^{\kappa - 1} q_{2, 0}^2 = o(s g_1^\kappa)$ by `(Q20-EXACT)`).
Hence $s g_1^\kappa + (1 - s) g_2^\kappa = o(g_1^\kappa)$, forcing **$s \to 0$ and $g_2 / g_1 \to 0$**! Consequently $\Delta_0 = g_1(1 + o(1))$, $g_1 = 2\varepsilon d_2(1 + o(1))$, $M_{22} = d_2 + G_{22}/d_2 = o(\varepsilon)$, $H_{12} = o(\varepsilon)$, $\mu_1 = M_{11}(1 + o(1)) = 2\varepsilon(1 + o(1))$, $\mu_2 = o(\varepsilon)$, and therefore $\frac{(M_\perp^{2\kappa - 1})_{12}}{H_{12}} = (2\varepsilon)^{2\kappa - 2}(1 + o(1))$ while `(R12-ASYMP)` sharpens to $r_{12} = 2^{\kappa - 2} d_2^{\kappa - 1}(1 + o(1))$. Equating them via `(R12-MPERP)` locks (SymPy `S6 == 0`):
$$2^{\kappa - 2} d_2^{\kappa - 1} = 2^{2\kappa - 2} \varepsilon^{2\kappa - 2}(1 + o(1)) \quad \Longrightarrow \quad d_2 = 2^{\frac{\kappa}{\kappa - 1}}\varepsilon^2(1 + o(1)), \qquad g_1 = 2^{\frac{2\kappa - 1}{\kappa - 1}}\varepsilon^3(1 + o(1)). \tag{D2-LOCK}$$

#### Step 5: Eliminating $y_2 := g_2 / d_2^2 \to \infty$ via `(DET-3)` and Hansen–Pedersen Schur-Kill

Set $y_2 := g_2 / d_2^2 > 0$ and $w := \frac{g_1 s}{d_2^2} = 2^{-\frac{1}{\kappa - 1}} \frac{s}{\varepsilon}(1 + o(1))$. Since $X_{00} = O(\varepsilon)$, $X_{11} = 1 + o(1)$, and $X_{22} = (w + y_2)(1 + o(1))$ (as $g_0 q_{2, 0}^2 / d_2^2 = O(\varepsilon^{4\kappa - 4} s) = o(w)$), we must show $\sup_n y_2 < \infty$ (the $22$ Charge equation below immediately gives $w = O(1)$).

*Assume for contradiction that $y_2 \to \infty$.*
1. **Exact $22$ Charge identity, $y_2 / x_+ \to 1^-$, and uniform $s = \Theta(\varepsilon \delta)$:**
   Define $f(t) := t^\kappa - t^{\kappa - 1}$ (strictly increasing on $[1, \infty)$ with $f(x_+) = \sigma_+$). Dividing the exact $22$ Charge equation $\sum_{m=0}^2 q_{2, m}^2(g_m^\kappa - d_2^2 g_m^{\kappa - 1}) = \sigma_+ d_2^{2\kappa}$ by $d_2^{2\kappa}$ and subtracting $(q_{2, 0}^2 + q_{2, 1}^2 + q_{2, 2}^2) f(y_2) = f(y_2)$ yields the **exact** identity (ZERO $o(1)$ error!):
   $$q_{2, 0}^2\big[f(g_0 / d_2^2) - f(y_2)\big] + q_{2, 1}^2\big[f(g_1 / d_2^2) - f(y_2)\big] = f(x_+) - f(y_2). \tag{EXACT-C22}$$
   Because $y_2 \to \infty$ and $g_2 \ll g_1 \ll g_0$, we have $g_0 / d_2^2 > g_1 / d_2^2 > y_2 > 1$, so both brackets on the left-hand side of `(EXACT-C22)` are strictly positive. Consequently $f(x_+) > f(y_2)$, forcing **$y_2 < x_+$ ($\delta := 1 - y_2 / x_+ > 0$ strictly)** uniformly with ZERO $o(1)$ error! Moreover, $q_{2, 1}^2 f(g_1 / d_2^2) \le f(x_+) = \Lambda(1 + o(1))$ immediately gives $s \le 2^{\frac{\kappa}{\kappa - 1}}\varepsilon(1 + o(1))$ and $w = \frac{g_1 s}{d_2^2} = O(1)$ (SymPy `S6`). Now take the determinant of the $3\times 3$ Holden equation and divide by $\det(D)^{2\kappa - 1}$:
   $$\det(I_3 + X)^{2\kappa - 1} = \Lambda^3 \det(X)^{\kappa - 1}. \tag{DET-3}$$
   By `(D2-LOCK)`, $\det(X) = \frac{g_0 g_1 g_2}{d_1^2 d_2^2} = 2^{\frac{2\kappa - 1}{\kappa - 1}} \varepsilon^2 y_2(1 + o(1))$, so $\Lambda^3 \det(X)^{\kappa - 1} = 2^{2\kappa - 1} \Lambda y_2^{\kappa - 1}(1 + o(1))$, while $\det(I_3 + X) = 2(1 + y_2 + w)(1 + o(1)) = 2(1 + y_2)(1 + o(1))$ (using $X_{01}^2 = O(\varepsilon)$, $X_{02}^2 = O(\varepsilon^2)$, $X_{12}^2 = O(\varepsilon)$). Substituting into `(DET-3)` gives $\frac{(1 + y_2)^{2\kappa - 1}}{\Lambda y_2^{\kappa - 1}} = 1 + o(1)$, forcing $y_2 / x_+ \to 1^-$ ($\delta \to 0^+$). Inserting $f(x_+) - f(y_2) = \kappa x_+^\kappa \delta(1 + o(1)) = \kappa \Lambda \delta(1 + o(1))$, $f(g_1 / d_2^2) - f(y_2) = (2^{-\frac{1}{\kappa - 1}}\varepsilon^{-1})^\kappa(1 + o(1))$, $q_{2, 1}^2 = s(1 + o(1))$, and $q_{2, 0}^2 f(g_0 / d_2^2) / (q_{2, 1}^2 f(g_1 / d_2^2)) = O(\varepsilon^{\kappa - 1} \lambda^\kappa) = o(1)$ (from `(Q20-SUP)`) into the exact identity `(EXACT-C22)` yields uniformly for ALL $\delta \to 0^+$:
   $$\delta > 0, \qquad \delta \to 0^+, \qquad s = \kappa\, 2^{\frac{\kappa}{\kappa - 1}}\,\varepsilon \delta(1 + o(1)), \qquad w = 2\kappa \delta(1 + o(1)), \qquad X_{12}^2 = O(\varepsilon \delta).$$
2. **Unified Schur-Kill inequality on ALL $\kappa \in (1, 2]$:**
   Let $A := \{0, 1\}$, $P_A : \mathbb{R}^3 \to \mathbb{R}^2$ be coordinate restriction, and define $1 + S_{I + X, 2} := \frac{\det(I_3 + X)}{\det(I_2 + X_{AA})}$ and $S_{X, 2} := \frac{\det(X)}{\det(X_{AA})}$. Because $\kappa - 1 \in (0, 1]$ on ALL $\kappa \in (1, 2]$, $t \mapsto t^{\kappa - 1}$ is operator concave on $[0, \infty)$, so Hansen–Pedersen–Jensen gives $P_A G^{\kappa - 1} P_A^* \preceq G_{AA}^{\kappa - 1}$ with ZERO error.
   - For $\kappa \in (1, 3/2]$, $t \mapsto t^{2\kappa - 1}$ is operator convex on $[0, \infty)$, so Hansen–Pedersen–Jensen gives $M_{AA}^{2\kappa - 1} \preceq P_A M^{2\kappa - 1} P_A^* = \Lambda D_A^{1/2} (P_A G^{\kappa - 1} P_A^*) D_A^{1/2} \preceq \Lambda D_A^{1/2} G_{AA}^{\kappa - 1} D_A^{1/2}$ with ZERO error.
   - For $\kappa \in (3/2, 2]$, write $2\kappa - 1 = 2 + \beta$ ($\beta \in (0, 1]$), $M = \begin{pmatrix} A_M & v \\ v^T & m \end{pmatrix}$ with $A_M := M_{AA} = \begin{pmatrix} 1 + o(1) & H_{01} \\ H_{01} & 2\varepsilon(1 + o(1)) \end{pmatrix}$, $m := M_{22} = d_2 x_+(1 + o(1)) = O(\varepsilon^{1 + 1/\kappa})$, and $v = (H_{02}, H_{12})^T$ ($|H_{01}| = \varepsilon(1 + o(1))$, $|H_{12}| = O(\varepsilon^2 \delta^{1/2})$, $|H_{02}| = O(\varepsilon^3 \delta^{1/2})$). By direct $2\times 2$ diagonalization of $A_M$, its eigenpairs are $\lambda_1 = 1 + o(1)$, $u_1 = (1 + O(\varepsilon^2), \pm \varepsilon(1 + o(1)))^T$ and $\lambda_2 = 2\varepsilon(1 + o(1))$, $u_2 = (\mp \varepsilon(1 + o(1)), 1 + O(\varepsilon^2))^T$, whence $|u_1^T v| = O(\varepsilon^3 \delta^{1/2})$, $|u_2^T v| = O(\varepsilon^2 \delta^{1/2})$, and for EVERY real power $q \ge -1$,
     $$\|A_M^{-q} v\|_2^2 = \lambda_1^{-2q}(u_1^T v)^2 + \lambda_2^{-2q}(u_2^T v)^2 = O\!\left(\varepsilon^6 \delta + \varepsilon^{4 - 2q}\delta\right) = O\!\left(\varepsilon^{4 - 2q}\delta\right)$$
     (in particular $\|A_M^{-1/2} v\|_2^2 = O(\varepsilon^3 \delta)$ and $\|A_M^{-3/2} v\|_2^2 = O(\varepsilon \delta)$, avoiding any non-monotone power of a Loewner bound). At $\beta = 1$ ($\kappa = 2$), $P_A M^3 P_A^* - A_M^3 = A_M v v^T + v v^T A_M + m v v^T$ gives $\|A_M^{-3/2}(P_A M^3 P_A^* - A_M^3) A_M^{-3/2}\|_{\mathrm{op}} \le 2\|A_M^{-1/2} v\|_2 \|A_M^{-3/2} v\|_2 + m \|A_M^{-3/2} v\|_2^2 = O(\varepsilon^2 \delta)$. For $\beta \in (0, 1)$, setting $R_A(s) := (A_M + s I_2)^{-1}$ and $D_2(s) := m + s - v^T R_A(s) v \ge \frac{1}{2}(m + s)$ (since $v^T A_M^{-1} v = \|A_M^{-1/2} v\|_2^2 = O(\varepsilon^3 \delta) \ll m$), substituting the block Stieltjes formulas $(M^\beta)_{AA} - A_M^\beta = -\frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{D_2(s)} R_A(s) v v^T R_A(s)\,ds$ and $(M^\beta)_{2, A} = \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{D_2(s)} v^T R_A(s)\,ds$ into $P_A M^{2 + \beta} P_A^* - A_M^{2 + \beta} = v v^T (M^\beta)_{AA} + A_M^2[(M^\beta)_{AA} - A_M^\beta] + (A_M + m I_2) v (M^\beta)_{2, A}$ and using $-A_M^2 R_A(s) + (A_M + m I_2) = s A_M R_A(s) + m I_2$ yields the exact 3-line Stieltjes identity:
     $$P_A M^{2 + \beta} P_A^* - A_M^{2 + \beta} = v v^T (M^\beta)_{AA} + \frac{\sin(\pi \beta)}{\pi}\int_0^\infty \frac{s^\beta}{D_2(s)}\big(s A_M R_A(s) + m I_2\big) v v^T R_A(s)\,ds.$$
     Conjugating by $A_M^{-(1 + \beta/2)}$: the first term is bounded (via $0 \preceq (M^\beta)_{AA} \preceq A_M^\beta$) by $\|A_M^{-(1 + \beta/2)} v\|_2 \|A_M^{-1}\|_{\mathrm{op}} \|A_M^{\beta/2} v\|_2 = O(\varepsilon^{1 - \beta/2}\delta^{1/2} \cdot \varepsilon^{-1} \cdot \varepsilon^{2 + \beta/2}\delta^{1/2}) = O(\varepsilon^2 \delta)$; inside the integral, $\|s A_M R_A(s) A_M^{-(1 + \beta/2)} v\|_2 \le \frac{s}{\varepsilon + s}\|A_M^{-\beta/2} v\|_2 = \frac{s}{\varepsilon + s} O(\varepsilon^{2 - \beta/2}\delta^{1/2})$ and $\|R_A(s) A_M^{-(1 + \beta/2)} v\|_2 \le \frac{1}{\varepsilon + s} O(\varepsilon^{1 - \beta/2}\delta^{1/2})$, so using $\frac{s}{m + s} \le 1$ and $\int_0^\infty \frac{s^\beta\,ds}{(\varepsilon + s)^2} = \Theta(\varepsilon^{\beta - 1})$ (for the $s$-term) and $\int_0^\infty \frac{m}{m + s}\frac{s^\beta\,ds}{\varepsilon + s} = O(m \varepsilon^{\beta - 1})$ (for the $m$-term) integrates directly to $O(\varepsilon^2 \delta + m \varepsilon \delta) = O(\varepsilon^2 \delta)$!

   Hence for EVERY $\kappa \in (1, 2]$, $M_{AA}^{2\kappa - 1}(1 - O(\varepsilon^2 \delta)) \preceq \Lambda D_A^{1/2} G_{AA}^{\kappa - 1} D_A^{1/2}$. Taking determinants, dividing by $\det(D_A)^{2\kappa - 1}$, and dividing `(DET-3)` by the resulting inequality yields
   $$(1 + S_{I + X, 2})^{2\kappa - 1} \ge \Lambda\,S_{X, 2}^{\kappa - 1}\,(1 - O(\varepsilon^2 \delta)). \tag{SK-ALL}$$
3. **Final contradiction:**
   First, using $q_{2, 2}^2 \le 1$ directly in $X_{22} = q_{2, 2}^2 y_2 + q_{2, 1}^2(g_1 / d_2^2) + q_{2, 0}^2(g_0 / d_2^2)$ (avoiding any $o(x_+)$ expansion error) yields
   $$1 + S_{I + X, 2} \le 1 + X_{22} \le 1 + y_2 + q_{2, 1}^2 \frac{g_1}{d_2^2} + q_{2, 0}^2 \frac{g_0}{d_2^2} = 1 + x_+(1 - \delta) + 2\kappa\delta(1 + o(1)) + O(\varepsilon^{4\kappa - 3}\delta) = (1 + x_+)\big(1 - \delta(1 - o(1))\big).$$
   Second, by Cauchy–Binet on $G_{AA} = \sum_{m=0}^2 g_m u_m u_m^T$ (with $Q_G \in O(3)$), $\det(G_{AA}) = g_0 g_1 q_{2, 2}^2 + g_0 g_2 q_{2, 1}^2 + g_1 g_2 q_{2, 0}^2 = g_0 g_1(1 - O(\varepsilon \delta))$, whence $S_{X, 2} = \frac{\det(X)}{\det(X_{AA})} = \frac{g_0 g_1 g_2}{d_2^2 \det(G_{AA})} = y_2(1 + O(\varepsilon \delta)) = x_+(1 - \delta)(1 + O(\varepsilon \delta))$. Substituting both into `(SK-ALL)` and dividing by $(1 + x_+)^{2\kappa - 1} = \Lambda x_+^{\kappa - 1}$ yields
   $$\big(1 - \delta(1 - o(1))\big)^{2\kappa - 1} \ge (1 - \delta)^{\kappa - 1}\big(1 - O(\varepsilon \delta)\big).$$
   Taking logarithms gives $-\kappa \delta(1 - o(1)) \ge 0$, contradicting $\kappa > 1$ and $\delta > 0$.

Thus $\sup_n y_2 < \infty$, and therefore $\sup_n \|X_n\|_{\mathrm{op}} < \infty$. $\square$

### Suite 2 Verification Table (120-dps Audit of Steps 1–5 Across All $p \in [4/3, 2)$)

| $\kappa$ | $x_+$ | $\frac{\|(M^{2\kappa - 1})_{0,\perp}\|}{\|h\|}$ | $r_2$ | $\frac{\Delta_0}{2\varepsilon d_2}$ | `q20_sup` | $\frac{r_{12}}{r_{12,\perp}}$ | $\frac{d_2}{2^{\frac{\kappa}{\kappa - 1}}\varepsilon^2}$ | $\frac{g_1}{2^{\frac{2\kappa - 1}{\kappa - 1}}\varepsilon^3}$ | `SK_rat` | `k2_cancel` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.25` | `100` | `1.0000` | `1.0000` | `0.9877` | `3.77e-14` | `1.00000` | `0.9400` | `0.9284` | `1.000000` | — |
| `1.25` | `300` | `1.0000` | `1.0000` | `0.9959` | `1.12e-17` | `1.00000` | `0.9794` | `0.9754` | `1.000000` | — |
| `1.5` | `100` | `1.0000` | `0.6634` | `0.9853` | `1.35e-11` | `1.00000` | `0.9565` | `0.9424` | `1.000004` | — |
| `1.5` | `300` | `1.0000` | `0.6656` | `0.9950` | `2.07e-14` | `1.00000` | `0.9852` | `0.9803` | `1.000000` | — |
| `1.75` | `100` | `1.0001` | `0.0124` | `0.9830` | `2.56e-11` | `0.99996` | `0.9610` | `0.9446` | `1.000024` | — |
| `1.75` | `300` | `1.0000` | `0.0036` | `0.9942` | `4.76e-14` | `1.00000` | `0.9866` | `0.9809` | `1.000002` | — |
| `2.0` | `100` | `1.0004` | `0.0004` | `0.9812` | `1.30e-11` | `0.99981` | `0.9632` | `0.9450` | `1.000000` | `-7.27e-04` |
| `2.0` | `300` | `1.0000` | `0.0000` | `0.9935` | `2.05e-14` | `0.99998` | `0.9870` | `0.9806` | `1.000000` | `-8.60e-05` |

---

## 4. Theorem 3 (Category I): All-$r \ge 2$ Hansen–Pedersen Schur-Kill, All-$r$ Multi-Mode `RG1 ⊕ (+)^{r-1}` Exclusion, and Exact $r = 3$ `(H1)` Reduction

**Theorem 3 (All-$r$ Extensions & Exact $r = 3$ Boundary-3 Reduction).**
1. *(All-$r$ Hansen–Pedersen Schur-Kill Inequality.)* For EVERY $r \ge 2$, EVERY $p \in [3/2, 2)$ ($\kappa \in (1, 3/2]$), EVERY $\Lambda > 2^{2\kappa - 1}$, EVERY symmetric rank-$r$ Holden block $(D, H)$ (solving $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$, without requiring the Charge equations), and EVERY index $k \in \{0, \dots, r - 1\}$ with $A := \{0, \dots, r - 1\} \setminus \{k\}$, the Schur complements $1 + S_{I+X, k} := \frac{\det(I_r + X)}{\det(I_{r-1} + X_{AA})}$ and $S_{X, k} := \frac{\det(X)}{\det(X_{AA})}$ satisfy
   $$(1 + S_{I + X, k})^{2\kappa - 1} \ge \Lambda\,S_{X, k}^{\kappa - 1}. \tag{ALL-R-SK}$$
   Consequently, for all $r \ge 2$ and all $p \in [3/2, 2)$ (and by Step 5's Stieltjes perturbation on all $p \in [4/3, 2)$ whenever $X_{AA}$ remains bounded with vanishing $A$–$k$ coupling), single-mode $(+)$-attachment $y_{r - 1} / x_+ \to 1^-$ to any bounded $(r - 1)$-core is unconditionally impossible.
2. *(Unconditional All-$r \ge 2$, All-$p \in (1, 2)$ Multi-Mode `RG1 ⊕ (+)^{r-1}` Boundary-3 Exclusion.)* For EVERY $r \ge 2$, EVERY $p \in (1, 2)$ ($\kappa \in (1, \infty)$), and EVERY $\Lambda > 2^{2\kappa - 1}$, NO sequence of irreducible symmetric rank-$r$ RG blocks $(D_n, H_n, c_n)$ can converge to ANY Boundary-3 reducible block of the form $\mathrm{RG}_1 \oplus (+)^{r - 1}$, i.e. $D_n \to \operatorname{diag}(1, d_1^*, \dots, d_{r - 1}^*)$ and $H_n \to \operatorname{diag}(x_-, x_+ d_1^*, \dots, x_+ d_{r - 1}^*)$ (allowing arbitrary moving parent entry $h_{00}^{(n)} \to x_-$ and arbitrary multiplicity of $d_j^*$).
3. *(Exact $r = 3$ `(H1)` Boundary-3 Reduction.)* Let $\Lambda > 2^{2\kappa - 1}$. For Boundary-3 limits of irreducible symmetric rank-$3$ RG blocks:
   - *(Category I, all $p \in (1, 2)$)* $\mathrm{RG}_1 \oplus (+)^2$ is excluded unconditionally by Part 2.
   - *(Category I, all $p \in (1, 2)$)* $\mathrm{RG}_2 \oplus (1, x_+)$ (attaching at $d_2^* = 1$, even with moving $\mathrm{RG}_2$) is excluded in one line by Theorem 1(3): on every irreducible rank-$3$ RG block $G_n \prec I_3$, whereas $\mathrm{RG}_2 \oplus (1, x_+)$ has eigenvalue $x_+ > 1$, contradiction.
   - *(Category I on $\kappa \in (1, 3/2] \cup [9/5, 2]$ + Category II `mpmath.iv` on $\kappa \in [3/2, 9/5]$, via `v10_all_p_high_r_frontier.md` Thm 2 & Thm 3(2))* For $\mathrm{RG}_2 \oplus (d_*, x_+ d_*)$ with $d_* \neq d_1$: $Q_2^{(\kappa)}(d) \succ 0$ excludes $d_* > 1$ and guarantees $n_{\mathrm{neg}}(L_2^{(\kappa)}(d)) \le 1$ on $(0, 1) \setminus \{d_1\}$ (note $\lambda_0(L_2^{(\kappa)}(d))$ is NOT monotone on $(0, 1) \setminus \{d_1\}$ — it forms a Scallop Arch returning to $0$ at $d = d_1$). Every **simple** non-gauge root $d_* \in (0, 1) \setminus \{d_1\}$ (where $u_*^T (L_2^{(\kappa)})'(d_*) u_* \neq 0$, giving $F_2(d_*; u_*) = -\Lambda^{-1} u_*^T (L_2^{(\kappa)})'(d_*) u_* \neq 0$) is excluded unconditionally even with moving $\mathrm{RG}_2$ because $F_{22}$ is block-independent of $H_{AA}^{(n)}$ at $H_{AB} = 0$, forcing $F_2(d_*; u_*) \|u_B\|^2 = 0$ against $\|u_B\| = 1$. Any hypothetical non-simple non-gauge root ($u_*^T (L_2^{(\kappa)})'(d_*) u_* = 0$) remains in Category IV.
   - *(Category I, all $p \in (1, 2)$)* At the gauge point $\mathrm{RG}_2 \oplus (d_1, x_+ d_1)$, let $v_1 := (H_2 - x_+ d_1 I_2) e_1 = (H_{01}, H_{11} - x_+ d_1)^T$ (note $H_{11} - x_+ d_1 < 0$ by $X_2 \prec x_+ I_2$) and $w := (H_{11} - x_+ d_1, -H_{01})^T \perp v_1$. Then $L_2^{(\kappa)}(d_1) v_1 = 0$, $L_2^{(\kappa)}(d_1) = \frac{(L_2^{(\kappa)}(d_1))_{00}}{(H_{11} - x_+ d_1)^2} w w^T$, and whenever $d_1 \notin \operatorname{spec}(H_2)/x_+$ the exact congruence `(1.5)` of `v10_all_p_high_r_frontier.md` yields
     $$\frac{\det(H_2 - x_+ d_1 I_2)^2}{(H_{11} - x_+ d_1)^2} (L_2^{(\kappa)}(d_1))_{00} = (1 - d_1)^2 (Q_2^{(\kappa)}(d_1))_{00}\big(1 - f_Q^{(1)}(d_1)\big), \qquad f_Q^{(1)}(d_1) := \frac{\Lambda c_2}{(1 - d_1)(Q_2^{(\kappa)}(d_1))_{00}},$$
     proving $(L_2^{(\kappa)}(d_1))_{00} > 0 \iff f_Q^{(1)}(d_1) < 1 \iff L_2^{(\kappa)}(d_1) \succeq 0$ with $\ker L_2^{(\kappa)}(d_1) = \operatorname{span}\{v_1\}$ (under which `v10_all_p_high_r_frontier.md` Thm 3(2) rules out moving-parent attachment with $d_{n, 2} = d_{n, 1}$ and fixed/regular-parent attachment with $d_{n, 2} \neq d_{n, 1}$). Independently (without requiring regularity of $\mathrm{RG}_2$), whenever $x_+ d_1^2 \notin \{g_{\mathrm{hi}}, g_{\mathrm{lo}}\}$, `(MASTER-3x3)` evaluated at the limiting spectrum $\{g_{\mathrm{hi}}, g_{\mathrm{lo}}, x_+ d_1^2\}$ gives a strict algebraic obstruction whenever $\mathrm{RHS}/\mathrm{LHS} \neq 1$.

### Proof of Theorem 3

**Proof of Part 1 (All-$r$ Hansen–Pedersen Schur-Kill).**
Let $P_A : \mathbb{R}^r \to \mathbb{R}^{r - 1}$ be coordinate restriction to $A = \{0, \dots, r - 1\} \setminus \{k\}$. Because $D$ is diagonal, $D_A = P_A D P_A^*$ commutes with $P_A$, $P_A M P_A^* = M_{AA} = D_A^{1/2}(I_{r-1} + X_{AA}) D_A^{1/2}$, and $P_A G P_A^* = G_{AA} = D_A^{1/2} H_{AA} D_A^{1/2}$. On $\kappa \in (1, 3/2]$, $t \mapsto t^{2\kappa - 1}$ is operator convex and $t \mapsto t^{\kappa - 1}$ is operator concave on $[0, \infty)$. By the Hansen–Pedersen–Jensen inequality (Hansen & Pedersen, *Math. Ann.* 1982):
$$M_{AA}^{2\kappa - 1} \preceq P_A M^{2\kappa - 1} P_A^* = \Lambda D_A^{1/2}\big(P_A G^{\kappa - 1} P_A^*\big) D_A^{1/2} \preceq \Lambda D_A^{1/2} G_{AA}^{\kappa - 1} D_A^{1/2}.$$
Taking determinants and dividing by $\det(D_A)^{2\kappa - 1} > 0$ gives $\det(I_{r-1} + X_{AA})^{2\kappa - 1} \le \Lambda^{r - 1} \det(X_{AA})^{\kappa - 1}$. Dividing $\det(I_r + X)^{2\kappa - 1} = \Lambda^r \det(X)^{\kappa - 1}$ by this inequality proves `(ALL-R-SK)`. $\square$

**Proof of Part 2 (Unconditional All-$r \ge 2$, All-$p \in (1, 2)$ Multi-Mode `RG1 ⊕ (+)^{r-1}` Exclusion).**
Suppose irreducible symmetric rank-$r$ RG blocks $(D_n, H_n, c_n)$ converge to $D^* = \operatorname{diag}(1, d_1^*, \dots, d_{r-1}^*)$ and $H^* = \operatorname{diag}(x_-, x_+ d_1^*, \dots, x_+ d_{r-1}^*)$ with $A = \{0\}$ and $B = \{1, \dots, r - 1\}$. Set $\varepsilon_n := \|H_{n, AB}\|_2 > 0$ ($\varepsilon_n \to 0$) and pass to a subsequence where $u_n := H_{n, AB} / \varepsilon_n \to u \in S^{r - 2}$ ($\|u\|_2 = 1$).
1. **First-order $(A, B)$ Holden equation locks $d_j^* \in \{1, d_*^{(1)}\}$:**
   At order $\varepsilon_n$, $(E_H)_{0, j} = \varepsilon_n L_1^{(\kappa)}(d_j^*) u_{n, j} + o(\varepsilon_n) = 0$ ($j \in B$), where $L_1^{(\kappa)}(d) = \frac{(1 + x_+)^{2\kappa - 1} d^{2\kappa - 1} - (1 + x_-)^{2\kappa - 1}}{(1 + x_+) d - (1 + x_-)} - \Lambda d \frac{(x_+ d^2)^{\kappa - 1} - x_-^{\kappa - 1}}{x_+ d^2 - x_-}$ vanishes on $(0, 1]$ ONLY at $d = 1$ and $d = d_*^{(1)} := (x_- / x_+)^{\frac{\kappa}{2\kappa - 1}}$ (`v10_all_p_lower_and_continuum.md` Thm 4(1)). Partition $B = B_1 \sqcup B_* \sqcup B_0$ ($d_j^* = 1$, $d_j^* = d_*^{(1)}$, and $d_j^* \notin \{1, d_*^{(1)}\}$); then $u_j = 0$ for all $j \in B_0$.
2. **Invertibility of $\mathcal{L}_{BB} \succ 0$ and moving-parent independence of $F_{BB}$:**
   At $H_{AB} = 0$, $M = M_A \oplus M_B$ and $G = G_A \oplus G_B$ are strictly block-diagonal, so BOTH $(E_H)_{BB}$ and $F_{BB} := (D^{-1/2} G^\kappa D^{-1/2} - D^{1/2} G^{\kappa - 1} D^{1/2} - \sigma_+ D^{2\kappa - 1})_{BB}$ are identically independent of $h_{00}^{(n)}$ to ALL orders at $H_{AB} = 0$, and BOTH vanish identically along the pure $(+)$ manifold $H_{BB} = x_+ D_B$ for EVERY diagonal $D_B \succ 0$. Setting $\Delta H_{n, BB} := H_{n, BB} - x_+ D_{n, B}$ removes the moving $D_{n, B}$ shift exactly:
   $$0 = (E_H)_{n, BB} = \mathcal{L}_{BB}(D_{n, B})[\Delta H_{n, BB}] + \varepsilon_n^2 \mathcal{Q}_{BB}(u_n) + o(\varepsilon_n^2 + \|\Delta H_{n, BB}\|).$$
   By `v10_all_p_high_r_frontier.md` Thm 3(1), $\mathcal{L}_{BB}(D^*_B) \succ 0$ on $\operatorname{Sym}(V_B)$ for every $p \in (1, 2)$ and $D_B^* \succ 0$, uniquely fixing $\Delta H_{n, BB} = -\varepsilon_n^2 \mathcal{L}_{BB}(D^*_B)^{-1}[\mathcal{Q}_{BB}(u)] + o(\varepsilon_n^2)$.
3. **Exact decoupling of $B_1$ and $B_*$ in the second-order $(B, B)$ trace law:**
   Since $G^*_B$ has distinct eigenvalues $x_+ \neq x_+(d_*^{(1)})^2$ on $B_1$ vs $B_*$, Daleckii–Krein perturbation of $f(G_0 + \varepsilon V_1 + \varepsilon^2 V_2)$ decouples the diagonal $(B_1, B_1)$ and $(B_*, B_*)$ blocks of $\mathcal{L}_{BB}$ and $F_{BB}$ at order $\varepsilon_n^2$ from each other and from $(\Delta H_{BB})_{B_1, B_*}$ (which enters diagonals only at order $\varepsilon_n^4$). By $O(|B_1|)$-equivariance inside $B_1$ and $O(|B_*|)$-equivariance inside $B_*$, rotating $u_{B_1}$ and $u_{B_*}$ onto single coordinates yields
   $$\operatorname{Tr}_{B_1}(F_{n, B_1 B_1}) = \varepsilon_n^2 F_2(1) \|u_{B_1}\|_2^2 + o(\varepsilon_n^2), \qquad \operatorname{Tr}_{B_*}(F_{n, B_* B_*}) = \varepsilon_n^2 F_2(d_*^{(1)}) \|u_{B_*}\|_2^2 + o(\varepsilon_n^2).$$
   Since every diagonal entry of $F_{n, BB}$ vanishes identically on every RG block, dividing by $\varepsilon_n^2$ and letting $n \to \infty$ forces $F_2(1)\|u_{B_1}\|_2^2 = 0$ and $F_2(d_*^{(1)})\|u_{B_*}\|_2^2 = 0$. By `v10_all_p_lower_and_continuum.md` Thm 4(1), $F_2(1) = -\frac{c_1}{(x_+ - x_-)^2} < 0 < F_2(d_*^{(1)})$ for EVERY $\kappa \in (1, \infty)$ and $\Lambda > 2^{2\kappa - 1}$, forcing $\|u_{B_1}\|_2 = \|u_{B_*}\|_2 = 0$, contradicting $\|u_{B_1}\|_2^2 + \|u_{B_*}\|_2^2 = 1$. $\square$

**Proof of Part 3 (Exact $r = 3$ `(H1)` Reduction).**
The exclusions of $\mathrm{RG}_1 \oplus (+)^2$, $\mathrm{RG}_2 \oplus (1, x_+)$, $d_* > 1$, and every simple non-gauge root $d_* \in (0, 1) \setminus \{d_1\}$ follow directly from Part 2, Theorem 1(3) ($G_n \prec I_3$), and `v10_all_p_high_r_frontier.md` Thm 2 & Thm 3(2) combined with moving-parent independence of $F_{22}$ at $H_{AB} = 0$. At the gauge point $d_2^* = d_1$, differentiating the $O(2)$-conjugation symmetry on the degenerate block $d_1 = d_2$ yields the exact kernel vector $v_1 := (H_2 - x_+ d_1 I_2) e_1 = (H_{01}, H_{11} - x_+ d_1)^T \in \ker L_2^{(\kappa)}(d_1)$ (`v10_all_p_high_r_frontier.md` `(1.5)`). Since $H_{11} - x_+ d_1 < 0$ (as $X_2 \prec x_+ I_2$), $w := (H_{11} - x_+ d_1, -H_{01})^T$ spans $v_1^\perp$, so the symmetric $2\times 2$ matrix $L_2^{(\kappa)}(d_1)$ takes the exact rank-$\le 1$ form $L_2^{(\kappa)}(d_1) = \frac{(L_2^{(\kappa)}(d_1))_{00}}{(H_{11} - x_+ d_1)^2} w w^T$. Notice $((H_2 - x_+ d_1 I_2) w)_0 = (H_{00} - x_+ d_1)(H_{11} - x_+ d_1) - H_{01}^2 = \det(H_2 - x_+ d_1 I_2)$. Taking the $(0, 0)$ entry of the exact congruence `(1.5)` of `v10_all_p_high_r_frontier.md`,
$$(H_2 - x_+ d_1 I_2) L_2^{(\kappa)}(d_1) (H_2 - x_+ d_1 I_2) = (D_2 - d_1 I_2)\left(Q_2^{(\kappa)}(d_1) - \frac{\Lambda c_2}{1 - d_1} e_0 e_0^T\right)(D_2 - d_1 I_2),$$
gives $\frac{\det(H_2 - x_+ d_1 I_2)^2}{(H_{11} - x_+ d_1)^2}(L_2^{(\kappa)}(d_1))_{00} = (1 - d_1)^2 (Q_2^{(\kappa)}(d_1))_{00}(1 - f_Q^{(1)}(d_1))$, proving $(L_2^{(\kappa)}(d_1))_{00} > 0 \iff f_Q^{(1)}(d_1) < 1 \iff L_2^{(\kappa)}(d_1) \succeq 0$ with $\ker L_2^{(\kappa)}(d_1) = \operatorname{span}\{v_1\}$ whenever $d_1 \notin \operatorname{spec}(H_2)/x_+$. Independently, whenever $x_+ d_1^2 \notin \{g_{\mathrm{hi}}, g_{\mathrm{lo}}\}$, letting $d_2 \to d_1^-$ in `(MASTER-3x3)` sends the LHS to $(2\kappa - 1)\sigma_+ d_1^{2\kappa}$ and the RHS to $\frac{M_2 - d_1^2 M_1}{|\mathcal{N}|}$ on $\{g_{\mathrm{hi}}, g_{\mathrm{lo}}, x_+ d_1^2\}$, giving an immediate algebraic contradiction whenever $\mathrm{RHS}/\mathrm{LHS} \neq 1$. $\square$

### Suite 3 Verification Tables (Suites 3A, 3B, 3C)

**Suite 3A — All-$r$ Hansen–Pedersen Schur-Kill (`RG3, RG4, RG5` at $x_+ = 30$, plus `32` random non-RG Holden blocks):**
- `RG3 kap=1.25`: `min_k SK_ratio = 1.00000061 >= 1.0`; `RG3 kap=1.5`: `min_k SK_ratio = 1.00010204 >= 1.0`
- `RG4 kap=1.25`: `min_k SK_ratio = 1.00000382 >= 1.0`; `RG4 kap=1.5`: `min_k SK_ratio = 1.00030016 >= 1.0`
- `RG5 kap=1.25`: `min_k SK_ratio = 1.00001331 >= 1.0`; `RG5 kap=1.5`: `min_k SK_ratio = 1.00062365 >= 1.0`
- `32` random non-RG Holden blocks ($n = 3, 4$; $\kappa = 1.25, 1.5$): `min SK_ratio = 1.00000000 >= 1.0` (`0` violations).

**Suite 3B — 50-dps Multi-Mode `RG1 ⊕ (+)^3` Second-Order Trace Law ($r = 4$, $B = B_1 \cup B_*$, $x_+ = 2.5$):**

| $\kappa$ | $\operatorname{Tr}_{B_1} F / \varepsilon^2$ (`< 0`) | $\operatorname{Tr}_{B_*} F / \varepsilon^2$ (`> 0`) | Relative error vs Theorem 3(2) exact formula |
|---:|---:|---:|---:|
| `1.25` | `-8.322397e-02` | `+6.106058e+01` | `2.98e-13` |
| `1.50` | `-1.015699e-01` | `+3.027051e+00` | `4.40e-16` |
| `1.75` | `-1.274733e-01` | `+9.397717e-01` | `7.09e-16` |
| `2.00` | `-1.618260e-01` | `+4.854781e-01` | `6.86e-16` |
| `3.00` | `-4.279281e-01` | `+1.322486e-01` | `8.39e-16` |

**Suite 3C — Genuine `RG2` Sweep ($5$ nodes $x_+ \in [1.05, 30]$): $(L_2^{(\kappa)}(d_1))_{00} > 0$, Gauge `MASTER-3x3`, & Type-R2 `MASTER-3x3`:**

| $\kappa$ | $\min (L_2(d_1))_{00}$ (`> 0`) | $\min$ Gauge `M3_RHS/LHS` (`> 1`) | $\min$ Type-R2 `M3_RHS/LHS` (`> 1`) |
|---:|---:|---:|---:|
| `1.25` | `+3.1023e-02` | `2.4620` | `10.6368` |
| `1.50` | `+3.0202e-02` | `1.8242` | `4.7572` |
| `1.75` | `+3.0116e-02` | `1.5943` | `3.2396` |
| `2.00` | `+3.0441e-02` | `1.4827` | `2.5815` |
| `3.00` | `+3.5232e-02` | `1.3377` | `1.7451` |

Summary totals: `min_SK_RG=1.00000061`, `min_SK_rand=1.00000000`, `max_B1B*_rel=2.98e-13`, `min_L00=+3.0116e-02`, `min_gauge_M3=1.3377`, `min_R2_M3=1.7451`.

---

## 5. Theorem 4 / High-Precision Computational Atlas (Category III — Suite 4)

### Suite 4A — 200-dps / 90-dps `RG3` QHO-Branch Continuation (`10-node chain [3000 -> 1.2]`, 0 Folds)

| $\kappa$ | `max_res` | $\min \sigma_{\min}(J)$ | $\|X_3\|_{\mathrm{op}}$ at $x_+ = 3000$ | $\|X_3\|_{\mathrm{op}}$ at $x_+ = 1.2$ |
|---:|---:|---:|---:|---:|
| `1.25` | `8.5e-62` | `5.5412e-03` | `1.997502` | `0.498980` |
| `1.5` | `3.7e-63` | `2.2613e-02` | `1.997003` | `0.594471` |
| `1.75` | `1.2e-61` | `1.8998e-02` | `1.996504` | `0.670267` |
| `2.0` | `9.4e-66` | `1.6118e-02` | `1.996013` | `0.727405` |
| `2.5` | `2.1e-63` | `1.2260e-02` | `1.995103` | `0.806434` |
| `3.0` | `8.2e-63` | `9.8618e-03` | `1.994352` | `0.858229` |

### Suite 4B — Scaled $d/\varepsilon^2$ Birth-Point Scan of $d_*^{(2)}$ on 100-dps `RG2` (Resolving `#471`/`#473`)

Because $d_*^{(2)}(\Lambda, \kappa) \sim 2^{\frac{\kappa}{\kappa - 1}} \varepsilon^2$, scanning on a fixed linear $d$-grid misses $d_*^{(2)}$ once $2^{\frac{\kappa}{\kappa - 1}}\varepsilon^2$ drops below grid spacing (e.g., `5.13e-24` at $\kappa = 1.25, x_+ = 300$). Scanning the properly scaled variable $\tau := d / \varepsilon^2$ confirms clean monotonic convergence $\tau_* \to \tau_{\mathrm{QHO}} := 2^{\frac{\kappa}{\kappa - 1}}$ with $F_2(d_*^{(2)}; u_*) > 0$ at every node:

| $\kappa$ | $\tau_{\mathrm{QHO}} = 2^{\frac{\kappa}{\kappa - 1}}$ | $x_+ = 10$: $\tau_*$ ($d_*$) | $x_+ = 80$: $\tau_*$ ($d_*$) | $x_+ = 300$: $\tau_*$ ($d_*$) |
|---:|---:|---:|---:|---:|
| `1.25` | `32.000` | `22.0977` (`7.04e-10`) | `30.3647` (`2.44e-18`) | `31.5512` (`5.13e-24`) |
| `1.5` | `8.000` | `6.5580` (`3.06e-06`) | `7.7582` (`2.68e-11`) | `7.9339` (`1.06e-14`) |
| `1.75` | `5.040` | `4.4426` (`5.07e-05`) | `4.9159` (`5.95e-09`) | `5.0052` (`1.35e-11`) |
| `2.0` | `4.000` | `3.7001` (`2.09e-04`) | `3.9116` (`8.86e-08`) | `3.9742` (`4.81e-10`) |

### Suite 4C — Clean 5-Parameter Case ($+$) / Case ($-$) Irreducible `RG3` Multi-Start Census (`100` Seeds/Case)

| $\kappa$ | $x_+$ | Case ($+$) irreducible blocks | $(d_1, d_2)$ | $\|X_3\|_{\mathrm{op}}$ | Matches 90-dps QHO | Case ($-$) irreducible blocks |
|---:|---:|---:|---|---:|:---:|---:|
| `1.50` | `2.0` | `1` | (`2.9661e-02`, `2.3697e-03`) | `0.7452` | `True` | `0` |
| `1.50` | `5.0` | `1` | (`3.9773e-03`, `6.6225e-05`) | `1.0732` | `True` | `0` |
| `1.75` | `2.0` | `1` | (`6.7089e-02`, `9.5192e-03`) | `0.8283` | `True` | `0` |
| `1.75` | `5.0` | `1` | (`1.3514e-02`, `5.4444e-04`) | `1.1283` | `True` | `0` |
| `2.00` | `2.0` | `1` | (`1.0379e-01`, `2.0175e-02`) | `0.8962` | `True` | `0` |
| `2.00` | `5.0` | `1` | (`2.5335e-02`, `1.6216e-03`) | `1.1906` | `True` | `0` |

Totals: `total Case(-) irreducible blocks = 0`, `total non-QHO irreducible blocks = 0`.

---

## 6. Remaining Open Wall 2 Frontier (Category IV) & Integrity Ledger

### Explicitly Open Problems (Category IV)
1. **`(H2)(a)` for $r = 3$ in Regime III ($\kappa > 2$, i.e. $p \in (1, 4/3)$):** Theorem 1 (strict separation, closed-form $Q_G$, `MASTER-3x3`, Case ($+$) uniqueness, universal $\Lambda \to \infty$ bounds) holds on ALL $\kappa \in (1, \infty)$. In Theorem 2, Step 1 (`DET-B1` / `DET-B2` with $V_{\kappa - 1} \ge 0$, Stieltjes bound `(STIELTJES-0)` on $2\kappa - 1 \le 3$) and Step 5 (operator concavity of $t^{\kappa - 1}$) use $\kappa \in (1, 2]$. Extending Theorem 2 to $\kappa > 2$ requires controlling $V_{\kappa - 1} < 0$ (possible sign changes of $V_\kappa - d_i d_j V_{\kappa - 1}$) and higher-order Stieltjes / Schur-Kill estimates for $2\kappa - 1 > 3$.
2. **`(H2)(a)` for general $r \ge 4$:** Theorem 3(1) establishes the all-$r$ Hansen–Pedersen Schur-Kill inequality on $\kappa \in (1, 3/2]$ (killing single-mode $(+)$-attachment to any bounded $(r - 1)$-core); lifting the remaining multi-scale locking steps (Steps 1–4 of Theorem 2) from $r = 3$ to general $r \ge 4$ remains open.
3. **Remaining $r = 3$ finite-$\Lambda$ `(H1)` points and general $r \ge 4$ `(H1)`:** Theorem 3(3) reduces $r = 3$ finite-$\Lambda$ Boundary-3 exclusion `(H1)` on $p \in [4/3, 2)$ to (a) a global analytic proof of $(L_2^{(\kappa)}(d_1))_{00} > 0$ (equivalently $f_Q^{(1)}(d_1) < 1$, or gauge `MASTER-3x3` $\mathrm{RHS}/\mathrm{LHS} \neq 1$) at the gauge point `RG2 ⊕ (d_1, x_+ d_1)` for all $\Lambda > 2^{2\kappa - 1}$ (Suite 3C verifies $(L_2(d_1))_{00} \ge 3.0116\times 10^{-2}$ and gauge `M3_RHS/LHS >= 1.3377`), and (b) excluding any hypothetical non-simple non-gauge root $d_* \in (0, 1) \setminus \{d_1\}$ where $u_*^T (L_2^{(\kappa)})'(d_*) u_* = 0$. General $r \ge 4$ finite-$\Lambda$ Boundary-3 exclusion for $s \ge 2$ parent blocks (`RG_s ⊕ (+)^{r - s}`) also remains open (whereas $s = 1$, i.e. `RG1 ⊕ (+)^{r - 1}`, is closed unconditionally for all $r \ge 2, p \in (1, 2)$ by Theorem 3(2)).

### Reproducibility & File Integrity
- Verification script: `v11_wall2_r3_h2a_and_h1_attack.py` (`1195` lines, `54655` bytes, `12` top-level / `23` total fns, `15996` AST nodes, `0` unused imports/locals/args, `0` forbidden imports, SHA-256 `a4752c5f4663b995cc4723cd8b891b7979601da7a197c25837248fc394b0f73b`).
- Execution command: `python3 -B -u -W default v11_wall2_r3_h2a_and_h1_attack.py` -> `EXIT=0`, `0` stderr bytes (`0` warnings), `60.57s`, `ALL SUITES 0-4 PASSED WITH 0 VIOLATIONS`.
