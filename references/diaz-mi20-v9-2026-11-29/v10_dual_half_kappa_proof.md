# The Dual Half $p \in (1, 3/2]$ ($\kappa \in [3/2, \infty)$) of Open Problem MI-20: Hadamard Three-Lines Log-Convexity, Universal Kubo–Ando Polar Domain Positivity, Furuta Cubic Barriers, $P_0$-Löwner Dual Core Decomposition, and Regime III Obstructions

**Deliverable Ownership:** Step-2 Dual Half Track (`@general-p-theory`) — Covering the entire Dual Half $p \in (1, 3/2]$ ($\kappa := \frac{p}{2(p-1)} \in [3/2, \infty)$), spanning both Regime II ($p \in [4/3, 3/2]$, $\kappa \in [3/2, 2]$) and Regime III ($p \in (1, 4/3)$, $\kappa \in (2, \infty)$), with all-$p \in (1, 2)$ operator corollaries.  
**Companion Verification Script:** [`v10_dual_half_kappa_proof.py`](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_dual_half_kappa_proof.py) (`1,584` lines, `80,665` bytes, `45` functions, `23,701` AST nodes, `0` AST unused locals, `8` `_iv_*` functions with `0` Python float literals, SHA-256 `ed55e8473f10cedf8ec2d9c656b6e23a816f3dcb9eaae4a4999b3f4c6d3f8dd9`; fresh `python3 -B -u -W default` run: **EXIT CODE `0` in `83.97s`**, `0` stderr bytes / `0` warnings across Suites 0–5).

---

## Executive Summary & Epistemic Status Ledger

For $1 < p < 2$ and every integer $m \ge 2$, the dimension-independent real and complex Schatten-$p$ Lee constants are
$$
C_p^{\mathbb{F}}(m) := \sup_{N \ge 1}\; \sup_{\substack{A_1, \dots, A_m \in M_N(\mathbb{F}) \\ \sum_{j=1}^m |A_j| \ne 0}} \frac{\bigl\|\sum_{j=1}^m A_j\bigr\|_{S_p}}{\bigl\|\sum_{j=1}^m |A_j|\bigr\|_{S_p}} \qquad (\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}),
$$
with Dual exponent $\kappa := \frac{p}{2(p-1)} \in (1, \infty)$ ($p = \frac{2\kappa}{2\kappa - 1}$). In Holden's operator reduction, for $\Lambda > L_0(\kappa) := \min_{x > 0}\frac{(1+x)^{2\kappa - 1}}{x^{\kappa - 1}} = \frac{(2\kappa - 1)^{2\kappa - 1}}{\kappa^\kappa (\kappa - 1)^{\kappa - 1}}$ (attained at $x_0 = \frac{\kappa - 1}{\kappa} \in (0, 1)$, so $L_0(\kappa) < 2^{2\kappa - 1}$ for every $\kappa > 1$; in the physical regime $\Lambda > 2^{2\kappa - 1}$ we have $x_+(\Lambda) > 1$ and $\sigma_+(\Lambda) := x_+^{\kappa - 1}(x_+ - 1) > 0$), a complex Hermitian Holden block $A = (D, H) \in \mathcal{H}_p(\Lambda)$ consists of $D, H \in \mathbb{H}_n^{++}$ obeying
$$
M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}, \qquad M := D + H, \qquad G := D^{1/2} H D^{1/2}, \qquad X := D^{-1/2} H D^{-1/2}, \qquad Q := D^{-1/2} G^{1/2} D^{-1/2},
$$
with energy operator $E := G^\kappa - D G^{\kappa - 1} D$ and normalized energy $\widehat{E} := D^{-\kappa} E D^{-\kappa}$.

The Dual Half $p \in (1, 3/2]$ ($\kappa \in [3/2, \infty)$) splits naturally into **Regime II** ($p \in [4/3, 3/2]$, $\kappa \in [3/2, 2]$) and **Regime III** ($p \in (1, 4/3)$, $\kappa \in (2, \infty)$). At both anchor points $p = 3/2$ and $p = 4/3$, the 1-variable $X$-reduction (Dual kernel $\widetilde{K}_{\mathrm{dual}, q}^{(3/2)}(X)$ at $p = 3/2$ [$\alpha = 1, \beta = \frac{1}{2}$]; Primal kernel $K_{\mathrm{op}, y}^{(4/3)}(X)$ at $p = 4/3$ [$\alpha = 1, \beta = 1$], whose all-$n$ matrix justifications are proved self-containedly in Theorem 5(2) via $\mathcal{Q}_{1/2} \equiv 0$ and $\mathcal{Q}_1 \ge 0$) yields unconditional balayage upper bounds alongside the elementary endpoints $C_1^{\mathbb{C}}(m) = 1$ and $C_2^{\mathbb{C}}(m) = \sqrt{(1 + \sqrt{m})/2}$. This report establishes **five complete unconditional all-$n$ theorems** across the Dual Half and all $1 < p < 2$, provides **100% self-contained zero-float `mpmath.iv` upper-bound certifications** across the entire Dual Half (using zero external assumptions), proves a sharp **3-line no-go theorem** ruling out $L$-block multiplicative tensor splittings in Regime III, and documents the exact **epistemic boundaries** of outward $\kappa$-continuation (`L4`) and Rosetta Stone pushforward measures.

### Strict 4-Category Epistemic Status Ledger

| Category | Exact Claims Covered in This Report | Proof / Verification Basis |
| :--- | :--- | :--- |
| **1. Proved Unconditionally (All $n \ge 1$, All $m \ge 2$)** | • **Theorem 1:** 6-line Hadamard Three-Lines exact log-convexity of $C_p^{\mathbb{C}}(m)$ in $1/p$ on $[1, 2]$ + 4-line proof of $C_2^{\mathbb{C}}(m) = \sqrt{\frac{1+\sqrt{m}}{2}}$ + exact all-$p \in (1, 2)$ interpolation bounds anchored at $\{1, 4/3, 3/2, 2\}$.<br>• **Theorem 2:** 4-line self-contained spectral enclosure $H \preceq x_+ D$ (all $\kappa > 1$) + 3-line Kubo–Ando universal polar domain positivity $\widetilde{G} \preceq \frac{x_+}{(1+x_+)^2} M^2$ and $\widetilde{Q} \preceq \frac{\sqrt{x_+}}{1+x_+} M$ (uniform strict spectral gap $\frac{1}{1+x_+}$ on $[0, x_+]$ and $[0, \sqrt{x_+}]$) + 1-line $\kappa$-free polar complete square $\widetilde{K}_{\mathrm{dual}, s}^{(\kappa)}(\delta) \succeq (\sigma_+ + \delta) I_n - \widehat{E}$.<br>• **Theorem 3:** 3-line Furuta cubic barrier $M^3 \preceq (1 + x_+)^3 D^3$ on all $\kappa \in [2, \infty)$ + unconditional Non-Löwner–Heinz bound $C_p^{\mathbb{C}}(m) \le C_{\mathrm{NLH}}(p, m)$ extended across all $p \in [5/4, 3/2]$.<br>• **Theorem 4:** Exact $P_0$-eigenbasis Löwner representation of $[E_\kappa, D] = 0$ (exact $n = 2$ determinant law) and $M$-free Dual core $D^{1/2} J_D(s) D^{1/2} = [\frac{1}{p_i p_j} L_{1/\kappa}(p_i^{2\kappa}, p_j^{2\kappa})] \circ D + \operatorname{diag}(\Delta_i(s))$ (holding for every $n \ge 1$, simple or degenerate $P_0$-spectrum via $[A_p, W_p] = 0$; universally PSD Hadamard kernel for all $\kappa > 1$, exact Cauchy kernel at $\kappa = 2$) + 2-line exact free-energy identity `MASTER-1`.<br>• **Theorem 5:** 3-line $L$-block multiplicative tensor No-Go theorem on Regime III ($\kappa > 2$ for $u_0 = 1$; $\kappa > 3/2$ for $u_0 = 1/2$) + 4-line endpoint complete-square proofs $\mathcal{Q}_{1/2} \equiv 0$, $\mathcal{Q}_1 \ge 0$ (all $\kappa > 1$) + Holden-eliminated $\mathcal{Q}_\beta$ identity + 2-line scalar proof of $\mathcal{Q}_\beta(x_-, x_+) > 0$ for all $\beta \in (\frac{1}{2}, 1]$ and all $\Lambda > L_0(\kappa)$ via $T_2/T_3 \ge 1$. | Purely analytic operator/complex-analysis proofs (Sections 1–5), zero unproved assumptions. |
| **2. Exact Symbolic / Zero-Float `mpmath.iv` Certified** | • `8/8` SymPy exact algebraic identities (`S1`–`S8` `== 0`), AST self-audit (`0` unused locals, `8` `_iv_*` functions with `0` Python float literals).<br>• 100% self-contained zero-float `mpmath.iv` 2D all-$\delta \ge 0$ anchor balayage certifications of $C_{3/2}^{\mathbb{C}}(m)$ and $C_{4/3}^{\mathbb{C}}(m)$ across $m \in \{2, 3, 4, 10, 50\}$ (`51`–`8645` boxes).<br>• 100% zero-float `mpmath.iv` certified Hadamard Three-Lines upper bounds vs `C_1x1` and `C_NLH` across `27` `(p, m)` points covering `p in {10/9, 6/5, 5/4, 4/3, 7/5, sqrt(2), 3/2, 5/3, 7/4}` $\times$ `m in {2, 10, 50}`. | Suites 0 & 1C–1D (`v10_dual_half_kappa_proof.py`). |
| **3. Numerical Corroboration / Open Frontier** | • Exact operator positivity of $c_\kappa(\delta) \widetilde{I}_{\mathrm{dual}}^{(\kappa)}(A; \delta) \succeq I_n$ on general $n \ge 3$ blocks for $p \in (1, 3/2) \setminus \{4/3\}$ (and Regime II matrix $\mathcal{Q}_{\kappa - 1} \ge 0$).<br>• Dual-half Rosetta Stone $\widetilde{I}_{\mathrm{dual}}^{(\kappa)} \succeq I_{\mathrm{pri}}^{(\kappa)}$ (`0` violations at $\kappa = 2$ `RG4` [`0, 0.166885, 0.185455, 0.210138`]) and Regime III continuous $\beta$-interpolation decrease $I_{1/2} \succeq I_{3/4} \succeq I_1$ ($\kappa = 2.5, 3.0, 4.0$).<br>• Scalar minimum-eigenvalue monotonicity $\frac{d}{d\kappa}\lambda_{\min}(c_\kappa \widetilde{I}_{\mathrm{dual}}^{(\kappa)}(0)) \ge 0$ along both fixed-$D$ (`L1`) and `L4` on $\delta_{\mathrm{req}} = 0$ (driven by `10x` dominant positive `dH_holden` after 3-digit `meas + op_exp` cancellation). | Suites 4C & 5A–5C (remains **OPEN** for exact all-$n$ proof off $\{4/3, 3/2\}$). |
| **4. Disproved / Falsified (Explicit Counterexamples)** | • **All $L$-block multiplicative tensor kernels with $D_A$-free $(U_0, V_0, W_0)$ in Regime III ($\kappa > 2$):** disproved unconditionally by Theorem 5(1).<br>• **Compressed 1-variable inequalities beyond $\beta = 1$:** $F_4(Q_A; \delta) \preceq ((\sigma_+ + \delta)I - \widehat{E}_A)^{-1}$ fails on $\kappa \ge 1.75$ (`-7.749e-06` to `-4.664e-03`); $G_4(X_A; \delta) \preceq ((\sigma_+ + \delta)I - \widehat{E}_A)^{-1}$ fails at $\kappa = 4.00$ (`-1.102e-03`).<br>• **Scalar $\mathcal{Q}_\beta, S_\beta \ge 0$ below physical threshold $\Lambda < 2^{2\kappa - 1}$:** fails at $\kappa = 1.01, 1.05$ (`Q = -2.463e-02`, `S = -2.023e-02`).<br>• **Operator bound $Y = D^{1/2-\kappa} G^{\kappa - 1/2} D^{1/2-\kappa} \preceq x_+^{\kappa - 1/2} I_n$:** fails on Holden block at $\kappa = 2.5, \Lambda = 844.93$ (`-30.8486`).<br>• **Non-Holden $M^3 \preceq (1+x_+)^3 D^3$:** fails on `35/300` random $X \preceq x_+ I_3$ (`-284.2403`).<br>• **Non-Holden $[E_2, D] = 0$ Dual & Rosetta positivity:** fails on `9` feasible $2\times 2$ pairs (`0.835415 < 1`, Rosetta `-0.164585 < 0`).<br>• **`L4` full-operator $\mathcal{D}_{\mathrm{L4}} \succeq 0$ and forward-invariance on $\delta_{\mathrm{req}} = 0$:** disproved at `RG4` ($m = 2$: `-1.206e-06..-2.266e-05` with positive right exit slope `+2.393e+00..+2.525e-01`; $m = 50$: `-2.226e+00..-6.399e-01`, independently corroborated by `@loopy-hunter` `#382`).<br>• **Pushforward measure $\sqrt{\nu_*}$ in $\kappa = 2$ Dual kernel:** fails (`0.999737 < 1` on `RG4`, `0.999525 < 1` on $2\times 2$ arch). | Suites 2, 3, 4A–4C, 5A, 5C. |

---

## 1. Theorem 1 (Suite 1): Hadamard Three-Lines Exact Log-Convexity of $C_p^{\mathbb{C}}(m)$ in $1/p$ & Elementary $p = 2$ Closure

### 1.1 Statement

> **Theorem 1 (Exact Log-Convexity of $C_p^{\mathbb{C}}(m)$ & Universal All-$p \in (1, 2)$ Certified Bounds).**
> Let $m \ge 2$ be any integer.
> 1. **(Exact $p = 2$ Constant, 4-Line Proof):** For every $N \ge 1$ and every $A_1, \dots, A_m \in M_N(\mathbb{C})$ with $\sum_{j=1}^m |A_j| \ne 0$,
>    $$
>    C_2^{\mathbb{R}}(m) \;=\; C_2^{\mathbb{C}}(m) \;=\; \sqrt{\frac{1 + \sqrt{m}}{2}}.
>    $$
> 2. **(Hadamard Three-Lines Log-Convexity in $1/p$, 6-Line Proof):** For all $1 \le p_0 < p < p_1 \le 2$ with $\frac{1}{p} = \frac{1 - \theta}{p_0} + \frac{\theta}{p_1}$ ($\theta \in (0, 1)$),
>    $$
>    C_p^{\mathbb{C}}(m) \;\le\; \bigl(C_{p_0}^{\mathbb{C}}(m)\bigr)^{1 - \theta}\, \bigl(C_{p_1}^{\mathbb{C}}(m)\bigr)^{\theta}.
>    $$
> 3. **(Unconditional All-$n$, All-$m$ Bounds Across $(1, 2)$ Anchored at $\{1, \frac{4}{3}, \frac{3}{2}, 2\}$):** Since $C_1^{\mathbb{C}}(m) = 1$, $C_2^{\mathbb{C}}(m) = \sqrt{(1+\sqrt{m})/2}$, and the anchors $C_{4/3}^{\mathbb{C}}(m), C_{3/2}^{\mathbb{C}}(m)$ obey the self-contained zero-float `mpmath.iv` all-$\delta \ge 0$ 1-variable $X$-balayage upper certificates $C_{4/3}^{\mathbb{C}}(m) \le C_{4/3}^{\mathrm{cert}}(m)$, $C_{3/2}^{\mathbb{C}}(m) \le C_{3/2}^{\mathrm{cert}}(m)$ (Suite 1C), every $m \ge 2$ satisfies unconditionally:
>    $$
>    C_p^{\mathbb{C}}(m) \;\le\; \begin{cases}
>    \bigl(C_{4/3}^{\mathbb{C}}(m)\bigr)^{4(1 - 1/p)} \;=\; \bigl(C_{4/3}^{\mathbb{C}}(m)\bigr)^{2/\kappa}, & p \in \bigl(1, \tfrac{4}{3}\bigr] \text{ (all Regime III)}, \\[4pt]
>    \bigl(C_{4/3}^{\mathbb{C}}(m)\bigr)^{12/p - 8}\,\bigl(C_{3/2}^{\mathbb{C}}(m)\bigr)^{9 - 12/p}, & p \in \bigl[\tfrac{4}{3}, \tfrac{3}{2}\bigr] \text{ (all Regime II)}, \\[4pt]
>    \bigl(C_{3/2}^{\mathbb{C}}(m)\bigr)^{6/p - 3}\,\Bigl(\dfrac{1 + \sqrt{m}}{2}\Bigr)^{2 - 3/p}, & p \in \bigl[\tfrac{3}{2}, 2\bigr] \text{ (all Regime I)}.
>    \end{cases}
>    $$

### 1.2 Complete Analytic Proof

**Proof of (1).** Write polar decompositions $A_j = U_j B_j$ with $U_j \in U(N)$ and $B_j := |A_j| \succeq 0$. Set $D := \sum_{j=1}^m \|B_j\|_2^2 > 0$ (since $\sum B_j \ne 0$) and $O := \sum_{i \ne j} \operatorname{Tr}(B_i B_j) \ge 0$, so $\|\sum_{j=1}^m |A_j|\|_2^2 = D + O$. For each pair $i \ne j$, set $W_{ij} := U_i^* U_j \in U(N)$; factoring $A_i^* A_j = B_i W_{ij} B_j$ and applying Hilbert–Schmidt Cauchy–Schwarz twice (first to $(B_i^{1/2} W_{ij} B_j^{1/2})(B_j^{1/2} B_i^{1/2})$, then to $\operatorname{Tr}((W_{ij}^* B_i W_{ij}) B_j)$ with unitary invariance of $\|\cdot\|_2$) yields
$$
\bigl|\operatorname{Tr}(A_i^* A_j)\bigr| \;\le\; \bigl\|B_i^{1/2} W_{ij} B_j^{1/2}\bigr\|_2 \cdot \bigl\|B_j^{1/2} B_i^{1/2}\bigr\|_2 \;=\; \sqrt{\operatorname{Tr}\bigl((W_{ij}^* B_i W_{ij}) B_j\bigr)}\,\sqrt{\operatorname{Tr}(B_i B_j)} \;\le\; \sqrt{\|B_i\|_2 \|B_j\|_2}\,\sqrt{\operatorname{Tr}(B_i B_j)}.
$$
Summing over $i \ne j$ and applying Cauchy–Schwarz across the $m(m-1)$ pairs, together with $\sum_{i \ne j}\|B_i\|_2\|B_j\|_2 = (\sum_i \|B_i\|_2)^2 - D \le (m - 1) D$, gives $\sum_{i \ne j} |\operatorname{Tr}(A_i^* A_j)| \le \sqrt{(m - 1) D O}$. Setting $t := \sqrt{O / D} \ge 0$ and applying the SymPy-certified identity (`S1` `== 0`)
$$
(1 + \sqrt{m})(1 + t^2) - 2\bigl(1 + \sqrt{m - 1}\, t\bigr) \;=\; \Bigl(\sqrt{\sqrt{m} + 1}\, t - \sqrt{\sqrt{m} - 1}\Bigr)^2 \;\ge\; 0,
$$
we obtain $\|\sum_{j=1}^m A_j\|_2^2 / \|\sum_{j=1}^m |A_j|\|_2^2 \le \frac{1 + \sqrt{m - 1}\, t}{1 + t^2} \le \frac{1 + \sqrt{m}}{2}$. Equality is attained in $M_m(\mathbb{R})$ by choosing real unit vectors $v_1, \dots, v_m \in \mathbb{R}^m$ with Gram matrix $(1 - c) I_m + c \mathbf{1}\mathbf{1}^T \succ 0$ at $c := \frac{1}{\sqrt{m} + 1}$ and setting $A_j := e_1 v_j^T$ ($|A_j| = v_j v_j^T$, yielding ratio $\sqrt{\frac{1 + (m-1)c}{1 + (m-1)c^2}} = \sqrt{\frac{1+\sqrt{m}}{2}}$). $\square$

**Proof of (2).** Fix $N \ge 1$ and $A_1, \dots, A_m \in M_N(\mathbb{C})$ with polar decompositions $A_j = U_j |A_j|$ (choosing unitary $U_j \in U(N)$, which always exists in finite dimensions) and $Y := \sum_{j=1}^m |A_j| \ne 0$. Replacing $A_j$ by $A_j^{(\varepsilon)} := U_j(|A_j| + \varepsilon I_N)$ ($\varepsilon > 0$) gives $|A_j^{(\varepsilon)}| = |A_j| + \varepsilon I_N \succ 0$ and $Y_\varepsilon = Y + m \varepsilon I_N \succ 0$; by continuity of $\|\cdot\|_{S_p}$ on $M_N(\mathbb{C})$ as $\varepsilon \downarrow 0$ and homogeneity, we may assume $Y \succ 0$ and $\|Y\|_{S_p} = 1$ (the case $\sum_{j=1}^m A_j = 0$ is trivial, so assume $\sum_{j=1}^m A_j \ne 0$). Set $P_j := Y^{-1/2} |A_j| Y^{-1/2} \succeq 0$, so $\sum_{j=1}^m P_j = I_N$ and $A_j = U_j Y^{1/2} P_j Y^{1/2}$.

By Schatten $S_p$/$S_{p'}$ duality ($\frac{1}{p} + \frac{1}{p'} = 1$), choose $V = W |V| \in M_N(\mathbb{C})$ with $W \in U(N)$, $|V| \succeq 0$, $\|V\|_{S_{p'}} = 1$, and $\operatorname{Tr}(V^* \sum_{j=1}^m A_j) = \|\sum_{j=1}^m A_j\|_{S_p}$. Writing the spectral decomposition of $|V|$ over its strictly positive eigenvalues $|V| = \sum_{\lambda_k > 0} \lambda_k \Pi_k$, define $|V|^\zeta := \sum_{\lambda_k > 0} \lambda_k^\zeta \Pi_k$ for all $\zeta \in \mathbb{C}$. Set $\alpha(z) := \frac{1 - z}{p_0} + \frac{z}{p_1}$, $\beta(z) := 1 - \alpha(z) = \frac{1 - z}{p_0'} + \frac{z}{p_1'}$ (with $1/p_0' := 0$ when $p_0 = 1$), and $\gamma := \frac{1}{p_1} - \frac{1}{p_0} \in \mathbb{R}$. On the closed strip $S := \{z \in \mathbb{C} : 0 \le \operatorname{Re}(z) \le 1\}$, define
$$
F(z) \;:=\; \operatorname{Tr}\!\Bigl(|V|^{p' \beta(z)}\, W^* \sum_{j=1}^m U_j\, Y^{\frac{p}{2}\alpha(z)}\, P_j\, Y^{\frac{p}{2}\alpha(z)}\Bigr).
$$
Since $Y \succ 0$ and the bases $\lambda_k > 0$ are finite and strictly positive, $F$ is entire and uniformly bounded on $S$. At $z = \theta$, $\frac{p}{2}\alpha(\theta) = \frac{1}{2}$ and $p'\beta(\theta) = 1$, so $F(\theta) = \operatorname{Tr}(V^* \sum_{j=1}^m A_j) = \|\sum_{j=1}^m A_j\|_{S_p}$.

On the left boundary $z = i t$ ($t \in \mathbb{R}$), set the exact unitary $\Omega_t := Y^{i \frac{p \gamma t}{2}} \in U(N)$ and positive matrices $\widetilde{B}_j := Y^{\frac{p}{2 p_0}} P_j Y^{\frac{p}{2 p_0}} \succeq 0$. Because $\Omega_t$ commutes with $Y$, we have $Y^{\frac{p}{2}\alpha(it)} P_j Y^{\frac{p}{2}\alpha(it)} = \Omega_t \widetilde{B}_j \Omega_t$. Defining $\widetilde{A}_{j, t} := (U_j \Omega_t) \widetilde{B}_j$ and $\widetilde{V}_t^* := \Omega_t |V|^{p' \beta(it)} W^*$, cyclicity of the trace moves the rightmost $\Omega_t$ to the left:
$$
F(it) \;=\; \operatorname{Tr}\!\Bigl(\widetilde{V}_t^* \sum_{j=1}^m \widetilde{A}_{j, t}\Bigr).
$$
Because $\Omega_t, W \in U(N)$ and $|V|^{-i p' \gamma t} = \sum_{\lambda_k > 0} \lambda_k^{-i p' \gamma t} \Pi_k$ is a partial isometry commuting with $|V|$, we have $\|\widetilde{V}_t\|_{S_{p_0'}} = \||V|^{p'/p_0'}\|_{S_{p_0'}} = \|V\|_{S_{p'}}^{p'/p_0'} = 1$ for $p_0 > 1$, and $\|\widetilde{V}_t\|_{S_\infty} \le 1$ when $p_0 = 1$. Meanwhile, since $U_j \Omega_t \in U(N)$ and $\widetilde{B}_j \succeq 0$, we have $|\widetilde{A}_{j, t}| = \widetilde{B}_j$, so
$$
\sum_{j=1}^m |\widetilde{A}_{j, t}| \;=\; Y^{\frac{p}{2 p_0}} \Bigl(\sum_{j=1}^m P_j\Bigr) Y^{\frac{p}{2 p_0}} \;=\; Y^{\frac{p}{p_0}}, \qquad \Bigl\|\sum_{j=1}^m |\widetilde{A}_{j, t}|\Bigr\|_{S_{p_0}} \;=\; \|Y\|_{S_p}^{p / p_0} \;=\; 1.
$$
By Schatten Hölder's inequality and the definition of $C_{p_0}^{\mathbb{C}}(m)$, $|F(it)| \le \|\widetilde{V}_t\|_{S_{p_0'}} \|\sum_{j=1}^m \widetilde{A}_{j, t}\|_{S_{p_0}} \le C_{p_0}^{\mathbb{C}}(m)$ for all $t \in \mathbb{R}$. Identically $|F(1 + it)| \le C_{p_1}^{\mathbb{C}}(m)$ for all $t \in \mathbb{R}$. The Hadamard Three-Lines Theorem yields $\|\sum_{j=1}^m A_j\|_{S_p} = F(\theta) \le C_{p_0}^{\mathbb{C}}(m)^{1 - \theta} C_{p_1}^{\mathbb{C}}(m)^\theta$. $\square$

**Proof of (3).** At $p = 1$, $\|\sum A_j\|_1 \le \sum \|A_j\|_1 = \operatorname{Tr}(\sum |A_j|) = \|\sum |A_j|\|_1$ gives $C_1^{\mathbb{C}}(m) = 1$. The interpolation weights on $(1, 4/3]$, $[4/3, 3/2]$, and $[3/2, 2]$ are certified `== 0` in SymPy (`S2`), and $C_2(m)^{4 - 6/p} = (\frac{1+\sqrt{m}}{2})^{2 - 3/p}$. $\square$

### 1.3 Suite 1 Verification & Zero-Float `mpmath.iv` All-$\delta$ Anchor Certification

**Suite 1A–1B (Direct Complex Matrix & Attainment Verification):**
- On random complex $4\times 4$ tuples ($m \in \{2, 3, 5\}$), $F(\theta)$ matches $\|\sum A_j\|_p$ to `7.78e-16`, `7.79e-16`, `7.24e-16`; boundary $\|\sum |\widetilde{A}_{j, t}|\|_{p_{\mathrm{end}}} - 1$ holds to `1.11e-15`, `2.22e-16`, `1.22e-15` with strict dominance `bnd_viol` `-8.14e-04`, `-1.20e-03`, `-2.55e-03`; and the $p_0 = 1$ rank-2 singular $|V|$ partial-isometry test matches to `5.56e-16`, `3.51e-17`, `3.14e-17` with $\max |F(it)| \in \{0.250064, 0.090953, 0.090630\} \le 1$.
- Rank-1 real attainment of $C_2^{\mathbb{C}}(m) = \sqrt{(1+\sqrt{m})/2}$ hits `err = 0.00e+00` across $m \in \{2, 3, 4, 10, 50\}$ (`1.098684113468`, `1.168770894480`, `1.224744871392`, `1.442615274453`, `2.008863834592`).

**Suite 1C (100% Zero-Float Pure `mpmath.iv` 2D All-$\delta \ge 0$ Anchor Certification):**  
Using the unconditionally proved 1-variable $X$-reductions — the Dual kernel $\widetilde{K}_{\mathrm{dual}, q}^{(3/2)}(X)$ at $p = 3/2$ ($\alpha = 1, \beta = \frac{1}{2}$, justified for all $n$ by $\mathcal{Q}_{1/2} \equiv 0$ in Theorem 5(2)) and the Primal kernel $K_{\mathrm{op}, y}^{(4/3)}(X)$ at $p = 4/3$ ($\alpha = 1, \beta = 1$, justified for all $n$ by $\mathcal{Q}_1 \ge 0$ in Theorem 5(2)) — together with the compactified variable $u := \frac{1}{1 + \delta} \in [0, 1]$, convexity $K_q''(x) \ge 0$ (affine at $q = 0$, strictly convex for $q > 0$, with all rational candidate atoms $q_j \ge 0$, giving the zero-$x$-wrapping endpoint upper bound $K_{\mathrm{hi}} = \max(K(x_0), K(x_1))$ after a 1D positivity pass certifying $K(x) > 0$ on $[0, x_+]$), and exact endpoint monotonicity of the fractional linear map $u \mapsto \frac{1 - u + u \sigma_{+,\mathrm{lo}}}{1 - u + u K_{\mathrm{hi}}}$ on $[0, 1]$, `_iv_certify_anchor_balayage` (AST-audited: `0` float literals) proves $C_{3/2}^{\mathbb{C}}(m) \le C_{3/2}^{\mathrm{cert}}(m)$ and $C_{4/3}^{\mathbb{C}}(m) \le C_{4/3}^{\mathrm{cert}}(m)$ simultaneously for **all $\delta \ge 0$**:

| $m$ | $p = 3/2$: $C_{\mathrm{cert}}$ (`iv.b`) | Boxes | `min_gap` (`> 0`) | $p = 4/3$: $C_{\mathrm{cert}}$ (`iv.b`) | Boxes | `min_gap` (`> 0`) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2` | `1.03712772244` | `51` | `0.0001149` | `1.01888040822` | `83` | `0.0001105` |
| `3` | `1.06382282298` | `93` | `6.006e-6` | `1.03237941885` | `165` | `2.589e-5` |
| `4` | `1.08544185533` | `141` | `6.753e-6` | `1.04333366186` | `237` | `9.282e-6` |
| `10` | `1.17075419511` | `307` | `2.44e-6` | `1.0867129885` | `611` | `4.662e-7` |
| `50` | `1.39051505161` | `2221` | `1.331e-7` | `1.19896993822` | `8645` | `2.611e-8` |

**Suite 1D (Zero-Float Pure `mpmath.iv` Certified Hadamard Three-Lines Upper Bounds Across $(1, 2)$ vs $C_{1\times 1}$ & Theorem 3 $C_{\mathrm{NLH}}$):**

| $p$ | $m$ | $C_{1\times 1}$ (`iv.a`) | $C_{\mathrm{Had}}$ (`iv.b`) | $C_{\mathrm{Had}}/C_{1\times 1} - 1$ | $C_{\mathrm{NLH}}$ (`iv.b`) | $C_{\mathrm{NLH}}/C_{1\times 1} - 1$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `10/9` | `2` | `1.002440905` | `1.007509812` | `0.005057` | — | — |
| `10/9` | `10` | `1.011452139` | `1.033822413` | `0.02212` | — | — |
| `10/9` | `50` | `1.026302943` | `1.075284332` | `0.04773` | — | — |
| `6/5` | `2` | `1.007324966` | `1.01254766` | `0.005185` | — | — |
| `6/5` | `10` | `1.034415023` | `1.057003857` | `0.02184` | — | — |
| `6/5` | `50` | `1.079229996` | `1.128596925` | `0.04574` | — | — |
| `5/4` | `2` | `1.010987534` | `1.015076022` | `0.004044` | `1.047712324` | `0.03633` |
| `5/4` | `10` | `1.051647357` | `1.068788781` | `0.0163` | `1.272450339` | `0.21` |
| `5/4` | `50` | `1.119011393` | `1.156236394` | `0.03327` | `1.697756101` | `0.5172` |
| `4/3` | `2` | `1.018302375` | `1.018880408` | `0.0005676` | `1.056040363` | `0.03706` |
| `4/3` | `10` | `1.086005407` | `1.086712989` | `0.0006515` | `1.299348919` | `0.1964` |
| `4/3` | `50` | `1.198222354` | `1.198969938` | `0.0006239` | `1.746041251` | `0.4572` |
| `7/5` | `2` | `1.025069071` | `1.026661041` | `0.001553` | `1.062029461` | `0.03606` |
| `7/5` | `10` | `1.117614364` | `1.12196553` | `0.003893` | `1.318909624` | `0.1801` |
| `7/5` | `50` | `1.270723742` | `1.277598293` | `0.00541` | `1.781369157` | `0.4019` |
| `sqrt(2)` | `2` | `1.026601755` | `1.028232185` | `0.001588` | `1.063237425` | `0.03569` |
| `sqrt(2)` | `10` | `1.124739308` | `1.12918851` | `0.003956` | `1.322876928` | `0.1762` |
| `sqrt(2)` | `50` | `1.286996919` | `1.294015248` | `0.005453` | `1.788556244` | `0.3897` |
| `3/2` | `2` | `1.036414357` | `1.037127722` | `0.0006883` | `1.070067795` | `0.03247` |
| `3/2` | `10` | `1.16995225` | `1.170754195` | `0.0006855` | `1.345449397` | `0.15` |
| `3/2` | `50` | `1.389582924` | `1.390515052` | `0.0006708` | `1.829587425` | `0.3166` |
| `5/3` | `2` | `1.057347736` | `1.061325219` | `0.003762` | — | — |
| `5/3` | `10` | `1.263461985` | `1.272739855` | `0.007343` | — | — |
| `5/3` | `50` | `1.598983754` | `1.610963189` | `0.007492` | — | — |
| `7/4` | `2` | `1.068134857` | `1.071867637` | `0.003495` | — | — |
| `7/4` | `10` | `1.310204712` | `1.319123965` | `0.006808` | — | — |
| `7/4` | `50` | `1.703889784` | `1.715835241` | `0.007011` | — | — |

On Regime II ($p = 7/5, m = 2$), Theorem 1 certifies $C_{7/5}^{\mathbb{C}}(2) \le 1.026661041$ (relative gap `0.001553`, **23x tighter** than $C_{\mathrm{NLH}}$'s `0.03606`); on Regime III ($p = 6/5, 10/9, m = 2$), it certifies $C_{6/5}^{\mathbb{C}}(2) \le 1.01254766$ (`0.005185` gap) and $C_{10/9}^{\mathbb{C}}(2) \le 1.007509812$ (`0.005057` gap), converging smoothly to $1$ as $p \to 1^+$.

---

## 2. Theorems 2 & 3 (Suite 2): Universal Kubo–Ando Polar Domain Positivity & Furuta Cubic Barrier

### 2.1 Statements

> **Theorem 2 (3-Line Kubo–Ando Universal Polar Domain Positivity & 1-Line $\kappa$-Free Polar Complete Square — All $1 < p < 2$, All $n \ge 1$).**
> Let $\kappa \in (1, \infty)$, $\Lambda > L_0(\kappa)$, and let $(D, H) \in \mathcal{H}_p(\Lambda)$ be any complex Hermitian Holden block ($n \ge 1$). Define the unitary polar matrix
> $$
> U \;:=\; \Lambda^{1/2} G^{(\kappa - 1)/2} D^{1/2} M^{1/2 - \kappa} \in U(n), \qquad \widetilde{G} := U^* G U, \qquad \widetilde{Q} := U^* G^{1/2} U = \widetilde{G}^{1/2},
> $$
> and set $A := D^{-\kappa} M^{\kappa - 1/2}$ and $B := D A = D^{1 - \kappa} M^{\kappa - 1/2}$. Then:
> 1. **(Spectral Enclosure):** $H \preceq x_+(\Lambda) D$ and $G \preceq x_+(\Lambda) D^2$.
> 2. **(Universal Polar Domain Positivity & Uniform Spectral Gaps):**
>    $$
>    M^{3 - 2\kappa} \;\succeq\; \frac{(1 + x_+)^2}{\Lambda x_+}\, D^{-1/2} G^{2 - \kappa} D^{-1/2} \;\Longleftrightarrow\; \widetilde{G} \;\preceq\; \frac{x_+}{(1 + x_+)^2}\, M^2,
>    $$
>    $$
>    M^{2 - 2\kappa} \;\succeq\; \frac{1 + x_+}{\Lambda \sqrt{x_+}}\, D^{-1/2} G^{\frac{3}{2} - \kappa} D^{-1/2} \;\Longleftrightarrow\; \widetilde{Q} \;\preceq\; \frac{\sqrt{x_+}}{1 + x_+}\, M.
>    $$
>    Consequently, for every $x \in [0, x_+(\Lambda)]$ and every $s \in [0, \sqrt{x_+(\Lambda)}]$ (including both right endpoints!),
>    $$
>    M^2 - (1 + x)\widetilde{G} \;\succeq\; \frac{1}{1 + x_+}\, M^2 \succ 0, \qquad M - s\widetilde{Q} \;\succeq\; \frac{1}{1 + x_+}\, M \succ 0.
>    $$
> 3. **(1-Line $\kappa$-Free Polar Complete Square):** $[E, D] = 0$, $\Lambda E = M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D$, $\Lambda \widehat{E} = A M A^* - B A^* - A B^*$, and for the Dual operator kernel
>    $$
>    \widetilde{K}_{\mathrm{dual}, s}^{(\kappa)}(D, H; \delta) \;:=\; (\sigma_+ + \delta) I_n - s\, D^{\frac{1}{2} - \kappa} G^{\kappa - \frac{1}{2}} D^{\frac{1}{2} - \kappa} + \Bigl(\Lambda D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1} - s\, D^{\kappa - \frac{3}{2}} G^{\frac{3}{2} - \kappa} D^{\kappa - \frac{3}{2}}\Bigr)^{-1},
>    $$
>    every $s \in [0, \sqrt{x_+(\Lambda)}]$ and every $\delta \in \mathbb{R}$ obey
>    $$
>    \Lambda \widetilde{K}_{\mathrm{dual}, s}^{(\kappa)}(D, H; \delta) - \Lambda\bigl((\sigma_+ + \delta) I_n - \widehat{E}\bigr) \;=\; \Bigl(A(M - s\widetilde{Q})^{1/2} - B(M - s\widetilde{Q})^{-1/2}\Bigr)\Bigl(A(M - s\widetilde{Q})^{1/2} - B(M - s\widetilde{Q})^{-1/2}\Bigr)^* \;\succeq\; 0.
>    $$

> **Theorem 3 (3-Line Furuta Cubic Barrier on All $\kappa \ge 2$ & Extended Non-Löwner–Heinz Bound on $p \in [5/4, 3/2]$).**
> 1. For every $\kappa \in [2, \infty)$, $\Lambda > L_0(\kappa)$, and every complex Hermitian Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$,
>    $$
>    M^3 \;\preceq\; \bigl(1 + x_+(\Lambda)\bigr)^3 D^3.
>    $$
> 2. Consequently, $W_1^{(\kappa)} := D^{1 - \kappa} M^{2\kappa - 2} D^{1 - \kappa} \preceq (1 + x_+(\Lambda))^{2\kappa - 2} I_n$ holds unconditionally for all $\kappa \in [\frac{3}{2}, \frac{5}{2}]$ ($p \in [\frac{5}{4}, \frac{3}{2}]$), yielding the closed-form all-$n$, all-$m \ge 2$ upper bound
>    $$
>    C_p^{\mathbb{C}}(m) \;\le\; C_{\mathrm{NLH}}(p, m) \;:=\; \left(\frac{1 + \sqrt{m}}{2}\right)^{1/p} m^{-\frac{2 - p}{4p}} \qquad \forall\, p \in \Bigl[\frac{5}{4}, \frac{3}{2}\Bigr],\; \forall\, m \ge 2.
>    $$

### 2.2 Complete Analytic Proofs

**Proof of Theorem 2(1) and Theorem 3(1) together.** Let $c := \lambda_{\max}(X) > 0$, so $H \preceq c D$ and $G = D^{1/2} H D^{1/2} \preceq c D^2$.
- If $\kappa \in (1, 2]$, then $\kappa - 1 \in (0, 1]$ is operator monotone (Löwner–Heinz), giving $G^{\kappa - 1} \preceq c^{\kappa - 1} D^{2\kappa - 2}$, hence $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} \preceq \Lambda c^{\kappa - 1} D^{2\kappa - 1}$; applying Löwner–Heinz with exponent $\frac{1}{2\kappa - 1} \in [\frac{1}{3}, 1)$ gives $M \preceq (\Lambda c^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$.
- If $\kappa \ge 2$, apply **Furuta's Inequality (1987)** to $A_{\mathrm{F}} := c D^2 \succeq G =: B_{\mathrm{F}} \succ 0$ with $r_{\mathrm{F}} := \frac{1}{4} > 0$, $p_{\mathrm{F}} := \kappa - 1 \ge 1$, and $q_{\mathrm{F}} := \frac{2\kappa - 1}{3} \ge 1$, which satisfies the exact Furuta condition $(1 + 2 r_{\mathrm{F}}) q_{\mathrm{F}} = \frac{3}{2} \cdot \frac{2\kappa - 1}{3} = \kappa - \frac{1}{2} = p_{\mathrm{F}} + 2 r_{\mathrm{F}}$ (`S4` `== 0`):
  $$
  \Bigl(c^{1/2} D^{1/2} G^{\kappa - 1} D^{1/2}\Bigr)^{\frac{3}{2\kappa - 1}} \;=\; \bigl(A_{\mathrm{F}}^{r_{\mathrm{F}}} B_{\mathrm{F}}^{p_{\mathrm{F}}} A_{\mathrm{F}}^{r_{\mathrm{F}}}\bigr)^{1/q_{\mathrm{F}}} \;\preceq\; A_{\mathrm{F}}^{(p_{\mathrm{F}} + 2 r_{\mathrm{F}})/q_{\mathrm{F}}} \;=\; c^{3/2} D^3.
  $$
  Substituting Holden's equation $D^{1/2} G^{\kappa - 1} D^{1/2} = \Lambda^{-1} M^{2\kappa - 1}$ cancels powers cleanly (`S4` `== 0`):
  $$
  M^3 \;\preceq\; \Lambda^{\frac{3}{2\kappa - 1}} c^{\frac{3(\kappa - 1)}{2\kappa - 1}} D^3 \;=\; \bigl(\Lambda c^{\kappa - 1}\bigr)^{\frac{3}{2\kappa - 1}} D^3.
  $$
  Applying Löwner–Heinz ($t \mapsto t^{1/3}$) again gives $M \preceq (\Lambda c^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$.

In both cases, conjugating by $D^{-1/2}$ gives $I_n + X \preceq (\Lambda c^{\kappa - 1})^{\frac{1}{2\kappa - 1}} I_n$; taking $\lambda_{\max}$ yields $(1 + c)^{2\kappa - 1} \le \Lambda c^{\kappa - 1}$. Because $t \mapsto (1 + t)^{2\kappa - 1}/t^{\kappa - 1}$ is strictly decreasing on $(0, \frac{\kappa - 1}{\kappa}]$ and strictly increasing on $[\frac{\kappa - 1}{\kappa}, \infty)$ with unique minimum $L_0(\kappa)$, $(1 + c)^{2\kappa - 1} \le \Lambda c^{\kappa - 1} \iff x_-(\Lambda) \le c \le x_+(\Lambda)$, forcing $c \le x_+(\Lambda)$. Hence $H \preceq x_+ D$ for all $\kappa > 1$, and substituting $c \le x_+$ into the Furuta bound gives $M^3 \preceq (\Lambda x_+^{\kappa - 1})^{\frac{3}{2\kappa - 1}} D^3 = (1 + x_+)^3 D^3$ for all $\kappa \ge 2$. $\square$

**Proof of Theorem 2(2).** By Theorem 2(1), $H \preceq x_+ D \implies D \succeq \frac{1}{x_+} H$, hence
$$
M \;=\; D + H \;\succeq\; \frac{1 + x_+}{x_+}\, H \;=\; \frac{1 + x_+}{x_+}\, D^{-1/2} G D^{-1/2}.
$$
Meanwhile, Holden's equation inverted is $M^{1 - 2\kappa} = \Lambda^{-1} D^{-1/2} G^{1 - \kappa} D^{-1/2}$. For any $\theta \in (0, 1)$, the Kubo–Ando $\theta$-weighted operator geometric mean $\#_\theta$ is monotone in both arguments and congruence-invariant. Taking $\theta = \frac{1}{\kappa} \in (0, 1)$ (resp. $\theta = \frac{1}{2\kappa} \in (0, \frac{1}{2})$) and using $\Lambda = (1 + x_+)^{2\kappa - 1} / x_+^{\kappa - 1}$ (all exponents and constants SymPy-certified `== 0` in `S3`):
$$
M^{3 - 2\kappa} \;=\; M^{1 - 2\kappa} \#_{\frac{1}{\kappa}} M \;\succeq\; \Lambda^{-(1 - \frac{1}{\kappa})}\Bigl(\frac{1 + x_+}{x_+}\Bigr)^{\frac{1}{\kappa}} D^{-1/2} \bigl(G^{1 - \kappa} \#_{\frac{1}{\kappa}} G\bigr) D^{-1/2} \;=\; \frac{(1 + x_+)^2}{\Lambda x_+}\, D^{-1/2} G^{2 - \kappa} D^{-1/2},
$$
$$
M^{2 - 2\kappa} \;=\; M^{1 - 2\kappa} \#_{\frac{1}{2\kappa}} M \;\succeq\; \Lambda^{-(1 - \frac{1}{2\kappa})}\Bigl(\frac{1 + x_+}{x_+}\Bigr)^{\frac{1}{2\kappa}} D^{-1/2} \bigl(G^{1 - \kappa} \#_{\frac{1}{2\kappa}} G\bigr) D^{-1/2} \;=\; \frac{1 + x_+}{\Lambda \sqrt{x_+}}\, D^{-1/2} G^{\frac{3}{2} - \kappa} D^{-1/2}.
$$
Since $U^* U = M^{1/2 - \kappa}(\Lambda D^{1/2} G^{\kappa - 1} D^{1/2}) M^{1/2 - \kappa} = I_n$, $U \in U(n)$. Conjugating the first inequality by $\Lambda^{1/2} G^{(\kappa - 1)/2} D^{1/2}$ gives $U M^2 U^* \succeq \frac{(1 + x_+)^2}{x_+} G \iff \widetilde{G} \preceq \frac{x_+}{(1 + x_+)^2} M^2$, and conjugating the second gives $U M U^* \succeq \frac{1 + x_+}{\sqrt{x_+}} G^{1/2} \iff \widetilde{Q} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$. For all $x \in [0, x_+]$ and $s \in [0, \sqrt{x_+}]$, $\frac{(1 + x) x_+}{(1 + x_+)^2} \le \frac{x_+}{1 + x_+}$ and $\frac{s \sqrt{x_+}}{1 + x_+} \le \frac{x_+}{1 + x_+}$, giving both uniform strict spectral gaps $\frac{1}{1 + x_+}$. $\square$

**Proof of Theorem 2(3).** From Holden, $D^{-1/2} G^\kappa D^{1/2} = (D^{-1/2} G D^{-1/2})(D^{1/2} G^{\kappa - 1} D^{1/2}) = \Lambda^{-1}(M - D) M^{2\kappa - 1}$ and $D^{-1/2}(D G^{\kappa - 1} D) D^{1/2} = \Lambda^{-1} M^{2\kappa - 1} D$, so $D^{-1/2} E D^{1/2} = \Lambda^{-1}(M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D)$ is Hermitian. Hence $D^{-1/2} E D^{1/2} = D^{1/2} E D^{-1/2}$, i.e., $[E, D] = 0$ and $\Lambda E = M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D$. Conjugating by $D^{-\kappa}$ yields $\Lambda \widehat{E} = A M A^* - B A^* - A B^*$. Using $U M^{\kappa - 1/2} = \Lambda^{1/2} G^{(\kappa - 1)/2} D^{1/2}$ and $U M^{1/2 - \kappa} = \Lambda^{-1/2} G^{(1 - \kappa)/2} D^{-1/2}$, direct substitution verifies
$$
A \widetilde{Q} A^* = \Lambda D^{1/2 - \kappa} G^{\kappa - 1/2} D^{1/2 - \kappa}, \qquad B^{-*}(M - s \widetilde{Q}) B^{-1} = D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1} - \Lambda^{-1} s D^{\kappa - 3/2} G^{3/2 - \kappa} D^{\kappa - 3/2},
$$
so $\Lambda \widetilde{K}_{\mathrm{dual}, s}^{(\kappa)}(\delta) = \Lambda(\sigma_+ + \delta) I_n - s A \widetilde{Q} A^* + B(M - s\widetilde{Q})^{-1} B^*$. Subtracting $\Lambda((\sigma_+ + \delta) I_n - \widehat{E})$ yields $A(M - s\widetilde{Q})A^* - B A^* - A B^* + B(M - s\widetilde{Q})^{-1} B^* = Z_s Z_s^* \succeq 0$, where $Z_s := A(M - s\widetilde{Q})^{1/2} - B(M - s\widetilde{Q})^{-1/2}$. $\square$

**Proof of Theorem 3(2).** For $\kappa \in [\frac{3}{2}, 2]$, $M^{2\kappa - 1} \preceq (1 + x_+)^{2\kappa - 1} D^{2\kappa - 1}$ and Löwner–Heinz with $\frac{2\kappa - 2}{2\kappa - 1} \in [\frac{1}{2}, \frac{2}{3}]$ give $M^{2\kappa - 2} \preceq (1 + x_+)^{2\kappa - 2} D^{2\kappa - 2}$. For $\kappa \in [2, \frac{5}{2}]$, Theorem 3(1) gives $M^3 \preceq (1 + x_+)^3 D^3$ and Löwner–Heinz with $\frac{2\kappa - 2}{3} \in [\frac{2}{3}, 1]$ gives $M^{2\kappa - 2} \preceq (1 + x_+)^{2\kappa - 2} D^{2\kappa - 2}$. Thus $W_1^{(\kappa)} = D^{1 - \kappa} M^{2\kappa - 2} D^{1 - \kappa} \preceq (1 + x_+)^{2\kappa - 2} I_n$ on all $\kappa \in [\frac{3}{2}, \frac{5}{2}]$. Setting $s = 0$ in Theorem 2(3) gives $\Lambda \widehat{E} + W_1^{(\kappa)} = Z_0 Z_0^* \succeq 0$ (where $Z_0 := A M^{1/2} - B M^{-1/2}$), so $-\widehat{E} \preceq \frac{1}{\Lambda} W_1^{(\kappa)} \preceq \frac{(1 + x_+)^{2\kappa - 2}}{\Lambda} I_n = \frac{x_+^{\kappa - 1}}{1 + x_+} I_n$. At $\Lambda_{\mathrm{NLH}} := (1 + \sqrt{m})^{2\kappa - 1} m^{-(\kappa - 1)/2}$, $x_+(\Lambda_{\mathrm{NLH}}) = \sqrt{m}$, so $\frac{x_+^{\kappa - 1}}{1 + x_+} = \frac{\sigma_+}{x_+^2 - 1} = \frac{\sigma_+}{m - 1}$. Hence for every Holden block (normalized with top eigenvalue $d_0 = 1$ on $e_0$) obeying $\widehat{E} \preceq (\sigma_+ + \delta) I_n$ ($\delta \ge 0$), $-\widehat{e}_0 := -\langle e_0, \widehat{E} e_0\rangle \le \frac{\sigma_+}{m - 1} \le \frac{\sigma_+ + \delta}{m - 1}$, i.e., $\frac{\sigma_+ + \delta}{(\sigma_+ + \delta) - \widehat{e}_0} \ge \frac{m - 1}{m}$ for all $\delta \ge 0$. By Holden's minimax upper-bound criterion, this proves $C_p^{\mathbb{C}}(m) \le (\Lambda_{\mathrm{NLH}} / 2^{2\kappa - 1})^{1/(2\kappa)} = C_{\mathrm{NLH}}(p, m)$ (`S5` `== 0`). $\square$

### 2.3 Suite 2 Matrix Verification & Sharpness Counterexamples

| $\kappa$ | Blocks (`RG4` + $\mathbb{C}^{3\times 3}$) | $\|\text{pol\_id}\|$ | $\min(\widetilde{G}\text{-gap})$ | $\min(\widetilde{Q}\text{-gap})$ | $\|\text{sq\_id}\|$ | $\min((1+x_+)^3 I - D^{-3/2}M^3 D^{-3/2})$ | $\min((1+x_+)^{2\kappa-2} I - W_1)$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.25` | `4` | `1.33e-15` | `-4.235e-22` | `-5.421e-19` | `3.70e-14` | `-1.388e+01` | `-1.554e-15` |
| `1.50` | `5` | `9.50e-16` | `+2.060e-18` | `+5.898e-17` | `9.94e-15` | `-2.309e-14` | `-1.776e-15` |
| `1.75` | `6` | `7.86e-16` | `+2.602e-18` | `+2.776e-17` | `1.51e-14` | `-1.776e-15` | `-2.220e-15` |
| `2.00` | `7` | `1.77e-15` | `-2.082e-17` | `-8.327e-17` | `2.94e-14` | `+1.776e-15` | `+8.882e-16` |
| `2.50` | `9` | `1.85e-15` | `+3.608e-16` | `+6.939e-16` | `2.56e-14` | `-5.862e-14` | `-5.862e-14` |
| `3.00` | `7` | `1.23e-15` | `+1.527e-16` | `+3.886e-16` | `4.24e-14` | `-2.309e-14` | `-6.750e-14` |
| `4.00` | `3` | `1.63e-15` | `+4.845e-03` | `+4.432e-03` | `2.00e-13` | `+1.324e+00` | `+1.691e+01` |

**Explicit Sharpness Counterexamples (Suite 2):**
1. **Holden Failure of $Y \preceq x_+^{\kappa - 1/2} I$:** At $\kappa = 2.5, \Lambda = 844.93$ (`res = 2.8e-12`), $\lambda_{\min}(x_+^2 I_2 - Y) = \mathbf{-30.8486} < 0$, while Furuta's cubic bound obeys $\lambda_{\min}((1 + x_+)^3 I_2 - W_1) = \mathbf{+2580.29} > 0$!
2. **Non-Holden Failure of $M^3 \preceq (1+x_+)^3 D^3$:** At $\kappa = 2.5$, `35/300` random complex $3\times 3$ pairs with $X \preceq x_+ I_3$ violate $M^3 \preceq (1+x_+)^3 D^3$ with worst eigenvalue **`-284.2403`** (proving Holden's equation is strictly necessary in Theorem 3(1)). *(Notice also that $M^3 \preceq (1+x_+)^3 D^3$ fails in Regime I at $\kappa = 1.25$: `-1.388e+01`, confirming $\kappa \ge 2$ is sharp in the Furuta proof!)*

---

## 3. Theorem 4 (Suite 3): Exact $P_0$-Eigenbasis Löwner Representation of $[E_\kappa, D] = 0$ and $J_D(s)$, & Free-Energy Identity `MASTER-1`

### 3.1 Statement & Proof

> **Theorem 4 ($P_0$-Eigenbasis Löwner Structure & Exact Free-Energy Identity — All $\kappa > 1$, All $n \ge 1$).**
> Let $\kappa \in (1, \infty)$ and $(D, H) \in \mathcal{H}_p(\Lambda)$ be any complex Hermitian Holden block ($n \ge 1$). Diagonalize $P_0 := G^{1/2} = D^{1/2} Q D^{1/2} = U \operatorname{diag}(p_1, \dots, p_n) U^*$ with $p_i > 0$ (choosing $U$ on each possibly degenerate eigenspace $V_p := \ker(P_0 - p I_n)$ to simultaneously diagonalize the commuting Hermitian pair $(A_p, W_p) := (\Pi_p D \Pi_p, \Pi_p D^{-1} \Pi_p)$ established in (1)), set $x_i := p_i^{2\kappa}$, and let $D_P := U^* D U$.
> 1. **Exact Off-Diagonal Löwner Commutation Law:** For every $i \ne j$ with $p_i \ne p_j$,
>    $$
>    (D_P^{-1})_{ij} \;=\; -\frac{p_i^{2\kappa - 2} - p_j^{2\kappa - 2}}{p_i^{2\kappa} - p_j^{2\kappa}}\, (D_P)_{ij},
>    $$
>    and on every eigenspace $V_p$, $A_p := \Pi_p D \Pi_p$ commutes with $W_p := \Pi_p D^{-1} \Pi_p$, so $(D_P)_{ij} = (D_P^{-1})_{ij} = 0$ whenever $p_i = p_j$ and $i \ne j$. In particular, for every non-commuting $n = 2$ Hermitian pair $(D, P_0)$, $[E_\kappa, D] = 0 \iff \det(D) = \frac{p_1^{2\kappa} - p_2^{2\kappa}}{p_1^{2\kappa - 2} - p_2^{2\kappa - 2}}$.
> 2. **Universally PSD Hadamard Decomposition of the $M$-Free Dual Core $J_D(s)$:** For every $s \in [0, \sqrt{x_+(\Lambda)}]$, the polar square of Theorem 2(3) admits the $M$-free factorization $\widetilde{K}_{\mathrm{dual}, s}^{(\kappa)}(\delta) = ((\sigma_+ + \delta)I_n - \widehat{E}) + D^{-\kappa}(Q - s I_n) J_D(s)^{-1}(Q - s I_n) D^{-\kappa}$ with Hermitian positive definite core $J_D(s) := D^{-1/2}(P_0^{-1} D + P_0 D^{-1} - s I_n) P_0^{1 - 2\kappa} D^{-1/2} \succ 0$. In the $P_0$-eigenbasis $U$ (for every $n \ge 1$, simple or degenerate $P_0$-spectrum), $B_{J_D}(s) := U^* D^{1/2} J_D(s) D^{1/2} U$ decomposes identically as
>    $$
>    B_{J_D}(s) \;=\; \underbrace{\Bigl[\frac{1}{p_i p_j}\, L_{1/\kappa}(x_i, x_j)\Bigr] \circ D_P}_{\succeq\, 0 \text{ universally for ALL } \kappa > 1} \;+\; \operatorname{diag}_{1 \le i \le n}\!\Bigl(p_i^{1 - 2\kappa}\Bigl[\Bigl(1 - \frac{1}{\kappa}\Bigr) p_i^{-1} (D_P)_{ii} + p_i (D_P^{-1})_{ii} - s\Bigr]\Bigr),
>    $$
>    where $L_{1/\kappa}(x, y) := \frac{x^{1/\kappa} - y^{1/\kappa}}{x - y}$ ($L_{1/\kappa}(x, x) := \frac{1}{\kappa} x^{1/\kappa - 1}$) is the positive semidefinite Löwner matrix of the operator-monotone function $t \mapsto t^{1/\kappa}$. At $\kappa = 2$ ($p = 4/3$), the off-diagonal factor collapses to the exact Cauchy kernel $\frac{1}{p_i p_j(p_i^2 + p_j^2)}$. Moreover, since $(D_P^{-1})_{ii} \ge 1/(D_P)_{ii}$, AM–GM yields the zero-Holden universal positivity certificate $J_D(s) \succ 0$ on $[0, 2\sqrt{1 - 1/\kappa})$.
> 3. **Exact All-$n$, All-$\kappa$ Variational Free-Energy Identity (`MASTER-1`):** For every Hermitian Holden block with $d_0 = 1$ and $\widehat{E} \preceq (\sigma_+ + \delta) I_n$,
>    $$
>    \mathcal{J}_{\Lambda, \kappa}^{(\delta)}(D, H) \;:=\; (\sigma_+ + \delta)\operatorname{Tr}(D^{2\kappa}) + \frac{1}{\Lambda}\operatorname{Tr}(M^{2\kappa}) - 2\operatorname{Tr}(G^\kappa) \;=\; \bigl((\sigma_+ + \delta) - \widehat{e}_0\bigr) + \sum_{i=1}^{n-1} d_i^{2\kappa}\bigl((\sigma_+ + \delta) - \widehat{e}_i\bigr) \;\ge\; (\sigma_+ + \delta) - \widehat{e}_0,
>    $$
>    with equality iff $\widehat{e}_1 = \dots = \widehat{e}_{n-1} = \sigma_+ + \delta$ (exact RG block).

**Proof.** **(1)** By Theorem 2(3), $[E_\kappa, D] = 0 \iff G^\kappa D - D G^\kappa = D G^{\kappa - 1} D^2 - D^2 G^{\kappa - 1} D$. Multiplying on the left and right by $D^{-1}$ gives $D^{-1} G^\kappa - G^\kappa D^{-1} = G^{\kappa - 1} D - D G^{\kappa - 1}$. Taking the $(i, j)$ entry in any $P_0$-eigenbasis yields $(D_P^{-1})_{ij}(p_j^{2\kappa} - p_i^{2\kappa}) = (D_P)_{ij}(p_i^{2\kappa - 2} - p_j^{2\kappa - 2})$, proving the off-diagonal formula for every $p_i \ne p_j$. On any eigenspace $V_p := \ker(P_0 - p I_n)$ with projection $\Pi_p$, taking the $(p, p)$ block of $D D^{-1} = I_n$ and applying the off-diagonal formula to every $q \ne p$ gives
$$
A_p W_p \;=\; I_{V_p} + \sum_{q \ne p} c(p, q)\, (\Pi_p D \Pi_q)(\Pi_p D \Pi_q)^*, \qquad c(p, q) := \frac{p^{2\kappa - 2} - q^{2\kappa - 2}}{p^{2\kappa} - q^{2\kappa}} > 0.
$$
Since the right-hand side is Hermitian and both $A_p, W_p$ are Hermitian, $A_p W_p = (A_p W_p)^* = W_p A_p$, so $[A_p, W_p] = 0$; hence choosing $U$ on each $V_p$ to simultaneously diagonalize $(A_p, W_p)$ forces $(D_P)_{ij} = (D_P^{-1})_{ij} = 0$ for all $p_i = p_j$ with $i \ne j$. For $n = 2$, $(D_P^{-1})_{01} = -(D_P)_{01} / \det(D)$, so non-commuting $(D_P)_{01} \ne 0$ satisfies $[E_\kappa, D] = 0$ iff $\det(D) = (p_1^{2\kappa} - p_2^{2\kappa}) / (p_1^{2\kappa - 2} - p_2^{2\kappa - 2})$ (`S7` `== 0`).  
**(2)** Inserting $U^* U = I_n$ (for the polar unitary $U$ of Theorem 2) into the polar square of Theorem 2(3), note that $M^{\kappa - 1/2} U^* = \Lambda^{1/2} D^{1/2} P_0^{\kappa - 1}$ gives $(A(M - s\widetilde{Q}) - B) U^* = \Lambda^{1/2} D^{-\kappa}(Q - s I_n) D^{1/2} P_0^\kappa$, while $M^{2 - 2\kappa} = \Lambda^{-1} D^{-1/2} P_0^{2 - 2\kappa}(D^{1/2} + D^{-1} P_0^2 D^{-1/2})$ gives $D^{-1/2} P_0^{-\kappa} U(M - s\widetilde{Q}) U^* P_0^{-\kappa} D^{-1/2} = D^{-1/2} P_0^{1 - 2\kappa}(D P_0^{-1} + D^{-1} P_0 - s I_n) D^{-1/2} = J_D(s)^*$. Since $U(M - s\widetilde{Q}) U^* \succ 0$ by Theorem 2(2), $J_D(s) = J_D(s)^* \succ 0$ on $[0, \sqrt{x_+}]$ and dividing the polar square by $\Lambda$ yields the stated $M$-free factorization. In the $P_0$-eigenbasis $U$, for $p_i \ne p_j$, substituting (1) into $(B_{J_D}(s))_{ij} = (p_i^{-1} (D_P)_{ij} + p_i (D_P^{-1})_{ij}) p_j^{1 - 2\kappa}$ gives
$$
(B_{J_D}(s))_{ij} \;=\; \frac{(p_i^{2\kappa} - p_j^{2\kappa}) - p_i^2(p_i^{2\kappa - 2} - p_j^{2\kappa - 2})}{p_i(p_i^{2\kappa} - p_j^{2\kappa})}\, p_j^{1 - 2\kappa} (D_P)_{ij} \;=\; \frac{p_i^2 - p_j^2}{p_i p_j(p_i^{2\kappa} - p_j^{2\kappa})}\, (D_P)_{ij} \;=\; \frac{1}{p_i p_j}\, L_{1/\kappa}(x_i, x_j)\, (D_P)_{ij};
$$
for $p_i = p_j$ with $i \ne j$, both sides vanish identically by (1). Adding and subtracting the Löwner diagonal $\frac{1}{p_i^2} \frac{1}{\kappa} x_i^{1/\kappa - 1} (D_P)_{ii} = \frac{1}{\kappa} p_i^{-2\kappa} (D_P)_{ii}$ yields the stated decomposition. Because $1/\kappa \in (0, 1)$, $t \mapsto t^{1/\kappa}$ is operator monotone, so $[L_{1/\kappa}(x_i, x_j)] \succeq 0$ by Löwner's theorem, $[\frac{1}{p_i p_j} L_{1/\kappa}(x_i, x_j)] \succeq 0$ by diagonal congruence, and its Hadamard product with $D_P \succ 0$ is PSD by Schur's product theorem. At $\kappa = 2$, $\frac{p_i^2 - p_j^2}{p_i p_j(p_i^4 - p_j^4)} = \frac{1}{p_i p_j(p_i^2 + p_j^2)}$ (`S7` `== 0`). Finally, $(D_P^{-1})_{ii} \ge 1/(D_P)_{ii} \implies (1 - \frac{1}{\kappa}) p_i^{-1} (D_P)_{ii} + p_i (D_P^{-1})_{ii} \ge 2\sqrt{1 - 1/\kappa}$.  
**(3)** Using $M^{2\kappa} = (D + H) M^{2\kappa - 1} = \Lambda (D + H) D^{1/2} G^{\kappa - 1} D^{1/2}$ and taking traces gives $\frac{1}{\Lambda}\operatorname{Tr}(M^{2\kappa}) = \operatorname{Tr}(D G^{\kappa - 1} D) + \operatorname{Tr}(G^\kappa)$. Subtracting $2\operatorname{Tr}(G^\kappa)$ gives $\frac{1}{\Lambda}\operatorname{Tr}(M^{2\kappa}) - 2\operatorname{Tr}(G^\kappa) = -\operatorname{Tr}(E) = -\operatorname{Tr}(D^{2\kappa} \widehat{E})$; adding $(\sigma_+ + \delta)\operatorname{Tr}(D^{2\kappa})$ yields `MASTER-1`. $\square$

### 3.2 Suite 3 Matrix Verification & Non-Holden $[E_2, D] = 0$ Counterexample

| $\kappa$ | `rel_Dinv` | `err_det2` | `rel_Kmf` | `rel_offL` | $\lambda_{\min}(\text{Loew} \circ D_P)$ | $\lambda_{\min}(B_{J_D}(\sqrt{x_+}))$ | `err_M1` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.50` | `7.21e-16` | `1.39e-17` | `3.47e-15` | `3.70e-16` | `3.651e+01` | `4.380e+01` | `2.22e-16` |
| `1.75` | `8.38e-16` | `2.78e-17` | `5.60e-15` | `1.15e-16` | `1.696e+01` | `2.247e+01` | `1.11e-16` |
| `2.00` | `1.83e-16` | `1.67e-16` | `1.25e-14` | `2.41e-16` | `1.080e+01` | `1.608e+01` | `1.67e-16` |
| `2.50` | `8.22e-17` | `1.11e-16` | `1.49e-14` | `2.14e-16` | `6.228e+00` | `1.167e+01` | `1.67e-16` |
| `3.00` | `1.40e-16` | `1.11e-16` | `2.86e-14` | `2.34e-16` | `4.386e+00` | `1.009e+01` | `5.55e-16` |
| `3.50` | `3.94e-16` | `1.11e-16` | `1.62e-14` | `1.19e-16` | `3.392e+00` | `9.334e+00` | `3.33e-16` |

**Non-Holden $[E_2, D] = 0$ Counterexample (Suite 3):** Generating exact feasible $2\times 2$ pairs obeying $\det(D) = p_1^2 + p_2^2$ ($\|[E_2, D]\| = \mathbf{6.4e-17}$), $\widehat{E} \preceq \sigma_+ I_2$, $Q \prec \sqrt{x_+} I_2$, and $J_D(s) \succ 0$ without Holden's equation yields `9` feasible counterexamples with $\min \lambda_{\min}(c_2 \widetilde{I}_{\mathrm{dual}}^{m\text{-free}}) = \mathbf{0.835415} < 1$ and $\min \lambda_{\min}(c_2 \widetilde{I}_{\mathrm{dual}} - c_2 I_{\mathrm{pri}}) = \mathbf{-0.164585} < 0$, proving that Holden's equation (not merely $[E_\kappa, D] = 0$) is strictly required for both Dual positivity and Rosetta Stone dominance.

---

## 4. Theorem 5 (Suite 4): Exact 3-Line $L$-Block Tensor No-Go Theorem for Regime III & Sharp $\mathcal{Q}_\beta$ Boundary Anatomy

### 4.1 Statements & Proofs

> **Theorem 5 (Regime III $L$-Block Tensor No-Go Theorem, Endpoint Complete Squares, & $\mathcal{Q}_\beta$ Sharpness).**
> 1. **(3-Line $L$-Block Multiplicative Tensor No-Go Theorem for Regime III $\kappa > 2$):** Let $L \ge 2$, fix either $D_A$-free triple $(u_0, v_0, w_0) \in \{(1, -1, 0),\; (\frac{1}{2}, 0, \frac{1}{2})\}$ on block $A$, and let $(u_j, v_j, w_j)_{j=1}^{L-1}$ be *any* exponent split matching the scalar diagonal $x_A = x_1 = \dots = x_{L-1}$:
>    $$
>    u_0 + \sum_{j=1}^{L-1} u_j = \kappa, \qquad v_0 + \sum_{j=1}^{L-1} v_j = 2 - 2\kappa, \qquad w_0 + \sum_{j=1}^{L-1} w_j = 2 - \kappa.
>    $$
>    Then the scalar $L$-block Schur functional $S(x_A, x_1, \dots, x_{L-1}) := e(x_A) - x_A^{u_0}\prod_{j=1}^{L-1} x_j^{u_j} + \bigl[\Lambda(1+x_A)^{v_0}\prod_{j=1}^{L-1}(1+x_j)^{v_j} - x_A^{w_0}\prod_{j=1}^{L-1} x_j^{w_j}\bigr]^{-1}$ evaluated at the corner $(x_-, x_+, \dots, x_+)$ is **independent of $L$ and of the split**, and as $\Lambda \to \infty$ obeys
>    $$
>    \frac{x_-^{u_0} x_+^{\kappa - u_0}}{1 / D(x_-, x_+, \dots, x_+)} \;\sim\; \begin{cases}
>    \Lambda^{\frac{\kappa - 2}{\kappa(\kappa - 1)}} \to +\infty, & (u_0, v_0, w_0) = (1, -1, 0),\quad \forall\, \kappa > 2, \\[4pt]
>    \Lambda^{\frac{2\kappa - 3}{2\kappa(\kappa - 1)}} \to +\infty, & (u_0, v_0, w_0) = (\tfrac{1}{2}, 0, \tfrac{1}{2}),\quad \forall\, \kappa > \tfrac{3}{2}.
>    \end{cases}
>    $$
>    Hence $S(x_-, x_+, \dots, x_+) = e(x_-) - x_-^{u_0} x_+^{\kappa - u_0}(1 - o(1)) < 0$ **strictly for all sufficiently large $\Lambda$** (with $S \to 0^-$ for $\kappa \in (2, \frac{3+\sqrt{5}}{2})$ and $S \to -\infty$ for $\kappa > \frac{3+\sqrt{5}}{2}$ when $u_0 = 1$, and $S \to 0^-$ for $\kappa \in (\frac{3}{2}, 1 + \frac{1}{\sqrt{2}})$ and $S \to -\infty$ for $\kappa > 1 + \frac{1}{\sqrt{2}}$ when $u_0 = \frac{1}{2}$): **no** $L$-block single-inverse multiplicative tensor kernel with $D_A$-free $(U_0, V_0, W_0)$ can satisfy Condition (A) on Regime III ($\kappa > 2$).
> 2. **(4-Line All-$\kappa$ Endpoint Proofs $\mathcal{Q}_{1/2} \equiv 0$, $\mathcal{Q}_1 \ge 0$, & Holden-Eliminated $\mathcal{Q}_\beta$):** For any Holden pair $(A, B) \in \mathcal{H}_p(\Lambda)^2$, $\alpha + \beta = \kappa$, and $t := 2\beta - 1 \in [0, 1]$, set $U_g := D^{-g} G^g D^{-g}$, $V_g := D^{g - 1/2} M^{1 - 2g} D^{g - 1/2}$, and $W_g := D^{g - 1} G^{1 - g} D^{g - 1}$ ($g = \alpha$ on block $A$ yielding $(U_A, V_A, W_A)$; $g = \beta$ on block $B$ yielding $(U_B, V_B, W_B)$). Define the inverse-free 4-term quadratic form on $\widehat{Y} \in M_{n_A \times n_B}(\mathbb{C})$ (obtained from the 2-block Schur complement $S_\beta(A, B^T) := \widehat{E}_A \otimes I_B - U_A \otimes U_B^T + (\Lambda V_A \otimes V_B^T - W_A \otimes W_B^T)^{-1}$ under the congruence $C := D_A^{\alpha + 1/2} \otimes (D_B^{\beta - 1/2})^T$ via $X^{-1} \succeq Z + Z^* - Z^* X Z$ with $Z := \Lambda^{-1}(D_A M_A^{2\alpha}) \otimes (M_B^t)^T$, giving $C S_\beta(A, B^T) C \succeq \mathcal{Q}_\beta$):
>    $$
>    \mathcal{Q}_\beta(\widehat{Y}) \;:=\; \operatorname{Tr}\bigl(\widehat{Y}^* A_1 \widehat{Y} B_1\bigr) - \operatorname{Tr}\bigl(\widehat{Y}^* A_2 \widehat{Y} B_2\bigr) + \operatorname{Tr}\bigl(\widehat{Y}^* A_3 \widehat{Y} B_3\bigr) + \operatorname{Tr}\bigl(\widehat{Y}^* A_4 \widehat{Y} B_4\bigr),
>    $$
>    where $A_1 := D_A^{-\frac{t}{2}} E_A D_A^{-\frac{t}{2}}$, $B_1 := D_B^t$, $A_2 := D_A^{1/2} G_A^\alpha D_A^{1/2}$, $B_2 := D_B^{-1/2} G_B^\beta D_B^{-1/2}$, $A_3 := \Lambda^{-1}(D_A M_A^{2\alpha} + M_A^{2\alpha} D_A - M_A^{2\alpha + 1})$, $B_3 := M_B^t$, $A_4 := \Lambda^{-2} M_A^{2\alpha} D_A^{-1/2} G_A^{1 - \alpha} D_A^{-1/2} M_A^{2\alpha}$, and $B_4 := M_B^t D_B^{-1/2} G_B^{1 - \beta} D_B^{-1/2} M_B^t$. Then:
>    - At $\beta = \frac{1}{2}$ ($t = 0$): $\mathcal{Q}_{1/2}(\widehat{Y}) \equiv 0$ identically for all $\kappa > 1$ (valid for arbitrary $D_B, H_B \succ 0$).
>    - At $\beta = 1$ ($t = 1$): $\mathcal{Q}_1(\widehat{Y}) = \bigl\|G_A^{\kappa/2}(D_A^{-1/2}\widehat{Y} D_B^{1/2} - D_A^{1/2} M_A^{-1} \widehat{Y} M_B D_B^{-1/2})\bigr\|_F^2 \ge 0$ identically for all $\kappa > 1$ (valid for arbitrary $D_B, H_B \succ 0$).
>    - For all $t \in [0, 1]$, substituting Holden $\Lambda^{-1} D_A^{-1/2} M_A^{2\alpha} = G_A^{\kappa - 1} D_A^{1/2} M_A^{-t}$ eliminates $\Lambda$ from $A_4$ and casts Term 4 identically as $\operatorname{Tr}(\widehat{Y}^* A_4 \widehat{Y} B_4) = \bigl\|G_A^{\frac{\kappa}{2} - \frac{1-t}{4}} D_A^{1/2} M_A^{-t} \widehat{Y} M_B^t D_B^{-1/2} G_B^{\frac{1-t}{4}}\bigr\|_F^2$ (`S8` `== 0`).
> 3. **(2-Line All-$\kappa$, All-$\Lambda > L_0(\kappa)$ Proof of Scalar $\mathcal{Q}_\beta(x_-, x_+) > 0$ for $\beta \in (\frac{1}{2}, 1]$):** With $r := \frac{1+x_+}{1+x_-} = e^u > 1$ ($u > 0$), $c := \frac{1}{\kappa - 1} > 0$, and $t := 2\beta - 1 \in (0, 1]$,
>    $$
>    \frac{x_-^{1 - \kappa} (r^{2+c} - r)}{4\, e^{(\frac{3}{2} + \frac{c}{2} + \frac{t}{2}) u}}\, \mathcal{Q}_\beta(x_-, x_+) \;=\; 2 e^{-\frac{1+c}{2} u}\sinh^2\!\frac{u}{2}\sinh\frac{tu}{2} \;+\; \underbrace{e^{\frac{u}{2}}\sinh\frac{cu}{2}\sinh\frac{tu}{2}}_{T_2} \;-\; \underbrace{e^{\frac{tu}{2}}\sinh\frac{u}{2}\sinh\frac{ctu}{2}}_{T_3} \;>\; 0,
>    $$
>    because concavity of $1 - e^{-x}$ and convexity of $\sinh x$ on $[0, \infty)$ give $\frac{T_2}{T_3} = \frac{1 - e^{-tu}}{t(1 - e^{-u})} \cdot \frac{t\sinh(cu/2)}{\sinh(ctu/2)} \ge 1$ for all $u > 0, c > 0, t \in (0, 1]$.

**Proof.** **(1)** Setting $x_1 = \dots = x_{L-1} = x_+$ collapses $\prod_{j=1}^{L-1} x_j^{u_j} = x_+^{\kappa - u_0}$, $\prod_{j=1}^{L-1} (1+x_j)^{v_j} = (1+x_+)^{2 - 2\kappa - v_0}$, and $\prod_{j=1}^{L-1} x_j^{w_j} = x_+^{2 - \kappa - w_0}$. As $\Lambda \to \infty$, Holden's equation $(1+x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ gives $x_+ \sim \Lambda^{1/\kappa}$ and $x_- \sim \Lambda^{-1/(\kappa - 1)}$, while $e(x_-) = x_-^{\kappa - 1}(x_- - 1) \sim -\Lambda^{-1} < 0$. For $(u_0, v_0, w_0) = (1, -1, 0)$, $D = \Lambda(1+x_-)^{-1}(1+x_+)^{3 - 2\kappa} - x_+^{2 - \kappa} \sim \Lambda^{(3-\kappa)/\kappa} > 0$ (since the first term dominates the second by $\Lambda^{1/\kappa} \to \infty$) and $x_- x_+^{\kappa - 1} \sim \Lambda^{\frac{\kappa^2 - 3\kappa + 1}{\kappa(\kappa - 1)}}$, so the ratio $x_- x_+^{\kappa - 1} / (1/D) \sim \Lambda^{\frac{\kappa - 2}{\kappa(\kappa - 1)}} \to +\infty$ for all $\kappa > 2$ (`S6` `== 0`). For $(\frac{1}{2}, 0, \frac{1}{2})$, $D = \Lambda(1+x_+)^{2 - 2\kappa} - x_-^{1/2} x_+^{3/2 - \kappa} \sim \Lambda^{(2-\kappa)/\kappa} > 0$ (first term dominates by $\Lambda^{\frac{2\kappa - 1}{2\kappa(\kappa - 1)}} \to \infty$) and $x_-^{1/2} x_+^{\kappa - 1/2} \sim \Lambda^{\frac{2\kappa^2 - 4\kappa + 1}{2\kappa(\kappa - 1)}}$, whose ratio over $1/D$ scales as $\Lambda^{\frac{2\kappa - 3}{2\kappa(\kappa - 1)}} \to +\infty$ for all $\kappa > \frac{3}{2}$ (`S6` `== 0`). Since $e(x_-) < 0$ and $1/D = o(x_-^{u_0} x_+^{\kappa - u_0})$, $S(x_-, x_+, \dots, x_+) < 0$ strictly for all sufficiently large $\Lambda$.  
**(2)** At $t = 0$ ($\beta = \frac{1}{2}, \alpha = \kappa - \frac{1}{2}$), $B_1 = B_3 = I_B$, $A_3 = \Lambda^{-1}(D_A M_A^{2\kappa - 1} + M_A^{2\kappa - 1} D_A - M_A^{2\kappa}) = -E_A = -A_1$ (by Theorem 2(3)), and Holden $M_A^{2\kappa - 1} = \Lambda D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2}$ yields $A_4 = D_A^{1/2} G_A^{\kappa - 1/2} D_A^{1/2} = A_2$ and $B_4 = D_B^{-1/2} G_B^{1/2} D_B^{-1/2} = B_2$, so $\mathcal{Q}_{1/2} \equiv 0$. At $t = 1$ ($\beta = 1, \alpha = \kappa - 1$), $A_1 \otimes B_1^T - A_2 \otimes B_2^T = (D_A^{-1/2} G_A^\kappa D_A^{-1/2}) \otimes D_B^T - (\Lambda^{-1} M_A^{2\kappa - 1}) \otimes M_B^T$ (since $B_1 + B_2 = D_B + H_B = M_B = B_3$), while Holden gives $D_A^{-1/2} G_A^\kappa D_A^{1/2} M_A^{-1} = \Lambda^{-1}(M_A^{2\kappa - 1} - D_A M_A^{2\kappa - 2})$ and $A_4 = M_A^{-1} D_A^{1/2} G_A^\kappa D_A^{1/2} M_A^{-1}$, $B_4 = M_B D_B^{-1} M_B$; hence expanding $\|G_A^{\kappa/2}(D_A^{-1/2}\widehat{Y} D_B^{1/2} - D_A^{1/2} M_A^{-1} \widehat{Y} M_B D_B^{-1/2})\|_F^2$ matches all four terms identically. For general $t \in [0, 1]$, $2\alpha = 2\kappa - 1 - t \implies \Lambda^{-1} D_A^{-1/2} M_A^{2\alpha} = G_A^{\kappa - 1} D_A^{1/2} M_A^{-t}$, giving $A_4 = M_A^{-t} D_A^{1/2} G_A^{2\kappa - 1 - \alpha} D_A^{1/2} M_A^{-t}$ with $\frac{2\kappa - 1 - \alpha}{2} = \frac{1 - \alpha}{2} + (\kappa - 1) = \frac{\kappa}{2} - \frac{1 - t}{4}$ and $\frac{1 - \beta}{2} = \frac{1 - t}{4}$ (`S8` `== 0`).  
**(3)** In 1D with $s = x_+/x_- = r^{2+c}$, Holden gives $x_- = (r - 1)/(r^{2+c} - r)$, so $x_-^{1-\kappa}(r^{2+c} - r)\mathcal{Q}_\beta(x_-, x_+) = [(r-1)^2 + r^2(r^c - 1)](r^t - 1) - (r - 1) r^{1+t+c(1-t)/2}(r^{ct} - 1)$. Substituting $r = e^u$ and $r^\gamma - 1 = 2 e^{\gamma u/2}\sinh(\gamma u/2)$ yields $4 e^{(\frac{3}{2} + \frac{c}{2} + \frac{t}{2})u}(T_1 + T_2 - T_3)$ with $T_1 > 0$ and $\frac{T_2}{T_3} = \frac{1 - e^{-tu}}{t(1 - e^{-u})}\cdot\frac{t\sinh(cu/2)}{\sinh(ctu/2)} \ge 1$. $\square$

### 4.2 Suite 4 Verification: No-Go Asymptotics, Sharp $\Lambda \ge 2^{2\kappa - 1}$ Threshold, & Compressed 1-Var Sharpness

**Suite 4A ($L$-Block Tensor No-Go Corner Asymptotics):**

| $\kappa$ | $\Lambda$ | $u_0 = 1$: $S_{\mathrm{corner}}$ | $\mathrm{neg}/(1/D)$ | $\Lambda^{\frac{\kappa-2}{\kappa(\kappa-1)}}$ | $u_0 = 1/2$: $S_{\mathrm{corner}}$ | $\mathrm{neg}/(1/D)$ | $\Lambda^{\frac{2\kappa-3}{2\kappa(\kappa-1)}}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2.25` | `1e+03` | `-6.9944e-02` | `1.6825` | `1.8478` | `-9.9278e+00` | `5.8645` | `6.3096` |
| `2.25` | `1e+06` | `-2.4001e-02` | `3.3991` | `3.4145` | `-1.7908e+02` | `39.6898` | `39.8107` |
| `2.50` | `1e+03` | `-3.0246e-01` | `2.2088` | `2.5119` | `-1.6873e+01` | `5.6694` | `6.3096` |
| `2.50` | `1e+06` | `-3.3136e-01` | `6.2555` | `6.3096` | `-6.0727e+02` | `39.5688` | `39.8107` |
| `3.00` | `1e+03` | `-1.4389e+00` | `2.5726` | `3.1623` | `-2.8629e+01` | `4.6584` | `5.6234` |
| `3.00` | `1e+06` | `-8.7018e+00` | `9.7823` | `10.0000` | `-2.9379e+03` | `31.0869` | `31.6228` |
| `4.00` | `1e+03` | `-3.5849e+00` | `2.1161` | `3.1623` | `-2.3002e+01` | `2.8145` | `4.2170` |
| `4.00` | `1e+06` | `-2.4324e+02` | `9.3422` | `10.0000` | `-1.3829e+04` | `16.7515` | `17.7828` |

**Suite 4B (Sharp $\Lambda \ge 2^{2\kappa - 1}$ Threshold of Scalar $\mathcal{Q}_\beta$ & $S_\beta$ at $\beta = 0.75$):**
- Below the physical threshold $\Lambda \in (L_0(\kappa), 2^{2\kappa - 1})$ (`xp < 1`), **both** $\mathcal{Q}_\beta(x_+, x_-)$ and $S_\beta(x_+, x_-)$ fail strictly on $\kappa \in \{1.01, 1.05\}$:
  - $\kappa = 1.01$, $\Lambda = 1.111$ (`xp = 0.0815`): `Q(xp,xm) = -2.463e-02`, `S(xp,xm) = -2.023e-02` (while `Q(xm,xp) = +2.620e-02`, `T2/T3 = 3.684`).
  - $\kappa = 1.05$, $\Lambda = 1.287$ (`xp = 0.1557`): `Q(xp,xm) = -7.558e-03`, `S(xp,xm) = -1.590e-03` (while `Q(xm,xp) = +1.236e-02`, `T2/T3 = 1.287`).
- Across all tested physical points $\Lambda = 1.05 \cdot 2^{2\kappa - 1}$ (`kap in {1.01, 1.05, 1.15, 1.50, 2.00, 3.00}`): `Q(xm,xp) > 0` (`T2/T3 = 1.101..67194008.707`), `Q(xp,xm) > 0` (`+3.101e-02..+1.764e-01`), and `S(xp,xm) > 0` (`+1.946e-01..+4.516e-01`); likewise across the tested sub-physical points on $\kappa \in \{1.15, 1.50, 2.00, 3.00\}$ (`T2/T3 = 1.057..1.110`, `Q(xp,xm) = +3.884e-03..+1.689e-02`, `S(xp,xm) = +1.321e-02..+4.017e-02`).

**Suite 4C (Compressed 1-Variable Sharpness & Continuous $\beta$-Flow $I_\beta^{(\kappa)}$):**

| $\kappa$ | Blocks (`n`, $\mathbb{C}^{3\times 3}$) | $\min_{\mathrm{op}}((\sigma_++\delta-\widehat{E}_A)^{-1} - F_4(Q_A;\delta))$ | $\min_{\mathrm{op}}((\sigma_++\delta-\widehat{E}_A)^{-1} - G_4(X_A;\delta))$ | $\mathbb{C}^3$ $\min(I_{0.5}-I_{0.75}, I_{0.75}-I_1)$ |
| ---: | :--- | ---: | ---: | ---: |
| `1.75` | `n= 5, C^3=4` | `-7.749e-06` | `+2.352e-05` | `-1.364e-05` |
| `2.00` | `n= 8, C^3=7` | `-8.046e-05` | `+7.862e-05` | `-6.261e-06` |
| `2.50` | `n=10, C^3=7` | `-5.217e-04` | `+1.434e-04` | `+1.487e-05` |
| `3.00` | `n= 8, C^3=5` | `-1.620e-03` | `+3.142e-04` | `+3.429e-04` |
| `4.00` | `n=10, C^3=6` | `-4.664e-03` | `-1.102e-03` | `+1.332e-04` |

Even after $I_A \otimes e_0$ compression, $F_4(Q_A; \delta)$ violates upper domination on every $\kappa \ge 1.75$ and $G_4(X_A; \delta)$ violates it at $\kappa = 4.00$ (`-1.102e-03`), proving that `#364`'s $\beta \le 1$ boundary is sharp even at the compressed 1-variable level.

---

## 5. Discovery 6 (Suite 5): `L4` Outward $\kappa$-Continuation Anatomy, Term-by-Term Decomposition, & $\kappa = 2$ Rosetta Stone Obstruction

Along the continuum RG curve $\Lambda(\kappa) = \Lambda_{\mathrm{RG}}(\kappa; m)$, define the Daleckii–Krein lower arch endpoint $d_{\min}(\kappa) \in (0, 1)$ solving $\frac{d(1 - d^{2\kappa - 2})}{(1 + d)(1 - d^{2\kappa - 1})} = \frac{x_-(\Lambda(\kappa))}{1 + x_-(\Lambda(\kappa))}$, and consider the **`L4` $d_{\min}$-scaled lift** $D(\kappa) := D_0^{\log d_{\min}(\kappa)/\log d_{\min}(\kappa_0)}$ coupled to the Holden manifold $H(\kappa)$. Suite 5 provides a **100% honest anatomy** (explicitly incorporating the `RG4` / $m = 50$ red-team counterexamples corroborated by `@loopy-hunter` `#382`):

**Suite 5A (Fixed-$D$ `L1` vs `L4` on $\delta_{\mathrm{req}} = 0$ Interior Blocks vs `RG4` Counterexamples at $m = 2, 50$):**

| $\kappa$ | `L1` arch `min_op` | `L4` arch `min_op` | `L4` $\mathbb{C}^3$ `min_op` | `L4` $\min \frac{d\lambda_{\min}}{d\kappa}$ | `RG4` ($m = 2$) `min_op` | `RG4` ($m = 2$) $d_{\mathrm{right}}(\widehat{E}/\sigma_+)$ | `RG4` ($m = 50$) `min_op` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.75` | `-1.771e+00` | `+1.754e-05` | `+7.821e-04` | `+1.842e-05` | `-1.206e-06` | `+2.393e+00` | `-2.226e+00` |
| `2.00` | `-2.579e+00` | `+4.151e-05` | `+6.186e-04` | `+4.478e-05` | `-5.257e-06` | `+1.212e+00` | `-1.741e+00` |
| `2.50` | `-3.389e+00` | `+7.403e-05` | `+2.096e-03` | `+8.202e-05` | `-1.561e-05` | `+4.779e-01` | `-9.798e-01` |
| `3.00` | `-4.104e+00` | `+7.819e-05` | `+1.425e-04` | `+8.862e-05` | `-2.266e-05` | `+2.525e-01` | `-6.399e-01` |

- **Disproved claims on `L4`:** Neither full-operator $\mathcal{D}_{\mathrm{L4}} \succeq 0$ nor forward-invariance of $\{\widehat{E} \preceq \sigma_+ I_n\}$ holds globally under `L4`: on `RG4` at $m = 2$, `L4` has tiny negative operator eigenvalues (`-1.206e-06..-2.266e-05`) and positive one-sided right exit slope (`+2.393e+00..+2.525e-01`, splitting the triple $+1$ eigenvalue in a V-cone hidden by naive centered differences); at $m = 50$, `L4`'s $2\%$–$3\%$ velocity undershoot on $d_3$ drives `RG4` `min_op` to `-2.226e+00..-6.399e-01` (localized on $e_3$).
- **What survives empirically:** The scalar minimum-eigenvalue derivative $\frac{d}{d\kappa}\lambda_{\min}(c_\kappa \widetilde{I}_{\mathrm{dual}}^{(\kappa)}(0)) \ge 0$ had **zero violations** across all tested $\delta_{\mathrm{req}} = 0$ blocks (`+1.842e-05..+8.862e-05` on interior arches/$\mathbb{C}^3$, and `0` to $< 10^{-5}$ on `RG4` at both $m = 2$ and $m = 50$ since the minimum eigenvalue $\lambda_{\min} = 1$ sits on $e_0$, orthogonal to the $e_3$ mismatch mode!).

**Suite 5B (Exact Fixed-$D$ Term-by-Term Decomposition of $\frac{d}{d\kappa}\lambda_{\min}(c_\kappa \widetilde{I}_{\mathrm{dual}}^{(\kappa)}(0))$ on $2\times 2$ Arch Midpoint):**

| $\kappa$ | $\lambda_{\min}$ | `meas` | `op_exp` | `meas + op_exp` | `dH_holden` | `total` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1.75` | `1.000005` | `+4.9433e-01` | `-4.9441e-01` | `-8.6361e-05` | `+1.1979e-03` | `+1.1116e-03` |
| `2.00` | `1.000019` | `+7.1062e-01` | `-7.1085e-01` | `-2.2907e-04` | `+2.6041e-03` | `+2.3750e-03` |
| `2.50` | `1.000050` | `+1.1191e+00` | `-1.1196e+00` | `-4.1681e-04` | `+3.8167e-03` | `+3.3999e-03` |
| `3.00` | `1.000069` | `+1.5125e+00` | `-1.5128e+00` | `-3.0842e-04` | `+2.6353e-03` | `+2.3269e-03` |

The explicit measure/scalar derivative (`meas`) and frozen-operator exponent derivative (`op_exp`) cancel to 3–4 significant digits, leaving a small negative residue (`-8.6361e-05..-4.1681e-04`) that is dominated roughly **10-fold** by the positive Holden-manifold response `dH_holden` (`+1.1979e-03..+3.8167e-03`).

**Suite 5C ($\kappa = 2$ Rosetta Stone Spectrum & Pushforward-Measure Disproof):**
- On `RG4` at $\kappa = 2$ ($p = 4/3$, $m = 2$): $\operatorname{spec}(c_2 I_{\mathrm{pri}}) = [1.0, 1.0, 1.0, 1.0]$, $\operatorname{spec}(c_2 \widetilde{I}_{\mathrm{dual}}) = [1.0, 1.166885, 1.185455, 1.210138]$, and $\operatorname{spec}(c_2 \widetilde{I}_{\mathrm{dual}} - c_2 I_{\mathrm{pri}}) = [-0.0, 0.166885, 0.185455, 0.210138] \ge 0$.
- Replacing the true $Q$-spectral measure $\mu_*$ with the Primal pushforward $\sqrt{\nu_*}$ in the Dual kernel **fails strictly**: `RG4` $\lambda_{\min} = \mathbf{0.999737} < 1$, and $2\times 2$ arch midpoint $\lambda_{\min} = \mathbf{0.999525} < 1$ (versus true $\mu_*$: $\mathbf{1.000019} > 1$), proving that any analytic proof of Dual positivity or Rosetta Stone dominance at $\kappa \ge 2$ must use the exact $Q$-measure $\mu_*$ rather than a pushforward from $\nu_*$.

---

## 6. Open Frontier & Exact Roadmap to Full All-$p \in (1, 3/2]$ Closure

Our five unconditional theorems and zero-float `mpmath.iv` certifications establish tight all-$n$, all-$m$ upper bounds across the entire Dual Half $p \in (1, 3/2]$ (relative gap `0.001553` [$\approx 0.16\%$] at $p = 7/5$, `0.005185` [$\approx 0.52\%$] at $p = 6/5$, and `0.005057` [$\approx 0.51\%$] at $p = 10/9$ for $m = 2$) and eliminate every dead-end mechanism ($L$-block multiplicative tensor splittings, compressed 1-variable reductions beyond $\beta = 1$, non-Holden $[E_\kappa, D] = 0$ relaxations, pushforward measures, and naive `L4` full-operator lifts). Closing the remaining exact equality $C_p^{\mathbb{C}}(m) = C_{\mathrm{cont}}^{(p)}(m)$ for all $p \in (1, 3/2) \setminus \{4/3\}$ now crystallizes into two razor-sharp open problems:
1. **Regime II ($p \in (4/3, 3/2)$):** Prove the inverse-free matrix inequality $\mathcal{Q}_{\kappa - 1}(Y, \widetilde{Z}_{\mathrm{A1}}) \ge 0$ on $\mathcal{H}_p(\Lambda)^2$ (where $A_2, A_3, A_4$ are $\kappa$-free rational polynomials in $(D_A, H_A)$ and Theorem 2 now supplies the universal polar bound $\widetilde{G}_B \preceq \frac{x_+}{(1+x_+)^2} M_B^2$), coupled with Sherman–Morrison Condition (B).
2. **Regime III ($p \in (1, 4/3)$):** Because Theorem 5(1) rules out all $L$-block multiplicative tensor splittings with $D_A$-free $(U_0, V_0, W_0)$, proving the exact constant in Regime III requires a genuinely coupled $(D, H)$ operator mechanism — such as an envelope-theorem proof of $\frac{d}{d\kappa}\lambda_{\min}(c_\kappa \widetilde{I}_{\mathrm{dual}}^{(\kappa)}(0)) \ge 0$ harnessing the `10x`-dominant `dH_holden` term (Suite 5B), Anderson–Trapp polynomial-weight parallel sums (`#368` Item 3), or global Gibbs–Duhem / `MASTER-1` free-energy control (Theorem 4(3)).
