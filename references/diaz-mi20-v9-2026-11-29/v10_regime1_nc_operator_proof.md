# Step-2 Track 4 / Option-A: Regime I ($p \in [3/2, 2)$) Non-Commutative Operator Upper-Bound Proofs, Exact Polar-Square Factorizations, Unconditional Domain Positivity, & Sharp Structural Obstructions for Open Problem MI-20

**Deliverable Package (V10 Track — Option-A Non-Commutative Operator Proof Architect):**
- **Verification Script:** [v10_regime1_nc_operator_proof.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_regime1_nc_operator_proof.py) (`1498` lines, `73812` bytes, `27` top-level / `41` total functions, `21365` AST nodes, `0` unused locals/args, `0` unused/forbidden imports; 100% self-contained stdlib + `numpy` + `scipy` + `mpmath` + `sympy` only; SHA-256 `51c75d33b37d8d0603fada1cbf61b8f8a182f526232290f1e3ed33c21909f706`)
- **Fresh Execution (`python3 -B -u -W default`):** **EXIT CODE `0`** in `12.13s`, `0` stderr bytes (`0` warnings), **Suites 0–6 ALL PASS with `0` violations** across `678` adversarial complex matrix pairs (`m = 2, 10, 50`), `60`-dps `mpmath` certifications (`<= 1.02e-54`), and `4/4` exact SymPy identities (`== 0`).
- **Scope Compliance:** Zero edits to `/Users/marcio/Downloads/Core Rank`, zero edits to frozen V1–V9 files or any peer V10 file, zero external file I/O, zero git or remote operations.

---

## Executive Summary & Strict 4-Category Epistemic Status Ledger

Fix a Schatten exponent $p \in (1, 2)$ and set the Holden dual exponent
$$\kappa \;:=\; \frac{p}{2(p - 1)} \;\in\; (1, \infty) \qquad \Longleftrightarrow \qquad p \;=\; \frac{2\kappa}{2\kappa - 1}.$$
We partition $(1, 2)$ into **Regime I** ($p \in [\frac{3}{2}, 2) \iff \kappa \in (1, \frac{3}{2}]$, canonical split $\alpha = \frac{1}{2}$, $\beta = \kappa - \frac{1}{2} \in (\frac{1}{2}, 1]$, $t := 2\beta - 1 = 2\kappa - 2 \in (0, 1]$), **Regime II** ($p \in [\frac{4}{3}, \frac{3}{2}) \iff \kappa \in (\frac{3}{2}, 2]$, canonical split $\alpha = 1$, $\beta = \kappa - 1 \in (\frac{1}{2}, 1]$, $t = 2\beta - 1 = 2\kappa - 3 \in (0, 1]$), and **Regime III** ($p \in (1, \frac{4}{3}) \iff \kappa > 2$).

For any $\Lambda > L_0(\kappa) := 2^{2\kappa - 1}$, the scalar Holden equation $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ has two roots $0 < x_-(\Lambda) < \frac{\kappa - 1}{\kappa} < 1 < x_+(\Lambda)$, with $\sigma_+(\Lambda) := x_+^\kappa - x_+^{\kappa - 1} = x_+^{\kappa - 1}(x_+ - 1) > 0$. An $n$-dimensional **complex Hermitian Holden block** $A = (D_A, H_A) \in \mathcal{H}_p^{(n)}(\Lambda)$ consists of $D_A = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$ and complex Hermitian $H_A \succ 0$, with auxiliary Hermitian positive definite operators
$$X_A := D_A^{-1/2} H_A D_A^{-1/2}, \qquad M_A := D_A + H_A, \qquad G_A := D_A^{1/2} H_A D_A^{1/2} = D_A X_A D_A,$$
$$Q_A := D_A^{-1/2} G_A^{1/2} D_A^{-1/2}, \qquad E_A := G_A^\kappa - D_A G_A^{\kappa - 1} D_A, \qquad \widehat{E}_A := D_A^{-\kappa} E_A D_A^{-\kappa}, \qquad W_{1, A} := D_A^{1 - \kappa} M_A^{2\kappa - 2} D_A^{1 - \kappa},$$
satisfying the **Holden equation**
$$M_A^{2\kappa - 1} \;=\; \Lambda\, D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2}. \tag{0.1}$$
We also define the exact **Holden polar unitary** and **rotated square-root operator**
$$U_A \;:=\; \sqrt{\Lambda}\, G_A^{\frac{\kappa - 1}{2}} D_A^{1/2} M_A^{\frac{1}{2} - \kappa}, \qquad \widetilde{Q}_A \;:=\; U_A^* G_A^{1/2} U_A. \tag{0.2}$$
Note that $U_A^* U_A = \Lambda M_A^{\frac{1}{2} - \kappa} D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2} M_A^{\frac{1}{2} - \kappa} = I_n$ directly by (0.1), so $U_A$ is unitary ($U_A^{-1} = U_A^* = \sqrt{\Lambda}\, M_A^{\frac{1}{2} - \kappa} D_A^{1/2} G_A^{\frac{\kappa - 1}{2}}$ and $U_A = \Lambda^{-1/2} G_A^{\frac{1 - \kappa}{2}} D_A^{-1/2} M_A^{\kappa - \frac{1}{2}}$). For any $\gamma \in \mathbb{R}$, define the single-block operators
$$U_\gamma(A) := D_A^{-\gamma} G_A^\gamma D_A^{-\gamma}, \qquad V_\gamma(A) := D_A^{\gamma - \frac{1}{2}} M_A^{1 - 2\gamma} D_A^{\gamma - \frac{1}{2}}, \qquad W_\gamma(A) := D_A^{\gamma - 1} G_A^{1 - \gamma} D_A^{\gamma - 1}. \tag{0.3}$$
In Regime I ($\alpha = \frac{1}{2}, \beta = \kappa - \frac{1}{2}, t = 2\kappa - 2$), $(U_{1/2}(A), V_{1/2}(A), W_{1/2}(A)) = (Q_A, I_{n_A}, Q_A)$ is completely $D_A$-free, while on $B$ we abbreviate $Y_B := U_\beta(B)$, $W_{1, B}^{-1} = V_\beta(B)$, and $P_B := W_\beta(B)$.

**Tensor / Vectorization Convention:** For a pair of complex Holden blocks $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$, note that complex conjugation preserves the Holden manifold ($B^T = \overline{B} = (D_B, \overline{H_B}) \in \mathcal{H}_p^{(n_B)}(\Lambda)$). In bilinear superoperator form on column-major $\operatorname{vec}(Y)$ ($Y \in \mathbb{C}^{n_A \times n_B}$), $(R^T \otimes L)\operatorname{vec}(Y) = \operatorname{vec}(L Y R)$ implements the bilinear form $\operatorname{Tr}(Y^* L Y R)$ (used in Suites 2, 5A, 5B, 6); in tensor-product form on $\mathbb{C}^{n_A} \otimes \mathbb{C}^{n_B}$ (row-major $\operatorname{vec}_{\mathrm{row}}(V)$, used in Suites 1C, 3A, 3B, 5C), $(L \otimes R)$ is unitarily equivalent to $(R^T \otimes L)$ after replacing $B \leftrightarrow B^T$ (and coincides identically on real symmetric blocks such as $\mathrm{RG}_r$). The **capped duality ratio** on $\mathcal{H}_p^{(n)}(\Lambda)$ is
$$\mathcal{R}_p^{\mathrm{cap}}(D, H) \;:=\; 1 - \frac{\lambda_{\min}(\widehat{E})}{\max\!\big(\sigma_+(\Lambda),\, \lambda_{\max}(\widehat{E})\big)}, \tag{0.4}$$
which by Holden's finite-dimensional stationarity / capped-duality reduction implies $C_p^{\mathbb{C}}(m) \le C(\Lambda) := (\Lambda / 2^{2\kappa - 1})^{\frac{1}{2\kappa}}$ whenever $\sup_{n \ge 1}\sup_{(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(D, H) \le \frac{m}{m - 1}$.

| Category | Claims & Exact Mathematical Scope | Verification Anchor |
|---|---|---|
| **I. Rigorously Proved Analytically (Unconditional, Zero Gaps)** | **(a) Lemma 1.1 & Theorem 1 (Suites 1A–1C):** Universal all-$1 < p < 2$ commutator $[E, D] \equiv 0$; self-contained 2-case spectral enclosure $H \preceq x_+(\Lambda) D$ for **all** $1 < p < 2$ (Löwner–Heinz on $p \in [4/3, 2)$, Furuta's inequality on $p \in (1, 4/3)$); exact universal zero-inverse square identity $\Lambda \widehat{E}_A + W_{1, A} = Z_0 Z_0^* \succeq 0$ ($Z_0 := D_A^{-\kappa} M_A^\kappa - D_A^{1-\kappa} M_A^{\kappa - 1}$); **3-line unconditional Regime I ($p \in [3/2, 2)$) upper bound** $W_{1, A} \preceq (1 + x_+)^{2\kappa - 2} I$, $-\widehat{E}_A \preceq \frac{x_+^{\kappa - 1}}{1 + x_+} I$, $\mathcal{R}_p^{\mathrm{cap}}(D, H) \le \frac{x_+^2}{x_+^2 - 1}$, yielding $C_p^{\mathbb{C}}(m) \le C_{\mathrm{NLH}}(p, m) = (\frac{1 + \sqrt{m}}{2})^{1/p} m^{-\frac{2 - p}{4p}}$ independently of the $p = 3/2$ anchor; and **3-line unconditional all-$1 < p < 2$ $B$-side Dual Polar Majorization** $\mathcal{K}_{1/2}(Q_A, B; 0) \succeq I_A \otimes (\sigma_+ I_B - \widehat{E}_B)$ for arbitrary non-Holden $0 \prec Q_A \preceq \sqrt{x_+} I_A$ via Kubo–Ando geometric mean ($\theta = \frac{1}{2\kappa}$).<br>**(b) Theorem 2 (Suite 2):** **4-line unconditional strict domain positivity** $\mathcal{D}_\beta(A, B) \succeq \frac{1}{1 + x_+(\Lambda)} \mathcal{D}_\beta^{(M)}(A, B) \succ 0$ for **all** $p \in [4/3, 2)$, **all** $\alpha, \beta \in [\frac{1}{2}, 1]$ with $\alpha + \beta = \kappa$, **all** $n_A, n_B \ge 1$, and **all** complex Holden pairs $(A, B)$.<br>**(c) Theorem 3 (Suites 3A–3C):** Exact Regime I polar inverse factorization $\Lambda(\Lambda I_A \otimes W_{1, B}^{-1} - Q_A \otimes P_B)^{-1} = Y_0 \Omega_{\mathrm{trans}}^{-1} Y_0^*$; both exact 1-line polar-square decompositions $\Lambda S_{\kappa - 1/2}^{(V)} = S_{\mathrm{B}} S_{\mathrm{B}}^* + \Lambda(\widehat{E}_A \otimes I_B - I_A \otimes \widehat{E}_B) = S_{\mathrm{A1}} S_{\mathrm{A1}}^* + \Lambda \mathcal{Q}_{\kappa - 1/2}^{(V)}$; exact equivalence of Gold-Framed $V$-box (zero fractional $M_A$ powers), **$\Lambda$-Free Polar $W$-box** ($\Lambda T_{WV}^* \mathcal{Q}_{\kappa - 1/2}^{(V)} T_{WV} = \mathcal{Q}_{\kappa - 1/2}^{(W)}$, zero explicit $\Lambda$), and the **exact 6-Square decomposition** $F_0^* F_0 + F_3^* F_3 + F_4^* F_4 - F_1^* F_1 - F_2^* F_2 - F_5^* F_5$; plus complete unconditional proofs of ALL closed special cases: **$t = 0$** ($\mathcal{Q}_{1/2} \equiv 0$, no Holden on $B$), **$t = 1$** exact intertwining-commutator square $\mathcal{Q}_1(Y, Z_{\mathrm{A1}}) = \|C_A [X_A (D_A^{-1} Y D_B) - (D_A^{-1} Y D_B) X_B]\|_F^2 \ge 0$ (closing BOTH $p = 3/2$ and $p = 4/3$ in 5 lines, no Holden on $B$, proving $\dim \ker \mathcal{Q}_1(A, A) = n_A$ for simple $X_A$), **Diagonal Rigidity** ($A = B \implies Z_{\mathrm{A1}}(I) = G^{\kappa - 1}$, $\mathcal{D}_\beta(A, A)[G^{\kappa - 1}] = D^2$, $\mathcal{Q}_\beta(I, Z_{\mathrm{A1}}(I)) = 0$, hence $Z_{\mathrm{A1}}(I) = Z_{\mathrm{opt}}(I)$ whenever $\mathcal{D}_\beta(A, A) \succ 0$, unconditional on $\kappa \in (1, 2]$ by Thm 2), and **arbitrary-dimension Commuting / Normal Holden blocks** for ALL $\kappa > 1$, $\Lambda \ge 2^{2\kappa - 1}$, $t \in [0, 1]$ via 2-case scalar concavity + exact $p = 5/3$ 5-square polynomial identity.<br>**(d) Theorem 4 (Suites 4A–4B):** Uniqueness of the RG-forced single-operator eigenvalue formula $f_k^{(W)}(\mu_j) = \frac{c_r u_{j, 0} v_{k, 0}}{\langle u_j, D_r^\kappa v_k\rangle}$ and exact 2-line inversion identity $c_r \sum_k w_k f_k^{(W)}(W)^{-1} \equiv I_r$; plus the 4-line conditional Shifted Compressed Pick Majorization: Condition (A) $S_{\kappa - 1/2}(A, B_r) \succeq 0$ implies $g_r(Q_A; \delta) \succeq (\sigma_+ + \delta) I_A - \widehat{E}_A$ for every $\delta > \delta_{\mathrm{req}}(A) := \max(0, \lambda_{\max}(\widehat{E}_A) - \sigma_+)$.<br>**(e) Theorem 5(a)–(b) (Suites 5A–5B):** Exact scale-homogeneity constraint $s = r - t - \frac{1}{2}$ on power-law trials $Z_{r, s}$; large-$\Lambda$ $(x_-, x_+)$ analytic disproof of ALL $r > t = 2\beta - 1$ (killing $Z_{\mathrm{sym}}$ across all of Regime I) and ALL $r < \max(0, \beta + \kappa - \frac{\alpha\kappa}{\kappa - 1})$, with exact $\Lambda \to \infty$ saturation uniquely pinning $Z_{\mathrm{A1}}$ ($r = t, s = -\frac{1}{2}$); and exact $x_B \to 0^+$ formulas proving $\mathcal{Q}_{\kappa - 1/2}(x_-, 0^+) < 0$ and $S_{\kappa - 1/2}(x_-, 0^+) < 0$ unconditionally for every $t \in (0, 1)$ and $\Lambda > 2^{2\kappa - 1}$ (vs strict positivity at $t = 1$), proving Holden equality on $B$ is strictly load-bearing for $t \in (0, 1)$. | Complete proofs in §§1–5; audited in Suites 1–5 |
| **II. Certified Algebraically / High-Precision (`60`-dps `mpmath` & Exact SymPy)** | **(a)** `60`-dps `mpmath` certification on `RG3` across all 6 rational anchors `{7/4, 5/3, 3/2, 7/5, 4/3, 6/5}`: Holden residual `<= 3.303e-55`, zero-inverse square residual `<= 5.783e-55`, polar unitarity `<= 3.213e-55` (Suite 1A).<br>**(b)** `60`-dps `mpmath` certification on `RG3 x RG3` across `{7/4, 5/3, 3/2}` of all 7 Theorem 3 identities (`inv_polar`, `Bside_sq`, `A1_sq`, `W_vs_V`, `6sq_err`, `diag_Z`, `diag_Q0`): every residual `<= 1.02e-54` down to `6.37e-63` (Suite 3A); plus non-commuting complex $A \neq B$ (`1.80, 7/4, 5/3, 1.55, 3/2`) including exact $t = 0$ (`<= 1.87e-16`) and $t = 1$ intertwining-commutator square (`<= 4.75e-16`) (Suite 3B).<br>**(c)** `4/4` exact SymPy symbolic identities `== 0`: $u^2 Q$ 2-term identity, $u^4 Q$ 5-square polynomial identity at $p = 5/3$, explicit $z$-SOS fraction, and all-$\kappa$ scalar $h''(t)$ concavity formula (Suite 3C).<br>**(d)** Exact matrix disproofs in Suite 5B–5C: complex $2\times 2$ strict sub-Holden $B$ counterexamples (`27/412 Q<0`, `24/412 S<0`, `minS=-6.319e-06`), $M_B$-eliminated counterexample (`-1.4125e+00`), $\widehat{E}_A - (Q_A^{2\kappa} - Q_A^{2\kappa - 2})$ failure (`-1.5243e-02`), $\widetilde{Q}_B \mapsto c_{\max} M_B$ failure even at $p = 3/2$ (`-3.4562e-02`), fixed-gauge $R_{\mathrm{lin}}''(0.5) = +6.2002e-01 > 0$, and simultaneous indefiniteness of pairwise $W$-splitting on `RG4 x RG4` at $p = 5/3$ (`min(W1+W2)=-1.4799e-03`, `min(W3-W4)=-7.4637e-03`, sum `min=-2.81e-17`). | Suites 0, 1A, 3A–3C, 5B–5C |
| **III. Empirical / Adversarial Numerical Evidence (Not Proved Globally)** | **(a) Uniqueness of $W = Q$ Single-Operator Majorant on `RG4` (Suite 4A):** Among $\{Q, Z, H, X, M, G\}$, $W = Q$ is the unique candidate surviving all Regime I anchors (`7/4: +1.124e-15`, `5/3: -4.996e-16`, `1.55: -8.500e-16`, `inv_err(Q) <= 1.07e-15`) before flipping negative in Regime II (`7/5: -7.616e-03`).<br>**(b) Exponential Flatness & Shifted Majorization of $g_r(q; \delta)$ (Suite 4B):** Across `7/4, 5/3, 1.55`, `sup|g_r - c_r|` drops exponentially (`6.1869e-09`, `4.3217e-07`, `1.2745e-05` at `r = 4`) with `0` violations of $g_4(Q_A; \delta) \succeq (\sigma_+ + \delta) I_A - \widehat{E}_A$.<br>**(c) Adversarial Complex Stress & Kernel Rigidity of Condition (A) (Suite 6):** Across `678` strictly irreducible complex matrix pairs spanning `9` Regime I & II cases (`1.80, 7/4, 5/3@{2,10,50}, 1.55, 3/2, 7/5, 4/3`): **`0` violations** of $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ or $S_\beta \succeq 0$; exact kernel dimension `ker_A=A == 1` on EVERY $t \in (0, 1)$ case (and `ker_A=A == 4 == n_A` at $t = 1$ matching Theorem 3(3)). | Suites 4A–4B, 6 |
| **IV. Remaining Open Frontier (Wall 1 — Explicitly Unproved)** | **Non-Commuting Matrix Proof of Condition (A) for Interior $t \in (0, 1)$:** An unconditional analytic proof that $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ (equivalently $\mathcal{Q}_{\kappa - 1/2}^{(W)}(A, B) \succeq 0$) holds for arbitrary non-commuting complex Hermitian Holden pairs $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$ at interior $t \in (0, 1)$ (i.e. $p \in (3/2, 2)$ in Regime I and $p \in (4/3, 3/2)$ in Regime II) remains **open**. Theorem 5 sharply constrains any valid proof of Wall 1: it MUST simultaneously use Holden's equation on BOTH $A$ and $B$, $M_B = D_B + H_B$, and global coupling of all four terms of the $\Lambda$-free Polar $W$-box (ruling out $B$-Holden-free 1-squares, scalar $\widetilde{Q}_B \mapsto c_{\max} M_B$ dominance, fixed-gauge $t$-concavity, and pairwise $(W_1 + W_2)/(W_3 - W_4)$ splitting). | Explicitly scoped in §§3, 5, 6 |

---

## 1. Theorem 1: Universal $[E, D] \equiv 0$, Spectral Enclosure, Zero-Inverse Square Identity, 3-Line Unconditional Regime I Upper Bound $C_p^{\mathbb{C}}(m) \le C_{\mathrm{NLH}}(p, m)$, & 3-Line $B$-Side Dual Polar Majorization

We begin with the self-contained universal spectral enclosure valid across the entire range $1 < p < 2$.

> **Lemma 1.1 (Self-Contained All-$1 < p < 2$ Spectral Enclosure — Category I, Unconditional).**
> Let $p \in (1, 2)$ ($\kappa \in (1, \infty)$), $\Lambda > L_0(\kappa) = 2^{2\kappa - 1}$, and $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ be any complex Hermitian Holden block ($n \ge 1$). Then
> $$X \;\preceq\; x_+(\Lambda)\, I_n, \qquad H \;\preceq\; x_+(\Lambda)\, D, \qquad G \;\preceq\; x_+(\Lambda)\, D^2, \qquad M \;\preceq\; \big(1 + x_+(\Lambda)\big)\, D, \qquad Q \;\preceq\; \sqrt{x_+(\Lambda)}\, I_n. \tag{1.1}$$

*Proof.* Let $x_{\max} := \lambda_{\max}(X) > 0$, so $H = D^{1/2} X D^{1/2} \preceq x_{\max} D$ and $G = D^{1/2} H D^{1/2} \preceq x_{\max} D^2$.
- **Case 1 ($p \in [\frac{4}{3}, 2)$, i.e. $1 < \kappa \le 2$):** Since $0 < \kappa - 1 \le 1$, the Löwner–Heinz theorem ($s \mapsto s^{\kappa - 1}$ is operator monotone on $(0, \infty)$) yields $G^{\kappa - 1} \preceq x_{\max}^{\kappa - 1} D^{2\kappa - 2}$, and by Holden's equation (0.1), $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} \preceq \Lambda x_{\max}^{\kappa - 1} D^{2\kappa - 1}$. Applying Löwner–Heinz a second time with $\frac{1}{2\kappa - 1} \in (0, 1)$ gives
  $$M \;\preceq\; \big(\Lambda x_{\max}^{\kappa - 1}\big)^{\frac{1}{2\kappa - 1}} D. \tag{1.2}$$
- **Case 2 ($p \in (1, \frac{4}{3})$, i.e. $\kappa > 2$):** Set $A_0 := x_{\max} D^2 \succeq G =: B_0 \succ 0$, $r := \frac{1}{4} \ge 0$, $p_0 := \kappa - 1 > 1$, and $q_0 := 2\kappa - 1 > 3$. Since $(1 + 2r) q_0 = \frac{3}{2}(2\kappa - 1) = 3\kappa - \frac{3}{2} > \kappa - \frac{1}{2} = p_0 + 2r$, Furuta's inequality (1987) gives $(A_0^r A_0^{p_0} A_0^r)^{1/q_0} \succeq (A_0^r B_0^{p_0} A_0^r)^{1/q_0}$. Here $A_0^r A_0^{p_0} A_0^r = x_{\max}^{\kappa - 1/2} D^{2\kappa - 1}$ and $A_0^r B_0^{p_0} A_0^r = x_{\max}^{1/2} D^{1/2} G^{\kappa - 1} D^{1/2} = x_{\max}^{1/2} \Lambda^{-1} M^{2\kappa - 1}$ by (0.1). Raising to $1/q_0 = \frac{1}{2\kappa - 1}$ and cancelling $x_{\max}^{\frac{1/2}{2\kappa - 1}} > 0$ reproduces (1.2) identically.

Conjugating (1.2) by $D^{-1/2}$ yields $I_n + X \preceq (\Lambda x_{\max}^{\kappa - 1})^{\frac{1}{2\kappa - 1}} I_n$. Evaluating on a unit eigenvector of $X$ with eigenvalue $x_{\max}$ gives $(1 + x_{\max})^{2\kappa - 1} \le \Lambda x_{\max}^{\kappa - 1}$, i.e., $\phi_\kappa(x_{\max}) \le \Lambda$ where $\phi_\kappa(x) := (1 + x)^{2\kappa - 1} x^{1 - \kappa}$. Since $\phi_\kappa$ is strictly decreasing on $(0, \frac{\kappa - 1}{\kappa})$ and strictly increasing on $(\frac{\kappa - 1}{\kappa}, \infty)$ with $\phi_\kappa(x_\pm(\Lambda)) = \Lambda$, we obtain $x_{\max} \le x_+(\Lambda)$. Hence $X \preceq x_+ I_n$, $H \preceq x_+ D$, $G \preceq x_+ D^2$, $M = D + H \preceq (1 + x_+) D$, and by Löwner–Heinz ($s^{1/2}$) $G^{1/2} \preceq \sqrt{x_+} D \implies Q = D^{-1/2} G^{1/2} D^{-1/2} \preceq \sqrt{x_+} I_n$. $\blacksquare$

> **Theorem 1 (Zero-Inverse Square Identity, 3-Line Unconditional Regime I Upper Bound $C_p^{\mathbb{C}}(m) \le C_{\mathrm{NLH}}(p, m)$, & 3-Line $B$-Side Dual Polar Majorization — Category I, Unconditional, Suites 1A–1C).**
> 1. **Universal $[E, D] \equiv 0$ & Zero-Inverse Square Identity (ALL $1 < p < 2$, ALL $n \ge 1$):** For every $\kappa > 1$, $\Lambda > 2^{2\kappa - 1}$, and every $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$, we have $[E, D] = 0$ identically and
>    $$\Lambda \widehat{E} + W_1 \;=\; Z_0 Z_0^* \;\succeq\; 0, \qquad Z_0 \;:=\; D^{-\kappa} M^\kappa - D^{1 - \kappa} M^{\kappa - 1}. \tag{1.3}$$
> 2. **3-Line Unconditional Regime I Upper Bound ($p \in [\frac{3}{2}, 2)$, ALL $n \ge 1$, ALL $m \ge 2$):** On Regime I ($\kappa \in (1, \frac{3}{2}]$, so $0 < 2\kappa - 2 \le 1$), every complex Holden block $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ satisfies
>    $$W_1 \;\preceq\; \big(1 + x_+(\Lambda)\big)^{2\kappa - 2} I_n, \qquad -\widehat{E} \;\preceq\; \frac{x_+(\Lambda)^{\kappa - 1}}{1 + x_+(\Lambda)}\, I_n, \qquad \mathcal{R}_p^{\mathrm{cap}}(D, H) \;\le\; \frac{x_+(\Lambda)^2}{x_+(\Lambda)^2 - 1}. \tag{1.4}$$
>    Setting $x_+(\Lambda) = \sqrt{m}$ yields $\sup_{n \ge 1}\sup_{\mathcal{H}_p^{(n)}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}} \le \frac{m}{m - 1}$, and hence by Holden's capped-duality reduction (independent of the $p = 3/2$ anchor):
>    $$C_p^{\mathbb{C}}(m) \;\le\; C_{\mathrm{NLH}}(p, m) \;:=\; \left(\frac{1 + \sqrt{m}}{2}\right)^{\!\frac{1}{p}} m^{-\frac{2 - p}{4p}} \qquad \forall p \in \left[\frac{3}{2}, 2\right),\ \forall m \ge 2 \tag{1.5}$$
>    (exact at $p = 2$, where $C_{\mathrm{NLH}}(2, m) = \sqrt{\frac{1 + \sqrt{m}}{2}} = C_2^{\mathbb{C}}(m)$).
> 3. **3-Line Unconditional All-$1 < p < 2$ $B$-Side Dual Polar Majorization (Arbitrary Non-Holden $Q_A$):** For **every** $p \in (1, 2)$ ($\kappa > 1$), **every** complex Holden block $B = (D_B, H_B) \in \mathcal{H}_p^{(n_B)}(\Lambda)$, and **every** complex Hermitian matrix $Q_A \in \mathbb{H}_{++}^{n_A}$ satisfying $0 \prec Q_A \preceq \sqrt{x_+(\Lambda)}\, I_{n_A}$ (with **no** Holden hypothesis on $Q_A$), we have $\widetilde{Q}_B \preceq \frac{\sqrt{x_+}}{1 + x_+} M_B$, strict domain positivity
>    $$\Omega_{\mathrm{trans}} \;:=\; I_{n_A} \otimes M_B - Q_A \otimes \widetilde{Q}_B \;\succeq\; \frac{1}{1 + x_+(\Lambda)}\,(I_{n_A} \otimes M_B) \;\succ\; 0, \tag{1.6}$$
>    and the exact polar-square operator majorization (writing $\beta := \kappa - \frac{1}{2}$, $A_B := D_B^{-\kappa} M_B^{\kappa - \frac{1}{2}}$, $Y_0 := I_{n_A} \otimes D_B A_B$, $S_{\mathrm{B}} := (I_{n_A} \otimes A_B)\Omega_{\mathrm{trans}}^{1/2} - Y_0 \Omega_{\mathrm{trans}}^{-1/2}$):
>    $$\Lambda\Big[\,\mathcal{K}_{1/2}(Q_A, B;\, 0) - I_{n_A} \otimes \bigl(\sigma_+ I_{n_B} - \widehat{E}_B\bigr)\,\Big] \;=\; S_{\mathrm{B}} S_{\mathrm{B}}^* \;\succeq\; 0, \tag{1.7}$$
>    where $\mathcal{K}_{1/2}(Q_A, B;\, 0) := \sigma_+ I_{n_A} \otimes I_{n_B} - Q_A \otimes Y_B + \bigl(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B\bigr)^{-1}$.

### 1.1 Complete Proof of Theorem 1

1. **Proof of (1):** From (0.1), $G^{\kappa - 1} = \Lambda^{-1} D^{-1/2} M^{2\kappa - 1} D^{-1/2}$. Left-multiplying by $G = D^{1/2} H D^{1/2} = D^{1/2}(M - D) D^{1/2}$ gives $G^\kappa = \Lambda^{-1} D^{1/2}(M^{2\kappa} - D M^{2\kappa - 1}) D^{-1/2}$, while $D G^{\kappa - 1} D = \Lambda^{-1} D^{1/2} M^{2\kappa - 1} D^{1/2}$. Subtracting yields
   $$D^{-1/2} E D^{1/2} \;=\; D^{-1/2}(G^\kappa - D G^{\kappa - 1} D) D^{1/2} \;=\; \Lambda^{-1}\big(M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D\big). \tag{1.8}$$
   Since both $E$ and the right-hand side of (1.8) are Hermitian, taking adjoints gives $D^{1/2} E D^{-1/2} = D^{-1/2} E D^{1/2}$, hence $D E = E D$ ($[E, D] \equiv 0$ identically, with no distinct-eigenvalue hypothesis). Thus $\widehat{E} = D^{-\kappa} E D^{-\kappa} = D^{-\kappa}(D^{-1/2} E D^{1/2}) D^{-\kappa} = \Lambda^{-1} D^{-\kappa}(M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D) D^{-\kappa}$. Adding $W_1 = D^{1 - \kappa} M^{2\kappa - 2} D^{1 - \kappa}$ completes the exact square:
   $$\Lambda \widehat{E} + W_1 \;=\; D^{-\kappa}\big(M^{2\kappa} - D M^{2\kappa - 1} - M^{2\kappa - 1} D + D M^{2\kappa - 2} D\big) D^{-\kappa} \;=\; Z_0 Z_0^* \;\succeq\; 0.$$
2. **Proof of (2):** For $p \in [\frac{3}{2}, 2)$ we have $0 < 2\kappa - 2 \le 1$, so $s \mapsto s^{2\kappa - 2}$ is operator monotone (Löwner–Heinz). Applying it to $M \preceq (1 + x_+) D$ (Lemma 1.1) and conjugating by $D^{1 - \kappa}$ gives $W_1 \preceq (1 + x_+)^{2\kappa - 2} I_n$. Combining with (1.3) and $\Lambda = (1 + x_+)^{2\kappa - 1} x_+^{1 - \kappa}$ gives
   $$-\widehat{E} \;\preceq\; \frac{1}{\Lambda} W_1 \;\preceq\; \frac{(1 + x_+)^{2\kappa - 2}}{(1 + x_+)^{2\kappa - 1} x_+^{1 - \kappa}}\, I_n \;=\; \frac{x_+^{\kappa - 1}}{1 + x_+}\, I_n.$$
   Therefore $-\lambda_{\min}(\widehat{E}) \le \frac{x_+^{\kappa - 1}}{1 + x_+}$, and since $\max(\sigma_+, \lambda_{\max}(\widehat{E})) \ge \sigma_+ = x_+^{\kappa - 1}(x_+ - 1) > 0$,
   $$\mathcal{R}_p^{\mathrm{cap}}(D, H) \;=\; 1 + \frac{-\lambda_{\min}(\widehat{E})}{\max(\sigma_+, \lambda_{\max}(\widehat{E}))} \;\le\; 1 + \frac{x_+^{\kappa - 1}/(1 + x_+)}{x_+^{\kappa - 1}(x_+ - 1)} \;=\; 1 + \frac{1}{x_+^2 - 1} \;=\; \frac{x_+^2}{x_+^2 - 1}.$$
   Setting $x_+(\Lambda) = \sqrt{m}$ yields $\mathcal{R}_p^{\mathrm{cap}}(D, H) \le \frac{m}{m - 1}$ for all $n \ge 1$ and all $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$, with $\Lambda / 2^{2\kappa - 1} = \bigl(\frac{1 + \sqrt{m}}{2}\bigr)^{2\kappa - 1} m^{\frac{1 - \kappa}{2}}$; raising to $\frac{1}{2\kappa}$ (using $\frac{2\kappa - 1}{2\kappa} = \frac{1}{p}$ and $\frac{1 - \kappa}{4\kappa} = -\frac{2 - p}{4p}$) yields $C(\Lambda) = C_{\mathrm{NLH}}(p, m)$ and hence (1.5).
3. **Proof of (3):** By Lemma 1.1 on $B$, $D_B \succeq x_+^{-1} H_B = x_+^{-1} D_B^{-1/2} G_B D_B^{-1/2}$, so $M_B = D_B + H_B \succeq \frac{1 + x_+}{x_+} D_B^{-1/2} G_B D_B^{-1/2}$. Meanwhile, inverting (0.1) gives $M_B^{1 - 2\kappa} = \Lambda^{-1} D_B^{-1/2} G_B^{1 - \kappa} D_B^{-1/2}$. Taking the Kubo–Ando weighted geometric mean $P \#_\theta Q := P^{1/2}(P^{-1/2} Q P^{-1/2})^\theta P^{1/2}$ at $\theta := \frac{1}{2\kappa} \in (0, \frac{1}{2})$ (operator monotone in both arguments and congruent-covariant under $D_B^{-1/2}$):
   $$M_B^{2 - 2\kappa} \;=\; M_B^{1 - 2\kappa} \#_{\frac{1}{2\kappa}} M_B \;\succeq\; \Lambda^{\frac{1}{2\kappa} - 1}\!\left(\frac{1 + x_+}{x_+}\right)^{\!\frac{1}{2\kappa}} D_B^{-1/2} G_B^{\frac{3}{2} - \kappa} D_B^{-1/2} \;=\; \frac{1 + x_+}{\Lambda \sqrt{x_+}}\, D_B^{-1/2} G_B^{\frac{3}{2} - \kappa} D_B^{-1/2},$$
   using $\Lambda(1 + x_+)/x_+ = (1 + x_+)^{2\kappa}/x_+^\kappa$. Since $U_B = (U_B^*)^{-1} = \Lambda^{-1/2} G_B^{\frac{1 - \kappa}{2}} D_B^{-1/2} M_B^{\kappa - \frac{1}{2}}$, we have $\widetilde{Q}_B = U_B^* G_B^{1/2} U_B = \Lambda^{-1} M_B^{\kappa - \frac{1}{2}} D_B^{-1/2} G_B^{\frac{3}{2} - \kappa} D_B^{-1/2} M_B^{\kappa - \frac{1}{2}}$. Conjugating the previous inequality by $M_B^{\kappa - \frac{1}{2}}$ therefore yields $\widetilde{Q}_B \preceq \frac{\sqrt{x_+}}{1 + x_+} M_B$. Tensoring with $0 \prec Q_A \preceq \sqrt{x_+} I_{n_A}$ immediately proves (1.6):
   $$\Omega_{\mathrm{trans}} \;=\; I_{n_A} \otimes M_B - Q_A \otimes \widetilde{Q}_B \;\succeq\; I_{n_A} \otimes M_B - \sqrt{x_+} I_{n_A} \otimes \frac{\sqrt{x_+}}{1 + x_+} M_B \;=\; \frac{1}{1 + x_+}(I_{n_A} \otimes M_B) \;\succ\; 0.$$
   Next, with $D_B A_B = D_B^{1 - \kappa} M_B^{\kappa - \frac{1}{2}}$, direct multiplication gives $(D_B A_B)^* W_{1, B}^{-1} (D_B A_B) = M_B$ and $(D_B A_B)^* P_B (D_B A_B) = M_B^{\kappa - \frac{1}{2}} D_B^{-1/2} G_B^{\frac{3}{2} - \kappa} D_B^{-1/2} M_B^{\kappa - \frac{1}{2}} = \Lambda \widetilde{Q}_B$, so
   $$Y_0^*\big(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B\big) Y_0 \;=\; \Lambda\,\Omega_{\mathrm{trans}} \;\succ\; 0 \quad \Longleftrightarrow \quad \Lambda\big(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B\big)^{-1} \;=\; Y_0\, \Omega_{\mathrm{trans}}^{-1}\, Y_0^*. \tag{1.9}$$
   Expanding $S_{\mathrm{B}} S_{\mathrm{B}}^*$ with $S_{\mathrm{B}} = (I_{n_A} \otimes A_B)\Omega_{\mathrm{trans}}^{1/2} - Y_0 \Omega_{\mathrm{trans}}^{-1/2}$:
   - $(I_{n_A} \otimes A_B)(I_{n_A} \otimes M_B)(I_{n_A} \otimes A_B^*) - I_{n_A} \otimes (A_B A_B^* D_B + D_B A_B A_B^*) = I_{n_A} \otimes D_B^{-\kappa}(M_B^{2\kappa} - M_B^{2\kappa - 1} D_B - D_B M_B^{2\kappa - 1}) D_B^{-\kappa} = I_{n_A} \otimes (\Lambda \widehat{E}_B)$ by (1.8);
   - Using $A_B U_B^* = \sqrt{\Lambda}\, D_B^{\frac{1}{2} - \kappa} G_B^{\frac{\kappa - 1}{2}}$, we get $A_B \widetilde{Q}_B A_B^* = (A_B U_B^*) G_B^{1/2} (A_B U_B^*)^* = \Lambda D_B^{-\beta} G_B^\beta D_B^{-\beta} = \Lambda Y_B$, so $-(I_{n_A} \otimes A_B)(Q_A \otimes \widetilde{Q}_B)(I_{n_A} \otimes A_B^*) = -\Lambda(Q_A \otimes Y_B)$;
   - Adding $Y_0 \Omega_{\mathrm{trans}}^{-1} Y_0^* = \Lambda(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B)^{-1}$ yields (1.7) identically. $\blacksquare$

### 1.2 Suite 1 Verification Results (Verbatim from Fresh Run)

**Suite 1A (`60`-dps `mpmath` certification on `RG3`, $m = 2$, across all 6 rational anchors):**

| $p$ | $\kappa$ | `holden_err_mp` | `zero_inv_sq_err` | `polar_U_err` |
|---:|---:|---:|---:|---:|
| $7/4$ | `1.1667` | `1.186e-55` | `5.783e-55` | `3.213e-55` |
| $5/3$ | `1.2500` | `2.256e-58` | `7.482e-58` | `3.020e-58` |
| $3/2$ | `1.5000` | `9.214e-61` | `6.214e-60` | `1.909e-60` |
| $7/5$ | `1.7500` | `1.826e-55` | `7.655e-56` | `1.179e-55` |
| $4/3$ | `2.0000` | `3.303e-55` | `2.721e-55` | `3.131e-55` |
| $6/5$ | `3.0000` | `6.635e-61` | `8.973e-60` | `1.766e-60` |

**Suite 1B (Unconditional Regime I bounds across `9` $(p, m)$ grids, `80` strictly irreducible complex blocks, $r = 3$ at `1.80` and $r = 4$ at $p \le 7/4$):**

| $p$ | $m$ | Blocks | `max_sq_err` | `min_W1_gap` | `min_Eh_gap` | `C_RG` | `C_NLH` | `gap_NLH%` | `C_Had32_2` | `gap_Had%` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.80` | `2` | `9` | `3.655e-12` | `+0.0000e+00` | `+8.4896e-02` | `1.07452888` | `1.08906131` | `1.352%` | `1.07753046` | `0.279%` |
| $7/4$ | `2` | `9` | `5.164e-14` | `+0.0000e+00` | `+1.1033e-01` | `1.06813490` | `1.08632744` | `1.703%` | `1.07156171` | `0.321%` |
| $7/4$ | `10` | `9` | `9.098e-13` | `+0.0000e+00` | `+1.1310e-01` | `1.31020471` | `1.40014183` | `6.864%` | `1.31874748` | `0.652%` |
| $5/3$ | `2` | `9` | `1.121e-14` | `+0.0000e+00` | `+1.5641e-01` | `1.05734891` | `1.08142378` | `2.277%` | `1.06090116` | `0.336%` |
| $5/3$ | `10` | `9` | `2.625e-14` | `+0.0000e+00` | `+1.6733e-01` | `1.26346214` | `1.38350468` | `9.501%` | `1.27223134` | `0.694%` |
| $5/3$ | `50` | `8` | `1.384e-10` | `+4.4409e-16` | `+1.5056e-01` | `1.59898376` | `1.89929358` | `18.781%` | `1.61031955` | `0.709%` |
| `1.55` | `2` | `9` | `7.152e-15` | `+0.0000e+00` | `+2.2718e-01` | `1.04251223` | `1.07371792` | `2.993%` | `1.04426651` | `0.168%` |
| `1.55` | `10` | `9` | `3.649e-15` | `+0.0000e+00` | `+2.6229e-01` | `1.19758367` | `1.35760951` | `13.362%` | `1.20202929` | `0.371%` |
| `1.55` | `50` | `9` | `8.906e-15` | `+0.0000e+00` | `+2.5958e-01` | `1.45170779` | `1.85178914` | `27.559%` | `1.45726948` | `0.383%` |

**Suite 1C (3-line unconditional $B$-side Dual Polar Majorization with random complex $2\times 2$ non-Holden $0 \prec Q_A \preceq \sqrt{x_+} I_2$ across all 7 exponents, `138` total trials, `0` violations):**

| $p$ | $\kappa$ | Trials | `min_gap_Bside` | `max_polar_err` | `viol` |
|---:|---:|---:|---:|---:|---:|
| `1.80` | `1.125` | `21` | `-2.1561e-16` | `9.936e-12` | `0` |
| $7/4$ | `1.167` | `21` | `-1.2098e-16` | `7.112e-12` | `0` |
| $5/3$ | `1.250` | `21` | `+6.9924e-15` | `1.037e-12` | `0` |
| $3/2$ | `1.500` | `21` | `+2.9839e-11` | `8.671e-14` | `0` |
| $7/5$ | `1.750` | `18` | `+6.9605e-10` | `2.307e-13` | `0` |
| $4/3$ | `2.000` | `18` | `+1.2457e-09` | `3.706e-14` | `0` |
| $6/5$ | `3.000` | `18` | `+1.3774e-08` | `1.328e-13` | `0` |

---

## 2. Theorem 2: 4-Line Unconditional Strict Domain Positivity for ALL $\alpha, \beta \in [\frac{1}{2}, 1]$ and ALL $p \in [\frac{4}{3}, 2)$

For any $p \in [\frac{4}{3}, 2)$ ($\kappa \in (1, 2]$), any split $\alpha, \beta \in [\frac{1}{2}, 1]$ with $\alpha + \beta = \kappa$, and any pair $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$, define the Condition (A) inverse-domain superoperator on column-major $\operatorname{vec}(Y)$:
$$\mathcal{D}_\beta(A, B) \;:=\; \mathcal{D}_\beta^{(M)}(A, B) - \mathcal{D}_\beta^{(G)}(A, B), \tag{2.1}$$
$$\mathcal{D}_\beta^{(M)}(A, B) \;:=\; \Lambda\,\bigl(D_B^{1/2} M_B^{1 - 2\beta} D_B^{1/2}\bigr)^T \otimes \bigl(D_A^{1/2} M_A^{1 - 2\alpha} D_A^{1/2}\bigr), \qquad \mathcal{D}_\beta^{(G)}(A, B) \;:=\; \bigl(G_B^{1 - \beta}\bigr)^T \otimes G_A^{1 - \alpha}.$$
(Conjugating by $(D_B^{\beta - 1})^T \otimes D_A^{\alpha - 1}$ gives the equivalent $V$-coordinate form $\Lambda\, V_\beta(B^T) \otimes V_\alpha(A) - W_\beta(B^T) \otimes W_\alpha(A)$.)

> **Theorem 2 (4-Line Unconditional Strict Domain Positivity — Category I, Unconditional, Suite 2).**
> For **every** $p \in [\frac{4}{3}, 2)$ ($\kappa \in (1, 2]$), **every** $\Lambda > 2^{2\kappa - 1}$, **every** $\alpha, \beta \in [\frac{1}{2}, 1]$ with $\alpha + \beta = \kappa$ (covering ALL of Regimes I & II), **every** $n_A, n_B \ge 1$, and **every** complex Hermitian Holden pair $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$,
> $$\mathcal{D}_\beta(A, B) \;\succeq\; \frac{1}{1 + x_+(\Lambda)}\,\mathcal{D}_\beta^{(M)}(A, B) \;\succ\; 0. \tag{2.2}$$
> The constant $\frac{1}{1 + x_+(\Lambda)}$ is exact and attained on the $1\times 1$ pair $(x_+, x_+)$.

### 2.1 Complete 4-Line Proof of Theorem 2

1. Fix any $\gamma \in [\frac{1}{2}, 1]$, so $0 \le 1 - \gamma \le \frac{1}{2} \le 1$ and $0 \le 2\gamma - 1 \le 1$. By the Löwner–Heinz theorem, both $s \mapsto s^{1 - \gamma}$ and $s \mapsto s^{2\gamma - 1}$ are operator monotone on $(0, \infty)$ (including the trivial endpoints $s^0 \equiv 1$ and $s^1 = s$).
2. By Lemma 1.1 on any complex Holden block $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$, we have $G \preceq x_+ D^2$ and $M \preceq (1 + x_+) D$. Applying $s^{1 - \gamma}$ to $G \preceq x_+ D^2$ and conjugating by $D^{-1/2}$ gives $D^{-1/2} G^{1 - \gamma} D^{-1/2} \preceq x_+^{1 - \gamma} D^{1 - 2\gamma}$. Applying $s^{2\gamma - 1}$ to $M \preceq (1 + x_+) D$ and inverting (operator anti-monotone on positive definite matrices) gives $D^{1 - 2\gamma} \preceq (1 + x_+)^{2\gamma - 1} M^{1 - 2\gamma}$.
3. Chaining and conjugating by $D^{1/2}$ yields the single-block operator inequality (equivalently $M^{\gamma - \frac{1}{2}} D^{-1/2} G^{1 - \gamma} D^{-1/2} M^{\gamma - \frac{1}{2}} \preceq s_\gamma I_n$):
   $$0 \;\prec\; G^{1 - \gamma} \;\preceq\; s_\gamma\, D^{1/2} M^{1 - 2\gamma} D^{1/2}, \qquad s_\gamma \;:=\; x_+^{1 - \gamma}(1 + x_+)^{2\gamma - 1}. \tag{2.3}$$
4. Applying (2.3) to $(A, \alpha)$ and to $(B^T, \beta)$ and taking the tensor product (which preserves the Löwner order on positive operators: $0 \prec P_1 \preceq Q_1, 0 \prec P_2 \preceq Q_2 \implies P_1 \otimes P_2 \preceq Q_1 \otimes P_2 \preceq Q_1 \otimes Q_2$) yields
   $$\mathcal{D}_\beta^{(G)}(A, B) \;\preceq\; \frac{s_\alpha s_\beta}{\Lambda}\,\mathcal{D}_\beta^{(M)}(A, B).$$
   Using $\alpha + \beta = \kappa$ and $\Lambda = (1 + x_+)^{2\kappa - 1} x_+^{1 - \kappa}$ gives the exact cancellation
   $$\frac{s_\alpha s_\beta}{\Lambda} \;=\; \frac{x_+^{2 - \kappa}(1 + x_+)^{2\kappa - 2}}{(1 + x_+)^{2\kappa - 1} x_+^{1 - \kappa}} \;=\; \frac{x_+(\Lambda)}{1 + x_+(\Lambda)},$$
   whence $\mathcal{D}_\beta(A, B) \succeq \bigl(1 - \frac{x_+}{1 + x_+}\bigr)\mathcal{D}_\beta^{(M)}(A, B) = \frac{1}{1 + x_+(\Lambda)}\mathcal{D}_\beta^{(M)}(A, B) \succ 0$. On the scalar pair $(x_+, x_+)$, both inequalities in Step 2 hold with equality, attaining $\frac{1}{1 + x_+(\Lambda)}$ identically. $\blacksquare$

### 2.2 Suite 2 Verification Results (`678` Complex Pairs Across Regimes I & II, `0` Violations)

| $p$ | $m$ | $\alpha$ | $\beta$ | Pairs | `max_cA/sA` | `max_cB/sB` | `min_rel_gap` | `1/(1+xp)` | `viol` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.80` | `2` | `0.5` | `0.625` | `81` | `1.000000` | `1.000000` | `0.426496` | `0.426496` | `0` |
| $7/4$ | `2` | `0.5` | `0.667` | `81` | `1.000000` | `1.000000` | `0.430133` | `0.430133` | `0` |
| $5/3$ | `2` | `0.5` | `0.750` | `81` | `1.000000` | `1.000000` | `0.436695` | `0.436695` | `0` |
| $5/3$ | `50` | `0.5` | `0.750` | `64` | `1.000000` | `1.000000` | `0.177010` | `0.177010` | `0` |
| `1.55` | `2` | `0.5` | `0.909` | `81` | `1.000000` | `1.000000` | `0.446727` | `0.446727` | `0` |
| $3/2$ | `2` | `0.5` | `1.000` | `81` | `1.000000` | `1.000000` | `0.451248` | `0.451248` | `0` |
| $7/5$ | `2` | `1.0` | `0.750` | `64` | `1.000000` | `1.000000` | `0.460564` | `0.460564` | `0` |
| $7/5$ | `50` | `1.0` | `0.750` | `81` | `1.000000` | `1.000000` | `0.262044` | `0.262044` | `0` |
| $4/3$ | `2` | `1.0` | `1.000` | `64` | `1.000000` | `1.000000` | `0.466927` | `0.466927` | `0` |

---

## 3. Theorem 3: Exact Regime I Polar-Square Factorizations, Gold-Framed $V$-Box, $\Lambda$-Free Polar $W$-Box, 6-Square Identity, & Complete Proofs of All Closed Special Cases

For any $\kappa > 1$, $\alpha, \beta \in [\frac{1}{2}, 1]$ with $\alpha + \beta = \kappa$, $t := 2\beta - 1 \in [0, 1]$, and $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$, define the **Schur excess superoperator** and the **canonical inverse-free $Z_{\mathrm{A1}}$ completion-of-square quadratic form** on $Y \in \mathbb{C}^{n_A \times n_B}$:
$$S_\beta(A, B)[Y] \;:=\; \operatorname{Tr}\!\big(Y^* D_A^{-\beta} E_A D_A^{-\beta} Y D_B^{2\beta}\big) - \operatorname{Tr}\!\big(Y^* G_A^\alpha Y G_B^\beta\big) + \Big\langle \operatorname{vec}(D_A Y D_B),\; \mathcal{D}_\beta(A, B)^{-1} \operatorname{vec}(D_A Y D_B) \Big\rangle, \tag{3.1}$$
$$\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \;:=\; \operatorname{Tr}\!\big(Y^* D_A^{-\beta} E_A D_A^{-\beta} Y D_B^{2\beta}\big) - \operatorname{Tr}\!\big(Y^* G_A^\alpha Y G_B^\beta\big) + 2\operatorname{Re}\operatorname{Tr}\!\big((D_A Y D_B)^* Z_{\mathrm{A1}}(Y)\big) - \big\langle \operatorname{vec}(Z_{\mathrm{A1}}(Y)),\, \mathcal{D}_\beta(A, B)\operatorname{vec}(Z_{\mathrm{A1}}(Y))\big\rangle, \tag{3.2}$$
where the canonical linear trial operator is
$$Z_{\mathrm{A1}}(Y) \;:=\; \frac{1}{\Lambda}\, D_A^{-1/2} M_A^{2\alpha} D_A^{-1/2}\, Y\, D_B^{1/2} M_B^t D_B^{-1/2}. \tag{3.3}$$
By exact completion of the square on $\mathcal{D}_\beta(A, B) \succ 0$ (Theorem 2), $S_\beta(A, B)[Y] - \mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) = \|\mathcal{D}_\beta^{1/2}(\operatorname{vec}(Z_{\mathrm{A1}}(Y)) - \mathcal{D}_\beta^{-1}\operatorname{vec}(D_A Y D_B))\|_2^2 \ge 0$, so $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ is an **inverse-free sufficient certificate** for Condition (A) ($S_\beta(A, B) \succeq 0$).

In Regime I ($\alpha = \frac{1}{2}, \beta = \kappa - \frac{1}{2}, t = 2\kappa - 2 \in (0, 1]$), changing coordinates from $Y$ to $V := D_A^{1/2} Y D_B^\beta$ and passing to tensor-product notation on $\mathbb{C}^{n_A} \otimes \mathbb{C}^{n_B}$ (replacing $B \leftrightarrow B^T$) converts $S_{\kappa - 1/2}$ into
$$S_{\kappa - 1/2}^{(V)}(A, B) \;:=\; \widehat{E}_A \otimes I_{n_B} - Q_A \otimes Y_B + \bigl(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B\bigr)^{-1}. \tag{3.4}$$

> **Theorem 3 (Polar-Square Factorizations, Gold-Framed $V$-Box, $\Lambda$-Free Polar $W$-Box, 6-Square Identity, & Exact Closed Special Cases — Category I, Unconditional, Suites 3A–3C).**
> Let $\Lambda > 2^{2\kappa - 1}$ and $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$.
> 1. **Two Exact Polar-Square Decompositions of $\Lambda S_{\kappa - 1/2}^{(V)}(A, B)$ (ALL $1 < p < 2$):** Recall $A_B := D_B^{-\kappa} M_B^{\kappa - \frac{1}{2}}$, $Y_0 := I_{n_A} \otimes D_B A_B$, $\Omega_{\mathrm{trans}} := I_{n_A} \otimes M_B - Q_A \otimes \widetilde{Q}_B \succ 0$, and $S_{\mathrm{B}} := (I_{n_A} \otimes A_B)\Omega_{\mathrm{trans}}^{1/2} - Y_0 \Omega_{\mathrm{trans}}^{-1/2}$. Setting $X_{\mathrm{A1}} := (D_A^{-1} M_A) \otimes (D_B A_B M_B^{-1})$ and $S_{\mathrm{A1}} := X_{\mathrm{A1}}\Omega_{\mathrm{trans}}^{1/2} - Y_0 \Omega_{\mathrm{trans}}^{-1/2}$, both identities hold identically:
>    $$\Lambda S_{\kappa - 1/2}^{(V)}(A, B) \;=\; S_{\mathrm{B}} S_{\mathrm{B}}^* + \Lambda\bigl(\widehat{E}_A \otimes I_{n_B} - I_{n_A} \otimes \widehat{E}_B\bigr) \;=\; S_{\mathrm{A1}} S_{\mathrm{A1}}^* + \Lambda \mathcal{Q}_{\kappa - 1/2}^{(V)}(A, B), \tag{3.5}$$
>    where $\mathcal{Q}_{\kappa - 1/2}^{(V)}(A, B)$ is the **Gold-Framed $V$-Box** (zero fractional powers of $M_A$):
>    $$\mathcal{Q}_{\kappa - 1/2}^{(V)}(A, B) \;:=\; \widehat{E}_A \otimes I_{n_B} - Q_A \otimes Y_B + \frac{1}{\Lambda}\big(I_{n_A} - D_A^{-1} H_A^2 D_A^{-1}\big) \otimes W_{1, B} + \frac{1}{\Lambda^2}\big(D_A^{-1} M_A Q_A M_A D_A^{-1}\big) \otimes \big(W_{1, B} P_B W_{1, B}\big). \tag{3.6}$$
> 2. **Exact $\Lambda$-Free Polar $W$-Box & Exact 6-Square Representation (ALL $1 < p < 2$):** Under the invertible congruence $T_{WV} := D_A \otimes D_B^{t/2}$ (corresponding to $V = D_A W D_B^{t/2}$, i.e., $Y = D_A^{1/2} W D_B^{-1/2}$), we have the exact **$\Lambda$-free identity**
>    $$\Lambda\, T_{WV}^*\, \mathcal{Q}_{\kappa - 1/2}^{(V)}(A, B)\, T_{WV} \;=\; \mathcal{Q}_{\kappa - 1/2}^{(W)}(A, B), \tag{3.7}$$
>    where
>    $$\begin{aligned}
>    \mathcal{Q}_{\kappa - 1/2}^{(W)}(A, B) \;:=\;\; &\Bigl[D_A^{\frac{1 - t}{2}}\bigl(Q_A M_A^{1 + t} Q_A - M_A^{1 + t}\bigr) D_A^{\frac{1 - t}{2}}\Bigr] \otimes D_B^t \;+\; (D_A^2 - H_A^2) \otimes M_B^t \\
>    &+\; (M_A Q_A M_A) \otimes \Bigl(M_B^{\frac{t - 1}{2}} \widetilde{Q}_B M_B^{\frac{t - 1}{2}}\Bigr) \;-\; (D_A Q_A D_A) \otimes \Bigl(D_B^{-1} M_B^{\frac{1 + t}{2}} \widetilde{Q}_B M_B^{\frac{1 + t}{2}} D_B^{-1}\Bigr).
>    \end{aligned} \tag{3.8}$$
>    Moreover, $\mathcal{Q}_{\kappa - 1/2}^{(W)}(A, B)$ admits the exact **6-Square Decomposition**
>    $$\mathcal{Q}_{\kappa - 1/2}^{(W)}(A, B) \;=\; F_0^* F_0 - F_1^* F_1 - F_2^* F_2 + F_3^* F_3 + F_4^* F_4 - F_5^* F_5, \tag{3.9}$$
>    with $F_0 := \sqrt{\Lambda}\, G_A^{\kappa/2} D_A^{-t/2} \otimes D_B^{t/2}$, $F_1 := \sqrt{\Lambda}\, G_A^{\frac{\kappa - 1}{2}} D_A^{1 - t/2} \otimes D_B^{t/2}$, $F_2 := \sqrt{\Lambda}\, G_A^{1/4} D_A^{1/2} \otimes G_B^{\beta/2} D_B^{-1/2}$, $F_3 := \Lambda^{-1/2} G_A^{1/4} D_A^{-1/2} M_A \otimes G_B^{\frac{1 - \beta}{2}} D_B^{-1/2} M_B^t$, $F_4 := D_A \otimes M_B^{t/2}$, and $F_5 := H_A \otimes M_B^{t/2}$.
> 3. **Complete Unconditional Proofs of ALL Closed Special Cases:**
>    - **(3a) Endpoint $t = 0$ ($\beta = \frac{1}{2}$, $\alpha = \kappa - \frac{1}{2}$, ALL $\kappa > 1$, arbitrary non-Holden $B \succ 0$):** $\mathcal{Q}_{1/2}(Y, Z_{\mathrm{A1}}) \equiv 0$ identically.
>    - **(3b) Endpoint $t = 1$ ($\beta = 1$, $\alpha = \kappa - 1$, ALL $\kappa > 1$, arbitrary non-Holden $(D_B, H_B) \succ 0$):** Exact intertwining-commutator 1-square:
>      $$\mathcal{Q}_1(Y, Z_{\mathrm{A1}}) \;=\; \Big\|\,\Lambda^{-1} G_A^{1 - \kappa/2} D_A^{-1/2} M_A^{2\kappa - 2} D_A^{1/2}\,\big[\,X_A(D_A^{-1} Y D_B) - (D_A^{-1} Y D_B) X_B\,\big]\,\Big\|_F^2 \;\ge\; 0. \tag{3.10}$$
>      In particular, Condition (A) holds unconditionally at BOTH **$p = \frac{3}{2}$** ($\kappa = \frac{3}{2}, \alpha = \frac{1}{2}, \beta = 1$) and **$p = \frac{4}{3}$** ($\kappa = 2, \alpha = 1, \beta = 1$), without using Holden on $B$, and $\ker \mathcal{Q}_1(A, B) = \{Y : X_A(D_A^{-1} Y D_B) = (D_A^{-1} Y D_B) X_B\}$ (giving $\dim \ker \mathcal{Q}_1(A, A) = n_A$ whenever $X_A$ has simple spectrum).
>    - **(3c) Diagonal Rigidity (ALL $\kappa > 1$, ALL $\beta \in [\frac{1}{2}, 1]$, ALL $n \ge 1$):** Whenever $A = B$, we have $Z_{\mathrm{A1}}(I_n) = G_A^{\kappa - 1}$, $\mathcal{D}_\beta(A, A)[G_A^{\kappa - 1}] = D_A^2$, and $\mathcal{Q}_\beta(I_n, Z_{\mathrm{A1}}(I_n)) = 0$ unconditionally for all $\kappa > 1$ (equivalently, in tensor-product $(L \otimes R)$ coordinates, $\mathcal{Q}_{\kappa - 1/2}^{(W)}(A, A^T)[\operatorname{vec}_{\mathrm{row}}(I_n)] = 0$, with $A^T = A$ whenever $A$ is real symmetric); hence $Z_{\mathrm{A1}}(I_n) = G_A^{\kappa - 1} = \mathcal{D}_\beta(A, A)^{-1}(D_A^2) = Z_{\mathrm{opt}}(I_n)$ whenever $\mathcal{D}_\beta(A, A) \succ 0$ (unconditional on $\kappa \in (1, 2]$ by Theorem 2).
>    - **(3d) Arbitrary-Dimension Commuting / Normal Holden Blocks (ALL $\kappa > 1$, ALL $\Lambda \ge 2^{2\kappa - 1}$, ALL $\beta \in [\frac{1}{2}, 1]$):** Whenever $[D_A, H_A] = 0$ and $[D_B, H_B] = 0$ ($n_A, n_B \ge 1$ arbitrary), $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ for all $Y \in \mathbb{C}^{n_A \times n_B}$. Moreover, at $p = \frac{5}{3}$ ($\kappa = \frac{5}{4}, \alpha = \frac{1}{2}, \beta = \frac{3}{4}$), setting $a := x_A^{1/4}$, $b := x_B^{1/4}$, $u := (1 + x_A)^{1/2}$, $v := (1 + x_B)^{1/2}$ (so $a u^{-3} = b v^{-3} = \Lambda^{-1}$), the scalar form satisfies the explicit 5-square polynomial identity
>      $$u^4\, q(x_A, x_B;\, \tfrac{1}{2}) \;=\; (v - u)^2\Big(a^5 u^2 + a^2 b^3 u^2 + a^3 b^2 v^2 + a^4 b u v + a^3 u v (b - a)^2\Big) \;\ge\; 0. \tag{3.11}$$

### 3.1 Complete Proof of Theorem 3

1. **Proof of (1):** The first equality in (3.5) is an immediate rearrangement of Theorem 1(3) (eq. (1.7)) since $S_{\kappa - 1/2}^{(V)}(A, B) = \mathcal{K}_{1/2}(Q_A, B; 0) - (\sigma_+ I_{n_A} - \widehat{E}_A) \otimes I_{n_B}$. For the second equality, expand $S_{\mathrm{A1}} S_{\mathrm{A1}}^* = X_{\mathrm{A1}} \Omega_{\mathrm{trans}} X_{\mathrm{A1}}^* - (X_{\mathrm{A1}} Y_0^* + Y_0 X_{\mathrm{A1}}^*) + Y_0 \Omega_{\mathrm{trans}}^{-1} Y_0^*$:
   - $Y_0 \Omega_{\mathrm{trans}}^{-1} Y_0^* = \Lambda(\Lambda I_{n_A} \otimes W_{1, B}^{-1} - Q_A \otimes P_B)^{-1}$ by (1.9);
   - Since $(D_B A_B) M_B^{-1} (D_B A_B)^* = D_B^{1 - \kappa} M_B^{2\kappa - 2} D_B^{1 - \kappa} = W_{1, B}$, we have
     $$X_{\mathrm{A1}}(I_{n_A} \otimes M_B) X_{\mathrm{A1}}^* - (X_{\mathrm{A1}} Y_0^* + Y_0 X_{\mathrm{A1}}^*) \;=\; \big(D_A^{-1} M_A^2 D_A^{-1} - D_A^{-1} M_A - M_A D_A^{-1}\big) \otimes W_{1, B} \;=\; -\big(I_{n_A} - D_A^{-1} H_A^2 D_A^{-1}\big) \otimes W_{1, B},$$
     using $M_A^2 - D_A M_A - M_A D_A = (D_A + H_A)^2 - D_A(D_A + H_A) - (D_A + H_A) D_A = H_A^2 - D_A^2$;
   - Using $\widetilde{Q}_B = \Lambda^{-1} (D_B A_B)^* P_B (D_B A_B)$, we get $(D_B A_B) M_B^{-1} \widetilde{Q}_B M_B^{-1} (D_B A_B)^* = \Lambda^{-1} W_{1, B} P_B W_{1, B}$, so $-X_{\mathrm{A1}}(Q_A \otimes \widetilde{Q}_B) X_{\mathrm{A1}}^* = -\Lambda^{-1}(D_A^{-1} M_A Q_A M_A D_A^{-1}) \otimes (W_{1, B} P_B W_{1, B})$.
   Subtracting $S_{\mathrm{A1}} S_{\mathrm{A1}}^*$ from $\Lambda S_{\kappa - 1/2}^{(V)}(A, B)$ leaves $\Lambda \mathcal{Q}_{\kappa - 1/2}^{(V)}(A, B)$ verbatim.
2. **Proof of (2):** Conjugate each of the four terms of $\Lambda \mathcal{Q}_{\kappa - 1/2}^{(V)}$ by $T_{WV} = D_A \otimes D_B^{t/2}$ ($t = 2\kappa - 2$):
   - *Term 1:* $D_A \widehat{E}_A D_A = D_A^{-t/2} E_A D_A^{-t/2}$. From (0.1), $G_A^{\kappa - 1} = \Lambda^{-1} D_A^{-1/2} M_A^{1 + t} D_A^{-1/2}$, so $G_A^\kappa = G_A^{1/2} G_A^{\kappa - 1} G_A^{1/2} = \Lambda^{-1} D_A^{1/2} Q_A M_A^{1 + t} Q_A D_A^{1/2}$ and $D_A G_A^{\kappa - 1} D_A = \Lambda^{-1} D_A^{1/2} M_A^{1 + t} D_A^{1/2}$. Hence $\Lambda D_A \widehat{E}_A D_A = D_A^{\frac{1 - t}{2}}(Q_A M_A^{1 + t} Q_A - M_A^{1 + t}) D_A^{\frac{1 - t}{2}}$, tensored with $D_B^t$.
   - *Term 2:* $D_A(I_{n_A} - D_A^{-1} H_A^2 D_A^{-1}) D_A = D_A^2 - H_A^2$, tensored with $D_B^{t/2} W_{1, B} D_B^{t/2} = M_B^t$.
   - *Term 3:* $D_A(D_A^{-1} M_A Q_A M_A D_A^{-1}) D_A = M_A Q_A M_A$, tensored with $\Lambda^{-1} D_B^{t/2} W_{1, B} P_B W_{1, B} D_B^{t/2} = M_B^{\frac{t - 1}{2}} \widetilde{Q}_B M_B^{\frac{t - 1}{2}}$ (since $D_B^{t/2} W_{1, B} = M_B^t D_B^{1 - \kappa}$ and $\Lambda \widetilde{Q}_B = M_B^{\frac{1 + t}{2}} D_B^{1 - \kappa} P_B D_B^{1 - \kappa} M_B^{\frac{1 + t}{2}}$).
   - *Term 4:* $-D_A Q_A D_A$, tensored with $\Lambda D_B^{t/2} Y_B D_B^{t/2} = (D_B^{t/2} A_B)\widetilde{Q}_B (D_B^{t/2} A_B)^* = D_B^{-1} M_B^{\frac{1 + t}{2}} \widetilde{Q}_B M_B^{\frac{1 + t}{2}} D_B^{-1}$ (using $\Lambda Y_B = A_B \widetilde{Q}_B A_B^*$ and $D_B^{t/2} A_B = D_B^{-1} M_B^{\frac{1 + t}{2}}$).
   This proves (3.7)–(3.8). For (3.9), direct expansion gives $F_0^* F_0 - F_1^* F_1 = \Lambda D_A^{-t/2} E_A D_A^{-t/2} \otimes D_B^t$ (Term 1), $F_4^* F_4 - F_5^* F_5 = (D_A^2 - H_A^2) \otimes M_B^t$ (Term 2), $F_3^* F_3 = \Lambda^{-1}(M_A Q_A M_A) \otimes (M_B^t D_B^{-1/2} G_B^{1 - \beta} D_B^{-1/2} M_B^t)$ (Term 3), and $-F_2^* F_2 = -\Lambda(D_A Q_A D_A) \otimes (D_B^{-1/2} G_B^\beta D_B^{-1/2})$ (Term 4, using $\frac{t}{2} - \beta = -\frac{1}{2}$).
3. **Proof of (3):**
   - **(3a) $t = 0$ ($\beta = \frac{1}{2}$, $\alpha = \kappa - \frac{1}{2}$):** The four $B$-side operators of $\mathcal{Q}_{1/2}(Y, Z_{\mathrm{A1}})$ collapse to $R_1 = D_B$, $R_2 = G_B^{1/2}$, $R_3 = D_B$, and $R_4 = (D_B^{1/2} D_B^{-1/2}) G_B^{1/2} (D_B^{-1/2} D_B^{1/2}) = G_B^{1/2}$. On $A$, $L_1 + L_3 = D_A^{-1/2} E_A D_A^{-1/2} + \Lambda^{-1} D_A^{-1/2}(D_A M_A^{2\kappa - 1} + M_A^{2\kappa - 1} D_A - M_A^{2\kappa}) D_A^{-1/2} = 0$ by (1.8) and $[E_A, D_A] = 0$, while $L_4 - L_2 = \Lambda^{-2} D_A^{-1/2} M_A^{2\kappa - 1} D_A^{-1/2} G_A^{\frac{3}{2} - \kappa} D_A^{-1/2} M_A^{2\kappa - 1} D_A^{-1/2} - G_A^{\kappa - \frac{1}{2}} = G_A^{\kappa - 1} G_A^{\frac{3}{2} - \kappa} G_A^{\kappa - 1} - G_A^{\kappa - \frac{1}{2}} = 0$ by (0.1). Hence $\mathcal{Q}_{1/2} \equiv 0$.
   - **(3b) $t = 1$ ($\beta = 1$, $\alpha = \kappa - 1$):** Set $F_0 Y := G_A^{\kappa/2} D_A^{-1} Y D_B$ and $F_3 Y := \Lambda^{-1} G_A^{1 - \kappa/2} D_A^{-1/2} M_A^{2\kappa - 2} D_A^{-1/2} Y D_B^{1/2} M_B D_B^{-1/2}$. Using $D_A^{-1} E_A D_A^{-1} = D_A^{-1} G_A^\kappa D_A^{-1} - G_A^{\kappa - 1}$, $D_B^2 + G_B = D_B^{1/2} M_B D_B^{1/2}$, and $G_A^{\kappa - 1} = \Lambda^{-1} D_A^{-1/2} M_A^{2\kappa - 1} D_A^{-1/2}$ from (0.1) on $A$ only, the four terms of $\mathcal{Q}_1(Y, Z_{\mathrm{A1}})$ combine to
     $$\|F_0 Y\|_F^2 + \frac{1}{\Lambda}\operatorname{Tr}\!\Big(Y^* D_A^{-1/2}\bigl(D_A M_A^{2\kappa - 2} + M_A^{2\kappa - 2} D_A - 2 M_A^{2\kappa - 1}\bigr) D_A^{-1/2} Y D_B^{1/2} M_B D_B^{1/2}\Big) + \|F_3 Y\|_F^2.$$
     Meanwhile, using $D_A^{-1} G_A D_A^{-1/2} = D_A^{-1/2} H_A = D_A^{-1/2}(M_A - D_A)$, the inner product $\langle F_0 Y, F_3 Y\rangle_F = \Lambda^{-1}\operatorname{Tr}(Y^* D_A^{-1} G_A D_A^{-1/2} M_A^{2\kappa - 2} D_A^{-1/2} Y D_B^{1/2} M_B D_B^{1/2})$ satisfies $-2\operatorname{Re}\langle F_0 Y, F_3 Y\rangle_F = \Lambda^{-1}\operatorname{Tr}(Y^* D_A^{-1/2}(D_A M_A^{2\kappa - 2} + M_A^{2\kappa - 2} D_A - 2 M_A^{2\kappa - 1}) D_A^{-1/2} Y D_B^{1/2} M_B D_B^{1/2})$, proving $\mathcal{Q}_1(Y, Z_{\mathrm{A1}}) = \|F_0 Y - F_3 Y\|_F^2$. Finally, substituting $G_A^{\kappa/2} D_A^{-1} = G_A^{1 - \kappa/2} G_A^{\kappa - 1} D_A^{-1} = \Lambda^{-1} G_A^{1 - \kappa/2} D_A^{-1/2} M_A^{2\kappa - 1} D_A^{-3/2}$ and $D^{-1/2} M D^{-1/2} = I + X$ gives
     $$F_0 Y - F_3 Y \;=\; \Lambda^{-1} G_A^{1 - \kappa/2} D_A^{-1/2} M_A^{2\kappa - 2} D_A^{1/2}\Big[\,(I_{n_A} + X_A)(D_A^{-1} Y D_B) - (D_A^{-1} Y D_B)(I_{n_B} + X_B)\,\Big],$$
     cancelling $I_{n_A}(D_A^{-1} Y D_B) - (D_A^{-1} Y D_B) I_{n_B} = 0$ and proving (3.10). Since the prefactor $C_A := \Lambda^{-1} G_A^{1 - \kappa/2} D_A^{-1/2} M_A^{2\kappa - 2} D_A^{1/2}$ is invertible, $Y \in \ker \mathcal{Q}_1(A, B) \iff X_A(D_A^{-1} Y D_B) = (D_A^{-1} Y D_B) X_B$.
   - **(3c) Diagonal Rigidity:** Setting $A = B$ and $Y = I_n$, (3.3) yields $Z_{\mathrm{A1}}(I_n) = \Lambda^{-1} D_A^{-1/2} M_A^{2\alpha + t} D_A^{-1/2} = \Lambda^{-1} D_A^{-1/2} M_A^{2\kappa - 1} D_A^{-1/2} = G_A^{\kappa - 1}$ by (0.1). Applying $\mathcal{D}_\beta(A, A)$ gives $\Lambda D_A^{1/2} M_A^{1 - 2\alpha} D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2} M_A^{-t} D_A^{1/2} - G_A^{1 - \alpha} G_A^{\kappa - 1} G_A^{1 - \beta} = D_A^{1/2} M_A D_A^{1/2} - G_A = D_A^2 = D_A I_n D_A$ unconditionally for all $\kappa > 1$, hence $Z_{\mathrm{A1}}(I_n) = Z_{\mathrm{opt}}(I_n)$ whenever $\mathcal{D}_\beta(A, A) \succ 0$ (unconditional on $\kappa \in (1, 2]$ by Theorem 2). Plugging into (3.2) yields $\operatorname{Tr}(D_A^{-2\beta} E_A D_A^{2\beta}) - \operatorname{Tr}(G_A^\kappa) + \operatorname{Tr}(D_A^2 G_A^{\kappa - 1}) = \operatorname{Tr}(E_A - G_A^\kappa + D_A G_A^{\kappa - 1} D_A) = 0$ by $[E_A, D_A] = 0$.
   - **(3d) Arbitrary-Dimension Commuting / Normal Holden Blocks:** When $[D_A, H_A] = 0$ and $[D_B, H_B] = 0$, simultaneous diagonalization reduces $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}})$ to a sum of positive weights times the scalar form $q(x_A, x_B; t)$ over $(x_A, x_B) \in \{x_-, x_+\}^2$. Diagonal pairs $x_A = x_B$ vanish by (3c). For $x_A \neq x_B$, set $s := x_B / x_A > 0$, $\ell := \ln s$, $\theta := \frac{\kappa - 1}{2\kappa - 1} \in (0, \frac{1}{2})$, and $w := \frac{1 + x_B}{1 + x_A} = s^\theta$ (by Holden's equation). Substituting $\Lambda = (1 + x_A)^{2\kappa - 1} x_A^{1 - \kappa}$ into $q(x_A, x_B; t)$ gives the exact identity
     $$\frac{q(x_A, x_B;\, t)}{x_A^{\kappa - 1} w^t} \;=\; h(t) \;:=\; (1 - x_A)\bigl(1 - e^{-\theta t \ell}\bigr) - 2 x_A e^{\frac{1}{2}\ell}\sinh\!\Big(\bigl(\tfrac{1}{2} - \theta\bigr) t \ell\Big). \tag{3.12}$$
     Since $\Lambda \ge 2^{2\kappa - 1}$, we have $0 < x_- < 1 \le x_+$.
     - *Case 1 ($x_A = x_- < 1 \le x_+ = x_B$, so $\ell > 0$):* Differentiating twice gives
       $$h''(t) \;=\; -(1 - x_A)(\theta \ell)^2 e^{-\theta t \ell} - 2 x_A e^{\frac{1}{2}\ell}\bigl((\tfrac{1}{2} - \theta)\ell\bigr)^2 \sinh\!\Big(\bigl(\tfrac{1}{2} - \theta\bigr) t \ell\Big) \;\le\; 0 \qquad \forall t \in [0, 1].$$
       Hence $h$ is concave on $[0, 1]$, with $h(0) = 0$ by (3a) and $h(1) \ge 0$ by (3b), proving $h(t) \ge t h(1) \ge 0$ for all $t \in [0, 1]$.
     - *Case 2 ($x_A = x_+ \ge 1 > x_- = x_B$, so $\ell < 0$):* Here $1 - x_A \le 0$ and $1 - e^{-\theta t \ell} \le 0$, so $(1 - x_A)(1 - e^{-\theta t \ell}) \ge 0$; likewise $\sinh((\frac{1}{2} - \theta) t \ell) \le 0$, so $-2 x_A e^{\frac{1}{2}\ell}\sinh((\frac{1}{2} - \theta) t \ell) \ge 0$. Both terms are individually non-negative for all $t \ge 0$.
     Finally, at $p = \frac{5}{3}$ ($\kappa = \frac{5}{4}, t = \frac{1}{2}$), setting $b = a z^3$, $v = u z$ ($z > 0$) gives $a^4 = (z^2 - 1)/(z^{12} - z^2)$ from $v^2 - u^2 = b^4 - a^4$, and algebraic expansion (verified identically in SymPy Suite 3C) yields both (3.11) and the explicit positive $z$-SOS fraction $x_A^{-1/4} q = (z - 1)^2 (z^9 + z^8 + z(z^3 - 1)^2 + z^4 + 1) / [z^2 (z^8 + z^6 + z^4 + z^2 + 1)] \ge 0$. $\blacksquare$

### 3.2 Suite 3 Verification Results (Verbatim from Fresh Run)

**Suite 3A (`60`-dps `mpmath` certification on `RG3 x RG3` across `{7/4, 5/3, 3/2}`):**

| $p$ | `inv_polar` | `Bside_sq` | `A1_sq` | `W_vs_V` | `6sq_err` | `diag_Z` | `diag_Q0` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $7/4$ | `2.90e-56` | `1.02e-54` | `4.75e-56` | `1.10e-58` | `1.10e-58` | `5.50e-57` | `1.92e-61` |
| $5/3$ | `6.50e-59` | `1.38e-57` | `5.44e-58` | `6.33e-61` | `9.73e-61` | `4.63e-60` | `6.45e-63` |
| $3/2$ | `8.37e-60` | `2.71e-59` | `8.91e-60` | `1.96e-61` | `1.25e-61` | `7.07e-62` | `6.37e-63` |

**Suite 3B (Complex non-commuting $A \neq B$ (`c2 x c3`) verification of Polar-Square, $\Lambda$-Free $W$-box, $t = 0$, & $t = 1$ intertwining-commutator square):**

| $p$ | `err_inv` | `err_Bside` | `err_A1` | `err_WV` | `err_t0` | `err_t1_sq` |
|---:|---:|---:|---:|---:|---:|---:|
| `1.80` | `5.61e-11` | `3.44e-11` | `4.33e-11` | `1.99e-16` | `2.20e-17` | `4.75e-16` |
| $7/4$ | `9.37e-13` | `2.55e-13` | `6.87e-13` | `6.64e-17` | `2.32e-17` | `1.91e-16` |
| $5/3$ | `6.97e-14` | `1.20e-13` | `4.54e-14` | `4.80e-16` | `1.76e-16` | `1.31e-16` |
| `1.55` | `1.68e-14` | `1.45e-14` | `7.19e-15` | `3.59e-16` | `1.87e-16` | `6.26e-17` |
| $3/2$ | `1.58e-14` | `1.32e-14` | `6.86e-15` | `4.20e-16` | `7.64e-17` | `5.24e-17` |

**Suite 3C (Exact SymPy certification — `4/4` identically `0`):**
- `SymPy u^2*Q - 2-term identity == 0`
- `SymPy u^4*Q - 5-square identity (on Holden curve) == 0`
- `SymPy xA^(-1/4)*Q - explicit z-SOS fraction == 0`
- `SymPy h''(t) exact concavity formula diff == 0`

---

## 4. Theorem 4: Regime I Single-Operator $W = Q$ RG-Forced Majorant & Shifted Compressed Pick-Function Theorem

Let $B_r = (D_r, H_r) \in \mathcal{H}_p^{(r)}(\Lambda_r)$ be an irreducible real symmetric rank-$r$ $\mathrm{RG}_r$ block at $(p, m)$ ($d_0 = 1$, $\sigma_+ I_r - \widehat{E}_r = c_r e_0 e_0^T$ with $c_r := \frac{m}{m - 1}\sigma_+(\Lambda_r) > 0$), with spectral decomposition $X_r = \sum_{k=1}^r x_k v_k v_k^T$ and weights $w_k := v_{k, 0}^2 > 0$ ($\sum_{k=1}^r w_k = 1$). Recall the primal kernel $K_{\mathrm{pri}, x}(B_r; 0) := \sigma_+ I_r - x\, U_{\kappa - 1}(B_r) + (\frac{\Lambda_r}{1 + x} V_{\kappa - 1}(B_r) - W_{\kappa - 1}(B_r))^{-1}$ and the dual kernel $\widetilde{K}_{\mathrm{dual}, q}^{(p)}(B_r; \delta) := (\sigma_+ + \delta) I_r - q\, Y_{B_r} + (\Lambda_r W_{1, B_r}^{-1} - q\, P_{B_r})^{-1}$, together with the **compressed Pick function** on $[0, \sqrt{x_+(\Lambda_r)}]$:
$$F_r^{(p)}(q;\, \delta) \;:=\; \Big\langle e_0,\, \widetilde{K}_{\mathrm{dual}, q}^{(p)}(B_r;\, \delta)^{-1} e_0 \Big\rangle \;>\; 0, \qquad g_r(q;\, \delta) \;:=\; F_r^{(p)}(q;\, \delta)^{-1}. \tag{4.1}$$

> **Theorem 4 (RG-Forced Single-Operator Formula & Shifted Compressed Pick Majorization — Category I Analytic Core, Suites 4A–4B).**
> 1. **Exact RG-Forced Single-Operator Uniqueness & Inversion Identity:** Let $W = \sum_{j=1}^r \mu_j u_j u_j^T$ be any real symmetric $r\times r$ matrix with distinct eigenvalues $\mu_1, \dots, \mu_r$ such that $u_{j, 0} \neq 0$ and $\langle u_j, D_r^\kappa v_k\rangle \neq 0$ for all $1 \le j, k \le r$. Assume $K_{\mathrm{pri}, x_k}(B_r; 0)$ is invertible and satisfies the RG $e_0$-eigenvector equation $K_{\mathrm{pri}, x_k}(B_r; 0)^{-1} e_0 = \frac{1}{c_r v_{k, 0}} D_r^\kappa v_k$ for every $k = 1, \dots, r$. Then a family of operators $f_k^{(W)}(W) = \sum_{j=1}^r f_k^{(W)}(\mu_j) u_j u_j^T$ diagonal in the $W$-eigenbasis satisfies the exact RG-saturation condition $f_k^{(W)}(W)^{-1} e_0 = K_{\mathrm{pri}, x_k}(B_r; 0)^{-1} e_0$ for all $k$ **if and only if**
>    $$f_k^{(W)}(\mu_j) \;=\; \frac{c_r\, u_{j, 0}\, v_{k, 0}}{\langle u_j, D_r^\kappa v_k\rangle} \qquad (1 \le j, k \le r), \tag{4.2}$$
>    and this forced family automatically satisfies the exact matrix inversion identity
>    $$c_r \sum_{k=1}^r w_k\, f_k^{(W)}(W)^{-1} \;=\; I_r. \tag{4.3}$$
> 2. **4-Line Conditional Shifted Compressed Pick Majorization (Regime I):** Fix $p \in [\frac{3}{2}, 2)$, $\Lambda > 2^{2\kappa - 1}$, a real symmetric block $B_r = \mathrm{RG}_r(\Lambda) \in \mathcal{H}_p^{(r)}(\Lambda)$, and any complex Holden block $A \in \mathcal{H}_p^{(n_A)}(\Lambda)$. Define the exact shift threshold $\delta_{\mathrm{req}}(A) := \max(0, \lambda_{\max}(\widehat{E}_A) - \sigma_+(\Lambda))$. If Condition (A) holds for $(A, B_r)$, i.e. $S_{\kappa - 1/2}(A, B_r) \succeq 0$ (domain positivity $\mathcal{D}_{\kappa - 1/2}(A, B_r) \succ 0$ being already unconditional by Theorem 2), then for every $\delta > \delta_{\mathrm{req}}(A)$ (and also $\delta = 0$ whenever $\lambda_{\max}(\widehat{E}_A) < \sigma_+(\Lambda)$),
>    $$g_r(Q_A;\, \delta) \;\succeq\; \bigl(\sigma_+(\Lambda) + \delta\bigr) I_{n_A} - \widehat{E}_A. \tag{4.4}$$
>    In particular, at fixed $\Lambda = \Lambda_*(m)$ (where $c_{\mathrm{cont}}^{(p)}(\Lambda) = \frac{m}{m - 1}\sigma_+(\Lambda)$), if Condition (A) holds for $(A, \mathrm{RG}_r(\Lambda))$ and Condition (B) holds in the uniform upper-bound form $\limsup_{r \to \infty}\sup_{q \in [0, \sqrt{x_+(\Lambda)}]} g_r(q; \delta) \le \frac{m}{m - 1}(\sigma_+(\Lambda) + \delta)$ for every $\delta > 0$ (note that while $g_r(q; 0) \to c_* = \frac{m}{m - 1}\sigma_+(\Lambda)$ flattens to a constant at $\delta = 0$, for $\delta > 0$ the limit is strictly non-constant in $q$ and only this uniform upper bound is required), then applying (4.4) at fixed $\Lambda$ and taking $r \to \infty$ gives $\frac{m}{m - 1}(\sigma_+(\Lambda) + \delta) I_{n_A} \succeq (\sigma_+(\Lambda) + \delta) I_{n_A} - \widehat{E}_A$; sending $\delta \downarrow \delta_{\mathrm{req}}(A)$ yields $\mathcal{R}_p^{\mathrm{cap}}(A) \le \frac{m}{m - 1}$ and hence the full MI-20 Regime I upper bound $C_p^{\mathbb{C}}(m) \le C_{\mathrm{cont}}^{(p)}(m)$.

### 4.1 Complete Proof of Theorem 4

1. **Proof of (1):** Expanding $f_k^{(W)}(W)^{-1} e_0 = \sum_{j=1}^r f_k^{(W)}(\mu_j)^{-1} u_{j, 0} u_j$ and taking inner products with $u_j$ equates $f_k^{(W)}(\mu_j)^{-1} u_{j, 0} = \frac{1}{c_r v_{k, 0}} \langle u_j, D_r^\kappa v_k\rangle$, which is equivalent to (4.2) since $u_{j, 0}, v_{k, 0}, \langle u_j, D_r^\kappa v_k\rangle \neq 0$. For (4.3), the $j$-th eigenvalue of $c_r \sum_{k=1}^r w_k f_k^{(W)}(W)^{-1}$ (with $w_k = v_{k, 0}^2$) is
   $$c_r \sum_{k=1}^r v_{k, 0}^2\,\frac{\langle u_j, D_r^\kappa v_k\rangle}{c_r u_{j, 0} v_{k, 0}} \;=\; \frac{1}{u_{j, 0}}\Big\langle u_j,\, D_r^\kappa\Big(\sum_{k=1}^r v_{k, 0} v_k\Big)\Big\rangle \;=\; \frac{\langle u_j, D_r^\kappa e_0\rangle}{u_{j, 0}} \;=\; \frac{d_0^\kappa u_{j, 0}}{u_{j, 0}} \;=\; 1,$$
   using $\sum_{k=1}^r (v_k v_k^T) e_0 = e_0$ and $d_0 = 1$.
2. **Proof of (2):** For any $\delta > \delta_{\mathrm{req}}(A)$ (or $\delta = 0$ if $\lambda_{\max}(\widehat{E}_A) < \sigma_+$), the operator $B_\delta(A) := (\sigma_+ + \delta) I_{n_A} - \widehat{E}_A$ is strictly positive definite. By Condition (A), $\mathcal{K}_{1/2}(A, B_r; \delta) = B_\delta(A) \otimes I_r + S_{\kappa - 1/2}^{(V)}(A, B_r) \succeq B_\delta(A) \otimes I_r \succ 0$ (since $B_r$ is real symmetric, $B_r^T = B_r$). Inverting (operator anti-monotone on positive definite matrices) and compressing by $I_{n_A} \otimes e_0$ gives
   $$B_\delta(A)^{-1} \;\succeq\; (I_{n_A} \otimes e_0^*)\,\mathcal{K}_{1/2}(A, B_r;\, \delta)^{-1}\,(I_{n_A} \otimes e_0) \;=\; F_r^{(p)}(Q_A;\, \delta) \;\succ\; 0,$$
   where the equality follows immediately by diagonalizing $Q_A = \sum_{j=1}^{n_A} q_j w_j w_j^*$ (since $\mathcal{K}_{1/2}(A, B_r; \delta)$ depends on $A$ exclusively through $Q_A$, with $\operatorname{spec}(Q_A) \subset (0, \sqrt{x_+}]$ by Lemma 1.1). Inverting both positive definite sides proves $g_r(Q_A; \delta) = F_r^{(p)}(Q_A; \delta)^{-1} \succeq B_\delta(A) = (\sigma_+ + \delta) I_{n_A} - \widehat{E}_A$. $\blacksquare$

### 4.2 Suite 4 Empirical & Numerical Certification (Category II / III)

**Suite 4A (`RG4` single-operator majorant $\min_k \lambda_{\min}(f_k^{(W)}(W) - K_{\mathrm{pri}, x_k})$ at $m = 2$ — identifying $W = Q$ as the UNIQUE survivor across all of Regime I):**

| $p$ | `inv_err(Q)` | `W=Q` | `W=Z` | `W=H` | `W=X` | `W=M` | `W=G` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $7/4$ | `5.55e-16` | `+1.124e-15` | `-5.887e-01` | `+1.291e-15` | `-1.298e-02` | `-6.759e-01` | `+1.312e-15` |
| $5/3$ | `1.07e-15` | `-4.996e-16` | `-7.059e-01` | `-5.551e-16` | `-2.804e-02` | `-6.607e+00` | `-4.195e-16` |
| `1.55` | `8.01e-16` | `-8.500e-16` | `-4.977e-01` | `-1.794e-02` | `-3.926e-02` | `-1.533e+00` | `-3.574e+00` |
| $7/5$ | `7.23e-16` | `-7.616e-03` | `-4.126e-01` | `-7.896e-02` | `-2.248e-02` | `-4.256e+00` | `-1.042e+00` |

Here $Z := D^{-1/2} M^{1/2} D^{-1/2}$. While $Z, X, M$ fail throughout Regime I and $H, G$ break down at $p = 1.55$, **$W = Q$ survives across ALL of Regime I** (down to machine precision `<= 8.500e-16`) before flipping strictly negative in Regime II (`7/5: -7.616e-03`), independently explaining why $Q_A$ is the canonical single-operator Regime I coordinate.

**Suite 4B (Compressed Pick function $g_r(q; \delta)$ flatness on $[0, \sqrt{x_+}]$ & shifted majorization $g_4(Q_A; \delta) \succeq (\sigma_+ + \delta) I_A - \widehat{E}_A$ at $\delta = \delta_{\mathrm{req}}(A) + 10^{-8}$ [or $0$ when $\delta_{\mathrm{req}} = 0$], `0` violations):**

| $p$ | $r$ | `c_r` | `sup|g_r-c_r|` | `min(g_r(Q_A;d)-(sig+d-Eh))` | `viol` |
|---:|---:|---:|---:|---:|---:|
| $7/4$ | `2` | `0.6809090` | `6.3881e-06` | *(r=4 pool check below)* | `0` |
| $7/4$ | `3` | `0.6809090` | `1.5156e-07` | *(r=4 pool check below)* | `0` |
| $7/4$ | `4` | `0.6809090` | `6.1869e-09` | `+0.0000e+00` | `0` |
| $5/3$ | `2` | `0.6179552` | `9.6683e-05` | *(r=4 pool check below)* | `0` |
| $5/3$ | `3` | `0.6179552` | `5.2841e-06` | *(r=4 pool check below)* | `0` |
| $5/3$ | `4` | `0.6179552` | `4.3217e-07` | `+1.1102e-16` | `0` |
| `1.55` | `2` | `0.5206263` | `7.5779e-04` | *(r=4 pool check below)* | `0` |
| `1.55` | `3` | `0.5206266` | `8.4769e-05` | *(r=4 pool check below)* | `0` |
| `1.55` | `4` | `0.5206266` | `1.2745e-05` | `+5.5511e-16` | `0` |

---

## 5. Theorem 5: Five Sharp Structural Obstructions & Exact Hypothesis Boundaries for Wall 1

To map the exact architecture required by any future non-commuting matrix proof of Condition (A) at interior $t \in (0, 1)$, we establish five sharp obstructions — the first two proved analytically and all five verified explicitly in Suite 5.

> **Theorem 5 (Sharp Structural Obstructions & Hypothesis Boundaries for Wall 1 — Category I for (a)–(b), Category II Exact Counterexamples for (b)–(c), Suites 5A–5C).**
> 1. **(5a) Scale-Homogeneity & Large-$\Lambda$ Selection of $Z_{\mathrm{A1}}$ among Power-Law Trials $Z_{r, s}$ (PROVED ANALYTICALLY):** Consider any two-parameter power-law trial
>    $$Z_{r, s}(Y) \;:=\; \frac{1}{\Lambda}\, D_A^{-1/2} M_A^{2\kappa - 1 - r} D_A^s\, Y\, D_B^{-s} M_B^r D_B^{-1/2} \qquad (r, s \in \mathbb{R}), \tag{5.1}$$
>    which matches $Z_{r, s}(I_n) = G^{\kappa - 1}$ on $A = B$ for all $(r, s)$. For $\mathcal{Q}_\beta(Y, Z_{r, s}) \ge 0$ to hold across all $1\times 1$ Holden pairs and all $\Lambda > 2^{2\kappa - 1}$:
>    - Scaling invariance ($D_B \mapsto \lambda D_B, H_B \mapsto \lambda H_B$) uniquely forces **$s = r - t - \frac{1}{2}$** (otherwise sending $\lambda \to 0$ or $\lambda \to \infty$ drives $\mathcal{Q}_\beta \to -\infty$ on every $1\times 1$ block);
>    - Large-$\Lambda$ asymptotics on $(x_A, x_B) = (x_-(\Lambda), x_+(\Lambda))$ strictly exclude **every $r > t = 2\beta - 1$** (where $2 z_{r, s} - D_{\mathrm{sc}} z_{r, s}^2 \sim -\Lambda^{\frac{2r - t}{\kappa} - 1} < 0$ while $\mathrm{base} < 0$, forcing $q(x_-, x_+; z_{r, s}) < 0$ for all large $\Lambda$) and **every $r < r_{\min}(\kappa, \alpha) := \max\bigl(0,\, \beta + \kappa - \frac{\alpha\kappa}{\kappa - 1}\bigr)$**.
>    In particular, the symmetric Regime I trial $Z_{\mathrm{sym}}$ ($r = \beta = t + (1 - \beta) > t$, $s = \frac{1}{2} - \beta$) **fails at large $\Lambda$ for every $p \in (\frac{3}{2}, 2)$** despite surviving all moderate-$\Lambda$ tests. Moreover, exact large-$\Lambda$ saturation $z_{r, s}(x_-, x_+)/z_{\mathrm{opt}}(x_-, x_+) \to 1$ (equivalently exact cancellation of $M_B^{-t}$ inside $Z_{r, s}^* \mathcal{D}_\beta^{(M)} Z_{r, s}$ and integer $A$-exponent $2\alpha \in \{1, 2\}$) **uniquely pins $r = t = 2\beta - 1$, $s = -\frac{1}{2}$, i.e., $Z_{r, s} = Z_{\mathrm{A1}}$**.
> 2. **(5b) Load-Bearing Necessity of BOTH Holden Equality on $B$ AND $M_B = D_B + H_B$ for $t \in (0, 1)$ (PROVED ANALYTICALLY + EXPLICIT COMPLEX COUNTEREXAMPLES):** Fix any $p \in (\frac{3}{2}, 2)$ ($t = 2\kappa - 2 \in (0, 1)$) and any $\Lambda > 2^{2\kappa - 1}$. Dropping Holden's equation on $B$ at $A = (1, x_-(\Lambda))$, $B = (1, x_B)$ and sending $x_B \to 0^+$ yields the exact closed-form limits
>    $$\mathcal{Q}_{\kappa - 1/2}(x_-, 0^+) \;=\; -\frac{1 - x_-}{\Lambda}(1 + x_-)\Big((1 + x_-)^t - 1\Big) \;<\; 0, \qquad S_{\kappa - 1/2}(x_-, 0^+) \;=\; \frac{1}{\Lambda}\Big(1 - (1 - x_-)(1 + x_-)^{2\kappa - 1}\Big) \;<\; 0. \tag{5.2}$$
>    By contrast, at $t = 1$ ($p = \frac{3}{2}$, $1 - \beta = 0$), $x_B^{1 - \beta} \equiv 1$ survives the limit and yields $\mathcal{Q}_1(x_-, 0^+) = (x_-^{3/4} - \Lambda^{-1}(1 + x_-) x_-^{1/4})^2 > 0$ and $S_1(x_-, 0^+) = (x_-^{3/2} - x_-^{1/2}) + (\Lambda - \sqrt{x_-})^{-1} > 0$. Furthermore, at $p = \frac{5}{3}$, BOTH relaxing Holden on $B$ to a strict sub-Holden complex $2\times 2$ block with $\operatorname{spec}(X_B) \subset (x_-, x_+)$ AND retaining pure Holden $M_B = (\Lambda D_B^{1/2} G_B^{\kappa - 1} D_B^{1/2})^{\frac{1}{2\kappa - 1}}$ while dropping $M_B = D_B + H_B$ produce explicit negative eigenvalues for both $\mathcal{Q}_\beta$ and $S_\beta$.
> 3. **(5c) Four Exact Matrix-Level Disproofs (Explicit Counterexamples, Zero Heuristics):** None of the following four natural shortcuts can close Wall 1:
>    - *(i) Single-variable $Q$-curve lower bound:* $\widehat{E}_A \succeq Q_A^{2\kappa} - Q_A^{2\kappa - 2}$ fails on `RG4` at $p = \frac{5}{3}$ (`-1.5243e-02`);
>    - *(ii) Replacing $\widetilde{Q}_B$ by its tight scalar upper bound $c_{\max} M_B$ ($c_{\max} = \frac{\sqrt{x_+}}{1 + x_+}$):* fails even on `RG4 x RG4` at $p = \frac{3}{2}$ (`-3.4562e-02`);
>    - *(iii) Fixed-gauge $t$-concavity of the remainder $R_{\mathrm{lin}}(t) := q(x_-, x_+; t) - \bigl(F_{\mathrm{lin}}(t) - F_3^{\mathrm{sc}}(t)\bigr)^2$:* with $F_{\mathrm{lin}}(t) := x_-^{\frac{\kappa}{2} - \frac{1 - t}{4}} x_+^{\frac{1 - t}{4}}$ and $F_3^{\mathrm{sc}}(t) := \Lambda^{-1}(1 + x_-)^{2\alpha} x_-^{\frac{1 - \alpha}{2}}(1 + x_+)^t x_+^{\frac{1 - \beta}{2}}$, concavity fails strictly at $\kappa = \frac{5}{4}, \Lambda = 101 \cdot 2^{3/2}, t = \frac{1}{2}$ (`+6.2002e-01 > 0`);
>    - *(iv) Pairwise splitting of the $\Lambda$-free Polar $W$-box (3.8):* writing $\mathcal{Q}_{\kappa - 1/2}^{(W)} = (W_1 + W_2) + (W_3 - W_4)$, BOTH $(W_1 + W_2)$ and $(W_3 - W_4)$ are **simultaneously strictly indefinite** on `RG4 x RG4` at $p = \frac{5}{3}$ (`min(W1+W2)=-1.4799e-03`, `min(W3-W4)=-7.4637e-03`), while their sum is PSD (`min=-2.81e-17`).

### 5.1 Complete Proof of Theorem 5(a)–(b)

1. **Proof of (5a):** Under $D_B \mapsto \lambda D_B$, $H_B \mapsto \lambda H_B$ ($\lambda > 0$), $M_B \mapsto \lambda M_B$, $G_B \mapsto \lambda^2 G_B$, the linear term $D_A Y D_B$ scales as $\lambda^1$ and $\mathcal{D}_\beta$ scales as $\lambda^{2 - 2\beta}$, so $Z_{\mathrm{opt}}(Y) = \mathcal{D}_\beta^{-1}(D_A Y D_B)$ scales as $\lambda^{2\beta - 1} = \lambda^t$. Meanwhile $Z_{r, s}(Y)$ scales as $\lambda^{r - s - \frac{1}{2}}$. Hence $s \neq r - t - \frac{1}{2}$ implies $Z_{r, s}/Z_{\mathrm{opt}} = \lambda^{\Delta}$ ($\Delta \neq 0$), so $2\operatorname{Re}\langle D_A Y D_B, Z_{r, s}\rangle - \langle Z_{r, s}, \mathcal{D}_\beta Z_{r, s}\rangle \to -\infty$ as $\lambda^\Delta \to +\infty$. Next, on $(x_A, x_B) = (x_-, x_+)$ as $\Lambda \to \infty$, we have $x_+ \sim \Lambda^{1/\kappa}$ and $x_- \sim \Lambda^{-1/(\kappa - 1)}$. Thus $D_{\mathrm{sc}} = \Lambda (1 + x_-)^{1 - 2\alpha}(1 + x_+)^{-t} - x_-^{1 - \alpha} x_+^{1 - \beta} \sim \Lambda^{1 - t/\kappa}$ (as $(1 - \frac{t}{\kappa}) - \frac{1 - \beta}{\kappa} = \frac{\alpha}{\kappa} > 0$), $z_{\mathrm{opt}} = D_{\mathrm{sc}}^{-1} \sim \Lambda^{t/\kappa - 1}$, and $z_{r, s} = \Lambda^{-1}(1 + x_-)^{2\kappa - 1 - r}(1 + x_+)^r \sim \Lambda^{r/\kappa - 1}$, so $D_{\mathrm{sc}} z_{r, s} \sim \Lambda^{(r - t)/\kappa}$.
   - If $r > t$: $D_{\mathrm{sc}} z_{r, s} \to +\infty$, so $2 z_{r, s} - D_{\mathrm{sc}} z_{r, s}^2 \sim -\Lambda^{\frac{2r - t}{\kappa} - 1} < 0$; since $\mathrm{base} := (x_-^\kappa - x_-^{\kappa - 1}) - x_-^\alpha x_+^\beta < 0$ strictly, $q(x_-, x_+; z_{r, s}) < 0$ for all large $\Lambda$.
   - If $r < r_{\min}(\kappa, \alpha)$: $2 z_{r, s} - D_{\mathrm{sc}} z_{r, s}^2 \sim 2\Lambda^{\frac{r}{\kappa} - 1}$, whereas $\mathrm{base} \sim -\Lambda^{-1} - \Lambda^{\frac{\beta}{\kappa} - \frac{\alpha}{\kappa - 1}}$ has strictly larger magnitude since $\frac{r}{\kappa} - 1 < \max(-1, \frac{\beta}{\kappa} - \frac{\alpha}{\kappa - 1})$, again forcing $q < 0$ for all large $\Lambda$.
   - Finally, $z_{r, s}/z_{\mathrm{opt}} \sim \Lambda^{(r - t)/\kappa} \to 1 \iff r = t \implies s = -\frac{1}{2}$, uniquely yielding $Z_{\mathrm{A1}}$.
2. **Proof of (5b):** At $A = (1, x_-)$ and $B = (1, x_B)$ with $t \in (0, 1)$ ($\beta = \kappa - \frac{1}{2} \in (\frac{1}{2}, 1)$), we have $1 - \beta > 0$, so as $x_B \to 0^+$ both $x_B^\beta \to 0$ and $x_B^{1 - \beta} \to 0$, while $1 + x_B \to 1$. Substituting $x_-^{\kappa - 1} = \Lambda^{-1}(1 + x_-)^{2\kappa - 1} = \Lambda^{-1}(1 + x_-)^{1 + t}$ into $\mathcal{Q}_{\kappa - 1/2}(x_-, x_B)$ yields
   $$\mathcal{Q}_{\kappa - 1/2}(x_-, 0^+) \;=\; -(1 - x_-) x_-^{\kappa - 1} + \frac{1}{\Lambda}(1 - x_-)(1 + x_-) \;=\; -\frac{1 - x_-}{\Lambda}(1 + x_-)\Big((1 + x_-)^t - 1\Big) \;<\; 0,$$
   and substituting $D_{\mathrm{sc}}(x_-, 0^+) = \Lambda$ into $S_{\kappa - 1/2}(x_-, 0^+)$ gives $S_{\kappa - 1/2}(x_-, 0^+) = \Lambda^{-1}(1 - g(x_-))$ where $g(x) := (1 - x)(1 + x)^{2\kappa - 1}$. Since $g(0) = 1$ and $g'(x) = 2\kappa (1 + x)^{2\kappa - 2}\bigl(\frac{\kappa - 1}{\kappa} - x\bigr) > 0$ on the entire interval $x \in (0, \frac{\kappa - 1}{\kappa})$ containing $x_-(\Lambda)$, we have $g(x_-) > 1$ and hence $S_{\kappa - 1/2}(x_-, 0^+) < 0$ unconditionally for every $t \in (0, 1)$ and $\Lambda > 2^{2\kappa - 1}$. At $t = 1$ ($\beta = 1$), $x_B^{1 - \beta} = x_B^0 \equiv 1$ persists in both $L_4 R_4$ and $D_{\mathrm{sc}}$, giving $\mathcal{Q}_1(x_-, 0^+) = (x_-^{3/4} - \Lambda^{-1}(1 + x_-) x_-^{1/4})^2 > 0$ and $S_1(x_-, 0^+) \ge \mathcal{Q}_1(x_-, 0^+) > 0$. $\blacksquare$

### 5.2 Suite 5 Verification Results (Verbatim from Fresh Run)

- **Suite 5A (`Z_sym` moderate-$\Lambda$ survival across `81` complex pairs vs large-$\Lambda = 10^4 L_0$ failure):**
  - $p = 7/4$: `mod-Lam Z_sym (81 pairs) min=-1.11e-16` | `Lam=1e4*L0 (xm,xp): qA1=+6.8643e-04, qOp=+6.8643e-04, qSy=-2.0913e-01 (FAIL)`
  - $p = 5/3$: `mod-Lam Z_sym (81 pairs) min=-1.08e-16` | `Lam=1e4*L0 (xm,xp): qA1=+2.1013e-03, qOp=+2.1013e-03, qSy=-9.5615e-02 (FAIL)`
  - $p =$ `1.55`: `mod-Lam Z_sym (81 pairs) min=-1.01e-16` | `Lam=1e4*L0 (xm,xp): qA1=+9.9847e-03, qOp=+9.9847e-03, qSy=-1.5518e-03 (FAIL)`
- **Suite 5B (Exact $x_B \to 0^+$ limits, complex $2\times 2$ strict sub-Holden $B$, & dropping $M_B = D_B + H_B$):**
  - $p = 7/4$ ($m = 2$, `xm=0.001572`): `Q_A1(xm, 0^+) = -1.7821e-04` | `S_beta(xm, 0^+) = -1.7737e-04`
  - $p = 5/3$ ($m = 2$, `xm=0.009466`): `Q_A1(xm, 0^+) = -1.4521e-03` | `S_beta(xm, 0^+) = -1.4246e-03`
  - $p =$ `1.55` ($m = 2$, `xm=0.041265`): `Q_A1(xm, 0^+) = -8.4684e-03` | `S_beta(xm, 0^+) = -8.0390e-03`
  - $p = 3/2$ ($m = 2$, `xm=0.064824`): `Q_A1(xm, 0^+) = +6.1166e-05` | `S_beta(xm, 0^+) = +6.4875e-05`
  - Complex $2\times 2$ strict sub-Holden $B$ ($\operatorname{spec}(X_B) \subset (x_-, x_+)$, $p = 5/3$): `27/412 Q<0`, `24/412 S<0` (`minS=-6.319e-06`)
  - Dropping $M_B = D_B + H_B$ (pure Holden $M_B$ at $g_B = 50$, $p = 5/3$): `min_eig(Q) = -1.4125e+00 (FAIL)`
- **Suite 5C (Four exact matrix-level disproofs):**
  - *(i)* $\widehat{E} - (Q^{2\kappa} - Q^{2\kappa - 2})$ on `RG4` ($p = 5/3$): `min_eig = -1.5243e-02 (FAIL)`
  - *(ii)* $\widetilde{Q}_B \mapsto c_{\max} M_B$ on `RG4 x RG4` ($p = 3/2$): `min_eig = -3.4562e-02 (FAIL)`
  - *(iii)* $R_{\mathrm{lin}}''(0.5)$ at $\kappa = 1.25$, $\Lambda = 101 \cdot L_0$: `d2_Rlin = +6.2002e-01 > 0 (NOT CONCAVE)`
  - *(iv)* Pairwise $W$-splitting on `RG4 x RG4` ($p = 5/3$): `min(W1+W2)=-1.4799e-03`, `min(W3-W4)=-7.4637e-03` (`BOTH < 0; sum min=-2.81e-17`)

---

## 6. Suite 6: Adversarial Complex Matrix Stress & Exact Kernel Rigidity Across Regimes I & II

To test Condition (A) ($\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ and $S_\beta(A, B) \succeq 0$) beyond commuting and endpoint regimes, Suite 6 builds strictly irreducible same-$\Lambda$ complex Hermitian Holden pools (`1xm`, `1xp`, `RG4`/`RG3`, `4` complex $2\times 2$ arch blocks, and `1`–`2` strictly irreducible complex $3\times 3$ island blocks, all checked for strict connectedness $|X_{01}|, |X_{12}| > 10^{-4}$ and Holden residual $< 10^{-11}$) across `9` Regime I & II parameter sets (`678` total complex pairs). Kernel dimensions `ker_A=A` and off-diagonal gaps `min_QV_neq` are measured in equilibrated $V$-coordinates $Q_V := T_{\mathrm{eq}} Q_{\mathrm{A1}} T_{\mathrm{eq}}$ ($T_{\mathrm{eq}} := D_B^{-\beta} \otimes D_A^{-\alpha}$), which preserve exact inertia and nullity by Sylvester's Law without $d_{\min}^{2\beta}$ scaling distortion:

| $p$ | $m$ | $\alpha$ | $\beta$ | Pairs | `min_Q_A1` | `min_S_beta` | `ker_A=A` | `min_QV_neq` | `viol` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.80` | `2` | `0.5` | `0.625` | `81` | `-1.719e-16` | `-2.776e-16` | `1` | `+5.995e-15` | `0` |
| $7/4$ | `2` | `0.5` | `0.667` | `81` | `-6.734e-17` | `-1.110e-16` | `1` | `+1.292e-12` | `0` |
| $5/3$ | `2` | `0.5` | `0.750` | `81` | `-1.483e-16` | `-1.294e-16` | `1` | `+6.081e-13` | `0` |
| $5/3$ | `10` | `0.5` | `0.750` | `81` | `-5.143e-15` | `-5.135e-15` | `1` | `+4.285e-14` | `0` |
| $5/3$ | `50` | `0.5` | `0.750` | `64` | `-3.553e-15` | `-1.110e-15` | `1` | `+0.000e+00` | `0` |
| `1.55` | `2` | `0.5` | `0.909` | `81` | `-4.441e-16` | `-3.903e-17` | `1` | `+6.039e-10` | `0` |
| $3/2$ | `2` | `0.5` | `1.000` | `81` | `-4.441e-16` | `-4.441e-16` | `4` | `+3.838e-14` | `0` |
| $7/5$ | `2` | `1.0` | `0.750` | `64` | `-8.025e-17` | `-1.036e-16` | `1` | `+1.979e-09` | `0` |
| $4/3$ | `2` | `1.0` | `1.000` | `64` | `-1.306e-16` | `-1.369e-16` | `4` | `+1.808e-11` | `0` |

**Sharp Structural Takeaway from Suite 6 (Category III Empirical Evidence):**
1. **Zero Violations (`0/678`):** Every single complex non-commuting pair across all `9` Regime I & II cases satisfies both $\mathcal{Q}_\beta(Y, Z_{\mathrm{A1}}) \ge 0$ and $S_\beta(A, B) \succeq 0$ to machine precision (`>= -5.143e-15`).
2. **Exact Kernel-Dimension Transition:** Across ALL interior $t \in (0, 1)$ cases (`1.80, 7/4, 5/3@{2,10,50}, 1.55, 7/5`), EVERY irreducible complex Holden block $A = B$ exhibits **strict rank-1 kernel rigidity** (`ker_A=A == 1`, sole null vector $Y_0 = I_{n_A}$), whereas at BOTH $t = 1$ endpoints (`3/2` and `4/3`) the kernel jumps to `ker_A=A == 4 == n_A` on `RG4`, matching Theorem 3(3b)'s exact intertwining-commutator characterization $\ker \mathcal{Q}_1(A, A) = \{D_A f(X_A) D_A^{-1}\}$!

---

## 7. Self-Contained Reproduction & Audit Metadata

Running the standalone script from any directory:
```bash
python3 -B -u -W default /Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_regime1_nc_operator_proof.py
```
- **Script:** `1498` lines, `73812` bytes, `27` top-level / `41` total functions, `21365` AST nodes, `0` unused locals/args, `0` unused/forbidden imports, SHA-256 `51c75d33b37d8d0603fada1cbf61b8f8a182f526232290f1e3ed33c21909f706`.
- **Execution:** `EXIT CODE 0`, `0` stderr bytes (`0` warnings), elapsed `12.13s`, `ALL SUITES 0-6 PASSED WITH ZERO VIOLATIONS`.
