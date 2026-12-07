# V12 Track A Proof Report: Exact Symmetric Split $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$, All-$p \in (1, 2)$ Complex $2 \times 2$ Closure (Including All of Regime III), Hadamard Three-Lines Chain & Polar Schur $\Psi(\beta)$, All-$n$ Schatten-$2k$ Convexity Theory, and Step 1B $x_-$ Anatomy

**Companion Certification Script:** `v12_wall1a_sym_split_and_n3_proof.py` (`1872` lines, `89202` bytes, `32` top-level / `55` total functions, `23538` AST nodes)  
**Script SHA-256:** `2a3c4a80ba84e2614817e5a8e177b90ece2a97f0c042aefb4cf8235160ee7417`  
**Verification Run:** `python3 -B -u -W default v12_wall1a_sym_split_and_n3_proof.py` — **EXIT `0`**, `0` stderr bytes, elapsed `15.19` s, Suite 0 AST/hygiene self-audit `0/0/0/0` (unused imports / forbidden imports / unused locals & args / forbidden refs).

---

## Executive Summary & Four-Category Epistemic Ledger

This self-contained V12 Track A monograph advances the all-$p \in (1, 2)$ ($\kappa = \frac{p}{2(p-1)} \in (1, \infty)$, $m := 2\kappa - 1 \in (1, \infty)$) Wall 1 matrix program along five pillars, each mapped one-to-one to Suites 1–5 of `v12_wall1a_sym_split_and_n3_proof.py`:

1. **Theorem 1 (Suite 1 — Category I):** Establishes the exact Symmetric Split superoperator $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$ across all $p \in (1, 2)$: (a) a 10-line *Book* proof of the scalar inequality $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+) > 0$ via exact hyperbolic parameterization and Karamata majorization; (b) a universal 3-line proof of Holden commutativity $[E, D] = 0$ and the exact matrix null eigenvector $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, A)[I_n] = 0$ ($\mathcal{D}_{\kappa/2}(A, A)[G_A^{\kappa - 1}] = D_A^2$) for every complex $n \times n$ Holden block and every $\kappa > 1$; (c) the all-$n$ Polar Neumann contraction $R_A = \Lambda^{1/2} M_A^{-\kappa/2}\widetilde{G}_A^{\kappa/2} M_A^{-\kappa/2} \in (0, I_{n_A})$ (sharpened to $R_A \preceq \sqrt{\frac{x_+}{1+x_+}} I_{n_A}$ on capped blocks); and (d) an unconditional 2-line all-$n$ proof of $\mathcal{S}_1^{\mathrm{sym}}(A, B) \succeq 0$ at $p = 4/3$ ($\kappa = 2$).
2. **Theorem 2 (Suite 2 — Category I):** Proves for every complex $n \times n$ Holden block and every $\kappa > 1$ the 4-line Hadamard Three-Lines Operator Chain $\Phi(s) \succeq \Phi(s - 1)$ on $s \in [1 - \kappa, \kappa]$, the Squared Holden AM-GM bound $\widetilde{G} \preceq \frac{1}{4} M^2$ (unconditionally proving $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$ across Regimes I and II for all $n \ge 1$), the Two-Sided Logarithmic Sandwich $\frac{\ln \Lambda}{2\kappa} I_n \prec \ln M - \frac{1}{2}\ln\widetilde{G} \prec \frac{\ln \Lambda}{2(\kappa - 1)} I_n$, and the exact Polar Schur Complement Equivalence $S_{\mathrm{opt}, \beta}(1, B) \succeq 0 \iff \Psi(\beta) := \Phi(-\kappa + \beta) + \Phi(\kappa - 1 + \beta) \succeq 2 I_n$ at $y_A = 1$ ($\Lambda = 2^m$), closing both endpoints $\Psi(\frac{1}{2}), \Psi(1) \succeq 2 I_n$ unconditionally for all $n \ge 1$.
3. **Theorem 3 (Suite 3 — Categories I & II):** **Closes 100% of complex $2 \times 2$ Holden blocks across ALL $p \in (1, 2)$ ($\kappa \in (1, \infty)$ — extending from $[4/3, 2)$ to ALL of Regime III $(1, 4/3)$!)** via a SymPy exact integer-polynomial upgrade of the Two-Term Perturbation Lemma to $W \in (0, 1 - \frac{1}{r}]$ for all $r \ge 2$ (`72` positive terms for $P_{\mathrm{end}}$, `368` positive remaining terms after subtracting $4(1 + 2\delta_r)(A - 1)^2 \Delta_B^4$), a 50-dps Book proof of $\widetilde{W} < \lambda = 1 - \frac{1}{r}$ for all $m > 1$ at $C_1 = 11/4 > e$, and a 1-line proof of all-$k$ unlogged Schatten-$2k$ convexity $\partial_t^2\operatorname{Tr}((4^t W_B(t)^* W_B(t))^k) \ge 0$ for every integer $k \ge 1$.
4. **Theorem 4 (Suite 4 — Categories I & III):** Develops the all-$n$ unlogged Schatten-$2k$ convexity framework bypassing the $n = 3$ log-convexity obstruction: exact $k \to \infty$ implication for $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$, a 4-line Holden-free exact $t = 0$ identity $\Phi_k''(0) \ge 0$, the exact all-$t$ linear ODE for $\Phi_1''(t)$, exact Lyapunov and Schur-multiplier forms for $\mathcal{I}_\kappa$, three sharp Category I obstructions (Obs A, B, C), and Category III adversarial verification across `180` strictly irreducible $3 \times 3$ and $4 \times 4$ Holden blocks (`0` violations).
5. **Theorem 5 (Suite 5 — Categories I & III):** Proves exact diagonal-unitary realification of $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$ for all complex $2 \times 2 \times 2 \times 2$ Holden pairs, proves Category I twin-indefiniteness of Step 1B at $y_A = x_-$ on $\mathrm{RG}_r$ off $\{3/2, 4/3\}$ (both Term I and Term II strictly negative on all `18` tested blocks while both $\widehat{\mathcal{Q}}_t \succ 0$ and $S_{\mathrm{opt}} \succ 0$), and audits $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$ on `195` $2 \times 2$ blocks (`93` with $\Lambda < 2^m$), `5` distinct irreducible complex $3 \times 3 \times 3 \times 3$ large-$\Lambda$ pairs, and `67` strongly-flux-seeded 3-cycle-irreducible Regime III $3 \times 3$ blocks (`0` nonzero Bargmann flux).

### Strict Four-Category Epistemic Ledger

| Category | Meaning | Claims in This Document |
| :--- | :--- | :--- |
| **Category I** | **Unconditional Pure-Math Theorems & Analytic Disproofs** (zero numerical dependence beyond exact rational algebra / closed-form analytic inequalities) | **Thm 1(1)–(4):** All-$\kappa$ scalar $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+) > 0$ Book proof; universal all-$n$ $[E, D] = 0$ & exact null mode $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, A)[I_n] = 0$; all-$n$ Polar Neumann contraction $0 \prec R_A \prec I_{n_A}$ (and capped $R_A \preceq \sqrt{\frac{x_+}{1+x_+}} I_{n_A}$); unconditional all-$n$ $p = 4/3$ ($\kappa = 2$) proof of $\mathcal{S}_1^{\mathrm{sym}}(A, B) \succeq 0$.<br>**Thm 2(1)–(4):** All-$n$, all-$\kappa$ Hadamard Three-Lines chain $\Phi(s) \succeq \Phi(s-1)$; Squared Holden AM-GM $\widetilde{G} \preceq \frac{1}{4} M^2$ & unconditional $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$; Two-Sided Log Sandwich (and power sandwich for $\kappa \ge 3/2$); exact Polar Schur equivalence $S_{\mathrm{opt}, \beta}(1, B) \succeq 0 \iff \Psi(\beta) \succeq 2 I_n$ with 1-line endpoint closures $\Psi(\frac{1}{2}), \Psi(1) \succeq 2 I_n$.<br>**Thm 3 (analytic half):** All-$m > 1$ Book proof of $\widetilde{W} < \lambda = 1 - \frac{1}{r}$ at $C_1 = 11/4$; 1-line all-$k$ Schatten-$2k$ convexity implication from $g'' \ge 0$.<br>**Thm 4(1)–(4):** $k \to \infty$ Schatten-$2k$ implication for $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$; exact $t = 0$ identity $\Phi_k''(0) \ge 0$; exact linear ODE for $\Phi_1''(t)$; Lyapunov/Schur equivalence for $\mathcal{I}_\kappa$; Sharp Obstructions Obs A (non-Holden $\|W(1)\|_{\mathrm{op}} \le \frac{1}{2}$ counterexample), Obs B (Gershgorin / operator-norm dominance failure on `RG_3` & `RG_4`), Obs C (50-dps non-Holden disproof of $\Psi(\beta) \succeq 2 I_2$ at $\kappa \in \{1.05, 1.10\}$).<br>**Thm 5(1)–(2a):** Complex $2 \times 2 \times 2 \times 2$ unitary realification of $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$; Twin-Indefiniteness disproof (`min(X) < x_-`, `min(Term I) < 0` & `min(Term II) < 0` on $\mathrm{RG}_r$ off $\{3/2, 4/3\}$). |
| **Category II** | **Computer-Assisted Exact Rational / Symbolic Certificates** (exact integer-polynomial arithmetic in SymPy + elementary 50-dps constant checks) | **Thm 3 (Lemma 3.1):** SymPy exact integer-polynomial verification of the upgraded Two-Term Perturbation Lemma at $W = 1 - \frac{1}{r}$ (`72` positive terms in $P_{\mathrm{end}}$; `370` terms in $P_{\mathrm{end}}^2 - Q_{\mathrm{end}}^2$ reducing to `368` strictly positive monomials after subtracting $4(1+2\delta_r)(A-1)^2 \Delta_B^4$). Combined with Category I Lemma 3.2, this gives a **complete rigorous closure of all complex $2 \times 2$ Holden blocks across ALL $p \in (1, 2)$ ($\kappa \in (1, \infty)$)**! |
| **Category III** | **High-Precision & Adversarial Empirical Verification** (strong numerical evidence, zero violations, NOT an analytic proof for general $n$) | **Suite 3C:** 40-dps sweep across `250` $2 \times 2$ blocks up to $\kappa = 5000$.<br>**Suite 4C:** `180` strictly irreducible $3 \times 3$ and $4 \times 4$ real/complex Holden blocks across $\kappa \in [1.15, 3.00]$ (`0` violations of $2^t\|W\|_{\mathrm{op}} \le 1$, $\mathcal{I}_\kappa \succ 0$, $\Phi_1'', \Phi_2'', \Phi_4'' > 0$, $\partial_t^2(4^t\|W\|_{\mathrm{op}}^2) > 0$).<br>**Suite 5B–5C:** Step 1B positivity $\widehat{\mathcal{Q}}_t(x_-, \mathrm{RG}_r) \succ 0$ and $S_{\mathrm{opt}}(x_-, \mathrm{RG}_r) \succ 0$ on all `18` tested RG blocks; `195` $2 \times 2$ blocks (`93` with $\Lambda < 2^m$) for $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(y_A, B) \succ 0$; `5` distinct irreducible complex $3 \times 3 \times 3 \times 3$ large-$\Lambda$ pairs (`K_pos` $\in \{2, 3, 4, 5\}$); `67` strongly-flux-seeded 3-cycle-irreducible Regime III $3 \times 3$ blocks relaxing to zero Bargmann flux (`<= 4.422e-14`). |
| **Category IV** | **Open Analytic Problems** (explicitly NOT claimed as proved!) | (1) Analytic proof of $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(y_A, B) \succeq 0$ (and $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B) \succeq 0$) for general $n \ge 2$ at $\kappa \neq 2$;<br>(2) Analytic proof of $\Phi_k''(t) \ge 0$ at $t \in (0, 1)$, $\mathcal{I}_\kappa \succeq 0$, $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$, and $\Psi(\beta) \succeq 2 I_n$ ($\beta \in (0, 1) \setminus \{\frac{1}{2}\}$) for general $n \ge 3$ Holden blocks;<br>(3) Analytic proof of Step 1B $S_\beta(x_-, \mathrm{RG}_r) \succeq 0$ (and $\widehat{\mathcal{Q}}_t(x_-, \mathrm{RG}_r) \succeq 0$) off $\{3/2, 4/3\}$ for $r \ge 2$;<br>(4) Analytic proof (or counterexample) ruling out nonzero Bargmann flux on complex $n \ge 3$ Holden blocks in Regime III ($\kappa > 2$). |

---

## Preliminaries & Exact Holden-Polar Conventions

Fix $p \in (1, 2)$ and set $\kappa := \frac{p}{2(p-1)} \in (1, \infty)$, $d := \kappa - 1 \in (0, \infty)$, and $m := 2\kappa - 1 = 1 + 2d \in (1, \infty)$. A complex $n \times n$ **Holden block** $A = (D_A, H_A, M_A, G_A)$ at spectral parameter $\Lambda > \Lambda_{\min}(\kappa) := \frac{m^m}{\kappa^\kappa d^d}$ consists of a positive diagonal matrix $D_A = \operatorname{diag}(d_1, \dots, d_n) \succ 0$ and Hermitian $H_A \succ 0$ such that, setting $M_A := D_A + H_A$ and $G_A := D_A^{1/2} H_A D_A^{1/2}$ (and $X_A := D_A^{-1/2} H_A D_A^{-1/2}$),
$$
M_A^{2\kappa - 1} = \Lambda D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2}, \qquad E_A := G_A^\kappa - D_A G_A^{\kappa - 1} D_A.
$$
The two scalar roots of $(1 + y)^{2\kappa - 1} y^{1 - \kappa} = \Lambda$ satisfy $0 < x_- < y_* := \frac{\kappa - 1}{\kappa} < x_+ < \infty$ (at $\Lambda = 2^m$, $x_+ = 1$ for every $\kappa > 1$ since $y_* = 1 - \frac{1}{\kappa} < 1$). The **Holden polar unitary**
$$
U_A := \Lambda^{1/2} M_A^{\frac{1}{2} - \kappa} D_A^{1/2} G_A^{\frac{\kappa - 1}{2}} \in \mathrm{U}(n)
$$
conjugates $G_A$ to $\widetilde{G}_A := U_A G_A U_A^* \succ 0$, transforming Holden's equation into the exact $D$-free **Master Riccati equation**:
$$
\underbrace{\Lambda M_A^{-\kappa} \widetilde{G}_A^\kappa M_A^{-\kappa}}_{=: A_A = X_0^* X_0} \;+\; \underbrace{\Lambda^{-1} M_A^{\kappa - 1} \widetilde{G}_A^{1 - \kappa} M_A^{\kappa - 1}}_{= I_n - A_A = Y_0^* Y_0} = I_n,
$$
where $X_0 := \Lambda^{1/2} \widetilde{G}_A^{\kappa/2} M_A^{-\kappa}$, $Y_0 := \Lambda^{-1/2} \widetilde{G}_A^{(1-\kappa)/2} M_A^{\kappa - 1}$, $A_A = M_A^{-1/2} H_A M_A^{-1/2}$, and $I_n - A_A = M_A^{-1/2} D_A M_A^{-1/2}$. In particular, the **All-$\theta$ Polar Congruence** holds for every $\theta \in \mathbb{R}$:
$$
D_A^{-1/2} G_A^\theta D_A^{-1/2} = \Lambda M_A^{\frac{1}{2} - \kappa} \widetilde{G}_A^{\theta + \kappa - 1} M_A^{\frac{1}{2} - \kappa}, \qquad D_A^{1/2} G_A^\theta D_A^{1/2} = \Lambda^{-1} M_A^{\kappa - \frac{1}{2}} \widetilde{G}_A^{\theta + 1 - \kappa} M_A^{\kappa - \frac{1}{2}},
$$
and the non-Hermitian polar interpolation operator is
$$
W_B(t) := \widetilde{G}_B^{\frac{m + t}{4}} M_B^{-t} \widetilde{G}_B^{-\frac{m - t}{4}} \qquad (t \in [0, 1]),
$$
which satisfies $W_B(0) = I_n$ and $W_B(1) = X_0 Y_0^*$, whence $\|W_B(1)\|_{\mathrm{op}} = \|X_0 Y_0^*\|_{\mathrm{op}} \le \frac{1}{2}$ unconditionally for all $n \ge 1, \kappa > 1$ (since $X_0^* X_0 + Y_0^* Y_0 = I_n$ gives singular values $\sigma_j(X_0 Y_0^*) = \sqrt{a_j(1 - a_j)} \le \frac{1}{2}$).

---

## Theorem 1 (Suite 1 — Category I): Exact Symmetric Split $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$, Universal $[E, D] = 0$, Null Mode $Y = I_n$, Polar Neumann Contraction, and $p = 4/3$ All-$n$ Closure

For any pair of complex Holden blocks $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$ and any $\kappa > 1$, define the symmetric-split denominator superoperator $\mathcal{D}_{\kappa/2}(A, B)$ and Hermitian quadratic form $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)[Y] = \langle Y, \mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, B)[Y]\rangle_F$ (with associated Hermitian linear superoperator $\mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$) on $Y, Z \in \mathbb{C}^{n_A \times n_B}$ by
$$
\mathcal{D}_{\kappa/2}(A, B)[Z] := \Lambda (D_A^{1/2} M_A^{1 - \kappa} D_A^{1/2}) Z (D_B^{1/2} M_B^{1 - \kappa} D_B^{1/2}) - G_A^{1 - \kappa/2} Z G_B^{1 - \kappa/2},
$$
$$
\begin{aligned}
\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)[Y] :=\;& \frac{1}{2}\operatorname{Tr}\bigl(Y^* D_A^{-\kappa/2} E_A D_A^{-\kappa/2} Y D_B^\kappa\bigr) + \frac{1}{2}\operatorname{Tr}\bigl(Y^* D_A^\kappa Y D_B^{-\kappa/2} E_B D_B^{-\kappa/2}\bigr) \\
&- \operatorname{Tr}\bigl(Y^* G_A^{\kappa/2} Y G_B^{\kappa/2}\bigr) + \bigl\langle D_A Y D_B,\; \mathcal{D}_{\kappa/2}(A, B)^{-1}[D_A Y D_B]\bigr\rangle_F.
\end{aligned}
$$

**Theorem 1 (Category I).** *For every $\kappa > 1$ and every $\Lambda > \Lambda_{\min}(\kappa)$:*
1. *(10-Line Scalar Book Proof).* *For the two distinct scalar Holden roots $0 < x_- < x_+$ at level $\Lambda$, $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+) > 0$ strictly (and $= 0$ iff $a = b$).*
2. *(Universal Holden Commutativity & Exact Null Eigenvector).* *Every complex $n \times n$ Holden block $A$ automatically satisfies $[E_A, D_A] = 0$ identically. Consequently, $\mathcal{D}_{\kappa/2}(A, A)[G_A^{\kappa - 1}] = D_A^2$, and the identity matrix $Y = I_n$ is an exact matrix null eigenvector of the Hermitian superoperator $\mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, A)$: $\mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, A)[I_n] = 0$ (hence $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, A)[I_n] = 0$).*
3. *(Universal All-$n$ Polar Neumann Contraction).* *Setting $C_A := M_A^{\frac{\kappa - 1}{2}} D_A^{-1/2}$ and $R_A := \Lambda^{-1/2} C_A G_A^{1 - \kappa/2} C_A^*$, one has the exact polar identity $R_A = \Lambda^{1/2} M_A^{-\kappa/2} \widetilde{G}_A^{\kappa/2} M_A^{-\kappa/2}$ with $0 \prec R_A \prec I_{n_A}$ (and on capped blocks $H_A \preceq x_+ D_A$, the sharp uniform contraction $R_A \preceq \sqrt{\frac{x_+}{1+x_+}} I_{n_A}$). Hence $\mathcal{D}_{\kappa/2}(A, B) \succ 0$ unconditionally for all $(A, B)$, with exact congruence $(C_A \otimes \overline{C_B})\mathcal{D}_{\kappa/2}(A, B)(C_A^* \otimes C_B^T) = \Lambda(I_{n_A n_B} - R_A \otimes R_B^T)$ and norm-convergent Neumann series $\mathcal{D}_{\kappa/2}(A, B)^{-1} = \Lambda^{-1}(C_A^* \otimes C_B^T)\sum_{j=0}^\infty (R_A \otimes R_B^T)^j (C_A \otimes \overline{C_B})$.*
4. *(Unconditional 2-Line All-$n$ Closure at $p = 4/3$, $\kappa = 2$).* *For all complex Holden blocks $A \in \mathcal{H}_{4/3}^{(n_A)}(\Lambda)$, $B \in \mathcal{H}_{4/3}^{(n_B)}(\Lambda)$ and all $Y \in \mathbb{C}^{n_A \times n_B}$, setting $Z_{A1}(Y) := \Lambda^{-1}(D_A^{-1/2} M_A^2 D_A^{-1/2}) Y (D_B^{1/2} M_B D_B^{-1/2})$ and $Z_{B1}(Y) := \Lambda^{-1}(D_A^{-1/2} M_A D_A^{1/2}) Y (D_B^{-1/2} M_B^2 D_B^{-1/2})$,*
   $$
   \mathcal{S}_1^{\mathrm{sym}}(A, B)[Y] \ge \frac{1}{2}\bigl\|Z_{A1}(Y) - G_A D_A^{-1} Y D_B\bigr\|_F^2 + \frac{1}{2}\bigl\|Z_{B1}(Y) - D_A Y D_B^{-1} G_B\bigr\|_F^2 \ge 0.
   $$

### Proof of Theorem 1

**Proof of (1).** Write $d := \kappa - 1 > 0$, $m := 2\kappa - 1 = 1 + 2d > 1$, and parameterize the pair $0 < a = x_- < b = x_+$ by $b/a = e^{2 m x}$ ($x > 0$). Solving $\Lambda(a) = \Lambda(b)$, i.e. $\bigl(\frac{1+b}{1+a}\bigr)^m = \bigl(\frac{b}{a}\bigr)^d = e^{2 m d x}$, gives $\frac{1+b}{1+a} = e^{2 d x}$, which solves linearly for $a$ and $b$:
$$
a = e^{-m x}\frac{\sinh(d x)}{\sinh(\kappa x)}, \quad b = e^{+m x}\frac{\sinh(d x)}{\sinh(\kappa x)}, \quad 1 + a = e^{-d x}\frac{\sinh(m x)}{\sinh(\kappa x)}, \quad 1 + b = e^{+d x}\frac{\sinh(m x)}{\sinh(\kappa x)}.
$$
Immediately $\sqrt{ab} = \frac{\sinh(dx)}{\sinh(\kappa x)}$, $(1+a)(1+b) = \frac{\sinh^2(mx)}{\sinh^2(\kappa x)}$, and $\Lambda = (1+a)^m a^{-d} = \frac{\sinh(mx)^m}{\sinh(dx)^d \sinh(\kappa x)^\kappa}$. Next compute the scalar denominator using $m - 2d = 1$ and $\kappa - 2d = 1 - d$:
$$
\mathcal{D}_{\kappa/2}(a, b) = \Lambda (1+a)^{-d}(1+b)^{-d} - (ab)^{\frac{1-d}{2}}
= (ab)^{\frac{1-d}{2}}\!\left[\frac{\sinh(mx)}{\sinh(dx)} - 1\right]
= (ab)^{\frac{1-d}{2}}\frac{2\sinh(\frac{\kappa}{2}x)\cosh(\frac{1+3d}{2}x)}{\sinh(dx)},
$$
where we used $m - d = \kappa$ and $\sinh(mx) - \sinh(dx) = 2\sinh(\frac{\kappa}{2}x)\cosh(\frac{1+3d}{2}x)$. Since $(ab)^{-1/2} = \frac{\sinh(\kappa x)}{\sinh(dx)} = \frac{2\sinh(\frac{\kappa}{2}x)\cosh(\frac{\kappa}{2}x)}{\sinh(dx)}$, the $\sinh(dx)$ and $2\sinh(\frac{\kappa}{2}x)$ factors cancel cleanly:
$$
\frac{\mathcal{D}_{\kappa/2}(a, b)^{-1}}{(ab)^{d/2}} = \frac{\cosh(\frac{\kappa}{2}x)}{\cosh(\frac{1+3d}{2}x)}.
$$
Meanwhile, using $\frac{1}{2}(a^\kappa + b^\kappa) - (ab)^{\kappa/2} = (ab)^{\kappa/2}(\cosh(m\kappa x) - 1)$ and $\frac{1}{2}(a^d + b^d) = (ab)^{d/2}\cosh(md x)$, dividing $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(a, b)$ by $(ab)^{d/2}$ gives $L_{ab} + L_{\mathrm{sc}}$, where
$$
L_{ab} := \frac{\sinh(dx)}{\sinh(\kappa x)}\bigl(\cosh(m\kappa x) - 1\bigr) - \bigl(\cosh(md x) - 1\bigr),
\qquad
L_{\mathrm{sc}} := \frac{\cosh(\frac{\kappa}{2}x)}{\cosh(\frac{1+3d}{2}x)} - 1.
$$
Set $\Delta_{\mathrm{br}} := \frac{2\sinh(\frac{dx}{2})\sinh(\frac{x}{2})}{\cosh(\frac{\kappa x}{2})}$. Using $\cosh(m\kappa x) - \cosh(\kappa x) = 2\sinh(d\kappa x)\sinh(\kappa^2 x)$ (since $m\kappa = \kappa^2 + d\kappa$, $\kappa = \kappa^2 - d\kappa$) and $\cosh(md x) - \cosh(dx) = 2\sinh(d\kappa x)\sinh(d^2 x)$ (since $md = d\kappa + d^2$, $d = d\kappa - d^2$), together with $\frac{\cosh(\kappa x) - 1}{\sinh(\kappa x)} = \tanh(\frac{\kappa x}{2})$ and $\sinh(\frac{\kappa x}{2})\cosh(\frac{dx}{2}) - \cosh(\frac{\kappa x}{2})\sinh(\frac{dx}{2}) = \sinh(\frac{x}{2})$, we obtain
$$
L_{ab} = 2\sinh(dx)\sinh(d\kappa x)\!\left[\frac{\sinh(\kappa^2 x)}{\sinh(\kappa x)} - \frac{\sinh(d^2 x)}{\sinh(dx)}\right] + \Delta_{\mathrm{br}}.
$$
For $L_{\mathrm{sc}}$, using $\cosh^2(\frac{\kappa x}{2}) + \sinh^2(dx) = \frac{1}{2}(\cosh(\kappa x) + \cosh(2dx)) = \cosh(\frac{1+3d}{2}x)\cosh(\frac{1-d}{2}x)$ and $\cosh(\frac{1-d}{2}x) - \cosh(\frac{1+d}{2}x) = -2\sinh(\frac{dx}{2})\sinh(\frac{x}{2})$, we obtain
$$
L_{\mathrm{sc}} = -\frac{\sinh^2(dx)}{\cosh(\frac{1+3d}{2}x)\cosh(\frac{\kappa}{2}x)} - \Delta_{\mathrm{br}}.
$$
Adding $L_{ab} + L_{\mathrm{sc}}$ cancels $\pm \Delta_{\mathrm{br}}$ identically and divides by $2\sinh(dx)$ to yield the exact identity:
$$
\frac{\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+)}{2(x_- x_+)^{d/2}\sinh(dx)}
= \sinh(d\kappa x)\!\left[\frac{\sinh(\kappa^2 x)}{\sinh(\kappa x)} - \frac{\sinh(d^2 x)}{\sinh(d x)}\right] - \frac{\sinh(d x)}{2\cosh(\frac{1+3d}{2}x)\cosh(\frac{\kappa}{2}x)}.
$$
Now evaluate the numerator of $\frac{\sinh(\kappa^2 x)}{\sinh(\kappa x)} - \frac{\sinh(d^2 x)}{\sinh(d x)} - 1$:
$$
2\bigl[\sinh(\kappa^2 x)\sinh(dx) - \sinh(d^2 x)\sinh(\kappa x) - \sinh(\kappa x)\sinh(dx)\bigr]
= \sum_{i=1}^3 \cosh(\alpha_i x) - \sum_{i=1}^3 \cosh(\beta_i x),
$$
with frequency triples $\alpha = (d^2 + 3d + 1,\, |d^2 - d - 1|,\, 1)$ and $\beta = (d^2 + d + 1,\, d^2 + d + 1,\, 2d + 1)$. Direct polynomial expansion (also checked symbolically in Suite 1A) gives:
$$
\sum_{i=1}^3 \alpha_i^2 - \sum_{i=1}^3 \beta_i^2 = 0, \qquad
\alpha_1^2 - \beta_1^2 = 4d(d+1)^2 > 0, \qquad
\alpha_1^2 - \beta_3^2 = d(d+1)(d^2 + 5d + 2) > 0,
$$
$$
\beta_1^2 - \alpha_3^2 = d(d+1)(d^2 + d + 2) > 0, \qquad
\beta_3^2 - \alpha_3^2 = 4d(d+1) > 0.
$$
Thus $(\alpha_1^2, \alpha_2^2, \alpha_3^2)$ strictly majorizes $(\beta_1^2, \beta_2^2, \beta_3^2)$ (in non-increasing order, the top entry of $\alpha^2$ strictly exceeds all entries of $\beta^2$, the bottom entry of $\alpha^2$ is strictly below all entries of $\beta^2$, and the sums match!). Because $f_x(u) := \cosh(\sqrt{u}\, x) = \sum_{j=0}^\infty \frac{x^{2j}}{(2j)!} u^j$ is strictly convex on $[0, \infty)$ for every $x > 0$, Karamata's inequality gives $\sum_{i=1}^3 \cosh(\alpha_i x) > \sum_{i=1}^3 \cosh(\beta_i x)$, hence $\frac{\sinh(\kappa^2 x)}{\sinh(\kappa x)} - \frac{\sinh(d^2 x)}{\sinh(d x)} > 1$. Finally, since $\kappa = 1 + d > 1 \implies \sinh(d\kappa x) > \sinh(d x) > 0$ and $2\cosh(\frac{1+3d}{2}x)\cosh(\frac{\kappa}{2}x) > 2 > 1$,
$$
\frac{\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(x_-, x_+)}{2(x_- x_+)^{d/2}\sinh(dx)}
> \sinh(d\kappa x) - \frac{\sinh(dx)}{2\cosh(\frac{1+3d}{2}x)\cosh(\frac{\kappa}{2}x)} > \sinh(dx) - \frac{1}{2}\sinh(dx) = \frac{1}{2}\sinh(dx) > 0.
$$

**Proof of (2).** Since $M_A$ commutes with $M_A^{2\kappa - 1} = \Lambda D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2}$ and $M_A = D_A + D_A^{-1/2} G_A D_A^{-1/2}$, multiplying $0 = \Lambda^{-1}[M_A, M_A^{2\kappa - 1}]$ on the left and right by $D_A^{1/2}$ gives
$$
\begin{aligned}
0 &= D_A^{1/2}(D_A + D_A^{-1/2} G_A D_A^{-1/2})(D_A^{1/2} G_A^{\kappa - 1} D_A) - (D_A G_A^{\kappa - 1} D_A^{1/2})(D_A + D_A^{-1/2} G_A D_A^{-1/2})D_A^{1/2} \\
&= (D_A^2 G_A^{\kappa - 1} D_A + G_A^\kappa D_A) - (D_A G_A^{\kappa - 1} D_A^2 + D_A G_A^\kappa)
= (G_A^\kappa - D_A G_A^{\kappa - 1} D_A) D_A - D_A (G_A^\kappa - D_A G_A^{\kappa - 1} D_A) = [E_A, D_A].
\end{aligned}
$$
Hence $D_A^{-\kappa/2} E_A D_A^{\kappa/2} = E_A$. Next act with $\mathcal{D}_{\kappa/2}(A, A)$ on $Z_0 := G_A^{\kappa - 1}$: using Holden's equation $D_A^{1/2} G_A^{\kappa - 1} D_A^{1/2} = \Lambda^{-1} M_A^{2\kappa - 1}$ and $D_A^{1/2} M_A D_A^{1/2} = D_A^2 + G_A$,
$$
\mathcal{D}_{\kappa/2}(A, A)[G_A^{\kappa - 1}]
= \Lambda D_A^{1/2} M_A^{1-\kappa} (\Lambda^{-1} M_A^{2\kappa - 1}) M_A^{1-\kappa} D_A^{1/2} - G_A^{1 - \kappa/2} G_A^{\kappa - 1} G_A^{1 - \kappa/2}
= D_A^{1/2} M_A D_A^{1/2} - G_A = D_A^2.
$$
Since $\mathcal{D}_{\kappa/2}(A, A) \succ 0$ by Part (3), $\mathcal{D}_{\kappa/2}(A, A)^{-1}[D_A^2] = G_A^{\kappa - 1}$, so acting with the associated Hermitian linear superoperator $\mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, A)$ on $Y = I_n$ yields
$$
\mathbf{S}_{\kappa/2}^{\mathrm{sym}}(A, A)[I_n]
= \frac{1}{2}\bigl(D_A^{-\kappa/2} E_A D_A^{\kappa/2} + D_A^{\kappa/2} E_A D_A^{-\kappa/2}\bigr) - G_A^\kappa + D_A G_A^{\kappa - 1} D_A
= E_A - E_A = 0.
$$

**Proof of (3).** With $C_A := M_A^{\frac{\kappa - 1}{2}} D_A^{-1/2}$, one has $C_A (D_A^{1/2} M_A^{1 - \kappa} D_A^{1/2}) C_A^* = I_{n_A}$. By All-$\theta$ Polar Congruence at $\theta = 1 - \kappa/2$,
$$
R_A := \Lambda^{-1/2} C_A G_A^{1 - \kappa/2} C_A^*
= \Lambda^{-1/2} M_A^{\frac{\kappa - 1}{2}} \bigl(\Lambda M_A^{\frac{1}{2} - \kappa} \widetilde{G}_A^{\kappa/2} M_A^{\frac{1}{2} - \kappa}\bigr) M_A^{\frac{\kappa - 1}{2}}
= \Lambda^{1/2} M_A^{-\kappa/2} \widetilde{G}_A^{\kappa/2} M_A^{-\kappa/2} \succ 0.
$$
From Master Riccati, $A_A = \Lambda M_A^{-\kappa} \widetilde{G}_A^\kappa M_A^{-\kappa} \prec I_{n_A}$, i.e. $\Lambda \widetilde{G}_A^\kappa \prec M_A^{2\kappa}$. Applying the operator-monotone square root $x \mapsto x^{1/2}$ (Löwner–Heinz) gives $\Lambda^{1/2} \widetilde{G}_A^{\kappa/2} \prec M_A^\kappa$, and conjugating by $M_A^{-\kappa/2}$ yields $0 \prec R_A \prec I_{n_A}$. On a capped block $H_A \preceq x_+ D_A$, we have $A_A = M_A^{-1/2} H_A M_A^{-1/2} \preceq \frac{x_+}{1+x_+} I_{n_A}$, i.e. $\Lambda \widetilde{G}_A^\kappa \preceq \frac{x_+}{1+x_+} M_A^{2\kappa}$, and the identical Löwner–Heinz step yields $R_A \preceq \sqrt{\frac{x_+}{1+x_+}} I_{n_A}$. Thus $\|R_A \otimes R_B^T\|_{\mathrm{op}} = \|R_A\|_{\mathrm{op}} \|R_B\|_{\mathrm{op}} < 1$, $(C_A \otimes \overline{C_B})\mathcal{D}_{\kappa/2}(A, B)(C_A^* \otimes C_B^T) = \Lambda(I_{n_A n_B} - R_A \otimes R_B^T) \succ 0$, and the Neumann series converges in operator norm.

**Proof of (4).** At $\kappa = 2$ ($p = 4/3$), $\mathcal{D}_1(A, B)[Z] = \Lambda(D_A^{1/2} M_A^{-1} D_A^{1/2}) Z (D_B^{1/2} M_B^{-1} D_B^{1/2}) - Z \succ 0$. For the one-sided quadratic form $\mathcal{Q}_1(A, B)[Y, Z] := \operatorname{Tr}(Y^* D_A^{-1} E_A D_A^{-1} Y D_B^2) - \operatorname{Tr}(Y^* G_A Y G_B) + 2\operatorname{Re}\langle D_A Y D_B, Z\rangle_F - \langle Z, \mathcal{D}_1(A, B)[Z]\rangle_F$, write $E_A = G_A^2 - D_A G_A D_A$, $D_B^2 + G_B = D_B^{1/2} M_B D_B^{1/2}$, and $D_A + G_A D_A^{-1} = D_A^{1/2} M_A D_A^{-1/2}$:
$$
\begin{aligned}
\mathcal{Q}_1(A, B)[Y, Z] - \|Z - G_A D_A^{-1} Y D_B\|_F^2
&= -\operatorname{Tr}(Y^* G_A Y D_B^{1/2} M_B D_B^{1/2}) + 2\operatorname{Re}\operatorname{Tr}\bigl(Z^*(D_A^{1/2} M_A D_A^{-1/2}) Y D_B\bigr) \\
&\quad - \Lambda \operatorname{Tr}\bigl(Z^* D_A^{1/2} M_A^{-1} D_A^{1/2} Z D_B^{1/2} M_B^{-1} D_B^{1/2}\bigr).
\end{aligned}
$$
Evaluating at $Z = Z_{A1}(Y) := \Lambda^{-1}(D_A^{-1/2} M_A^2 D_A^{-1/2}) Y (D_B^{1/2} M_B D_B^{-1/2})$, we have $\Lambda(D_A^{1/2} M_A^{-1} D_A^{1/2}) Z_{A1}(Y) (D_B^{1/2} M_B^{-1} D_B^{1/2}) = (D_A^{1/2} M_A D_A^{-1/2}) Y D_B$, and by Holden's equation $M_A^3 = \Lambda D_A^{1/2} G_A D_A^{1/2}$ ($D_A^{-1/2} M_A^3 D_A^{-1/2} = \Lambda G_A$):
$$
\operatorname{Tr}\bigl(Z_{A1}(Y)^*(D_A^{1/2} M_A D_A^{-1/2}) Y D_B\bigr)
= \Lambda^{-1}\operatorname{Tr}\bigl(Y^* (D_A^{-1/2} M_A^3 D_A^{-1/2}) Y (D_B^{1/2} M_B D_B^{1/2})\bigr)
= \operatorname{Tr}(Y^* G_A Y D_B^{1/2} M_B D_B^{1/2}).
$$
Thus the right-hand side vanishes identically, proving $\mathcal{S}_1(A, B)[Y] \ge \mathcal{Q}_1(A, B)[Y, Z_{A1}(Y)] = \|Z_{A1}(Y) - G_A D_A^{-1} Y D_B\|_F^2 \ge 0$. Averaging with the transposed partner $\mathcal{S}_1(B, A)[Y^*] \ge \|Z_{B1}(Y) - D_A Y D_B^{-1} G_B\|_F^2$ proves Part (4). $\square$

### Suite 1 Verbatim Certification Summary

- **Suite 1A (SymPy + 60-dps Scalar Book Identity):** Exact Karamata difference `sum(alpha_i^2) - sum(beta_i^2) = 0`; across `24` grid points ($d \in [0.05, 5]$, $x \in [0.01, 2.5]$), `max|Lam_a-Lam_b|/Lam = 5.22e-60`, `max_rel_err(Book_ID) = 1.05e-55`, `min(kar_term - 1) = 1.9797e-06 > 0`, `min(S_norm) = 2.7501e-04 > 0`.
- **Suite 1B (65-dps `RG_3`, $m_{\mathrm{mat}} = 2$):**

| $p$ | $\kappa$ | $\|[E, D]\|_F$ | $\|\mathcal{D}_{\kappa/2}[G^{\kappa-1}] - D^2\|_F$ | $\|\mathcal{S}[I_3]\|_F$ | $\|R - R_{\mathrm{pol}}\|_F$ | $\lambda_{\max}(R)$ | $\sqrt{\frac{x_+}{1+x_+}}$ | Neumann Factor Err |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $7/4$ | `1.1667` | `7.03e-68` | `7.14e-66` | `2.27e-66` | `3.18e-60` | `0.198823` | `0.754895` | `7.84e-65` |
| $5/3$ | `1.2500` | `4.52e-68` | `5.57e-67` | `3.32e-67` | `2.92e-62` | `0.306185` | `0.750536` | `3.40e-64` |
| $3/2$ | `1.5000` | `6.12e-69` | `2.26e-65` | `2.25e-68` | `2.93e-65` | `0.472640` | `0.740778` | `2.13e-64` |
| $7/5$ | `1.7500` | `1.43e-68` | `8.40e-66` | `9.43e-68` | `6.34e-65` | `0.544528` | `0.734463` | `5.58e-64` |
| $4/3$ | `2.0000` | `2.96e-68` | `3.02e-66` | `4.95e-68` | `3.33e-65` | `0.583425` | `0.730118` | `4.18e-64` |
| $6/5$ | `3.0000` | `4.07e-68` | `2.23e-65` | `1.19e-67` | `9.71e-65` | `0.644595` | `0.721167` | `4.40e-64` |

- **Suite 1C (65-dps $p = 4/3$ All-$n$ Square Identity):** `|Q_A1 - ||.||^2| <= 8.90e-67` (`1.27e-67`, `8.90e-67`, `1.85e-68`) and `|Q_B1 - ||.||^2| <= 1.48e-67` (`0.00e+00`, `3.71e-68`, `1.48e-67`) across `xm x RG3(4/3)`, `xp x RG3(4/3)`, and `RG3 x RG3(4/3)`.

---

## Theorem 2 (Suite 2 — Category I): Hadamard Three-Lines Operator Chain, Squared Holden AM-GM, Two-Sided Log Sandwich, and Exact Polar Schur Complement $\Psi(\beta)$

For any complex $n \times n$ Holden block $(D, H, M, G)$ at level $\Lambda > \Lambda_{\min}(\kappa)$, set $A_0 := \frac{1}{2} M \succ 0$, $B_0 := \widetilde{G}^{1/2} \succ 0$, and define the one-parameter Hermitian operator family
$$
\Phi(s) := A_0^s B_0^{-2s} A_0^s = \Bigl(\frac{1}{2} M\Bigr)^s \widetilde{G}^{-s} \Bigl(\frac{1}{2} M\Bigr)^s \qquad (s \in \mathbb{R}).
$$

**Theorem 2 (Category I).** *For every $n \ge 1$, every $\kappa > 1$, and every complex $n \times n$ Holden block at any $\Lambda > \Lambda_{\min}(\kappa)$:*
1. *(Hadamard Three-Lines Operator Chain).* *For every $s \in [1 - \kappa, \kappa]$, $\Phi(s) \succeq \Phi(s - 1)$ (equivalently $\widetilde{G}^s \preceq \frac{1}{4} M \widetilde{G}^{s - 1} M$).*
2. *(Squared Holden AM-GM & Unconditional $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$).* *Setting $s = 1 \in [1 - \kappa, \kappa]$ gives $\widetilde{G} \preceq \frac{1}{4} M^2$ (with strict inequality whenever $\Lambda \neq 2^m$ or the block has no $y = 1$ summand). Consequently, at $y_A = 1$ ($\Lambda = 2^m$), the Step 1B denominator $\mathcal{D}_{\mathrm{op}}(1, B) := 2^{2\beta} D^{1/2} M^{1 - 2\beta} D^{1/2} - G^{1 - \beta}$ satisfies $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$ unconditionally for ALL $n \ge 1$ in both Regime I ($\alpha = \frac{1}{2}$) and Regime II ($\alpha = 1$), and indeed for all $\alpha \in [0, 1]$!*
3. *(Two-Sided Logarithmic & Power Sandwiches).* *$\frac{\ln \Lambda}{2\kappa} I_n \prec \ln M - \frac{1}{2}\ln\widetilde{G} \prec \frac{\ln \Lambda}{2(\kappa - 1)} I_n$ for all $\kappa > 1$; for $\kappa \ge 3/2$, $\Lambda^{\frac{1}{2\kappa}} \widetilde{G}^{1/2} \prec M \prec \Lambda^{\frac{1}{2(\kappa - 1)}} \widetilde{G}^{1/2}$.*
4. *(Exact Polar Schur Complement Equivalence at $y_A = 1$).* *At $y_A = 1$ ($\Lambda = 2^m$, where $E_A(1) = 0$) and any $\beta$ with $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$, setting $L_c := 2^{\frac{1}{2} - \beta} M^{\beta - \frac{1}{2}} D^{-1/2}$ and $\Psi(\beta) := \Phi(-\kappa + \beta) + \Phi(\kappa - 1 + \beta)$,*
   $$
   L_c \bigl(D G^{-\beta} D - \mathcal{D}_{\mathrm{op}}(1, B)\bigr) L_c^* = \Psi(\beta) - 2 I_n,
   \qquad
   S_{\mathrm{opt}, \beta}(1, B) := D \mathcal{D}_{\mathrm{op}}(1, B)^{-1} D - G^\beta \succeq 0 \iff \Psi(\beta) \succeq 2 I_n.
   $$
   *Moreover, $\Psi(0) = 2 I_n$ is Master Riccati itself, while both physical endpoints close unconditionally in 1 line for ALL $n \ge 1$ and ALL $\kappa > 1$:*
   $$
   \Psi\!\left(\frac{1}{2}\right) = \Phi\!\left(-\frac{m}{2}\right) + \Phi\!\left(-\frac{m}{2}\right)^{-1} \succeq 2 I_n, \qquad
   \Psi(1) = \frac{1}{2}\bigl(A(I_n - A)\bigr)^{-1} \succeq 2 I_n.
   $$

### Proof of Theorem 2

**Proof of (1).** Consider the entire analytic matrix function $K(z) := \widetilde{G}^{\frac{1 + mz}{4}} A_0^{-1} \widetilde{G}^{\frac{1 - mz}{4}}$ on the strip $\operatorname{Re}(z) \in [-1, 1]$. On the right boundary $z = 1 + iy$ ($y \in \mathbb{R}$), since $\frac{1 + m}{4} = \frac{\kappa}{2}$ and $\frac{1 - m}{4} = \frac{1 - \kappa}{2}$,
$$
K(1 + iy) = \widetilde{G}^{i m y / 4} \bigl(2 \widetilde{G}^{\kappa/2} M^{-1} \widetilde{G}^{(1-\kappa)/2}\bigr) \widetilde{G}^{-i m y / 4} = \widetilde{G}^{i m y / 4} \bigl(2 W_B(1)\bigr) \widetilde{G}^{-i m y / 4},
$$
so $\|K(1 + iy)\|_{\mathrm{op}} = \|2 W_B(1)\|_{\mathrm{op}} \le 1$. On the left boundary $z = -1 + iy$, $K(-1 + iy) = \widetilde{G}^{i m y / 4} (2 W_B(1)^*) \widetilde{G}^{-i m y / 4}$, so $\|K(-1 + iy)\|_{\mathrm{op}} = \|2 W_B(1)^*\|_{\mathrm{op}} \le 1$. By the Hadamard Three-Lines Theorem applied to $z \mapsto \langle u, K(z) v\rangle$ for arbitrary unit vectors $u, v \in \mathbb{C}^n$, $\|K(x)\|_{\mathrm{op}} \le 1$ for all $x \in [-1, 1]$. Setting $s := \frac{1 + mx}{2} \in [1 - \kappa, \kappa]$, we have $K(x) = B_0^s A_0^{-1} B_0^{1-s}$, so $\|K(x)\|_{\mathrm{op}} \le 1 \iff B_0^s A_0^{-1} B_0^{2 - 2s} A_0^{-1} B_0^s \preceq I_n \iff A_0^{-1} B_0^{2 - 2s} A_0^{-1} \preceq B_0^{-2s} \iff \Phi(s - 1) \preceq \Phi(s)$ (equivalently $\widetilde{G}^s \preceq \frac{1}{4} M \widetilde{G}^{s-1} M$).

**Proof of (2).** Putting $s = 1 \in [1 - \kappa, \kappa]$ in Part (1) gives $I_n = \Phi(0) \preceq \Phi(1) = A_0 B_0^{-2} A_0 \iff B_0^2 \preceq A_0^2 \iff \widetilde{G} \preceq \frac{1}{4} M^2$. Moreover, equality $A_0^2 v = B_0^2 v$ ($v \neq 0$) forces the unit vectors $w := A_0 v / \|A_0 v\|$ and $u := B_0 v / \|A_0 v\|$ to satisfy $\langle u, K(1/m) w\rangle = \langle u, B_0 A_0^{-1} w\rangle = 1$ at the interior strip point $x = 1/m \in (0, 1)$, so by the Maximum Modulus Principle $\langle u, K(z) w\rangle \equiv 1$ on $|\operatorname{Re} z| \le 1$; evaluating on $z = 1/m + iy$ forces $B_0 A_0^{-1} \widetilde{G}^{-imy/4} w = \widetilde{G}^{-imy/4} u$ for all $y \in \mathbb{R}$, so $B_0 = A_0$ on the $\widetilde{G}$-cyclic subspace of $w$, where Master Riccati reduces to $\Lambda 4^{-\kappa} + \Lambda^{-1} 4^{\kappa - 1} = 1 \iff \Lambda = 2^m$ and $A = \frac{1}{2} I$ (a decoupled $y = 1$ scalar summand); hence $\widetilde{G} \prec \frac{1}{4} M^2$ strictly whenever $\Lambda \neq 2^m$ or the block has no $y = 1$ summand. For any $\alpha \in [0, 1]$, applying operator-monotone $x \mapsto x^\alpha$ to $B_0^2 \preceq A_0^2$ gives $B_0^{2\alpha} \preceq A_0^{2\alpha} \iff \Phi(-\alpha) = A_0^{-\alpha} B_0^{2\alpha} A_0^{-\alpha} \preceq I_n \prec 2 I_n$. By Part (4)'s congruence (computed directly for $\mathcal{D}_{\mathrm{op}}$ below), $L_c \mathcal{D}_{\mathrm{op}}(1, B) L_c^* = 2 I_n - \Phi(-\alpha) \succeq I_n \succ 0$, proving $\mathcal{D}_{\mathrm{op}}(1, B) \succ 0$ unconditionally for all $n \ge 1$ and all $\alpha \in [0, 1]$.

**Proof of (3).** From $X_0^* X_0 + Y_0^* Y_0 = I_n$ with $X_0, Y_0$ invertible, $X_0 X_0^* \prec I_n$ and $Y_0 Y_0^* \prec I_n$ give $\Lambda \widetilde{G}^\kappa \prec M^{2\kappa}$ and $M^{2(\kappa - 1)} \prec \Lambda \widetilde{G}^{\kappa - 1}$. Applying operator-monotone $\ln$ gives $\frac{\ln \Lambda}{2\kappa} I_n \prec \ln M - \frac{1}{2}\ln\widetilde{G} \prec \frac{\ln \Lambda}{2(\kappa - 1)} I_n$. When $\kappa \ge 3/2$, both $\frac{1}{2\kappa} \in (0, \frac{1}{3}]$ and $\frac{1}{2(\kappa - 1)} \in (0, 1]$ lie in $(0, 1]$, so Löwner–Heinz yields $\Lambda^{\frac{1}{2\kappa}} \widetilde{G}^{1/2} \prec M \prec \Lambda^{\frac{1}{2(\kappa - 1)}} \widetilde{G}^{1/2}$.

**Proof of (4).** Since $G^\beta, \mathcal{D}_{\mathrm{op}}(1, B) \succ 0$, taking inverses reverses Loewner order: $D \mathcal{D}_{\mathrm{op}}^{-1} D \succeq G^\beta \iff D^{-1} \mathcal{D}_{\mathrm{op}} D^{-1} \preceq G^{-\beta} \iff D G^{-\beta} D - \mathcal{D}_{\mathrm{op}} \succeq 0$. Recall $\Lambda = 2^{2\kappa - 1}$ and $\alpha = \kappa - \beta$, so $\Lambda 2^{1 - 2\alpha} = 2^{2\beta}$ and $\mathcal{D}_{\mathrm{op}}(1, B) = 2^{2\beta} D^{1/2} M^{1 - 2\beta} D^{1/2} - G^{1 - \beta}$. Conjugating by $L_c := 2^{\frac{1}{2} - \beta} M^{\beta - \frac{1}{2}} D^{-1/2}$:
- $L_c (2^{2\beta} D^{1/2} M^{1 - 2\beta} D^{1/2}) L_c^* = 2 I_n$;
- By All-$\theta$ Polar Congruence at $\theta = -\beta$: $D^{1/2} G^{-\beta} D^{1/2} = 2^{1 - 2\kappa} M^{\kappa - \frac{1}{2}} \widetilde{G}^{1 - \kappa - \beta} M^{\kappa - \frac{1}{2}}$, so
  $$
  L_c (D G^{-\beta} D) L_c^* = 2^{2 - 2\kappa - 2\beta} M^{\kappa - 1 + \beta} \widetilde{G}^{1 - \kappa - \beta} M^{\kappa - 1 + \beta} = \Phi(\kappa - 1 + \beta);
  $$
- By All-$\theta$ Polar Congruence at $\theta = 1 - \beta$: $D^{-1/2} G^{1 - \beta} D^{-1/2} = 2^{2\kappa - 1} M^{\frac{1}{2} - \kappa} \widetilde{G}^{\kappa - \beta} M^{\frac{1}{2} - \kappa}$, so
  $$
  L_c G^{1 - \beta} L_c^* = 2^{2\kappa - 2\beta} M^{\beta - \kappa} \widetilde{G}^{\kappa - \beta} M^{\beta - \kappa} = \Phi(-\kappa + \beta).
  $$
Combining gives $L_c(D G^{-\beta} D - \mathcal{D}_{\mathrm{op}}(1, B)) L_c^* = \Phi(-\kappa + \beta) + \Phi(\kappa - 1 + \beta) - 2 I_n = \Psi(\beta) - 2 I_n$. At $\beta = 0$, $\Phi(-\kappa) = 2 A$ and $\Phi(\kappa - 1) = 2(I_n - A)$, so $\Psi(0) = 2 I_n$. At $\beta = \frac{1}{2}$, $-\kappa + \frac{1}{2} = -\frac{m}{2}$ and $\kappa - \frac{1}{2} = +\frac{m}{2}$, so $\Psi(\frac{1}{2}) = \Phi(-\frac{m}{2}) + \Phi(-\frac{m}{2})^{-1} \succeq 2 I_n$ (since $X + X^{-1} \succeq 2 I_n$ for every $X \succ 0$). At $\beta = 1$, $\Phi(1 - \kappa) = \Phi(\kappa - 1)^{-1} = \frac{1}{2}(I_n - A)^{-1}$ and $\Phi(\kappa) = \Phi(-\kappa)^{-1} = \frac{1}{2} A^{-1}$, so $\Psi(1) = \frac{1}{2} A^{-1} + \frac{1}{2}(I_n - A)^{-1} = \frac{1}{2}(A(I_n - A))^{-1} \succeq 2 I_n$ (since $0 \prec A \prec I_n \implies A(I_n - A) \preceq \frac{1}{4} I_n$). $\square$

*Remark (Sharpness of $\beta \in [0, 1]$).* The window $\beta \in [0, 1]$ ($t = 2\beta - 1 \in [-1, 1]$, matching the Hadamard strip!) is sharp for non-commuting blocks: while scalar $\Psi(\beta) = 2 r^\beta > 2$ holds for all $\beta > 0$, on non-commuting $3 \times 3$ Holden blocks at $\kappa = 3$, $\Psi(\beta) - 2 I_3$ is strictly positive on $\beta \in [\frac{1}{2}, 1]$ (`1.3705e-04` at $\beta = 3/4$) yet becomes strictly indefinite for $\beta > 1$.

### Suite 2 Verbatim Certification Summary

- **Suite 2A (65-dps `RG_3`, $m_{\mathrm{mat}} = 2$):**

| $p$ | $\kappa$ | $\|W(1)\|_{\mathrm{op}}$ | $\min_s(\Phi(s) - \Phi(s-1))$ | $\min(\frac{1}{4} M^2 - \widetilde{G})$ | Log Lower Gap | Log Upper Gap | Power Gap ($\kappa \ge 3/2$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $7/4$ | `1.1667` | `0.472333` | `6.9477e-02` | `2.8852e-10` | `1.5530e+00` | `1.6146e-03` | n/a ($\kappa < 3/2$) |
| $5/3$ | `1.2500` | `0.474358` | `6.6053e-02` | `8.6620e-08` | `1.0657e+00` | `7.4452e-03` | n/a ($\kappa < 3/2$) |
| $3/2$ | `1.5000` | `0.483934` | `4.5381e-02` | `3.5857e-05` | `5.4709e-01` | `3.5886e-02` | `1.8739e-03` |
| $7/5$ | `1.7500` | `0.489630` | `3.1296e-02` | `3.0967e-04` | `3.7195e-01` | `5.8398e-02` | `8.6790e-03` |
| $4/3$ | `2.0000` | `0.492837` | `2.2631e-02` | `9.2952e-04` | `2.8430e-01` | `7.0548e-02` | `1.6107e-02` |
| $6/5$ | `3.0000` | `0.497490` | `8.7111e-03` | `4.2357e-03` | `1.5046e-01` | `7.5317e-02` | `3.9203e-02` |

- **Suite 2B (`12` Complex $3 \times 3$ Blocks at $y_A = 1$, $\Lambda = 2^m$):** Exact relative congruence error $\le$ `1.24e-12` (`4.95e-15` to `1.24e-12`), `max|Psi(0) - 2I| <= 1.22e-12`, `max_D_ratio <= 1.000000` (hitting exact tightness `1.000000` and $\Psi \approx 2I$ on reducible $2\times 2 \oplus (y=1)$ samples at $\kappa \in \{1.15, 2.00\}$ and strictly positive margins `7.6984e-05` to `1.2530e-01` on the irreducible samples at $\kappa \in \{1.25, 1.50, 1.75, 3.00\}$).

---

## Theorem 3 (Suite 3 — Categories I & II): Complete Unconditional Complex $2 \times 2$ Closure Across ALL $p \in (1, 2)$ ($\kappa \in (1, \infty)$ — Closing All of Regime III!)

For any irreducible complex $2 \times 2$ Holden block at any $\kappa > 1$ ($m = 2\kappa - 1 > 1$) and any $\Lambda > \Lambda_{\min}(\kappa)$, polar Riccati reduction puts $M = \operatorname{diag}(e^{-y_M}, e^{y_M})$ and $\widetilde{G} = u^2 U_\phi \operatorname{diag}(e^{-y_G}, e^{y_G}) U_\phi^*$ with $y_M > 0$, spectral ratio $\lambda := \frac{y_G}{2 y_M} \in (\frac{1}{2}, 1)$, angle $\gamma := \cos(2\phi) = 1 - 2s \in (\frac{2\sqrt{2}}{3}, 1)$ ($c := \cos^2\phi = 1 - s$), and
$$
\widetilde{W} := \frac{2s}{c} \cosh(m y_G) = \frac{1 - \gamma}{1 + \gamma}\cdot 2\cosh(m y_G).
$$
Let $L(t) := \frac{1}{2}\operatorname{Tr}\bigl(u^{-2t} W_B(t)^* W_B(t)\bigr) = \cosh(g(t))$ ($g(t) \ge 0$), where the eigenvalues of $4^t W_B(t)^* W_B(t)$ are $e^{g(t) - \alpha_0 t}$ and $e^{-g(t) - \alpha_0 t}$ with $\alpha_0 := 2\ln(1/(2u)) \ge 0$. As established in the exact $2 \times 2$ polar decomposition,
$$
L(t) = c^2 M_1(t) + s^2 \cosh\bigl(t(2y_M + y_G)\bigr) + 2cs \cosh(t y_G),
\qquad
M_1(t) := \cosh\bigl(t(2y_M - y_G)\bigr) + \widetilde{W}\bigl(\cosh(2 t y_M) - 1\bigr),
$$
with frequency ratio $r := \frac{2 y_M}{2 y_M - y_G} = \frac{1}{1 - \lambda} > 2$, so that **$1 - \frac{1}{r} = \lambda \in (\frac{1}{2}, 1)$**! Notice that in Regime III ($\kappa > 2$, $m > 3$), $\widetilde{W}$ exceeds $\frac{1}{2}$ (approaching $\lambda$ as $\kappa \to \infty$), so the V11 bound $\widetilde{W} < \frac{1}{2}$ fails in Regime III — **yet the sharp upgraded threshold $W_{\max}(r) = 1 - \frac{1}{r} = \lambda$ succeeds across ALL $\kappa \in (1, \infty)$!**

**Lemma 3.1 (Upgraded Two-Term Perturbation Lemma — Category II Exact Rational Certificate).** *For every $r \ge 2$ and every $W \in (0, 1 - \frac{1}{r}]$, the function $M_1(\tau) := \cosh(\tau) + W(\cosh(r\tau) - 1)$ satisfies $\frac{d^2}{d\tau^2}\operatorname{arccosh}(M_1(\tau)) > 0$ for all $\tau > 0$.*

*Proof.* Set $A := \cosh(\tau) - 1 > 0$, $B := \cosh(r\tau) - 1 > 0$, $S_1 := \sinh(\tau) = \sqrt{A(A+2)}$, and $S_2 := \sinh(r\tau) = \sqrt{B(B+2)}$. The sign of $\frac{d^2}{d\tau^2}\operatorname{arccosh}(M_1(\tau))$ is the sign of $N(\tau; W) := M_1'' (M_1^2 - 1) - M_1 (M_1')^2 = W \cdot (c_1 + W c_2 + W^2 c_3)$, where $c_3 = -r^2 B^2 < 0$. Because $W \mapsto c_1 + W c_2 + W^2 c_3$ is strictly concave in $W$, positivity on $(0, 1 - \frac{1}{r}]$ holds if it holds at the two endpoints $W = 0$ and $W = 1 - \frac{1}{r} = \frac{r - 1}{r}$:
- **Endpoint $W = 0$ (Category I 1-line identity):** Writing $X := A(A+2) = \sinh^2\tau > 0$, $c_1 = P_0 - 2r(A+1) S_1 S_2$ with $P_0 = r^2 X(B+1) + B(X+2) > 0$, and $P_0^2 - 4r^2(X+1) X B(B+2) = \bigl(r^2 X(B+1) - B(X+2)\bigr)^2 + 4 r^2 X B (B - X) > 0$, since $r \ge 2 \implies B = \cosh(r\tau) - 1 \ge \cosh(2\tau) - 1 = 2\sinh^2\tau = 2X > X$.
- **Endpoint $W = 1 - \frac{1}{r}$ (Category II SymPy exact integer-polynomial certificate):** Clear denominators by $r^2$: $Q_{\mathrm{end}} := r^2 c_1 + r(r - 1) c_2 + (r - 1)^2 c_3 = P_{\mathrm{end}} - q_{\mathrm{end}} S_1 S_2$. Substitute $B = \frac{1}{2} r^2 A(A + 2) + \Delta_B$ (valid since $\cosh(r\tau) - 1 \ge \frac{1}{2} r^2 \sinh^2\tau$ for all $r \ge 2, \tau > 0$, with exact equality at $r = 2$ and strict inequality for $r > 2$ — proved by Taylor comparison $(r\tau)^{2j}/(2j)! \ge \frac{r^2}{2}\cdot \frac{2^{2j-1}\tau^{2j}}{(2j)!}$ for all $j \ge 1$ when $r \ge 2$) and $r = 2 + \delta_r$ ($\delta_r \ge 0$, $\Delta_B \ge 0$, $A > 0$). Exact integer-polynomial expansion in SymPy (Suite 3A) proves:
  1. $P_{\mathrm{end}}(A, \Delta_B, \delta_r)$ has **`72` monomials with `0` negative coefficients**, and its pure-$A$ slice at $\delta_r = \Delta_B = 0$ is $P_{\mathrm{end}}(A, 0, 0) = 8 A(A + 2)(5A^3 + 18A^2 + 16A + 4) > 0$, hence $P_{\mathrm{end}} > 0$ strictly for all $A > 0, \Delta_B \ge 0, \delta_r \ge 0$;
  2. $P_{\mathrm{end}}^2 - q_{\mathrm{end}}^2 A(A+2) B(B+2)$ has **`370` monomials**, of which ONLY **`2`** have negative coefficients (`-8 A dB^4` and `-16 A dB^4 dr`);
  3. Subtracting the manifestly nonnegative square $4(1 + 2\delta_r)(A - 1)^2 \Delta_B^4 \ge 0$ leaves **`368` strictly positive monomials (`0` negative)**, whose pure-$A$ slice at $\delta_r = \Delta_B = 0$ is $64 A^4(A + 2)^3(9A^3 + 34A^2 + 32A + 8) > 0$!
Thus $Q_{\mathrm{end}} > 0$ strictly for all $r \ge 2$ and $\tau > 0$, completing Lemma 3.1. $\square$

**Lemma 3.2 (All-$m > 1$ Book Proof of $\widetilde{W} < \lambda$ — Category I).** *For every $m = 2\kappa - 1 > 1$, every $y_M > 0$, and every $\lambda \in (\frac{1}{2}, 1)$, one has $\widetilde{W} < \lambda = 1 - \frac{1}{r}$ strictly.*

*Proof.* Set $Y := m y_G > 0$ and fix the threshold $C_1 := \frac{11}{4} = 2.75 > e$. By sharp universal angle rigidity $\gamma = \cos(2\phi) > \frac{2\sqrt{2}}{3}$, we have $\frac{2s}{c} = \frac{1 - \gamma}{1 + \gamma} \cdot 2 < 2(17 - 12\sqrt{2})$.
- **Case 1 ($Y \le \frac{11}{4}$, all $m > 1$):** $\widetilde{W} < 2(17 - 12\sqrt{2})\cosh(\frac{11}{4}) = \text{\texttt{0.462357949784}} < \frac{1}{2} < \lambda$.
- **Case 2a ($Y \ge \frac{11}{4}$ and $m \in (1, 3]$):** By the exact V11 Theorem 4(3) monotonicity bound on $m \in (1, 3]$, $\widetilde{W} < B(3; \frac{11}{4}) = \frac{4\sqrt{3}(3 - 2\sqrt{2})\cosh(11/4)}{3(\cosh(11/4) - \cosh(11/12))} = \text{\texttt{0.485985558458}} < \frac{1}{2} < \lambda$.
- **Case 2b ($Y \ge \frac{11}{4}$ and $m > 3$):** Using $1 - \gamma = \frac{\sinh(y_G - y_M)/\sinh(y_M) - \sinh(m(y_G - y_M))/\sinh(m y_M)}{2\sinh(\kappa y_G)\sinh((\kappa - 1)y_G)}$ with $2\sinh(\kappa y_G)\sinh((\kappa - 1)y_G) = \cosh(m y_G) - \cosh(y_G) = \cosh(Y) - \cosh(Y/m)$ and $\gamma = 1 - (1 - \gamma) > 1 - \frac{1}{\cosh(Y) - \cosh(Y/m)}$ (so $\frac{1 + \gamma}{2} > 1 - \frac{1}{2(\cosh Y - \cosh(Y/m))}$), we obtain
  $$
  \widetilde{W} = \frac{1 - \gamma}{(1 + \gamma)/2}\cosh(Y)
  < \frac{N(Y, m, \lambda)}{\bigl(1 - a(Y)\bigr)\bigl(1 - b(Y)\bigr)},
  $$
  where $N := \frac{\sinh((2\lambda - 1) y_M)}{\sinh(y_M)} - \frac{\sinh(m(2\lambda - 1) y_M)}{\sinh(m y_M)}$, $a(Y) := \frac{\cosh(Y/3)}{\cosh(Y)} \ge \frac{\cosh(Y/m)}{\cosh(Y)}$, and $b(Y) := \frac{1}{2(\cosh(Y) - \cosh(Y/3))} \ge \frac{1}{2(\cosh(Y) - \cosh(Y/m))}$ (since $m > 3$). Write $z := 2\lambda - 1 \in (0, 1)$, $\varepsilon := 1 - \lambda = \frac{1 - z}{2} \in (0, \frac{1}{2})$, and $s := \frac{\varepsilon}{1 - \varepsilon} = \frac{1 - \lambda}{\lambda} \in (0, 1)$, so $2\lambda m y_M = Y$ gives $(1 - z) m y_M = \frac{2\varepsilon}{2\lambda} Y = s Y$. Because $z \mapsto 1 - e^{-2zu}$ is concave on $[0, 1]$, we have $z e^{-(1-z)u} < \frac{\sinh(zu)}{\sinh u} < z$ for every $u > 0, z \in (0, 1)$. Applying the upper bound to the first term of $N$ and the lower bound to the second yields
  $$
  \frac{N}{\lambda} < \frac{z}{\lambda}\bigl(1 - e^{-(1-z) m y_M}\bigr) = (1 - s)(1 - e^{-s Y}).
  $$
  Set $s_0 := \frac{\ln Y}{Y}$. Since $Y \ge \frac{11}{4} > e$, $\ln Y > 1$, so:
  - if $s \ge s_0$, then $(1 - s)(1 - e^{-s Y}) < 1 - s \le 1 - \frac{\ln Y}{Y} < 1 - \frac{1}{Y}$;
  - if $s < s_0$, then $(1 - s)(1 - e^{-s Y}) < 1 - e^{-s_0 Y} = 1 - \frac{1}{Y}$.
  Thus $\frac{N}{\lambda} < 1 - \frac{1}{Y}$ unconditionally for all $s \in (0, 1), Y \ge \frac{11}{4}$! Meanwhile, on $[\frac{11}{4}, \infty)$, $u_1(Y) := Y a(Y)$ and $u_2(Y) := Y b(Y)$ are strictly decreasing because
  $$
  \frac{u_1'(Y)}{u_1(Y)} = \frac{1}{Y} + \frac{1}{3}\tanh\!\left(\frac{Y}{3}\right) - \tanh(Y) < \frac{4}{11} + \frac{1}{3} - \tanh\!\left(\frac{11}{4}\right) = \text{\texttt{-0.29489003}} < 0,
  $$
  $$
  \frac{u_2'(Y)}{u_2(Y)} = \frac{1}{Y} - \frac{\sinh(Y) - \frac{1}{3}\sinh(Y/3)}{\cosh(Y) - \cosh(Y/3)} < \frac{4}{11} - \frac{2}{3}\tanh\!\left(\frac{11}{4}\right) = \text{\texttt{-0.29760345}} < 0
  $$
  (using $\sinh(Y) - \frac{1}{3}\sinh(Y/3) > \frac{2}{3}\sinh(Y) > \frac{2}{3}\tanh(Y)(\cosh(Y) - \cosh(Y/3))$). Hence for all $Y \ge \frac{11}{4}$,
  $$
  Y\bigl(a(Y) + b(Y)\bigr) = u_1(Y) + u_2(Y) \le u_1\!\left(\frac{11}{4}\right) + u_2\!\left(\frac{11}{4}\right) = \text{\texttt{0.722634841094}} < 1 \implies (1 - a(Y))(1 - b(Y)) > 1 - a(Y) - b(Y) > 1 - \frac{1}{Y},
  $$
  and therefore $\frac{\widetilde{W}}{\lambda} < \frac{1 - 1/Y}{1 - 1/Y} = 1$, i.e. $\widetilde{W} < \lambda$ for ALL $m > 1$! $\square$

**Theorem 3 (Unconditional All-$p \in (1, 2)$ Complex $2 \times 2$ Closure — Categories I & II).** *For EVERY complex $2 \times 2$ Holden block $B$, EVERY $p \in (1, 2)$ ($\kappa \in (1, \infty)$ — Regimes I, II, AND III), EVERY $\Lambda > \Lambda_{\min}(\kappa)$, EVERY $t \in [0, 1]$, and EVERY integer $k \ge 1$:*
1. $g''(t) \ge 0$ on $[0, 1]$ (strictly positive on irreducible blocks), hence $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$, $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$, and $\mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0$;
2. *(All-$k$ Unlogged Schatten-$2k$ Convexity).* *Setting $\Phi_k(t) := \operatorname{Tr}\bigl((4^t W_B(t)^* W_B(t))^k\bigr)$, one has $\Phi_k''(t) \ge 0$ identically on $[0, 1]$.*

*Proof.* By Lemmas 3.1–3.2, $\tau \mapsto \operatorname{arccosh}(M_1(\tau))$ is strictly convex, while $\cosh(t(2y_M + y_G))$ and $\cosh(t y_G)$ have linear $\operatorname{arccosh}$. Since $w \mapsto \cosh(w)$ is convex and $\operatorname{arccosh}$ of a convex combination of log-convex/$\operatorname{arccosh}$-convex terms $c^2 M_1 + s^2 \cosh(t(2y_M+y_G)) + 2cs \cosh(t y_G)$ preserves convexity (as $\frac{d^2}{dt^2}\operatorname{arccosh}(\sum w_i \cosh(g_i)) \ge 0$ by Cauchy–Schwarz whenever $g_i'' \ge 0$), $g''(t) \ge 0$. Because $g(0) = 0$ and $g(1) \le \alpha_0$ (from $\|W_B(1)\|_{\mathrm{op}} \le \frac{1}{2}$), convexity gives $g(t) \le \alpha_0 t \iff 2^t \|W_B(t)\|_{\mathrm{op}} = e^{(g(t) - \alpha_0 t)/2} \le 1$, which implies $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$ and (differentiating at $t = 0^+$) $\mathcal{I}_\kappa \succeq 0$. For Part (2), $\Phi_k(t) = e^{-k\alpha_0 t}(e^{kg(t)} + e^{-kg(t)})$, and differentiating twice gives the 1-line sum-of-nonnegative-terms identity:
$$
\Phi_k''(t) = e^{-k\alpha_0 t}\!\Bigl[k^2 (g'(t) - \alpha_0)^2 e^{k g(t)} + k^2 (g'(t) + \alpha_0)^2 e^{-k g(t)} + k g''(t)\bigl(e^{k g(t)} - e^{-k g(t)}\bigr)\Bigr] \ge 0,
$$
since $g(t) \ge 0 \implies e^{k g(t)} \ge e^{-k g(t)}$ and $g''(t) \ge 0$. $\square$

### Suite 3 Verbatim Certification Summary (`250` Blocks up to $\kappa = 5000$)

| $\kappa$ | Blocks | $\max(\widetilde{W}/\lambda)$ | $\min g''(t)$ | $\max(2^t \|W_B(t)\|_{\mathrm{op}})$ | $\min \Phi_1''(t)$ | $\min \Phi_4''(t)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1.01` | `25` | `0.115061` | `1.6767e-13` | `0.947340` | `0.59734` | `0.00016499` |
| `1.05` | `25` | `0.125806` | `1.6767e-13` | `0.981553` | `0.70941` | `0.015596` |
| `1.25` | `25` | `0.184360` | `1.6767e-13` | `0.999399` | `0.39533` | `0.27038` |
| `1.50` | `25` | `0.259703` | `1.6767e-13` | `0.999735` | `0.12594` | `0.37296` |
| `2.00` | `25` | `0.380336` | `1.6767e-13` | `0.999522` | `0.024809` | `0.096356` |
| `2.50` | `25` | `0.479985` | `1.6767e-13` | `0.999905` | `0.0078351` | `0.001747` |
| `3.00` | `25` | `0.561190` | `1.6767e-13` | `0.999992` | `0.0032062` | `1.6952e-5` |
| `10.00` | `25` | `0.804199` | `1.6768e-13` | `1.000000` | `4.7583e-8` | `2.9381e-37` |
| `100.00` | `25` | `0.951948` | `1.6817e-13` | `0.999997` | `7.2282e-113` | `6.8118e-463` |
| `1000.00` | `15` | `0.958088` | `2.1265e-13` | `0.999391` | `1.687e-74` | `3.5758e-309` |
| `5000.00` | `10` | `0.957981` | `4.5634e-13` | `0.992085` | `1.547e-35` | `1.5908e-151` |

---

## Theorem 4 (Suite 4 — Categories I & III): All-$n$ Unlogged Schatten-$2k$ Convexity Theory, Exact Identities, Three Sharp Obstructions, and Adversarial $n = 3, 4$ Stress

Because log-convexity $\partial_t^2 \ln(4^t \|W_B(t)\|_{\mathrm{op}}^2) \ge 0$ fails on genuine $3 \times 3$ Holden blocks (V11 Theorem 2 Obs 6), we pivot to **unlogged Schatten-$2k$ convexity** of $\Phi_k(t) := \operatorname{Tr}\bigl(S(t)^k\bigr)$ where $S(t) := \widehat{W}(t)^* \widehat{W}(t)$ and $\widehat{W}(t) := 2^t W_B(t) = \widetilde{G}^{\frac{m+t}{4}} A_0^{-t} \widetilde{G}^{-\frac{m-t}{4}}$. Set $H_1 := \ln A_0 = \ln(\frac{1}{2}M)$, $H_2 := \frac{1}{2}\ln\widetilde{G}$, $\Delta_{\ln} := H_1 - H_2$, and $\mathcal{I}_\kappa := \frac{1}{2}\bigl(\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4} + \widetilde{G}^{-m/4}\Delta_{\ln}\widetilde{G}^{m/4}\bigr)$.

**Theorem 4 (Parts (1)–(4) Category I; Part (5) Category III).**
1. *(Exact $k \to \infty$ Sufficiency for All-$n$ Step 1B at $y_A = 1$).* *For any $n \times n$ Holden block $B$, if $\Phi_k''(t) \ge 0$ on $[0, 1]$ for all integers $k \ge 1$, then $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$ for all $t \in [0, 1]$.*
2. *(Holden-Free Exact $t = 0$ Schatten-$2k$ Identity for All $n \ge 1, k \ge 1$).* *For arbitrary SPD matrices $M, \widetilde{G} \succ 0$ and every integer $k \ge 1$,*
   $$
   \Phi_k''(0) = 2k\Bigl(\|\Delta_{\ln}\|_F^2 + \|\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4}\|_F^2\Bigr) + 4k(k - 1)\|\mathcal{I}_\kappa\|_F^2 \ge 4k\|\Delta_{\ln}\|_F^2 + 4k(k - 1)\|\mathcal{I}_\kappa\|_F^2 \ge 0.
   $$
3. *(Exact All-$t$ Linear-ODE & Lyapunov/Schur-Multiplier Forms).* *Defining $C(t) := \widetilde{G}^{\frac{m+t}{2}} A_0^{-t}$, $C(t)$ solves the autonomous linear commutator ODE $C'(t) = H_2 C(t) - C(t) H_1$, $\Phi_1(t) = \operatorname{Tr}\bigl(C(t)\widetilde{G}^{-m} C(t)\bigr)$, and*
   $$
   \Phi_1''(t) = \operatorname{Tr}\bigl(C''(t)\widetilde{G}^{-m} C(t) + 2 C'(t)\widetilde{G}^{-m} C'(t) + C(t)\widetilde{G}^{-m} C''(t)\bigr).
   $$
   *Moreover, $2\widetilde{G}^{m/4}\mathcal{I}_\kappa \widetilde{G}^{m/4} = \widetilde{G}^{m/2}\Delta_{\ln} + \Delta_{\ln}\widetilde{G}^{m/2}$, so in the eigenbasis $V_G$ of $\widetilde{G} = V_G \operatorname{diag}(g_1, \dots, g_n) V_G^*$, $\mathcal{I}_\kappa \succeq 0 \iff C^{(m/4)} \circ (V_G^* \Delta_{\ln} V_G) \succeq 0$, where $C^{(m/4)}_{ij} := \cosh\!\bigl(\frac{m}{4}\ln\frac{g_i}{g_j}\bigr)$.*
4. *(Three Sharp Structural Obstructions — Category I Disproofs).*
   - **Obs A (Non-Holden $\|W(1)\|_{\mathrm{op}} \le \frac{1}{2}$ Counterexample):** Imposing $\|W(1)\|_{\mathrm{op}} \le \frac{1}{2}$ alone (which enforces $\widetilde{G} \preceq \frac{1}{4} M^2$, $\Delta_{\ln} \succ 0$, $\rho(W(t)) \le 2^{-t}$, and $\det(W(t)) \le 2^{-nt}$) does NOT imply $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$, $\mathcal{I}_\kappa \succeq 0$, or $\Phi_k''(t) \ge 0$. Explicitly at $\kappa = 1.25$ with $A_0 = \operatorname{diag}(e^2, e^{-2})$ and $B_0$ rotated by $\theta = 0.35$ with eigenvalue ratio $e^{7.6}$ normalized so $\|W(1)\|_{\mathrm{op}} = \text{\texttt{0.500000}}$ (`min(Dln) = +3.9402 > 0`), one has $2^{0.5}\|W(0.5)\|_{\mathrm{op}} = \text{\texttt{8.5556}} > 1$, $\lambda_{\min}(\mathcal{I}_\kappa) = \text{\texttt{-186.0006}} < 0$, and $\min \Phi_k''(t) < 0$ across $k \in \{1, 2, 3, 5\}$ (`-5.911e+04`, `-4.423e+07`, `-2.855e+10`, `-1.096e+16`).
   - **Obs B (Gershgorin / Operator-Norm Dominance Failure for $\mathcal{I}_\kappa$ on `RG_3` & `RG_4`):** For the normalized Schur matrix $T_{ij} := (V_G^* \mathcal{I}_\kappa V_G)_{ij} / \sqrt{(V_G^* \Delta_{\ln} V_G)_{ii}(V_G^* \Delta_{\ln} V_G)_{jj}}$ (unit diagonal), BOTH $\|\operatorname{off}(T)\|_1 > 1$ AND $\|\operatorname{off}(T)\|_{\mathrm{op}} > 1$ fail on the genuine physical extremizers `RG_3` and `RG_4` (reaching `||off(T)||_1 = 2.10053`, `||off(T)||_op = 1.81177` on `RG_4` at $\kappa = 3.00$, yet `min_eig(T) = 0.01850 > 0`), ruling out any naive diagonal-dominance proof of $\mathcal{I}_\kappa \succeq 0$ for $n \ge 3$.
   - **Obs C (50-dps Non-Holden Disproof of Optimal Schur $\Psi(\beta) \succeq 2 I_n$):** Even the optimal Schur complement $\Psi(\beta) \succeq 2 I_n$ fails under $\|W(1)\|_{\mathrm{op}} = \frac{1}{2}$ alone: at $(y_M, y_G, \theta) = (5, 0.5, 1.2)$, 50-dps exact arithmetic gives `||W(1)|| = 0.5` yet `min_eig(Psi(beta) - 2I) = -0.0002733120038 < 0` at $\kappa = 1.05$ and `-0.0001283471638 < 0` at $\kappa = 1.10$, proving the full Master Riccati equation is indispensable even for $\Psi(\beta) \succeq 2 I_n$.
5. *(Category III Adversarial $n = 3, 4$ Verification).* Across `180` strictly irreducible $3 \times 3$ and $4 \times 4$ real and complex Holden blocks ($\kappa \in \{1.15, 1.25, 1.50, 1.75, 2.00, 3.00\}$), `0/180` violate $2^t\|W_B(t)\|_{\mathrm{op}} \le 1$, $\mathcal{I}_\kappa \succ 0$, $\Phi_1'', \Phi_2'', \Phi_4'' > 0$, or $\partial_t^2(4^t\|W_B(t)\|_{\mathrm{op}}^2) > 0$.

### Proof of Theorem 4 (Parts 1–3)

**Proof of (1).** Since $\widehat{W}(0) = I_n$ and $\|\widehat{W}(1)\|_{\mathrm{op}} = 2\|W_B(1)\|_{\mathrm{op}} \le 1$, we have $\Phi_k(0) = n$ and $\Phi_k(1) = \operatorname{Tr}(S(1)^k) \le n$. Convexity of $\Phi_k$ on $[0, 1]$ yields $4^{kt}\|W_B(t)\|_{\mathrm{op}}^{2k} \le \Phi_k(t) \le (1-t)\Phi_k(0) + t\Phi_k(1) \le n$, so $4^t \|W_B(t)\|_{\mathrm{op}}^2 \le n^{1/k}$. Letting $k \to \infty$ gives $4^t\|W_B(t)\|_{\mathrm{op}}^2 \le 1$.

**Proof of (2).** Factor $\widehat{W}(t) = \widetilde{G}^{m/4} F(t) \widetilde{G}^{-m/4}$ where $F(t) := e^{\frac{t}{2} H_2} e^{-t H_1} e^{\frac{t}{2} H_2}$. Expanding $F(t)$ symmetrically to $O(t^2)$ cancels the commutator $[H_1, H_2]$: $F(0) = I_n$, $F'(0) = H_2 - H_1 = -\Delta_{\ln}$, and $F''(0) = \frac{1}{4} H_2^2 + H_1^2 + \frac{1}{4} H_2^2 + \frac{1}{2} H_2^2 - H_2 H_1 - H_1 H_2 = (H_2 - H_1)^2 = \Delta_{\ln}^2$. Hence $\widehat{W}'(0) = -\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4}$ and $\widehat{W}''(0) = \widetilde{G}^{m/4}\Delta_{\ln}^2\widetilde{G}^{-m/4}$. For $S(t) = \widehat{W}(t)^*\widehat{W}(t)$, $S(0) = I_n$, $S'(0) = \widehat{W}'(0)^* + \widehat{W}'(0) = -2\mathcal{I}_\kappa$, and $S''(0) = \widehat{W}''(0)^* + 2\widehat{W}'(0)^*\widehat{W}'(0) + \widehat{W}''(0)$, whose trace is $\operatorname{Tr}(S''(0)) = 2\|\Delta_{\ln}\|_F^2 + 2\|\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4}\|_F^2$ (by cyclicity of trace). Differentiating $\Phi_k(t) = \operatorname{Tr}(S(t)^k)$ twice at $t = 0$ (where $S(0) = I_n$ commutes with everything) yields
$$
\Phi_k''(0) = k\operatorname{Tr}(S''(0)) + k(k - 1)\operatorname{Tr}(S'(0)^2)
= 2k\bigl(\|\Delta_{\ln}\|_F^2 + \|\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4}\|_F^2\bigr) + 4k(k - 1)\|\mathcal{I}_\kappa\|_F^2.
$$
By Cauchy–Schwarz (or $X + X^{-1} \ge 2$ on eigenvalue ratios $g_i/g_j$), $\|\widetilde{G}^{m/4}\Delta_{\ln}\widetilde{G}^{-m/4}\|_F^2 = \sum_{i,j} (g_i/g_j)^{m/2} |(V_G^*\Delta_{\ln} V_G)_{ij}|^2 \ge \sum_{i,j} |(V_G^*\Delta_{\ln} V_G)_{ij}|^2 = \|\Delta_{\ln}\|_F^2$.

**Proof of (3).** Because $C(t) = e^{(m+t)H_2} e^{-t H_1}$, differentiating gives $C'(t) = H_2 C(t) - C(t) H_1$ directly. Cyclicity of trace gives $\Phi_1(t) = \operatorname{Tr}(\widetilde{G}^{(m+t)/2} A_0^{-t} \widetilde{G}^{-(m-t)/2} A_0^{-t}) = \operatorname{Tr}(C(t)\widetilde{G}^{-m} C(t))$, and applying the product rule twice (noting $C(t)$ is non-Hermitian and does not commute with $\widetilde{G}^{-m}$) yields $\Phi_1''(t) = \operatorname{Tr}(C''\widetilde{G}^{-m} C + 2 C'\widetilde{G}^{-m} C' + C\widetilde{G}^{-m} C'')$. Finally, $2\widetilde{G}^{m/4}\mathcal{I}_\kappa \widetilde{G}^{m/4} = \widetilde{G}^{m/2}\Delta_{\ln} + \Delta_{\ln}\widetilde{G}^{m/2}$ is immediate, and in the eigenbasis $V_G$ of $\widetilde{G}$, $(V_G^*\mathcal{I}_\kappa V_G)_{ij} = \frac{1}{2}((g_i/g_j)^{m/4} + (g_j/g_i)^{m/4})(V_G^*\Delta_{\ln} V_G)_{ij} = \cosh(\frac{m}{4}\ln\frac{g_i}{g_j})(V_G^*\Delta_{\ln} V_G)_{ij}$. $\square$

### Suite 4 Verbatim Certification Summary

- **Suite 4A (65-dps `RG_3`, $m_{\mathrm{mat}} = 2$):** Exact $t = 0$ Schatten-$2k$ identity errors `<= 2.00e-28` ($k=1$: `7.29e-32` to `2.00e-28`; $k=5$: `1.00e-32` to `3.57e-29`); exact linear ODE error at $t = 0.5$ `<= 4.49e-28` (`7.43e-31` to `4.49e-28`); Lyapunov and Schur-multiplier identity errors `<= 3.99e-65`.
- **Suite 4B (Obs B on Deterministic `RG_3` & `RG_4`, $m_{\mathrm{mat}} = 2$):** `RG_3` ($\kappa = 1.50, 2.00, 3.00$) gives `||off(T)||_1 = 1.46221, 1.52130, 1.54905`, `||off(T)||_op = 1.24030, 1.28473, 1.30575`, `min_eig(T) = 0.12508, 0.09323, 0.07868`; `RG_4` ($\kappa = 1.50, 2.00, 3.00$) gives `||off(T)||_1 = 2.03581, 2.07870, 2.10053`, `||off(T)||_op = 1.75736, 1.79329, 1.81177`, `min_eig(T) = 0.04627, 0.02678, 0.01850`.
- **Suite 4C (Category III — `180` Strictly Irreducible $3 \times 3$ & $4 \times 4$ Holden Blocks):**

| Dim | $\kappa$ | Blocks | $\max(2^t\|W\|_{\mathrm{op}})$ | $\min \lambda(\mathcal{I}_\kappa)$ | $\min \Phi_1''$ | $\min \Phi_2''$ | $\min \Phi_4''$ | $\min \partial_t^2(4^t\|W\|_{\mathrm{op}}^2)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3\times 3$ | `1.15` | `15` | `0.977654` | `1.5397e-01` | `3.1513e+00` | `3.4153e+00` | `1.8979e+00` | `3.3371e-01` |
| $3\times 3$ | `1.25` | `15` | `0.975509` | `1.6931e-01` | `3.1410e+00` | `3.4347e+00` | `2.8609e+00` | `3.9608e-01` |
| $3\times 3$ | `1.50` | `15` | `0.994892` | `3.4877e-02` | `1.8587e+00` | `1.8686e+00` | `1.6878e+00` | `5.8843e-02` |
| $3\times 3$ | `1.75` | `15` | `0.998588` | `9.6306e-03` | `1.1134e+00` | `1.6013e+00` | `1.3776e+00` | `1.7121e-02` |
| $3\times 3$ | `2.00` | `15` | `0.999468` | `3.6305e-03` | `6.7007e-01` | `1.2464e+00` | `1.2296e+00` | `5.2415e-03` |
| $3\times 3$ | `3.00` | `15` | `0.999953` | `3.2241e-04` | `8.2766e-02` | `2.6860e-01` | `7.1311e-01` | `5.8217e-04` |
| $4\times 4$ | `1.15` | `15` | `0.982836` | `1.1823e-01` | `4.1183e+00` | `5.9235e+00` | `4.2141e+00` | `2.6331e-01` |
| $4\times 4$ | `1.25` | `15` | `0.996531` | `2.3521e-02` | `3.3699e+00` | `3.7902e+00` | `3.2940e+00` | `3.0360e-02` |
| $4\times 4$ | `1.50` | `15` | `0.998183` | `1.2414e-02` | `2.3320e+00` | `2.3392e+00` | `1.7939e+00` | `1.7770e-02` |
| $4\times 4$ | `1.75` | `15` | `0.999480` | `3.5240e-03` | `1.3918e+00` | `1.7373e+00` | `1.4989e+00` | `4.4407e-03` |
| $4\times 4$ | `2.00` | `15` | `0.999784` | `1.4773e-03` | `8.4834e-01` | `1.4998e+00` | `1.3403e+00` | `1.6788e-03` |
| $4\times 4$ | `3.00` | `15` | `0.999965` | `2.3569e-04` | `1.1795e-01` | `3.7526e-01` | `9.6067e-01` | `9.8063e-05` |

---

## Theorem 5 (Suite 5 — Categories I & III): Complex $2 \times 2 \times 2 \times 2$ Realification, Step 1B $x_-$ Twin-Indefiniteness, Large-$\Lambda$ $3 \times 3 \times 3 \times 3$ $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$, and Regime III Zero-Flux Audit

**Theorem 5 (Part (1) & Part (2a) Category I; Parts (2b)–(3) Category III).**
1. *(Exact Diagonal-Unitary Realification of $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$ on Complex $2 \times 2 \times 2 \times 2$ Pairs — Category I).* *Every complex $2 \times 2$ Holden block $A$ is diagonal-unitarily equivalent via $U_A = \operatorname{diag}(1, e^{i\varphi_A})$ to a real symmetric Holden block $A_{\mathrm{re}}$ ($D_A = D_{A_{\mathrm{re}}}$, $H_A = U_A H_{A_{\mathrm{re}}} U_A^*$, $M_A = U_A M_{A_{\mathrm{re}}} U_A^*$, $G_A = U_A G_{A_{\mathrm{re}}} U_A^*$, $E_A = U_A E_{A_{\mathrm{re}}} U_A^*$). Consequently, in row-major vectorization $\operatorname{vec}_{\mathrm{row}}(U_A Y U_B^*) = (U_A \otimes \overline{U_B})\operatorname{vec}_{\mathrm{row}}(Y)$,*
   $$
   (U_A \otimes \overline{U_B})^*\, \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)\, (U_A \otimes \overline{U_B}) = \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A_{\mathrm{re}}, B_{\mathrm{re}}),
   $$
   *so positivity of $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$ for arbitrary complex $2 \times 2$ Holden pairs reduces identically to the real symmetric case.*
2. *(Step 1B at $y_A = x_-$ on $\mathrm{RG}_r$ off $\{3/2, 4/3\}$ — Category I Twin-Indefiniteness Disproof + Category III Positivity).* *Writing $\widehat{\mathcal{Q}}_t(x_-, B) = \mathrm{Term\,I} + \mathrm{Term\,II}$ with $\mathrm{Term\,I} := (1 - x_-)((1 + x_-)^{-t} M_B^t - D_B^t)$ and $\mathrm{Term\,II} := x_-^{\frac{1-t}{2}}(x_-^t(1+x_-)^{-2t} M_B^t \widehat{G}_- M_B^t - \widehat{G}_+)$, across ALL `18` tested $\mathrm{RG}_r$ blocks ($p \in \{7/4, 5/3, 7/5\}$, $r \in \{2, 3, 4\}$, $m_{\mathrm{mat}} \in \{2, 10\}$), one has $\lambda_{\min}(X_r) < x_-$, **BOTH** $\lambda_{\min}(\mathrm{Term\,I}) < 0$ **AND** $\lambda_{\min}(\mathrm{Term\,II}) < 0$ (disproving any standalone Term I or Term II positivity strategy at $y_A = x_-$!), YET BOTH the frozen sum $\widehat{\mathcal{Q}}_t(x_-, \mathrm{RG}_r) \succ 0$ AND the optimal Schur complement $S_{\mathrm{opt}, \beta}(x_-, \mathrm{RG}_r) \succ 0$ hold strictly with `0/18` violations.*
3. *(Comprehensive $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}$ & Regime III Bargmann-Flux Stress — Category III).*
   - **`195` $2 \times 2$ Holden blocks** ($\kappa \in [1.1, 6.0]$, including `93` sub-$2^m$ blocks with $\Lambda \in (\Lambda_{\min}, 2^m)$): `0` violations (`min S(xm, B) = 5.3596e-36`, `min S(xp, B) = 1.1877e-09`, `min S(sub-2^m) = 1.0591e-09`).
   - **`5` distinct irreducible complex $3 \times 3 \times 3 \times 3$ large-$\Lambda$ pairs** across all 3 regimes ($\kappa \in \{1.25, 1.50, 1.75, 2.00, 3.00\}$, $\Lambda / 2^m \in [1.227, 1.794]$, Holden residuals `<= 2.63e-13`, all 3 off-diagonals `>= 1.25e-04`): `0` violations, strictly positive $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B) \succ 0$ achieved at tiny Neumann truncation depth $K_{\mathrm{pos}} \in \{2, 3, 4, 5\}$, and exact zero eigenvalue on $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, A)$ (`|min(S_AA)| <= 1.70e-14`).
   - **Regime III $n = 3$ Bargmann-flux search (`160` strongly-flux-seeded complex starts across $\kappa \in \{2.0, 2.5, 3.0, 4.0\}$):** All `67` converged 3-cycle-irreducible complex $3 \times 3$ blocks (`min|H01 H12 H20| >= 1.08e-06`) spontaneously relax to zero Bargmann flux (`max_rel_Bargmann_flux <= 4.422e-14`), providing strong empirical evidence that complex $3 \times 3$ Holden blocks remain realifiable even in Regime III.

### Proof of Theorem 5 (Part 1)

Since $D_A, D_B$ are diagonal, $U_A = \operatorname{diag}(1, e^{i\varphi_A})$ commutes with every power of $D_A$, and $f(U_A K U_A^*) = U_A f(K) U_A^*$ for every spectral function $f$ on $M_A, G_A, E_A$ (and identically for $B$). Every Kronecker term $L_A \otimes R_B^T$ in $\mathcal{D}_{\kappa/2}(A, B)$ and $\mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$ therefore satisfies
$$
(U_A L_{A_{\mathrm{re}}} U_A^*) \otimes (U_B R_{B_{\mathrm{re}}} U_B^*)^T
= (U_A L_{A_{\mathrm{re}}} U_A^*) \otimes (\overline{U_B} R_{B_{\mathrm{re}}}^T U_B^T)
= (U_A \otimes \overline{U_B})(L_{A_{\mathrm{re}}} \otimes R_{B_{\mathrm{re}}}^T)(U_A \otimes \overline{U_B})^*,
$$
since $(U_B^*)^T = \overline{U_B}$ and $U_B^T = \overline{U_B}^*$. Taking inverses preserves unitary conjugation, yielding the exact identity $(U_A \otimes \overline{U_B})^* \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B) (U_A \otimes \overline{U_B}) = \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A_{\mathrm{re}}, B_{\mathrm{re}})$. $\square$

### Suite 5 Verbatim Certification Summary

- **Suite 5A (Complex $2 \times 2 \times 2 \times 2$ Realification):** `||U S U* - S_re||` spans `1.28e-20` to `2.03e-17` across $\kappa \in \{1.15, 1.25, 1.50, 1.75, 2.00, 3.00\}$, with `min(S_AB)` from `1.0885e-12` to `4.1929e-05` and `|min(S_AA)| <= 7.88e-17`.
- **Suite 5B (Step 1B at $y_A = x_-$ Twin-Indefiniteness on `18` $\mathrm{RG}_r$ Blocks):**

| $p$ | $r$ | $m_{\mathrm{mat}}$ | $x_-$ | $\lambda_{\min}(X_r)$ | $\min(\mathrm{Term\,I})$ | $\min(\mathrm{Term\,II})$ | $\min(\widehat{\mathcal{Q}}_t)$ | $\min(S_{\mathrm{opt}})$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $7/4$ | `2` | `2` | `1.57e-03` | `6.86e-05` | `-5.645e-05` | `-1.395e-03` | `7.180e-07` | `2.861e-07` |
| $7/4$ | `4` | `10` | `8.90e-05` | `1.02e-10` | `-5.737e-07` | `-1.091e-04` | `3.879e-09` | `5.312e-14` |
| $5/3$ | `2` | `2` | `9.47e-03` | `1.31e-03` | `-1.350e-03` | `-6.997e-03` | `2.147e-05` | `7.634e-06` |
| $5/3$ | `4` | `10` | `1.52e-03` | `1.94e-07` | `-1.181e-04` | `-1.547e-03` | `9.876e-07` | `1.874e-11` |
| $7/5$ | `2` | `2` | `1.35e-01` | `7.65e-02` | `-1.564e-02` | `-4.039e-02` | `1.097e-03` | `2.055e-04` |
| $7/5$ | `4` | `10` | `7.52e-02` | `9.00e-03` | `-1.387e-02` | `-4.154e-02` | `8.082e-04` | `1.895e-06` |

- **Suite 5C-2 (Distinct Irreducible Complex $3 \times 3 \times 3 \times 3$ Large-$\Lambda$ Pairs):**

| $\kappa$ | $\Lambda$ | $\Lambda / 2^m$ | Holden Res | $\min|X_{ij}|$ | $\lambda_{\max}(R_A)$ | $\lambda_{\max}(R_B)$ | $\min \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, B)$ | $K_{\mathrm{pos}}$ | $\min \mathcal{S}_{\kappa/2}^{\mathrm{sym}}(A, A)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1.25` | `5.075` | `1.794` | `2.63e-13` | `1.25e-04` | `0.1524` | `0.2405` | `2.795e-12` | `2` | `-1.70e-14` |
| `1.50` | `6.406` | `1.602` | `5.11e-15` | `1.16e-03` | `0.3607` | `0.4458` | `1.823e-08` | `3` | `-2.48e-16` |
| `1.75` | `8.351` | `1.476` | `4.22e-15` | `3.43e-03` | `0.4776` | `0.5222` | `2.992e-07` | `3` | `-1.09e-16` |
| `2.00` | `11.135` | `1.392` | `9.55e-15` | `6.28e-03` | `0.5421` | `0.5679` | `1.135e-06` | `4` | `-6.63e-17` |
| `3.00` | `39.261` | `1.227` | `1.47e-14` | `1.42e-02` | `0.6391` | `0.6419` | `6.799e-06` | `5` | `-1.50e-16` |

- **Suite 5C-3 (Regime III Complex $3 \times 3$ Bargmann-Flux Search — `160` Flux-Seeded Starts):**
  - $\kappa = 2.00$: `32/40` 3-cycle-irreducible, `min|H01 H12 H20| = 1.08e-06`, `max_rel_Bargmann_flux = 4.422e-14`;
  - $\kappa = 2.50$: `20/40` 3-cycle-irreducible, `min|H01 H12 H20| = 1.20e-05`, `max_rel_Bargmann_flux = 3.031e-14`;
  - $\kappa = 3.00$: `6/40` 3-cycle-irreducible, `min|H01 H12 H20| = 1.34e-05`, `max_rel_Bargmann_flux = 9.573e-15`;
  - $\kappa = 4.00$: `9/40` 3-cycle-irreducible, `min|H01 H12 H20| = 1.93e-05`, `max_rel_Bargmann_flux = 1.211e-14`.
