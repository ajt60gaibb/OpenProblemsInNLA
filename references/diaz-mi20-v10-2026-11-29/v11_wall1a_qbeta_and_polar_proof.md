# V11 Wall 1A — Holden Polar Unitary, Exact $D$-Free Riccati Equivalence, Sharp $2\times 2$ Angle Rigidity, & Unconditional Complex $2\times 2$ Closure of Step 1B on All $p \in [4/3, 2)$

**Deliverable Track:** MI-20 Version 11 — Track 1 (Wall 1A Matrix Attack: $\mathcal{Q}_\beta(A, B) \succeq 0$)  
**Companion Certification Script:** [`v11_wall1a_qbeta_and_polar_proof.py`](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_wall1a_qbeta_and_polar_proof.py)  
**Zero-Trust Execution Metadata (Fresh `python3 -B -u -W default` Run):**
- **Script Size / AST:** `2219` lines | `110563` bytes | `25` top-level functions (`47` total) | `30098` AST nodes
- **Script SHA-256:** `a51185e655db9bac05cdbb91f1727368d5b3923256c5a86897d603168145527c`
- **AST & Hygiene Audit (Suite 0):** `0` unused imports, `0` forbidden imports, `0` unused locals, `0` forbidden references (stdlib + `numpy`, `scipy`, `mpmath`, `sympy` only)
- **Exit Status / Warnings / Runtime:** **EXIT CODE `0`** | **`0` stderr bytes (`0` warnings)** | **`26.89s`** | **ALL SUITES 0–5 PASSED WITH `0` VIOLATIONS**

---

## 0. Setup, Notation, and Architecture

Fix $p \in (1, 2)$ and its conjugate Holden exponent
$$
\kappa := \frac{p}{2(p - 1)} \in (1, \infty), \qquad m := 2\kappa - 1 = \frac{1}{p - 1} \in (1, \infty).
$$
*(Notation disambiguation: throughout Sections 1–4, $m := 2\kappa - 1$ denotes the Holden exponent; when referring to the number of matrices in an $m_{\mathrm{mat}}$-term RG extremal block, we write $m_{\mathrm{mat}} \ge 2$ in Theorem 5(3), corresponding to the integer column label `m` $\in \{2, 10, 50\}$ in the companion script's stdout tables.)*
For $n \ge 1$ and $\Lambda > 0$, a **complex $n \times n$ Holden block at level $\Lambda$**, written $(D, H, M, G) \in \mathcal{H}_p^{(n)}(\Lambda)$, consists of a positive diagonal matrix $D = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$ and a Hermitian positive-definite matrix $H = H^* \succ 0$ such that
$$
M := D + H \succ 0, \qquad G := D^{1/2} H D^{1/2} \succ 0, \qquad M^{2\kappa - 1} = \Lambda\, D^{1/2} G^{\kappa - 1} D^{1/2}.
\tag{0.1}
$$
We also write $X := D^{-1/2} H D^{-1/2} = D^{-1} G D^{-1} \succ 0$, $Q := D^{-1/2} G^{1/2} D^{-1/2} \succ 0$, and the normalized Holden excess matrix
$$
\widehat{E} := D^{-\kappa}\bigl(G^\kappa - D G^{\kappa - 1} D\bigr) D^{-\kappa}.
\tag{0.2}
$$
For a scalar ($1 \times 1$) Holden block $(1, y, 1 + y, y) \in \mathcal{H}_p^{(1)}(\Lambda)$, equation (0.1) reduces to
$$
(1 + y)^{2\kappa - 1} y^{1 - \kappa} = \Lambda, \qquad \sigma(y) := y^\kappa - y^{\kappa - 1} = y^{\kappa - 1}(y - 1).
\tag{0.3}
$$
The function $\Lambda_{\mathrm{sc}}(y) := (1 + y)^{2\kappa - 1} y^{1 - \kappa}$ attains its unique strict minimum on $(0, \infty)$ at $y_* = \frac{\kappa - 1}{\kappa} \in (0, 1)$, with
$$
\Lambda_{\min}(\kappa) := \Lambda_{\mathrm{sc}}(y_*) = \frac{(2\kappa - 1)^{2\kappa - 1}}{\kappa^\kappa (\kappa - 1)^{\kappa - 1}} < 2^{2\kappa - 1} = \Lambda_{\mathrm{sc}}(1).
\tag{0.4}
$$
Thus for every $\Lambda > \Lambda_{\min}(\kappa)$, (0.3) has exactly two positive roots $0 < x_-(\Lambda) < y_* < x_+(\Lambda)$, and $x_+(\Lambda) > 1$ whenever $\Lambda > 2^{2\kappa - 1}$.

Given two blocks $A = (D_A, H_A, M_A, G_A) \in \mathcal{H}_p^{(n_A)}(\Lambda)$ and $B = (D_B, H_B, M_B, G_B) \in \mathcal{H}_p^{(n_B)}(\Lambda)$ at a common level $\Lambda > 0$, and an exponent split $\alpha + \beta = \kappa$ (Regime I: $\kappa \in (1, 3/2]$, $\alpha = \frac{1}{2}$, $\beta = \kappa - \frac{1}{2}$, $t := 2\beta - 1 = 2\kappa - 2 \in (0, 1]$; Regime II: $\kappa \in [3/2, 2]$, $\alpha = 1$, $\beta = \kappa - 1$, $t := 2\beta - 1 = 2\kappa - 3 \in [0, 1]$), the Wall 1A Hermitian quadratic form on $Y \in \mathbb{C}^{n_A \times n_B}$ is
$$
\mathcal{Q}_\beta(A, B)[Y] := \operatorname{Term}_1(Y) + \operatorname{Term}_2(Y) + \operatorname{Term}_3(Y) + \operatorname{Term}_4(Y),
\tag{0.5}
$$
where, setting $E_A := G_A^\kappa - D_A G_A^{\kappa - 1} D_A$ and $Z_{A1}(Y) := \Lambda^{-1} D_A^{-1/2} M_A^{2\alpha} D_A^{-1/2} Y D_B^{1/2} M_B^t D_B^{-1/2}$,
$$
\begin{aligned}
\operatorname{Term}_1(Y) &:= \operatorname{Tr}\!\bigl(Y^* D_A^{-\beta} E_A D_A^{-\beta} Y D_B^{2\beta}\bigr), \\
\operatorname{Term}_2(Y) &:= -\operatorname{Tr}\!\bigl(Y^* G_A^\alpha Y G_B^\beta\bigr), \\
\operatorname{Term}_3(Y) &:= 2\operatorname{Re}\operatorname{Tr}\!\bigl((D_A Y D_B)^* Z_{A1}(Y)\bigr) - \Lambda\operatorname{Tr}\!\bigl(Z_{A1}(Y)^* D_A^{1/2} M_A^{1 - 2\alpha} D_A^{1/2} Z_{A1}(Y) D_B^{1/2} M_B^{-t} D_B^{1/2}\bigr), \\
\operatorname{Term}_4(Y) &:= +\operatorname{Tr}\!\bigl(Z_{A1}(Y)^* G_A^{1 - \alpha} Z_{A1}(Y) G_B^{1 - \beta}\bigr).
\end{aligned}
\tag{0.6}
$$
Equivalently, with the cross-kernel
$$
\mathcal{D}_\beta(A, B)[Z] := \Lambda\, D_A^{1/2} M_A^{1 - 2\alpha} D_A^{1/2} Z D_B^{1/2} M_B^{-t} D_B^{1/2} - G_A^{1 - \alpha} Z G_B^{1 - \beta},
\tag{0.7}
$$
we have the compact representation
$$
\mathcal{Q}_\beta(A, B)[Y] = \operatorname{Tr}\!\bigl(Y^* D_A^{-\beta} E_A D_A^{-\beta} Y D_B^{2\beta}\bigr) - \operatorname{Tr}\!\bigl(Y^* G_A^\alpha Y G_B^\beta\bigr) + 2\operatorname{Re}\operatorname{Tr}\!\bigl((D_A Y D_B)^* Z_{A1}(Y)\bigr) - \bigl\langle Z_{A1}(Y),\, \mathcal{D}_\beta(A, B)[Z_{A1}(Y)]\bigr\rangle_F.
\tag{0.8}
$$

The document is strictly acyclic and maps one-to-one to Suites 1–5 of `v11_wall1a_qbeta_and_polar_proof.py`:
- **Section 1 (Theorem 1 / Suite 1):** Holden Polar Unitary $U$, exact $D$-free Master Riccati equivalence & unitary-gauge converse, all-$\theta$ polar congruence, exact polar SVD of $W(1)$, universal Holden AM-GM & log-AM-GM, and exact all-$(\alpha, \beta)$ polar reduction of $\operatorname{Term}_4 + \operatorname{Term}_2$.
- **Section 2 (Theorem 2 / Suite 2):** Complete one-sided decomposition (Step 1A exact 1-squares & sharp domain/envelope obstructions; Step 1B exact $\kappa$-free reduction & all-$n$ polar equivalence $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$ at $y_A = 1$) + six sharp structural obstructions (including the large-$m$ disproof of $R_4 \preceq (1 + x_+)^2 R_3$, RG4 Loewner convexity disproof, and 50-dps $3 \times 3$ log-convexity disproof).
- **Section 3 (Theorem 3 / Suite 3):** Exact complex $2 \times 2$ Riccati solution, spectral separation $y_M < y_G < 2 y_M$, and sharp universal eigenbasis angle rigidity $\cos(2\phi) > \frac{2\sqrt{2}}{3}$ ($\phi < \frac{1}{2}\arcsin(\frac{1}{3})$) across ALL $p \in (1, 2)$.
- **Section 4 (Theorem 4 / Suite 4):** Complete unconditional closure of $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$ and $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$ for ALL complex $2 \times 2$ Holden blocks on ALL $p \in [4/3, 2)$ ($\kappa \in (1, 2]$), via the Master $\operatorname{arccosh}$-Convexity Lemma, SymPy 269-monomial certificate, exact $r = 2$ sharpness factorization, and the 6-line Book Proof of $\widetilde{W} < \frac{1}{2}$ at $C_0 = \frac{11}{4}$.
- **Section 5 (Theorem 5 / Suite 5):** Exact $W_3 - W_4$ polarization identities, exact complex $2 \times 2 \times 2 \times 2$ diagonal-unitary realification + genuinely distinct non-commuting Step 1A/1B/1C stress, and Bonus Condition (B2) exact resolvent formula, spectral sum rule, and right-edge scan.
- **Section 6:** Strict 4-Category Epistemic Status Ledger.

---

## 1. Theorem 1 (Suite 1): Holden Polar Unitary, Exact $D$-Free Master Riccati Equivalence, Universal AM-GM, & Polar Reduction of Terms 4 + 2

> **Theorem 1 (Category I — All $n \ge 1$, All $\kappa > 1$, All $\Lambda > 0$).**
> Let $(D, H, M, G) \in \mathcal{H}_p^{(n)}(\Lambda)$ be any complex $n \times n$ Holden block satisfying (0.1), with $m := 2\kappa - 1 > 1$. Define
> $$
> U := \Lambda^{1/2} M^{\frac{1 - 2\kappa}{2}} D^{1/2} G^{\frac{\kappa - 1}{2}}, \qquad \widetilde{G} := U G U^* \succ 0, \qquad S := U^* M U \succ 0, \qquad A := M^{-1/2} H M^{-1/2}.
> \tag{1.1}
> $$
> Then:
> 1. **(Holden Polar Unitary & Symmetrization)** $U \in \mathcal{U}(n)$ is unitary ($U U^* = U^* U = I_n$), with $U = \Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}$. Moreover, $S = G^{\frac{\kappa - 1}{2}} D^{1/2} M D^{-1/2} G^{-\frac{\kappa - 1}{2}} = S^* \succ 0$ is Hermitian positive definite and obeys the exact all-$s$ similarity
>    $$
>    D^{1/2} M^s D^{-1/2} = G^{-\frac{\kappa - 1}{2}} S^s G^{\frac{\kappa - 1}{2}} \qquad (\forall s \in \mathbb{R}).
>    \tag{1.2}
>    $$
> 2. **(Exact $D$-Free Master Riccati Equivalence & Unitary-Gauge Converse)** The pair $(M, \widetilde{G}) \in \mathbb{H}_{++}^n \times \mathbb{H}_{++}^n$ satisfies $0 \prec A \prec I_n$ and the exact $D$-free Master Riccati identities
>    $$
>    \Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa} = A, \qquad
>    \Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1} = I_n - A, \qquad
>    \Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa} + \Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1} = I_n.
>    \tag{1.3}
>    $$
>    *Conversely*, given ANY pair $(M, \widetilde{G}) \in \mathbb{H}_{++}^n \times \mathbb{H}_{++}^n$ solving the third equation of (1.3) at level $\Lambda > 0$, define
>    $$
>    P_M := \Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa} \in (0, I_n), \qquad H := M^{1/2} P_M M^{1/2} \succ 0, \qquad D := M^{1/2}(I_n - P_M) M^{1/2} \succ 0,
>    \tag{1.4}
>    $$
>    and $U_0 := \Lambda^{-1/2} \widetilde{G}^{\frac{1 - \kappa}{2}} M^{\frac{2\kappa - 1}{2}} D^{-1/2}$. Then $U_0 \in \mathcal{U}(n)$, $U_0 (D^{1/2} H D^{1/2}) U_0^* = \widetilde{G}$, and $M^{2\kappa - 1} = \Lambda D^{1/2}(D^{1/2} H D^{1/2})^{\kappa - 1} D^{1/2}$. In particular, $D$ in (1.4) is Hermitian positive definite (not necessarily diagonal), and conjugating $(D, H, M, \widetilde{G})$ by any unitary $V_D \in \mathcal{U}(n)$ that diagonalizes $D$ ($V_D^* D V_D = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$) produces a standard diagonal-$D$ Holden block in $\mathcal{H}_p^{(n)}(\Lambda)$ with the exact same unitary-invariant polar pair up to $V_D$-conjugation.
> 3. **(All-$\theta$ Polar Congruence & Product Identity)** For every $\theta \in \mathbb{R}$,
>    $$
>    \widetilde{G}^{\kappa - 1 + \theta} = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} \bigl(D^{-1/2} G^\theta D^{-1/2}\bigr) M^{\frac{2\kappa - 1}{2}}, \qquad
>    M^{-\kappa} \widetilde{G} M^{\kappa - 1} = A M (I_n - A).
>    \tag{1.5}
>    $$
> 4. **(Exact Polar SVD of $W(1)$ & Universal Holden AM-GM / Log-AM-GM)** Let
>    $$
>    W(t) := \widetilde{G}^{\frac{m + t}{4}} M^{-t} \widetilde{G}^{-\frac{m - t}{4}} \qquad (t \in [0, 1]),
>    \tag{1.6}
>    $$
>    so $W(1) = \widetilde{G}^{\frac{\kappa}{2}} M^{-1} \widetilde{G}^{\frac{1 - \kappa}{2}}$. Define $V_A := \Lambda^{1/2} A^{-1/2} M^{-\kappa} \widetilde{G}^{\frac{\kappa}{2}}$ and $V_B := \Lambda^{-1/2}(I_n - A)^{-1/2} M^{\kappa - 1} \widetilde{G}^{\frac{1 - \kappa}{2}}$. Then $V_A, V_B \in \mathcal{U}(n)$ and
>    $$
>    W(1) = V_A^*\, A^{1/2}(I_n - A)^{1/2}\, V_B \implies \|W(1)\|_{\mathrm{op}} = \bigl\|A^{1/2}(I_n - A)^{1/2}\bigr\|_{\mathrm{op}} \le \frac{1}{2}.
>    \tag{1.7}
>    $$
>    Consequently, every complex $n \times n$ Holden block satisfies the **Universal Holden AM-GM**, **Fractional AM-GM**, and **Log-AM-GM** inequalities:
>    $$
>    \widetilde{G}^{1/2} \preceq \frac{1}{2} M \;\Longleftrightarrow\; S \succeq 2 G^{1/2}, \qquad
>    \widetilde{G}^{t/2} \preceq 2^{-t} M^t \quad (\forall t \in [0, 1]), \qquad
>    \Delta_{\ln} := \ln M - \frac{1}{2}\ln \widetilde{G} - (\ln 2) I_n \succeq 0.
>    \tag{1.8}
>    $$
> 5. **(Exact All-$(\alpha, \beta)$ Polar Reduction of Terms 4 + 2)** For any pair $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$, any $\alpha + \beta = \kappa$ ($t := 2\beta - 1$, $m := 2\kappa - 1$), and any $Y \in \mathbb{C}^{n_A \times n_B}$, define
>    $$
>    L_A(\alpha) := \Lambda^{-1} G_A^{\frac{1 - \alpha}{2}} D_A^{-1/2} M_A^{2\alpha} D_A^{-1/2} G_A^{-\frac{\alpha}{2}}, \qquad
>    \widetilde{W}_A(t) := \widetilde{G}_A^{\frac{1 + t}{4}} M_A^{-t} \widetilde{G}_A^{-\frac{1 - t}{4}},
>    \tag{1.9}
>    $$
>    and $\widetilde{X} := \Lambda^{1/2} U_A G_A^{\alpha/2} Y D_B^{1/2} M_B^{-m/2} \widetilde{G}_B^{\frac{m + t}{4}}$. Then $\widetilde{W}_A(t)$ is completely $(\alpha, \kappa, \Lambda)$-free,
>    $$
>    U_A L_A(\alpha) U_A^* = \widetilde{W}_A(t),
>    \tag{1.10}
>    $$
>    and with $(W_B(t)^*)^{-1} = \widetilde{G}_B^{-\frac{m + t}{4}} M_B^t \widetilde{G}_B^{\frac{m - t}{4}}$,
>    $$
>    \operatorname{Term}_4(Y) + \operatorname{Term}_2(Y) = \bigl\|\widetilde{W}_A(t)\, \widetilde{X}\, (W_B(t)^*)^{-1}\bigr\|_F^2 - \|\widetilde{X}\|_F^2.
>    \tag{1.11}
>    $$

### Proof of Theorem 1

**(1)** Directly from (0.1),
$$
U U^* = \Lambda\, M^{\frac{1 - 2\kappa}{2}} \bigl(D^{1/2} G^{\kappa - 1} D^{1/2}\bigr) M^{\frac{1 - 2\kappa}{2}} = M^{\frac{1 - 2\kappa}{2}} M^{2\kappa - 1} M^{\frac{1 - 2\kappa}{2}} = I_n.
$$
Since $U$ is square, $U^* = U^{-1} = \Lambda^{-1/2} G^{\frac{1 - \kappa}{2}} D^{-1/2} M^{\frac{2\kappa - 1}{2}}$; taking adjoints yields the second formula $U = \Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}$. Substituting $U^*$ from the definition and $U$ from the inverse formula gives
$$
S := U^* M U = \bigl(\Lambda^{1/2} G^{\frac{\kappa - 1}{2}} D^{1/2} M^{\frac{1 - 2\kappa}{2}}\bigr) M \bigl(\Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}\bigr) = G^{\frac{\kappa - 1}{2}} D^{1/2} M D^{-1/2} G^{-\frac{\kappa - 1}{2}}.
$$
Since $S = U^* M U$ is unitarily congruent to $M \succ 0$, $S = S^* \succ 0$. Raising both sides of $D^{1/2} M D^{-1/2} = G^{-\frac{\kappa - 1}{2}} S G^{\frac{\kappa - 1}{2}}$ to any real power $s \in \mathbb{R}$ via functional calculus gives (1.2).

**(2)** Since $U$ is unitary, $\widetilde{G}^\gamma = U G^\gamma U^*$ for every $\gamma \in \mathbb{R}$. First, using $U = \Lambda^{1/2} M^{\frac{1 - 2\kappa}{2}} D^{1/2} G^{\frac{\kappa - 1}{2}}$:
$$
\widetilde{G}^{1 - \kappa} = U G^{1 - \kappa} U^* = \bigl(\Lambda^{1/2} M^{\frac{1 - 2\kappa}{2}} D^{1/2} G^{\frac{\kappa - 1}{2}}\bigr) G^{1 - \kappa} \bigl(\Lambda^{1/2} G^{\frac{\kappa - 1}{2}} D^{1/2} M^{\frac{1 - 2\kappa}{2}}\bigr) = \Lambda M^{\frac{1 - 2\kappa}{2}} D M^{\frac{1 - 2\kappa}{2}}.
$$
Multiplying left and right by $\Lambda^{-1/2} M^{\kappa - 1}$ yields
$$
\Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1} = M^{-1/2} D M^{-1/2} = M^{-1/2}(M - H) M^{-1/2} = I_n - A.
$$
Second, using $U = \Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}$ on both sides of $G^\kappa$:
$$
\widetilde{G}^\kappa = U G^\kappa U^* = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}} G^\kappa G^{\frac{1 - \kappa}{2}} D^{-1/2} M^{\frac{2\kappa - 1}{2}} = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} \bigl(D^{-1/2} G D^{-1/2}\bigr) M^{\frac{2\kappa - 1}{2}} = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} H M^{\frac{2\kappa - 1}{2}},
$$
since $G = D^{1/2} H D^{1/2}$. Multiplying left and right by $\Lambda^{1/2} M^{-\kappa}$ gives $\Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa} = M^{-1/2} H M^{-1/2} = A$. Adding the two identities gives the third equation of (1.3); positivity of $D, H$ yields $0 \prec A \prec I_n$.

*Converse:* Assume $(M, \widetilde{G}) \in \mathbb{H}_{++}^n \times \mathbb{H}_{++}^n$ satisfies $\Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa} + \Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1} = I_n$. Both summands are Hermitian positive definite, hence $0 \prec P_M \prec I_n$, $H \succ 0$, $D \succ 0$, and $D + H = M$. Moreover,
$$
U_0^* U_0 = \Lambda^{-1} D^{-1/2} M^{\frac{2\kappa - 1}{2}} \widetilde{G}^{1 - \kappa} M^{\frac{2\kappa - 1}{2}} D^{-1/2} = D^{-1/2} M^{1/2} \bigl(\Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1}\bigr) M^{1/2} D^{-1/2} = D^{-1/2} M^{1/2}(I_n - P_M) M^{1/2} D^{-1/2} = I_n,
$$
so $U_0 \in \mathcal{U}(n)$ and $U_0^* = U_0^{-1} = \Lambda^{1/2} D^{1/2} M^{-\frac{2\kappa - 1}{2}} \widetilde{G}^{\frac{\kappa - 1}{2}}$. Therefore, setting $G_{\mathrm{rec}} := D^{1/2} H D^{1/2}$,
$$
U_0 G_{\mathrm{rec}} U_0^* = \bigl(\Lambda^{-1/2} \widetilde{G}^{\frac{1 - \kappa}{2}} M^{\frac{2\kappa - 1}{2}} D^{-1/2}\bigr) D^{1/2} \bigl(\Lambda M^{\frac{1 - 2\kappa}{2}} \widetilde{G}^\kappa M^{\frac{1 - 2\kappa}{2}}\bigr) D^{1/2} \bigl(\Lambda^{-1/2} D^{-1/2} M^{\frac{2\kappa - 1}{2}} \widetilde{G}^{\frac{1 - \kappa}{2}}\bigr) = \widetilde{G}.
$$
Finally, from $U_0^* \widetilde{G}^{1 - \kappa} U_0 = G_{\mathrm{rec}}^{1 - \kappa}$ we have
$$
\Lambda D^{1/2} G_{\mathrm{rec}}^{\kappa - 1} D^{1/2} = \Lambda D^{1/2} (U_0^* \widetilde{G}^{\kappa - 1} U_0) D^{1/2} = \Lambda D^{1/2} \bigl(\Lambda^{-1/2} D^{-1/2} M^{\frac{2\kappa - 1}{2}} \widetilde{G}^{\frac{1 - \kappa}{2}}\bigr) \widetilde{G}^{\kappa - 1} \bigl(\Lambda^{-1/2} \widetilde{G}^{\frac{1 - \kappa}{2}} M^{\frac{2\kappa - 1}{2}} D^{-1/2}\bigr) D^{1/2} = M^{2\kappa - 1}.
$$
Diagonalizing the Hermitian PD matrix $D$ by any unitary $V_D \in \mathcal{U}(n)$ leaves (0.1) invariant and yields a standard diagonal-$D$ Holden block in $\mathcal{H}_p^{(n)}(\Lambda)$.

**(3)** Using $U = \Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}$ on both sides of $G^{\kappa - 1 + \theta}$ gives
$$
\widetilde{G}^{\kappa - 1 + \theta} = U G^{\kappa - 1 + \theta} U^* = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}} G^{\kappa - 1 + \theta} G^{\frac{1 - \kappa}{2}} D^{-1/2} M^{\frac{2\kappa - 1}{2}} = \Lambda^{-1} M^{\frac{2\kappa - 1}{2}} (D^{-1/2} G^\theta D^{-1/2}) M^{\frac{2\kappa - 1}{2}}.
$$
Multiplying the first two equations of (1.3) in the order $A \cdot M \cdot (I_n - A)$ gives
$$
A M (I_n - A) = (\Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa}) M (\Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1}) = M^{-\kappa} \widetilde{G} M^{\kappa - 1}.
$$

**(4)** From (1.3),
$$
V_A V_A^* = A^{-1/2} \bigl(\Lambda M^{-\kappa} \widetilde{G}^\kappa M^{-\kappa}\bigr) A^{-1/2} = I_n, \qquad
V_B V_B^* = (I_n - A)^{-1/2} \bigl(\Lambda^{-1} M^{\kappa - 1} \widetilde{G}^{1 - \kappa} M^{\kappa - 1}\bigr) (I_n - A)^{-1/2} = I_n,
$$
so $V_A, V_B \in \mathcal{U}(n)$, and
$$
V_A^*\, A^{1/2}(I_n - A)^{1/2}\, V_B = \bigl(\Lambda^{1/2} \widetilde{G}^{\frac{\kappa}{2}} M^{-\kappa} A^{-1/2}\bigr) A^{1/2}(I_n - A)^{1/2} \bigl(\Lambda^{-1/2} (I_n - A)^{-1/2} M^{\kappa - 1} \widetilde{G}^{\frac{1 - \kappa}{2}}\bigr) = \widetilde{G}^{\frac{\kappa}{2}} M^{-1} \widetilde{G}^{\frac{1 - \kappa}{2}} = W(1).
$$
Since $0 \prec A \prec I_n$ commutes with $I_n - A$, the eigenvalues of $A^{1/2}(I_n - A)^{1/2}$ lie in $(0, \frac{1}{2}]$, proving $\|W(1)\|_{\mathrm{op}} \le \frac{1}{2}$. Now $\|W(1)\|_{\mathrm{op}} \le \frac{1}{2}$ is equivalent to $W(1)^* W(1) \preceq \frac{1}{4} I_n$, i.e.,
$$
\widetilde{G}^{\frac{1 - \kappa}{2}} M^{-1} \widetilde{G}^\kappa M^{-1} \widetilde{G}^{\frac{1 - \kappa}{2}} \preceq \frac{1}{4} I_n \;\Longleftrightarrow\; \widetilde{G}^\kappa \preceq \frac{1}{4} M \widetilde{G}^{\kappa - 1} M.
$$
Conjugating both sides of $4 \widetilde{G}^\kappa \preceq M \widetilde{G}^{\kappa - 1} M$ by $\widetilde{G}^{\frac{\kappa - 1}{2}}$ yields
$$
4 \widetilde{G}^{2\kappa - 1} \preceq \bigl(\widetilde{G}^{\frac{\kappa - 1}{2}} M \widetilde{G}^{\frac{\kappa - 1}{2}}\bigr)^2.
$$
Because $x \mapsto x^{1/2}$ is operator monotone on $(0, \infty)$ (Löwner–Heinz), taking square roots yields $2 \widetilde{G}^{\kappa - \frac{1}{2}} \preceq \widetilde{G}^{\frac{\kappa - 1}{2}} M \widetilde{G}^{\frac{\kappa - 1}{2}}$; conjugating by $\widetilde{G}^{-\frac{\kappa - 1}{2}}$ yields $\widetilde{G}^{1/2} \preceq \frac{1}{2} M$, equivalently $U^* \widetilde{G}^{1/2} U = G^{1/2} \preceq \frac{1}{2} U^* M U = \frac{1}{2} S$. Applying Löwner–Heinz $x \mapsto x^t$ ($t \in [0, 1]$) and operator monotonicity of $x \mapsto \ln x$ immediately yields $\widetilde{G}^{t/2} \preceq 2^{-t} M^t$ and $\Delta_{\ln} := \ln M - \frac{1}{2}\ln \widetilde{G} - (\ln 2) I_n \succeq 0$.

**(5)** From Part (1), $U_A = \Lambda^{1/2} M_A^{-m/2} D_A^{1/2} G_A^{\frac{\kappa - 1}{2}}$ is unitary, so its inverse $U_A^* = \Lambda^{-1/2} G_A^{-\frac{\kappa - 1}{2}} D_A^{-1/2} M_A^{m/2}$ yields the twin identities
$$
D_A^{-1/2} = \Lambda^{1/2} G_A^{\frac{\kappa - 1}{2}} U_A^* M_A^{-m/2} = \Lambda^{1/2} M_A^{-m/2} U_A G_A^{\frac{\kappa - 1}{2}}.
$$
Substituting the first into the left $D_A^{-1/2}$ and the second into the right $D_A^{-1/2}$ of $U_A L_A(\alpha) U_A^*$ cancels $\Lambda^{-1} \cdot \Lambda^{1/2} \cdot \Lambda^{1/2} = 1$ and gives
$$
U_A L_A(\alpha) U_A^* = \bigl(U_A G_A^{\frac{\kappa - \alpha}{2}} U_A^*\bigr)\, M_A^{2\alpha - m}\, \bigl(U_A G_A^{\frac{\kappa - 1 - \alpha}{2}} U_A^*\bigr) = \widetilde{G}_A^{\frac{1 + t}{4}} M_A^{-t} \widetilde{G}_A^{-\frac{1 - t}{4}} = \widetilde{W}_A(t),
$$
since $\kappa - \alpha = \beta = \frac{1 + t}{2}$, $2\alpha - m = 2(\kappa - \beta) - (2\kappa - 1) = -t$, and $\kappa - 1 - \alpha = \beta - 1 = -\frac{1 - t}{2}$. This proves (1.10). Next, by (1.5) at $\theta = \beta = \frac{1 + t}{2}$ (where $\kappa - 1 + \beta = \frac{m + t}{2}$) and $\theta = 1 - \beta = \frac{1 - t}{2}$ (where $\kappa - 1 + 1 - \beta = \frac{m - t}{2}$),
$$
\Lambda D_B^{1/2} M_B^{-m/2} \widetilde{G}_B^{\frac{m + t}{2}} M_B^{-m/2} D_B^{1/2} = G_B^\beta, \qquad
\Lambda D_B^{1/2} M_B^{-m/2} \widetilde{G}_B^{\frac{m - t}{2}} M_B^{-m/2} D_B^{1/2} = G_B^{1 - \beta}.
$$
Unitarity of $U_A$ immediately gives $\|\widetilde{X}\|_F^2 = \operatorname{Tr}(Y^* G_A^\alpha Y G_B^\beta) = -\operatorname{Term}_2(Y)$. Finally, $(W_B(t)^*)^{-1} = \widetilde{G}_B^{-\frac{m + t}{4}} M_B^t \widetilde{G}_B^{\frac{m - t}{4}}$, so using (1.10) on the left and commuting $M_B^{-m/2} M_B^t = M_B^t M_B^{-m/2}$ on the right,
$$
\widetilde{W}_A(t)\, \widetilde{X}\, (W_B(t)^*)^{-1} = U_A G_A^{\frac{1 - \alpha}{2}} \Bigl(\Lambda^{-1} D_A^{-1/2} M_A^{2\alpha} D_A^{-1/2} Y D_B^{1/2} M_B^t D_B^{-1/2}\Bigr) \Lambda^{1/2} D_B^{1/2} M_B^{-m/2} \widetilde{G}_B^{\frac{m - t}{4}} = U_A G_A^{\frac{1 - \alpha}{2}} Z_{A1}(Y)\, \Lambda^{1/2} D_B^{1/2} M_B^{-m/2} \widetilde{G}_B^{\frac{m - t}{4}}.
$$
Taking $\|\cdot\|_F^2$ yields $\operatorname{Tr}(Z_{A1}(Y)^* G_A^{1 - \alpha} Z_{A1}(Y) G_B^{1 - \beta}) = \operatorname{Term}_4(Y)$, proving (1.11). $\square$

### Suite 1 Verification Table (65-dps on `RG3`, $m = 2$, + 12 Complex $3 \times 3$ Blocks)

| $p$ | $\kappa$ | `U_unit` | `S_sym` | `ric_res` | `conv_res` | `cong_err` | `prod_err` | `svd_err` | `\|\|W(1)\|\|` | `amgm_min` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `1.1667` | `4.53e-60` | `2.19e-63` | `2.70e-59` | `3.21e-59` | `1.05e-62` | `2.59e-64` | `2.18e-58` | `0.472333` | `1.4731e-05` |
| `5/3` | `1.2500` | `8.04e-64` | `1.68e-65` | `1.43e-61` | `1.24e-61` | `1.21e-64` | `2.88e-64` | `1.00e-60` | `0.474358` | `2.0988e-04` |
| `3/2` | `1.5000` | `8.35e-65` | `1.43e-65` | `8.40e-64` | `1.06e-63` | `2.45e-66` | `3.42e-64` | `5.22e-63` | `0.483934` | `2.8606e-03` |
| `7/5` | `1.7500` | `5.41e-59` | `3.81e-59` | `1.45e-57` | `1.69e-57` | `7.42e-60` | `7.68e-58` | `7.13e-57` | `0.489630` | `6.4007e-03` |
| `4/3` | `2.0000` | `1.15e-64` | `2.65e-65` | `2.26e-64` | `1.78e-64` | `2.34e-66` | `7.23e-65` | `9.12e-64` | `0.492837` | `8.9619e-03` |
| `6/5` | `3.0000` | `6.16e-65` | `4.07e-65` | `3.29e-64` | `6.62e-64` | `7.07e-66` | `1.85e-64` | `9.91e-64` | `0.497490` | `1.0638e-02` |

**Suite `[1B]` (65-dps Exact All-$(\alpha, \beta)$ Polar Reduction of Terms 4 + 2 on `RG3 x RG3`):**

| $p$ | $\alpha$ | $t$ | `err(U L_A U*-Wtil)` | `err(W_B* inv)` | `err(T4+T2)` |
|---:|---:|---:|---:|---:|---:|
| `7/4` | `0.50` | `0.333` | `1.87e-59` | `4.51e-63` | `1.58e-65` |
| `5/3` | `0.50` | `0.500` | `8.92e-62` | `1.52e-63` | `2.87e-67` |
| `3/2` | `0.50` | `1.000` | `1.65e-64` | `9.25e-65` | `3.64e-66` |
| `7/5` | `1.00` | `0.500` | `1.55e-58` | `2.17e-65` | `6.55e-60` |
| `4/3` | `1.00` | `1.000` | `4.26e-65` | `3.58e-65` | `3.71e-67` |

- **Complex $3 \times 3$ Hermitian Holden blocks (`12` blocks, `min|Im H|` = `2.192e-03`):** `max_id_err` = `4.52e-12`, `max||W(1)||` = `0.499821`, `min_eig(M/2 - Gt^1/2)` = `4.5716e-06`.

---

## 2. Theorem 2 (Suite 2): Complete One-Sided Decomposition (Steps 1A & 1B) + Six Sharp Structural Obstructions

> **Theorem 2 (Category I — One-Sided Decomposition & Six Obstructions).**
> Fix $\kappa \in (1, 2]$, $\Lambda > \Lambda_{\min}(\kappa)$, and let $x_- < x_+$ be the two scalar roots of (0.3).
>
> 1. **(Step 1A: Scalar $B = y_B$ Exact 1-Squares & Sharp Domain)** Let $A = (D_A, H_A, M_A, G_A) \in \mathcal{H}_p^{(n)}(\Lambda)$ and let $y_B \in \{x_-, x_+\}$ solve (0.3) at the same level $\Lambda$. Define the reduced $n \times n$ Hermitian operators (the $V$-gauge Schur reductions of $\mathcal{Q}_\beta(A, y_B)$ inherited from V10; their congruence to $\mathcal{Q}_\beta(A, y_B)$ is **not** re-derived in this package, and Suite `[2A]` reports $\lambda_{\min}(\mathcal{Q}_\beta(A, y_B))$ independently from the direct assembly (0.8))
>    $$
>    S_{\kappa - 1/2}(A, y_B) := \widehat{E}_A - y_B^{\kappa - \frac{1}{2}} Q_A + \bigl(\Lambda (1 + y_B)^{2 - 2\kappa} I_n - y_B^{\frac{3}{2} - \kappa} Q_A\bigr)^{-1}, \qquad
>    S_{\kappa - 1}(A, y_B) := \widehat{E}_A - y_B^{\kappa - 1} X_A + \bigl(\Lambda (1 + y_B)^{3 - 2\kappa}(I_n + X_A)^{-1} - y_B^{2 - \kappa} I_n\bigr)^{-1}.
>    $$
>    Then they satisfy the exact 1-square identities:
>    - **Regime I ($\alpha = \frac{1}{2}$, $\beta = \kappa - \frac{1}{2}$):**
>      $$
>      S_{\kappa - 1/2}(A, y_B) = \bigl(\widehat{E}_A - \sigma(y_B) I_n\bigr) + y_B^\kappa\, (Q_A - \sqrt{y_B} I_n)^2 \bigl((1 + y_B) I_n - \sqrt{y_B} Q_A\bigr)^{-1}.
>      \tag{2.1}
>      $$
>    - **Regime II ($\alpha = 1$, $\beta = \kappa - 1$):**
>      $$
>      S_{\kappa - 1}(A, y_B) = \bigl(\widehat{E}_A - \sigma(y_B) I_n\bigr) + y_B^\kappa\, (X_A - y_B I_n)^2 \bigl((1 + y_B + y_B^2) I_n - y_B X_A\bigr)^{-1}.
>      \tag{2.2}
>      $$
>    Moreover, the same-$\Lambda$ domain $y_B \in \{x_-, x_+\}$ is **sharp** for all interior $t \in (0, 1)$: evaluating $\mathcal{Q}_\beta(A, y_B)$ at sub-root $y_B = 0.2 x_- < x_-$ produces strictly negative eigenvalues on `RG4` ($m = 2$) for every interior anchor ($p \in \{7/4, 5/3, 7/5\}$), in sharp contrast to the boundary points $t = 1$ ($p \in \{3/2, 4/3\}$) where $\mathcal{Q}_1(A, y_B) \succeq 0$ holds for all $y_B > 0$. Furthermore, for ALL five anchors (including $p \in \{3/2, 4/3\}$), the pointwise spectral envelope fails: $\widehat{E}_A + \inf_{y_B \in [x_-, x_+]} \psi_{y_B}(W_A) \not\succeq 0$ (where $S_\beta(A, y_B) = \widehat{E}_A + \psi_{y_B}(W_A)$ with $W_A \in \{Q_A, X_A\}$), proving that Step 1A cannot be lifted to general $B$ via spectral freezing of $y_B$.
>
> 2. **(Step 1B: Scalar $A = y_A$ Exact $\kappa$-Free Reduction & All-$n$ Polar Equivalence at $y_A = 1$)** Let $B = (D_B, H_B, M_B, G_B) \in \mathcal{H}_p^{(n)}(\Lambda)$ and let $y_A > 0$ solve (0.3) at the same level $\Lambda$. For BOTH Regime I and Regime II ($t = 2\beta - 1 \in (0, 1]$), the exact matrix operator $\mathbf{Q}_\beta(y_A, B)$ satisfies the **$\kappa$-free, $\Lambda$-free** congruence
>    $$
>    y_A^{1 - \kappa} \mathbf{Q}_\beta(y_A, B) = D_B^{1/2} \widehat{\mathcal{Q}}_t(y_A, B) D_B^{1/2},
>    \tag{2.3}
>    $$
>    where
>    $$
>    \widehat{\mathcal{Q}}_t(y_A, B) := \underbrace{(1 - y_A)\bigl((1 + y_A)^{-t} M_B^t - D_B^t\bigr)}_{\text{Term I}} + \underbrace{y_A^{\frac{1 - t}{2}}\Bigl(y_A^t (1 + y_A)^{-2t} M_B^t \bigl(D_B^{-1/2} G_B^{\frac{1 - t}{2}} D_B^{-1/2}\bigr) M_B^t - D_B^{-1/2} G_B^{\frac{1 + t}{2}} D_B^{-1/2}\Bigr)}_{\text{Term II}}.
>    \tag{2.4}
>    $$
>    In particular:
>    - **(Term I Positivity at $y_A = x_+$)** Whenever $y_A = x_+ > 1$ and $B \in \mathcal{H}_p^{(n)}(\Lambda)$ satisfies $H_B \preceq x_+ D_B$ (so $M_B = D_B + H_B \preceq (1 + x_+) D_B$), Löwner–Heinz $x \mapsto x^t$ ($t \in (0, 1]$) gives $(1 + x_+)^{-t} M_B^t \preceq D_B^t$, hence $\text{Term I} = (x_+ - 1)\bigl(D_B^t - (1 + x_+)^{-t} M_B^t\bigr) \succeq 0$.
>    - **(Exact All-$n$ Polar Equivalence at $y_A = 1$)** At $y_A = 1$ (where $\Lambda = 2^{2\kappa - 1}$ and Term I vanishes identically),
>      $$
>      \Lambda^{-1} M_B^{\frac{m}{2}}\, \widehat{\mathcal{Q}}_t(1, B)\, M_B^{\frac{m}{2}} = 4^{-t} M_B^t \widetilde{G}_B^{\frac{m - t}{2}} M_B^t - \widetilde{G}_B^{\frac{m + t}{2}} \succeq 0 \;\Longleftrightarrow\; \|W_B(t)\|_{\mathrm{op}} \le 2^{-t},
>      \tag{2.5}
>      $$
>      where $W_B(t) = \widetilde{G}_B^{\frac{m + t}{4}} M_B^{-t} \widetilde{G}_B^{-\frac{m - t}{4}}$ from (1.6).
>    - **(Proved All-$n$ Spectral Bounds & $t = 0^+$ Necessary Condition)** For EVERY complex $n \times n$ Holden block $B$, every $\kappa > 1$, and every $t \in [0, 1]$:
>      $$
>      \det\bigl(W_B(t)^* W_B(t)\bigr) \le 4^{-nt}, \qquad \rho(W_B(t)) \le 2^{-t}, \qquad \|W_B(0)\|_{\mathrm{op}} = 1, \qquad \|W_B(1)\|_{\mathrm{op}} \le \frac{1}{2}.
>      \tag{2.6}
>      $$
>      Moreover, setting $F(t) := 4^t W_B(t)^* W_B(t)$, we have $F(0) = I_n$ and $F'(0) = -2\, \mathcal{I}_\kappa(M_B, \widetilde{G}_B)$, where
>      $$
>      \mathcal{I}_\kappa(M_B, \widetilde{G}_B) := \operatorname{Sym}\!\Bigl(\widetilde{G}_B^{\frac{m}{4}}\, \Delta_{\ln}\, \widetilde{G}_B^{-\frac{m}{4}}\Bigr), \qquad \Delta_{\ln} = \ln M_B - \frac{1}{2}\ln \widetilde{G}_B - (\ln 2) I_n \succeq 0.
>      \tag{2.7}
>      $$
>      Hence $\mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0$ is a sharp necessary first-order condition for $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$ near $t = 0^+$.
>
> 3. **(Six Sharp Structural Obstructions)** Each of the following natural shortcuts is **FALSE**, proved by explicit counterexamples certified in Suite `[2C]`:
>    - **Obstruction 1 (Large-$m$ Disproof of $R_4(B) \preceq (1 + x_+)^2 R_3(B)$):** Work in Regime I ($t = 2\kappa - 2$, anchors $p \in \{7/4, 5/3, 1.55, 3/2\}$), with $R_3(B) := \Lambda^{-1} M_B^t (D_B^{-1/2} G_B^{\frac{1 - t}{2}} D_B^{-1/2}) M_B^t$ and $R_4(B) := \Lambda D_B^{-1/2} G_B^{\frac{1 + t}{2}} D_B^{-1/2}$. Using $\Lambda^2 x_+^t (1 + x_+)^{-2t} = (1 + x_+)^2$ (valid exactly when $t = 2\kappa - 2$), the two terms of (2.4) at $y_A = x_+$ are positive multiples of
>      $$
>      W_{12} := (x_+^2 - 1)\bigl((1 + x_+)^t D_B^t - M_B^t\bigr) = (1 + x_+)^{1 + t}\,\text{Term I}, \qquad W_{34} := \sqrt{x_+}\bigl((1 + x_+)^2 R_3(B) - R_4(B)\bigr) = \Lambda x_+^{t/2}\,\text{Term II}.
>      $$
>      The standalone Term-II inequality $R_4(B) \preceq (1 + x_+)^2 R_3(B)$ (`#404` Item 1) **FAILS** in `11/36` RG cases ($r \in \{2, 3, 4\}$, $m \in \{2, 10, 50\}$); the nine representative rows printed below contain 7 of the 11 failures (all at $m \in \{10, 50\}$), with maximal generalized eigenvalue ratio `1.438262` and $\lambda_{\min}(W_{34}) =$ `-2.2421e-02`. By contrast, the reweighted sum $W_{12} + W_{34} \succ 0$ holds in all 36 cases (`0/36` failures; Category III evidence — note $W_{12} + W_{34}$ is a positively reweighted combination of Term I and Term II, not literally $\widehat{\mathcal{Q}}_t(x_+, B)$). Thus Term I and Term II **must** be combined at $y_A = x_+$.
>    - **Obstruction 2 (Non-Holden $(D, H)$):** Arbitrary PD pairs $(D, H)$ violate $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$ (`max ratio` = `7.144862` $> 1$).
>    - **Obstruction 3 ($[E, D] = 0$ Alone):** Commutation $[G^\kappa - D G^{\kappa - 1} D, D] = 0$ alone (with $G = D^{1/2} H D^{1/2}$ but WITHOUT the Holden power equation (0.1)) fails $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$ (`||[E,D]||` = `1.20e-15`, `min eig Qhat_t(1)` = `-2.5688e-02`).
>    - **Obstruction 4a & 4b (Dual Riccati Half-Constraints):** Imposing the Holden power equation $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ without $M = D + H$ fails (`||W(t)|| / 2^-t` = `7.759884`), and imposing the Kubo–Ando geometric-mean reformulation $X_2^{-1} \#_{\frac{1 + t}{2}} X_1 \preceq 4^{-t} M^t (X_2^{-1} \#_{\frac{1 - t}{2}} X_1) M^t$ with $X_1 = M^\kappa A M^\kappa$, $X_2 = M^{1 - \kappa}(I - A) M^{1 - \kappa}$ without power-compatibility between $X_1, X_2$ also fails (`max_eig` = `1.069884`, `min_eig(RHS-LHS)` = `-1.3969e+00`).
>    - **Obstruction 5 (Failure of Loewner Convexity of $F(t) = 4^t W(t)^* W(t)$):** On `RG4` ($m = 2$), the matrix function $t \mapsto 4^t W(t)^* W(t)$ is **NOT** Loewner convex for any $p \in \{5/3, 3/2, 7/5, 4/3\}$ ($\lambda_{\min}(\partial_t^2 F) \in \{$ `-9.3142e-03`, `-1.3856e-02`, `-7.7780e-03`, `-4.3921e-03` $\} < 0$).
>    - **Obstruction 6 (50-dps Failure of Log-Convexity of $t \mapsto \ln\|W(t)\|_{\mathrm{op}}$ at $n = 3$):** On the genuine irreducible $3 \times 3$ Holden block at $p = 7/5$ ($\kappa = 7/4$), $M = \operatorname{diag}(1, 2, 12)$, $\Lambda = 9.5$ (`ric` = `1.60e-50`),
>      $$
>      \left.\frac{d^2}{dt^2}\ln\|W(t)\|_{\mathrm{op}}\right|_{t = 0.25} = \text{\texttt{-3.261130e-04}} < 0,
>      $$
>      ruling out Hadamard three-lines / log-convexity proofs for $n \ge 3$! Remarkably, on the very same witness, unlogged spectral convexity holds strongly: $\frac{d^2}{dt^2}(2^t \|W(t)\|_{\mathrm{op}}) =$ `+3.041713e-03` $> 0$, $\frac{d^2}{dt^2}(4^t \|W(t)\|_{\mathrm{op}}^2) =$ `+1.262400e-02` $> 0$, and $\lambda_{\min}(\mathcal{I}_\kappa) =$ `+5.8376e-02` $> 0$.

### Proof of Theorem 2

**(1) Step 1A:** For scalar $B = (1, y_B, 1 + y_B, y_B)$ at level $\Lambda = (1 + y_B)^{2\kappa - 1} y_B^{1 - \kappa}$:
- *Regime I* ($\alpha = \frac{1}{2}$, $\beta = \kappa - \frac{1}{2}$): Substituting $\Lambda (1 + y_B)^{2 - 2\kappa} = (1 + y_B) y_B^{1 - \kappa}$ into $S_{\kappa - 1/2}(A, y_B) = \widehat{E}_A - y_B^{\kappa - 1/2} Q_A + \bigl(\Lambda (1 + y_B)^{2 - 2\kappa} I_n - y_B^{3/2 - \kappa} Q_A\bigr)^{-1}$ gives
  $$
  S_{\kappa - 1/2}(A, y_B) - (\widehat{E}_A - \sigma(y_B) I_n) = y_B^{\kappa - 1}\Bigl((y_B - 1) I_n - \sqrt{y_B} Q_A + \bigl((1 + y_B) I_n - \sqrt{y_B} Q_A\bigr)^{-1}\Bigr).
  $$
  Setting $u := \sqrt{y_B}$ and putting over the commuting denominator $(1 + u^2) I_n - u Q_A$:
  $$
  \bigl((u^2 - 1) I_n - u Q_A\bigr)\bigl((1 + u^2) I_n - u Q_A\bigr) + I_n = (u^4 - 1) I_n - 2 u^3 Q_A + u^2 Q_A^2 + I_n = u^2 (Q_A - u I_n)^2.
  $$
  Multiplying by $y_B^{\kappa - 1} u^2 = y_B^\kappa$ yields (2.1).
- *Regime II* ($\alpha = 1$, $\beta = \kappa - 1$): Substituting $\Lambda (1 + y_B)^{3 - 2\kappa} = (1 + y_B)^2 y_B^{1 - \kappa}$ into $S_{\kappa - 1}(A, y_B) = \widehat{E}_A - y_B^{\kappa - 1} X_A + \bigl(\Lambda (1 + y_B)^{3 - 2\kappa}(I_n + X_A)^{-1} - y_B^{2 - \kappa} I_n\bigr)^{-1}$ gives
  $$
  \bigl((1 + y_B)^2 (I_n + X_A)^{-1} - y_B I_n\bigr)^{-1} = (I_n + X_A)\bigl((1 + y_B + y_B^2) I_n - y_B X_A\bigr)^{-1},
  $$
  and putting over the commuting denominator $(1 + y_B + y_B^2) I_n - y_B X_A$:
  $$
  \bigl((y_B - 1) I_n - X_A\bigr)\bigl((1 + y_B + y_B^2) I_n - y_B X_A\bigr) + (I_n + X_A) = (y_B^3 - 1) I_n - (2 y_B^2 + 1) X_A + y_B X_A^2 + I_n + X_A = y_B (X_A - y_B I_n)^2.
  $$
  Multiplying by $y_B^{\kappa - 1} y_B = y_B^\kappa$ yields (2.2).

**(2) Step 1B:** For scalar $A = (1, y_A, 1 + y_A, y_A)$ at level $\Lambda = (1 + y_A)^{2\kappa - 1} y_A^{1 - \kappa}$, a row vector $Y = v^* \in \mathbb{C}^{1 \times n}$ gives $Z_{A1}(v^*)^* = Z_B v$ with $Z_B := \Lambda^{-1}(1 + y_A)^{2\alpha} D_B^{-1/2} M_B^t D_B^{1/2}$ and $\mathcal{D}_{\mathrm{op}, B} := \Lambda (1 + y_A)^{1 - 2\alpha} D_B^{1/2} M_B^{-t} D_B^{1/2} - y_A^{1 - \alpha} G_B^{1 - \beta}$. Expanding $\mathbf{Q}_\beta(y_A, B) = (y_A^\kappa - y_A^{\kappa - 1}) D_B^{2\beta} - y_A^\alpha G_B^\beta + D_B Z_B + Z_B^* D_B - Z_B^* \mathcal{D}_{\mathrm{op}, B} Z_B$:
- Since $2\beta = 1 + t$, the first term is $y_A^{\kappa - 1}(y_A - 1) D_B^{1/2} D_B^t D_B^{1/2}$.
- Since $Z_B^* \bigl(\Lambda (1 + y_A)^{1 - 2\alpha} D_B^{1/2} M_B^{-t} D_B^{1/2}\bigr) Z_B = \Lambda^{-1} (1 + y_A)^{2\alpha + 1} D_B^{1/2} M_B^t D_B^{1/2}$ and $D_B Z_B + Z_B^* D_B = 2\Lambda^{-1}(1 + y_A)^{2\alpha} D_B^{1/2} M_B^t D_B^{1/2}$, combining these two terms gives
  $$
  \Lambda^{-1}(1 + y_A)^{2\alpha}\bigl(2 - (1 + y_A)\bigr) D_B^{1/2} M_B^t D_B^{1/2} = (1 - y_A)\, \Lambda^{-1} (1 + y_A)^{2\alpha} D_B^{1/2} M_B^t D_B^{1/2}.
  $$
  Using $\Lambda = (1 + y_A)^{2\kappa - 1} y_A^{1 - \kappa}$ and $2\alpha - (2\kappa - 1) = 1 - 2\beta = -t$, the scalar prefactor simplifies to $(1 - y_A) y_A^{\kappa - 1} (1 + y_A)^{-t}$! Combining with the first term produces $y_A^{\kappa - 1} D_B^{1/2} \cdot (1 - y_A)((1 + y_A)^{-t} M_B^t - D_B^t) \cdot D_B^{1/2}$.
- The remaining two terms are $+y_A^{1 - \alpha} Z_B^* G_B^{1 - \beta} Z_B - y_A^\alpha G_B^\beta$. Substituting $\Lambda^{-2}(1 + y_A)^{4\alpha} y_A^{1 - \alpha} = y_A^{2\kappa - 1 - \alpha}(1 + y_A)^{-2t}$ and noting $\alpha = \kappa - \beta = (\kappa - 1) + \frac{1 - t}{2}$, $2\kappa - 1 - \alpha = (\kappa - 1) + \frac{1 + t}{2}$, both factor out $y_A^{\kappa - 1} y_A^{\frac{1 - t}{2}} D_B^{1/2}(\cdots) D_B^{1/2}$, proving (2.3)–(2.4) identically with zero $\kappa$ or $\Lambda$ dependence!
- At $y_A = 1$, Term I vanishes and $\widehat{\mathcal{Q}}_t(1, B) = 4^{-t} M_B^t (D_B^{-1/2} G_B^{\frac{1 - t}{2}} D_B^{-1/2}) M_B^t - D_B^{-1/2} G_B^{\frac{1 + t}{2}} D_B^{-1/2}$. Conjugating by $\Lambda^{-1/2} M_B^{m/2}$ and applying All-$\theta$ Polar Congruence (1.5) at $\theta = \frac{1 - t}{2}$ ($\kappa - 1 + \theta = \frac{m - t}{2}$) and $\theta = \frac{1 + t}{2}$ ($\kappa - 1 + \theta = \frac{m + t}{2}$) yields
  $$
  \Lambda^{-1} M_B^{m/2} \widehat{\mathcal{Q}}_t(1, B) M_B^{m/2} = 4^{-t} M_B^t \widetilde{G}_B^{\frac{m - t}{2}} M_B^t - \widetilde{G}_B^{\frac{m + t}{2}}.
  $$
  Conjugating by $M_B^{-t}$ and then by $\widetilde{G}_B^{-\frac{m - t}{4}}$ (i.e. $\widetilde{G}_B^{\frac{m + t}{2}} \preceq 4^{-t} M_B^t \widetilde{G}_B^{\frac{m - t}{2}} M_B^t \iff M_B^{-t} \widetilde{G}_B^{\frac{m + t}{2}} M_B^{-t} \preceq 4^{-t} \widetilde{G}_B^{\frac{m - t}{2}} \iff W_B(t)^* W_B(t) \preceq 4^{-t} I_n$) proves (2.5).
- For (2.6): $\det(W_B(t)^* W_B(t)) = (\det \widetilde{G}_B)^t (\det M_B)^{-2t} = \det(\widetilde{G}_B^{1/2} M_B^{-1})^{2t} \le 4^{-nt}$ by (1.8) ($\widetilde{G}_B^{1/2} \preceq \frac{1}{2} M_B$). Similarly, $W_B(t)$ is similar to $\widetilde{G}_B^{\frac{t}{4}} M_B^{-t} \widetilde{G}_B^{\frac{t}{4}}$, whose spectral radius equals $\|\widetilde{G}_B^{\frac{t}{4}} M_B^{-t} \widetilde{G}_B^{\frac{t}{4}}\|_{\mathrm{op}} \le 2^{-t}$ by fractional AM-GM $\widetilde{G}_B^{t/2} \preceq 2^{-t} M_B^t$ in (1.8). Endpoints $W_B(0) = I_n$ and $\|W_B(1)\|_{\mathrm{op}} \le \frac{1}{2}$ follow from (1.7).
- For (2.7): Writing $W_B(t) = \widetilde{G}_B^{m/4} \bigl(\widetilde{G}_B^{t/4} M_B^{-t} \widetilde{G}_B^{t/4}\bigr) \widetilde{G}_B^{-m/4}$, differentiating at $t = 0$ gives $W_B'(0) = \widetilde{G}_B^{m/4} (\frac{1}{2}\ln \widetilde{G}_B - \ln M_B) \widetilde{G}_B^{-m/4}$, hence
  $$
  F'(0) = \left.\frac{d}{dt}\bigl(4^t W_B(t)^* W_B(t)\bigr)\right|_{t = 0} = (2\ln 2) I_n + W_B'(0)^* + W_B'(0) = -2 \operatorname{Sym}\!\Bigl(\widetilde{G}_B^{m/4} \Delta_{\ln} \widetilde{G}_B^{-m/4}\Bigr) = -2\, \mathcal{I}_\kappa(M_B, \widetilde{G}_B).
  $$
  Since $F(0) = I_n$ and $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t} \iff F(t) \preceq I_n$, $F'(0) \preceq 0 \iff \mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0$ is necessary.

**(3)** Obstructions 1–6 are certified by explicit numerical/50-dps counterexamples in Suite `[2C]` below. Note explicitly that non-commuting $2 \times 2$ Holden blocks exist at the exact same-$\Lambda$ threshold $\Lambda = 2^{2\kappa - 1}$ where $y_A = 1$ (since $\Lambda_{\min}(\kappa) < 2^{2\kappa - 1}$, explicitly constructed in Theorem 3 / Suite 3), so the $y_A = 1$ equivalence (2.5) is genuinely non-trivial at the exact same level $\Lambda$. $\square$

### Suite 2 Verification Tables

**Suite `[2A]` (65-dps Step 1A Exact 1-Squares on `RG3`, $m = 2$, + Sharp Domain & Envelope Obstruction on `RG4`, $m = 2$):**

| $p$ | Reg | `err_1sq(xm)` | `err_1sq(xp)` | `minQ_1A(xm)` | `minQ_1A(xp)` | $t$ (`RG4`) | `minQ(0.2*xm)` | `min(inf_psi+Ehat)` |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | I | `1.19e-66` | `2.56e-66` | `2.0251e-08` | `9.9208e-06` | `0.333` | `-1.2780e-05` | `-8.7383e-04` |
| `5/3` | I | `4.53e-67` | `1.95e-66` | `5.3614e-07` | `1.4928e-04` | `0.500` | `-8.6804e-05` | `-5.1520e-03` |
| `3/2` | I | `6.45e-67` | `1.13e-66` | `2.5948e-09` | `7.8861e-05` | `1.000` | `6.8962e-13` | `-3.6485e-02` |
| `3/2` | II | `1.47e-66` | `2.10e-66` | `-1.5484e-19` | `-1.9725e-18` | — | — | — |
| `7/5` | II | `8.51e-67` | `5.36e-66` | `6.7687e-06` | `1.0288e-04` | `0.500` | `-4.2690e-04` | `-3.2203e-02` |
| `4/3` | II | `1.51e-66` | `3.89e-66` | `8.1663e-08` | `7.5575e-05` | `1.000` | `7.6483e-09` | `-3.2727e-02` |

*(Note: at $p = 3/2$ Regime II, $\beta = \frac{1}{2}$ and $t = 0$ (outside the interior range $t \in (0, 1]$ of Theorem 2(2)); the `-1.5484e-19` / `-1.9725e-18` entries are at float64 round-off level (script tolerance $\ge -10^{-12}$), i.e. numerically zero — no strict positivity is claimed for this row.)*

**Suite `[2B]` (65-dps Step 1B $\kappa$-Free Reduction & All-$n$ Polar Equivalence at $y_A = 1$ on `RG3`, $m = 2$):**

| $p$ | $t$ | `err_Qhat(xm)` | `err_Qhat(xp)` | `err_pol(1)` | `det_ratio` | `rho/2^-t` | `\|\|W(t)\|\|/2^-t` | `min_T1(xp)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `0.333` | `6.30e-67` | `3.86e-66` | `2.51e-67` | `0.023307` | `0.645648` | `0.895529` | `1.3785e-03` |
| `5/3` | `0.500` | `1.20e-66` | `1.48e-66` | `5.21e-67` | `0.023993` | `0.660929` | `0.924711` | `1.3148e-03` |
| `3/2` | `1.000` | `2.07e-66` | `9.50e-66` | `9.96e-67` | `0.032876` | `0.717721` | `0.967869` | `8.2606e-04` |
| `7/5` | `0.500` | `4.42e-67` | `4.77e-66` | `1.65e-60` | `0.362275` | `0.906283` | `0.985593` | `5.1380e-03` |
| `4/3` | `1.000` | `1.44e-66` | `7.28e-66` | `3.17e-67` | `0.256566` | `0.881949` | `0.985675` | `2.7222e-03` |

**Suite `[2C]` Obstruction 1 (Large-$m$ Counterexample to $R_4(B) \preceq (1 + x_+)^2 R_3(B)$ — `11/36` FAIL $W_{34} \succeq 0$, `0/36` FAIL $W_{12} + W_{34} \succ 0$):**

| $p$ | $m$ | $r$ | `ratio_R4/R3` | `min(W34)` | `min(W12+W34)` |
|---:|---:|---:|---:|---:|---:|
| `7/4` | `50` | `4` | `0.846683` | `2.7108e-05` | `6.3482e-04` |
| `5/3` | `10` | `4` | `0.993935` | `2.5896e-05` | `1.7190e-03` |
| `5/3` | `50` | `4` | `1.065258` | `-3.2145e-05` | `6.3895e-04` |
| `1.55` | `10` | `4` | `1.099312` | `-9.7301e-04` | `1.0259e-03` |
| `1.55` | `50` | `4` | `1.332734` | `-4.7368e-03` | `4.4451e-04` |
| `3/2` | `10` | `3` | `1.104459` | `-2.6461e-03` | `8.5199e-03` |
| `3/2` | `10` | `4` | `1.127850` | `-2.4382e-03` | `7.6293e-04` |
| `3/2` | `50` | `3` | `1.438262` | `-2.2421e-02` | `7.1715e-03` |
| `3/2` | `50` | `4` | `1.414671` | `-2.2420e-02` | `3.4109e-04` |

*(Row `p = 7/4, m = 50, r = 4` is evaluated in 55-dps `mpmath` to avoid float64 underflow on $d_3^2 \sim 10^{-23}$.)*

---

## 3. Theorem 3 (Suite 3): Exact $2 \times 2$ Hyperbolic Rigidity & Sharp Universal Angle Bound $\cos(2\phi) > \frac{2\sqrt{2}}{3}$

> **Theorem 3 (Category I — All Complex $2 \times 2$ Holden Blocks, All $p \in (1, 2)$, All $\Lambda > 0$).**
> Let $(D, H, M, G) \in \mathcal{H}_p^{(2)}(\Lambda)$ be any irreducible (non-commuting) complex $2 \times 2$ Holden block at any $\kappa > 1$ and $\Lambda > 0$, and let $(M, \widetilde{G})$ be its polar pair from Theorem 1. Write the eigenvalues of $M$ and $\widetilde{G}$ as
> $$
> \sigma(M) = \{r_M e^{-y_M},\; r_M e^{+y_M}\}, \qquad \sigma(\widetilde{G}) = \{r_G e^{-y_G},\; r_G e^{+y_G}\} \qquad (r_M, r_G > 0,\; y_M, y_G > 0),
> \tag{3.1}
> $$
> let $u := r_G^{1/2} / r_M > 0$, let $\phi \in (0, \frac{\pi}{2})$ be the acute angle between the ordered eigenbases of $M$ and $\widetilde{G}$ (specifically, in the eigenbasis of $M$ after diagonal-phase realification, $\widetilde{G} = r_G R(\phi)^T \operatorname{diag}(e^{-y_G}, e^{y_G}) R(\phi)$ with $R(\phi) = \begin{pmatrix}\cos\phi & -\sin\phi \\ \sin\phi & \cos\phi\end{pmatrix}$), and set $\gamma := \cos(2\phi) \in (-1, 1)$ and $\eta := \Lambda u^{2\kappa - 1}$. Then:
> 1. **(Closed-Form Riccati Parametrization)**
>    $$
>    \eta = \sqrt{\frac{\sinh((\kappa - 1) y_G)}{\sinh(\kappa y_G)}}, \qquad
>    u^{-1} = \frac{\sinh((2\kappa - 1) y_M)}{\sinh(y_M)} \cdot \frac{\sinh(y_G)}{\sqrt{\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)}},
>    \tag{3.2}
>    $$
>    and
>    $$
>    \gamma = \frac{\coth(\kappa y_G)\sinh(2\kappa y_M) - \coth((\kappa - 1) y_G)\sinh((2\kappa - 2) y_M)}{\cosh(2\kappa y_M) - \cosh((2\kappa - 2) y_M)}.
>    \tag{3.3}
>    $$
> 2. **(Exact Spectral Separation)** Every irreducible complex $2 \times 2$ Holden block obeys
>    $$
>    y_M < y_G < 2 y_M \quad \Longleftrightarrow \quad \lambda := \frac{y_G}{2 y_M} \in \Bigl(\frac{1}{2}, 1\Bigr).
>    \tag{3.4}
>    $$
> 3. **(Twin Cancellation-Free Formulas for $1 - \gamma$)** Setting $f_\lambda(w) := \frac{\sinh((1 - \lambda) w)}{\sinh(\lambda w)}$ and $m := 2\kappa - 1$,
>    $$
>    1 - \gamma = \frac{f_\lambda((2\kappa - 2) y_M) - f_\lambda(2\kappa y_M)}{\cosh(2\kappa y_M) - \cosh((2\kappa - 2) y_M)} = \frac{\frac{\sinh(y_G - y_M)}{\sinh(y_M)} - \frac{\sinh(m(y_G - y_M))}{\sinh(m y_M)}}{2\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)}.
>    \tag{3.5}
>    $$
> 4. **(Sharp Universal Eigenbasis Angle Rigidity)** For ALL $\kappa > 1$, ALL $\Lambda > 0$, and ALL irreducible complex $2 \times 2$ Holden blocks,
>    $$
>    \gamma = \cos(2\phi) > \frac{2\sqrt{2}}{3} = \text{\texttt{0.942809041582}}\dots \quad \Longleftrightarrow \quad \phi < \frac{1}{2}\arcsin\!\Bigl(\frac{1}{3}\Bigr) = \text{\texttt{9.735610317}}^\circ.
>    \tag{3.6}
>    $$
>    The constant $\frac{2\sqrt{2}}{3}$ is **sharp**: $\inf \gamma = \frac{2\sqrt{2}}{3}$, approached as $y_M \to 0^+$ with $\lambda \to \frac{1}{\sqrt{2}}$ (for any fixed $\kappa > 1$).

### Proof of Theorem 3

**(1)** Conjugate the $D$-free Master Riccati equation (1.3) into an orthonormal eigenbasis of $M$ so $M = r_M \operatorname{diag}(e^{-y_M}, e^{y_M})$. Since $\widetilde{G} \succ 0$ is $2 \times 2$ Hermitian with distinct eigenvalues (otherwise $[\widetilde{G}, M] = 0$, contradicting irreducibility), a diagonal unitary $U_{\mathrm{ph}} = \operatorname{diag}(1, e^{i\theta})$ commutes with $M$ and makes $\widetilde{G}$ real symmetric with off-diagonal entry $\widetilde{G}_{01} > 0$, i.e. $\widetilde{G} = r_G R(\phi)^T \operatorname{diag}(e^{-y_G}, e^{y_G}) R(\phi)$ with $\phi \in (0, \frac{\pi}{2})$. For any $q \in \mathbb{R}$,
$$
\widetilde{G}^q = r_G^q \begin{pmatrix} \cosh(q y_G) - \gamma \sinh(q y_G) & \sin(2\phi)\sinh(q y_G) \\ \sin(2\phi)\sinh(q y_G) & \cosh(q y_G) + \gamma \sinh(q y_G) \end{pmatrix}.
$$
Substituting $q = \kappa$ and $q = 1 - \kappa$ into (1.3) ($\eta = \Lambda u^{2\kappa - 1}$):
- The off-diagonal equation reads
  $$
  \eta\, u \sin(2\phi) \sinh(\kappa y_G) - \eta^{-1} u \sin(2\phi) \sinh((\kappa - 1) y_G) = 0.
  $$
  Since $\sin(2\phi) \neq 0$, this immediately gives $\eta^2 = \frac{\sinh((\kappa - 1) y_G)}{\sinh(\kappa y_G)}$, proving the first formula of (3.2).
- The two diagonal equations read
  $$
  \begin{aligned}
  \eta u\, e^{2\kappa y_M}\bigl(\cosh(\kappa y_G) - \gamma \sinh(\kappa y_G)\bigr) + \eta^{-1} u\, e^{-(2\kappa - 2) y_M}\bigl(\cosh((\kappa - 1) y_G) + \gamma \sinh((\kappa - 1) y_G)\bigr) &= 1, \\
  \eta u\, e^{-2\kappa y_M}\bigl(\cosh(\kappa y_G) + \gamma \sinh(\kappa y_G)\bigr) + \eta^{-1} u\, e^{(2\kappa - 2) y_M}\bigl(\cosh((\kappa - 1) y_G) - \gamma \sinh((\kappa - 1) y_G)\bigr) &= 1.
  \end{aligned}
  $$
  Substituting $\eta \sinh(\kappa y_G) = \eta^{-1} \sinh((\kappa - 1) y_G) = \sqrt{\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)} =: \Sigma$, subtracting the second equation from the first eliminates $1$ and yields
  $$
  2 \Sigma \Bigl(\coth(\kappa y_G)\sinh(2\kappa y_M) - \coth((\kappa - 1) y_G)\sinh((2\kappa - 2) y_M) - \gamma\bigl(\cosh(2\kappa y_M) - \cosh((2\kappa - 2) y_M)\bigr)\Bigr) = 0,
  $$
  proving (3.3). Adding the two diagonal equations gives $u^{-1} = \Sigma\bigl[c_1\cosh a + c_2\cosh b - \gamma(\sinh a + \sinh b)\bigr]$, where $c_1 := \coth(\kappa y_G)$, $c_2 := \coth((\kappa - 1) y_G)$, $a := 2\kappa y_M$, and $b := (2\kappa - 2) y_M$. Substituting $\gamma = \frac{c_1\sinh a - c_2\sinh b}{\cosh a - \cosh b}$ yields
  $$
  \begin{aligned}
  u^{-1} &= \Sigma\,\frac{c_1\bigl(\cosh^2 a - \sinh^2 a - \cosh(a + b)\bigr) + c_2\bigl(\cosh(a + b) - \cosh^2 b + \sinh^2 b\bigr)}{\cosh a - \cosh b} \\
  &= \Sigma\,(c_2 - c_1)\frac{\cosh(a + b) - 1}{\cosh a - \cosh b}
  = \Sigma \cdot \frac{\sinh(y_G)}{\Sigma^2} \cdot \frac{2\sinh^2((2\kappa - 1) y_M)}{2\sinh((2\kappa - 1) y_M)\sinh(y_M)}
  = \frac{\sinh((2\kappa - 1) y_M)}{\sinh(y_M)} \cdot \frac{\sinh(y_G)}{\sqrt{\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)}},
  \end{aligned}
  $$
  proving the second formula of (3.2).

**(2)** From (3.3) and the identity $\cosh w - \coth(\lambda w)\sinh w = -\frac{\sinh((1 - \lambda) w)}{\sinh(\lambda w)} = -f_\lambda(w)$ evaluated at $w_1 = (2\kappa - 2) y_M$ and $w_2 = 2\kappa y_M$ (noting $\lambda w_1 = (\kappa - 1) y_G$ and $\lambda w_2 = \kappa y_G$), we obtain the first identity of (3.5):
$$
1 - \gamma = \frac{f_\lambda((2\kappa - 2) y_M) - f_\lambda(2\kappa y_M)}{\cosh(2\kappa y_M) - \cosh((2\kappa - 2) y_M)}.
$$
Differentiating $f_\lambda(w)$ with $\mu := 2\lambda - 1$ gives
$$
f_\lambda'(w) = \frac{(1 - \lambda)\cosh((1 - \lambda) w)\sinh(\lambda w) - \lambda\sinh((1 - \lambda) w)\cosh(\lambda w)}{\sinh^2(\lambda w)} = \frac{\sinh(\mu w) - \mu\sinh(w)}{2\sinh^2(\lambda w)}.
$$
For $w > 0$, $\frac{\sinh(\mu w)}{\mu\sinh(w)} < 1$ if and only if $|\mu| < 1$. Hence:
- If $\lambda \le \frac{1}{2}$ (so $\mu \le 0$), then $\sinh(\mu w) - \mu\sinh(w) = |\mu|(\sinh w - \frac{\sinh(|\mu| w)}{|\mu|}) \ge 0$ (strictly $> 0$ for $\lambda < \frac{1}{2}$, identically $0$ for $\lambda = \frac{1}{2}$), so $f_\lambda'(w) \ge 0$ for all $w > 0$, forcing $1 - \gamma \le 0$ and contradicting $\gamma < 1$.
- If $\lambda = 1$, then $f_1(w) \equiv 0$, forcing $\gamma = 1$, contradicting irreducibility.
- If $\lambda > 1$ (so $\mu > 1$), then $\sinh(\mu w) > \mu\sinh(w)$ for all $w > 0$, so $f_\lambda'(w) > 0$, forcing $1 - \gamma < 0$ and contradicting $\gamma < 1$.

Thus $\lambda \in (\frac{1}{2}, 1)$ ($y_M < y_G < 2 y_M$) is necessary for every irreducible $2 \times 2$ Holden block.

**(3)** The first identity of (3.5) was proved in Part (2). For the second identity, substitute $y_G = 2\lambda y_M$ into Formula 1, multiply numerator and denominator by $2\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)$, and apply $\cosh(2\kappa y_M) - \cosh((2\kappa - 2) y_M) = 2\sinh(m y_M)\sinh(y_M)$ together with the hyperbolic product-to-sum identity:
$$
\begin{aligned}
2\sinh(\kappa y_G)\sinh\bigl((\kappa - 1)(2 y_M - y_G)\bigr) - 2\sinh((\kappa - 1) y_G)\sinh\bigl(\kappa(2 y_M - y_G)\bigr) \\
= 2\sinh(m y_M)\sinh(y_G - y_M) - 2\sinh(m(y_G - y_M))\sinh(y_M),
\end{aligned}
$$
and dividing by $4\sinh(m y_M)\sinh(y_M)\sinh(\kappa y_G)\sinh((\kappa - 1) y_G)$ yields the second identity of (3.5) (certified `== 0` in SymPy Suite 3).

**(4)** By the Fundamental Theorem of Calculus applied to Formula 1 in (3.5) on $[w_1, w_2] = [(2\kappa - 2) y_M, 2\kappa y_M]$,
$$
1 - \gamma = \frac{\int_{w_1}^{w_2} \bigl(-f_\lambda'(v)\bigr)\, dv}{\int_{w_1}^{w_2} \sinh(v)\, dv} = \frac{\int_{w_1}^{w_2} q_\lambda(v)\, \sinh(v)\, dv}{\int_{w_1}^{w_2} \sinh(v)\, dv},
\tag{3.7}
$$
where $q_\lambda(v) := \frac{-f_\lambda'(v)}{\sinh(v)}$ and $\mu := 2\lambda - 1 \in (0, 1)$ (so $2\lambda = 1 + \mu$). Using $2\sinh^2(\lambda v) = \cosh((1 + \mu) v) - 1$ and $2\sinh(v)\cosh((1 + \mu) v) = \sinh((2 + \mu) v) - \sinh(\mu v)$:
$$
q_\lambda(v) = \frac{\mu \sinh(v) - \sinh(\mu v)}{2\sinh^2(\lambda v)\sinh(v)} = \frac{2\bigl(\mu\sinh(v) - \sinh(\mu v)\bigr)}{\sinh((2 + \mu) v) - \sinh(\mu v) - 2\sinh(v)}.
\tag{3.8}
$$
Expanding numerator and denominator of (3.8) as convergent odd power series in $v > 0$:
$$
q_\lambda(v) = \frac{\sum_{n = 1}^{\infty} \frac{2\mu(1 - \mu^{2n})}{(2n + 1)!}\, v^{2n + 1}}{\sum_{n = 1}^{\infty} \frac{b_n(\mu)}{(2n + 1)!}\, v^{2n + 1}}, \qquad b_n(\mu) := (2 + \mu)^{2n + 1} - \mu^{2n + 1} - 2.
$$
At $n = 1$: the numerator coefficient is $2\mu(1 - \mu^2)$ and the denominator coefficient is $b_1(\mu) = (2 + \mu)^3 - \mu^3 - 2 = 6(1 + \mu)^2$, giving the $v \to 0^+$ limit
$$
\lim_{v \to 0^+} q_\lambda(v) = \frac{2\mu(1 - \mu^2)}{6(1 + \mu)^2} = \frac{\mu(1 - \mu)}{3(1 + \mu)} =: L(\mu).
$$
For every $n \ge 2$ and $\mu \in (0, 1)$, since $1 - \mu^{2n} = (1 - \mu^2)\sum_{k = 0}^{n - 1}\mu^{2k} < n(1 - \mu^2)$, we have $2\mu(1 - \mu^{2n}) < 2n\,\mu(1 - \mu^2)$. Meanwhile, keeping only the $j \in \{0, 1, 2\}$ binomial terms in $(2 + \mu)^{2n + 1}$ (all $j \ge 3$ terms are strictly positive, and the $j = 2n + 1$ term $+\mu^{2n + 1}$ cancels $-\mu^{2n + 1}$) gives for every $n \ge 2$:
$$
b_n(\mu) > (2^{2n + 1} - 2) + (2n + 1) 2^{2n}\mu + n(2n + 1) 2^{2n - 1}\mu^2 > 6n(1 + \mu)^2,
$$
since at $n = 2$ the coefficients $(30, 80, 80)$ strictly exceed $(12, 24, 12)$, and incrementing $n \mapsto n + 1$ multiplies each left-hand coefficient by at least $4$ while scaling the right-hand side by $\frac{n + 1}{n} \le \frac{3}{2}$. Therefore, for every $n \ge 2$ and $\mu \in (0, 1)$,
$$
\frac{2\mu(1 - \mu^{2n})}{b_n(\mu)} < \frac{2n\,\mu(1 - \mu^2)}{6n(1 + \mu)^2} = \frac{\mu(1 - \mu)}{3(1 + \mu)} = L(\mu).
$$
Hence every $n \ge 2$ term in (3.8) has strictly smaller numerator-to-denominator ratio than the $n = 1$ leading term $L(\mu)$, so $q_\lambda(v) < L(\mu)$ strictly for ALL $v > 0$ and ALL $\mu \in (0, 1)$. By (3.7), $1 - \gamma < L(\mu)$. Maximizing $L(\mu) = \frac{\mu(1 - \mu)}{3(1 + \mu)}$ on $(0, 1)$ via $L'(\mu) = \frac{1 - 2\mu - \mu^2}{3(1 + \mu)^2} = 0$ gives the unique maximum $\mu = \sqrt{2} - 1 \in (0, 1)$ ($\lambda = \frac{1}{\sqrt{2}}$), where $L(\sqrt{2} - 1) = \frac{3 - 2\sqrt{2}}{3}$. Thus $\gamma = \cos(2\phi) > 1 - \frac{3 - 2\sqrt{2}}{3} = \frac{2\sqrt{2}}{3}$, equivalently $\sin(2\phi) < \frac{1}{3}$ and $\phi < \frac{1}{2}\arcsin(\frac{1}{3})$. Taking $y_M \to 0^+$ with $\mu = \sqrt{2} - 1$ makes $1 - \gamma \to L(\sqrt{2} - 1) = \frac{3 - 2\sqrt{2}}{3}$, proving sharpness. $\square$

### Suite 3 Verification Table (SymPy + 65-dps `RG2` + 2596-Block Exhaustive Sweep)

- **SymPy Exact Certificates (`== 0`):** Formula 1 (`1 - gamma`): `0`; Formula 2 (`1 - gamma`): `0`; `q_lambda(v)`: `0`; $\lim_{v \to 0} q_\lambda(v) = -\mu(\mu - 1)/(3(\mu + 1))$, sharp at $\mu = \sqrt{2} - 1$ (`diff = 0`); $b_n - 6n(1 + \mu)^2$ strictly positive coefficients for $n = 2, 3, 4, 5$: `True`.
- **Universal Bound:** $\gamma > 2\sqrt{2}/3 =$ `0.942809041582`, $\phi < \frac{1}{2}\arcsin(\frac{1}{3}) =$ `9.735610317` deg.

| $p$ | `y_M` | `y_G` | `lam=yG/2yM` | `gamma` | `phi_deg` | `u_err` | `gam_err` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `2.992228` | `5.174349` | `0.864631` | `0.99975058` | `0.63986` | `1.04e-59` | `1.62e-63` |
| `5/3` | `2.116541` | `3.748051` | `0.885419` | `0.99896997` | `1.30038` | `4.38e-61` | `1.07e-63` |
| `3/2` | `1.193171` | `2.209045` | `0.925704` | `0.99712075` | `2.17446` | `1.39e-61` | `4.97e-63` |
| `7/5` | `0.853994` | `1.620224` | `0.948616` | `0.99692097` | `2.24867` | `2.51e-60` | `1.34e-62` |
| `4/3` | `0.671973` | `1.293731` | `0.962636` | `0.99726870` | `2.11783` | `8.77e-63` | `6.77e-64` |
| `6/5` | `0.371708` | `0.732637` | `0.985501` | `0.99863431` | `1.49739` | `4.75e-66` | `0.00e+00` |

- **Same-$\Lambda$ Threshold Witness ($p = 5/3$, $\Lambda = 2^{2\kappa - 1} =$ `2.8284271`, $y_M =$ `1.5`):** $\lambda =$ `0.64725902`, $\gamma =$ `0.9889883928` $< 1$ (strictly non-commuting at the exact $y_A = 1$ threshold!).
- **Exhaustive $2 \times 2$ Riccati Sweep (`2596` blocks, $\kappa \in [1.05, 100]$):** `0` violations, `min_gamma` = `0.942809041929` (gap above $2\sqrt{2}/3$ = `3.473e-10` at $k =$ `1.05`, $y_M =$ `0.0001`, $\lambda =$ `0.707107`).

---

## 4. Theorem 4 (Suite 4): Complete Unconditional Complex $2 \times 2$ Closure of Step 1B at $y_A = 1$ on All $p \in [4/3, 2)$

> **Theorem 4 (Categories I & II — All Complex $2 \times 2$ Holden Blocks on All $p \in [4/3, 2)$ / $\kappa \in (1, 2]$, All $\Lambda > 0$, All $t \in [0, 1]$).**
> 1. **(Master $\operatorname{arccosh}$-Convexity Lemma — Category I)** Let $L_1, \dots, L_K : [0, 1] \to [1, \infty)$ be $C^2$ functions on $(0, 1]$ with $L_j(0) = 1$, $L_j(t) > 1$ for $t > 0$, and $(\operatorname{arccosh} L_j)''(t) \ge 0$ for all $t \in (0, 1]$. Then for any convex weights $w_j \ge 0$, $\sum_{j = 1}^K w_j = 1$, the mixture $L(t) := \sum_{j = 1}^K w_j L_j(t)$ satisfies
>    $$
>    (\operatorname{arccosh} L)''(t) \ge 0 \qquad (\forall t \in (0, 1]).
>    \tag{4.1}
>    $$
> 2. **(Two-Term Perturbation Lemma & Exact $r = 2$ Sharpness — Category II via SymPy Exact Rational Certificates)** For $r \ge 2$ and $W \in [0, \frac{1}{2}]$, define
>    $$
>    M_1(t) := \cosh(t) + W\bigl(\cosh(r t) - 1\bigr) \qquad (t > 0).
>    \tag{4.2}
>    $$
>    Then $N(t) := M_1''(t)(M_1(t)^2 - 1) - M_1(t) M_1'(t)^2 > 0$ for all $t > 0$, $r \ge 2$, and $W \in (0, \frac{1}{2}]$, so $t \mapsto \operatorname{arccosh}(M_1(t))$ is strictly convex on $(0, \infty)$. Moreover, the threshold $W = \frac{1}{2}$ is **exact and sharp**: at $r = 2$, setting $A := \cosh(t) - 1 > 0$,
>    $$
>    N(t)\big|_{r = 2} = 2 W A^2 (A + 2)^2 \bigl(1 + 2W - 8W^2 + 2 W A\bigr),
>    \tag{4.3}
>    $$
>    which turns strictly negative for small $t > 0$ ($A \to 0^+$) for every $W > \frac{1}{2}$!
> 3. **(Six-Line Book Proof of $\widetilde{W} < \frac{1}{2}$ on All $\kappa \in (1, 2]$ — Categories I & II)** For EVERY irreducible complex $2 \times 2$ Holden block with $m = 2\kappa - 1 \in (1, 3]$ (i.e., $p \in [4/3, 2)$), setting $c := \cos^2\phi = \frac{1 + \gamma}{2}$, $s := \sin^2\phi = \frac{1 - \gamma}{2}$, and $\widetilde{W} := \frac{2s}{c}\cosh(m y_G)$, we have unconditionally
>    $$
>    \widetilde{W} < \frac{1}{2},
>    \tag{4.4}
>    $$
>    certified at the exact split $C_0 = \frac{11}{4}$ by $\max(\text{\texttt{0.462357949784}},\, \text{\texttt{0.485985558458}}) < \text{\texttt{0.5}}$.
> 4. **(Complete Unconditional Complex $2 \times 2$ Closure on All $p \in [4/3, 2)$)** For EVERY complex $2 \times 2$ Holden block $B = (D, H, M, G) \in \mathcal{H}_p^{(2)}(\Lambda)$ with $p \in [4/3, 2)$ ($\kappa \in (1, 2]$), EVERY $\Lambda > 0$, and EVERY $t \in [0, 1]$:
>    $$
>    \|W_B(t)\|_{\mathrm{op}} \le 2^{-t}, \qquad \widehat{\mathcal{Q}}_t(1, B) \succeq 0, \qquad \mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0.
>    \tag{4.5}
>    $$

### Proof of Theorem 4

**(1) Master $\operatorname{arccosh}$-Convexity Lemma:** Set $g_j(t) := \operatorname{arccosh} L_j(t) > 0$, so $L_j = \cosh g_j$, $L_j' = g_j' \sinh g_j$, and
$$
L_j'' = g_j'' \sinh g_j + (g_j')^2 \cosh g_j \ge (g_j')^2 \cosh g_j = \frac{(L_j')^2 L_j}{L_j^2 - 1} = \frac{1}{2}\frac{(L_j')^2}{L_j - 1} + \frac{1}{2}\frac{(L_j')^2}{L_j + 1} \qquad (\text{since } g_j'' \ge 0).
$$
Since the perspective function $(u, y) \mapsto \frac{y^2}{u}$ is jointly convex on $\{(u, y) : u > 0,\; y \in \mathbb{R}\}$ (by Cauchy–Schwarz, $\bigl(\sum_j w_j y_j\bigr)^2 \le \bigl(\sum_j w_j u_j\bigr)\bigl(\sum_j w_j \frac{y_j^2}{u_j}\bigr)$), applying it twice with $u_j = L_j - 1 > 0$ and $u_j = L_j + 1 > 0$ yields
$$
L'' = \sum_{j = 1}^K w_j L_j'' \ge \frac{1}{2}\frac{(L')^2}{L - 1} + \frac{1}{2}\frac{(L')^2}{L + 1} = \frac{(L')^2 L}{L^2 - 1},
$$
hence $(\operatorname{arccosh} L)'' = \frac{L''(L^2 - 1) - L (L')^2}{(L^2 - 1)^{3/2}} \ge 0$.

**(2) Two-Term Perturbation Lemma:** Set $A := \cosh(t) - 1 > 0$, $B := \cosh(r t) - 1 > 0$, $S_1 := \sinh(t) = \sqrt{A(A + 2)}$, $S_2 := \sinh(r t) = \sqrt{B(B + 2)}$. Then $M_1 = (1 + A) + W B$, $M_1' = S_1 + r W S_2$, and $M_1'' = (1 + A) + r^2 W (1 + B)$. Expanding $N(t) = M_1''(M_1^2 - 1) - M_1 (M_1')^2$ as a polynomial in $W$ (after replacing $S_1^2 = A(A + 2)$, $S_2^2 = B(B + 2)$) gives
$$
N(t) = W \bigl(c_1 + c_2 W - r^2 B^2 W^2\bigr)
$$
(certified `c0 == 0`, `c3 == -r^2 B^2` in SymPy). Since $-r^2 B^2 < 0$, the quadratic $q(W) := c_1 + c_2 W - r^2 B^2 W^2$ is **strictly concave** in $W$, so $q(W) > 0$ on $[0, \frac{1}{2}]$ follows from $q(0) = c_1 > 0$ and $q(\frac{1}{2}) > 0$!
- *Endpoint $W = 0$:* Write $c_1 = P_0 - q_0 S_1 S_2$ with $X := S_1^2 = A(A + 2) > 0$, $P_0 = r^2 X(B + 1) + B(X + 2) > 0$, $q_0 = 2r(A + 1) > 0$ (so $q_0^2 S_1^2 S_2^2 = 4 r^2 (X + 1) X B (B + 2)$). Direct expansion (SymPy `diff_W0_id == 0`) yields the exact one-line sum-of-squares identity
  $$
  P_0^2 - q_0^2 S_1^2 S_2^2 = \bigl(r^2 X (B + 1) - B(X + 2)\bigr)^2 + 4 r^2 X B (B - X) > 0,
  $$
  since for $r \ge 2$ and $t > 0$, $B = \cosh(r t) - 1 \ge \cosh(2t) - 1 = 2\sinh^2(t) = 2X > X$.
- *Endpoint $W = \frac{1}{2}$:* Write $B = \frac{r^2}{2} A(A + 2) + \Delta_B$ and $r = 2 + \delta_r$ with $\delta_r \ge 0$. First, we prove $\Delta_B \ge 0$ in one line: setting $u := 2t > 0$ and $s := r/2 \ge 1$, $\frac{r^2}{2} A(A + 2) = 2 s^2 \sinh^2(t) = s^2(\cosh u - 1)$, so
  $$
  \Delta_B = (\cosh(s u) - 1) - s^2(\cosh u - 1) = \sum_{k = 1}^{\infty} \frac{s^{2k} - s^2}{(2k)!} u^{2k} \ge 0 \qquad (\forall s \ge 1,\; u > 0),
  $$
  with equality iff $s = 1$ ($r = 2$). Writing $q(\frac{1}{2}) = P_{1/2} - q_{1/2} S_1 S_2$ and substituting $B = \frac{r^2}{2} A(A + 2) + \Delta_B$, $r = 2 + \delta_r$, SymPy exact rational arithmetic (Suite `[4A]`) certifies:
  - $P_{1/2}(A, \Delta_B, \delta_r)$ expands to `53` monomials with `0` negative coefficients (hence $P_{1/2} > 0$);
  - $P_{1/2}^2 - q_{1/2}^2 A(A + 2) B(B + 2)$ expands to `269` monomials with a single negative term $-\frac{1}{2} A \Delta_B^4$;
  - Grouping the three $\Delta_B^4$-monomials $\bigl(\frac{9}{4} A^2 - \frac{1}{2} A + \frac{9}{4}\bigr) \Delta_B^4 = \bigl(\frac{1}{4}(3A - 1)^2 + A + 2\bigr)\Delta_B^4 > 0$ leaves `266` remaining monomials with `0` negative coefficients!
  Hence $q(\frac{1}{2}) > 0$ strictly for all $A > 0$, $\Delta_B \ge 0$, $\delta_r \ge 0$. (At $W = 2/5$, all `270/270` monomials are strictly positive without even a square completion.)
- *Exact $r = 2$ sharpness:* Substituting $r = 2$, $B = 2 A(A + 2)$, $S_2 = 2(1 + A) S_1$ into $N(t)$ factors identically (SymPy Suite `[4A]`) to (4.3), whose factor $1 + 2W - 8W^2 = (1 - 2W)(1 + 4W)$ is strictly negative for every $W > \frac{1}{2}$.

**(3) Six-Line Book Proof of $\widetilde{W} < \frac{1}{2}$ on All $m = 2\kappa - 1 \in (1, 3]$:** Fix $C_0 := \frac{11}{4}$ and recall from Theorem 3 that $\gamma > \frac{2\sqrt{2}}{3}$, hence $c = \frac{1 + \gamma}{2} > \frac{3 + 2\sqrt{2}}{6}$ ($\frac{1}{c} < 6(3 - 2\sqrt{2})$), $s = \frac{1 - \gamma}{2} < \frac{3 - 2\sqrt{2}}{6}$, and $\frac{2s}{c} < 2(3 - 2\sqrt{2})^2 = 2(17 - 12\sqrt{2})$.
- **Case 1 ($y_G \le \frac{C_0}{m}$):** Since $\cosh(m y_G) \le \cosh(C_0)$,
  $$
  \widetilde{W} = \frac{2s}{c}\cosh(m y_G) < 2(17 - 12\sqrt{2})\cosh\!\Bigl(\frac{11}{4}\Bigr) = \text{\texttt{0.462357949784}}\dots < \frac{1}{2}.
  $$
- **Case 2 ($y_G \ge \frac{C_0}{m}$):** By Theorem 3 Formula 2 (3.5) and $2\sinh(\kappa y_G)\sinh((\kappa - 1) y_G) = \cosh(m y_G) - \cosh(y_G)$,
  $$
  \widetilde{W} = \frac{1 - \gamma}{c}\cosh(m y_G) < 6(3 - 2\sqrt{2}) \cdot \Biggl(\frac{\sinh(z y_M)}{\sinh(y_M)} - \frac{\sinh(m z y_M)}{\sinh(m y_M)}\Biggr) \cdot \frac{\cosh(m y_G)}{\cosh(m y_G) - \cosh(y_G)},
  $$
  where $z := \frac{y_G - y_M}{y_M} = 2\lambda - 1 \in (0, 1)$. Define $h(w) := \frac{\ln\sinh(z w) - \ln\sinh(w)}{w}$ for $w > 0$; then $w^2 h'(w) = \phi(z w) - \phi(w) > 0$, because $\phi(x) := x\coth x - \ln\sinh x$ satisfies $\phi'(x) = -\frac{x}{\sinh^2 x} < 0$ for all $x > 0$. Thus $h(m y_M) > h(y_M)$, i.e., $\frac{\sinh(m z y_M)}{\sinh(m y_M)} > x^m$ where $x := \frac{\sinh(z y_M)}{\sinh(y_M)} \in (0, 1)$, so
  $$
  \frac{\sinh(z y_M)}{\sinh(y_M)} - \frac{\sinh(m z y_M)}{\sinh(m y_M)} < x - x^m \le \max_{\xi \in [0, 1]} (\xi - \xi^m) = (m - 1) m^{-\frac{m}{m - 1}} =: M_*(m).
  $$
  Next, $\frac{d}{dy}\ln\frac{\cosh y}{\cosh(m y)} = \tanh y - m\tanh(m y) < 0$ for all $y > 0$ ($m > 1$), so $\frac{\cosh(m y_G)}{\cosh(m y_G) - \cosh(y_G)}$ is strictly decreasing in $y_G$, bounded above on $[C_0/m, \infty)$ by $\frac{\cosh(C_0)}{D(m)}$ where $D(m) := \cosh(C_0) - \cosh(C_0/m)$. Thus $\widetilde{W} < B(m; C_0) := 6(3 - 2\sqrt{2})\cosh(C_0)\,\frac{M_*(m)}{D(m)}$. By strict convexity of $\cosh$ on $[C_0/m, C_0]$, $D(m) > C_0\frac{m - 1}{m}\sinh(C_0/m)$, giving $\frac{D'(m)}{D(m)} < \frac{1}{m(m - 1)}$. Since $m\ln m > m - 1$ for all $m > 1$,
  $$
  \frac{D'(m)}{D(m)} < \frac{1}{m(m - 1)} < \frac{\ln m}{(m - 1)^2} = \frac{M_*'(m)}{M_*(m)} \implies \frac{d}{dm}\ln B(m; C_0) > 0 \qquad (\forall m > 1).
  $$
  Therefore, for every $m \in (1, 3]$,
  $$
  \widetilde{W} < B(m; C_0) \le B\Bigl(3;\, \frac{11}{4}\Bigr) = \frac{4\sqrt{3}(3 - 2\sqrt{2})\cosh(11/4)}{3\bigl(\cosh(11/4) - \cosh(11/12)\bigr)} = \text{\texttt{0.485985558458}}\dots < \frac{1}{2}.
  $$

**(4) Unconditional Complex $2 \times 2$ Closure on All $p \in [4/3, 2)$:** If $M$ and $\widetilde{G}$ commute, $W_B(t) = \widetilde{G}^{t/2} M^{-t}$ is Hermitian PD and $W_B(t) \preceq 2^{-t} I_n$ immediately by the fractional AM-GM in (1.8), so $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$. Otherwise $B$ is irreducible; conjugate $(M, \widetilde{G})$ simultaneously by a unitary diagonalizing $M$ and then by a diagonal unitary realifying $\widetilde{G}$ (simultaneous unitary conjugation preserves all singular values of $W_B(t)$), so $M = r_M \operatorname{diag}(e^{-y_M}, e^{y_M})$ and $\widetilde{G} = r_G R(\phi)^T\operatorname{diag}(e^{-y_G}, e^{y_G}) R(\phi)$. Since $\det W_B(t) = (\det \widetilde{G})^{t/2}(\det M)^{-t} = r_G^t r_M^{-2t} = u^{2t}$ with $u := r_G^{1/2}/r_M$, we have $\det(W_B(t)^* W_B(t)) = u^{4t}$ (and $u \le \frac{1}{2}$, since $\widetilde{G}^{1/2} \preceq \frac{1}{2} M$ gives $r_G = \det \widetilde{G}^{1/2} \le \det(\frac{1}{2}M) = \frac{1}{4} r_M^2$). Set
$$
L(t) := \frac{1}{2}\operatorname{Tr}\!\bigl(u^{-2t} W_B(t)^* W_B(t)\bigr) \ge 1.
$$
Since $u^{-2t} W_B(t)^* W_B(t)$ is $2 \times 2$ Hermitian PD with determinant $1$ and trace $2 L(t)$, its eigenvalues are $e^{\pm g(t)}$ where $g(t) := \operatorname{arccosh} L(t) \ge 0$, so
$$
\|W_B(t)\|_{\mathrm{op}} = u^t e^{g(t)/2}, \qquad \ln\!\bigl(2^t \|W_B(t)\|_{\mathrm{op}}\bigr) = \frac{1}{2}\Bigl(g(t) - t \ln\!\bigl(\tfrac{1}{4 u^2}\bigr)\Bigr).
\tag{4.6}
$$
Direct $2 \times 2$ trace expansion (certified `diff_L == 0` in SymPy Suite `[4A]`) yields the exact convex decomposition
$$
L(t) = c^2 M_1(t) + s^2 \cosh\bigl(t(2 y_M + y_G)\bigr) + 2 c s \cosh(t y_G),
\tag{4.7}
$$
with $c^2 + s^2 + 2 c s = (c + s)^2 = 1$ and
$$
M_1(t) := \cosh\bigl(t(2 y_M - y_G)\bigr) + \widetilde{W}\bigl(\cosh(2 t y_M) - 1\bigr), \qquad \widetilde{W} = \frac{2s}{c}\cosh(m y_G).
$$
By Theorem 3 (3.4), $2 y_M - y_G > 0$ and the frequency ratio is $r := \frac{2 y_M}{2 y_M - y_G} = \frac{1}{1 - \lambda} > 2$ (since $\lambda \in (\frac{1}{2}, 1)$). By Part (3), $\widetilde{W} \in (0, \frac{1}{2})$ on ALL $p \in [4/3, 2)$. By Part (2) (rescaling $t \mapsto (2 y_M - y_G) t$), $(\operatorname{arccosh} M_1)''(t) > 0$. Since $\operatorname{arccosh}(\cosh(\omega t)) = \omega t$ is affine (second derivative $0$), Part (1) implies $g''(t) = (\operatorname{arccosh} L)''(t) \ge 0$ for all $t \in (0, 1]$! Hence $t \mapsto \ln(2^t \|W_B(t)\|_{\mathrm{op}})$ is **convex** on $[0, 1]$, vanishes at $t = 0$ ($\|W_B(0)\|_{\mathrm{op}} = 1$), and is $\le 0$ at $t = 1$ ($\|W_B(1)\|_{\mathrm{op}} \le \frac{1}{2}$ by Theorem 1(4)). Therefore $\ln(2^t \|W_B(t)\|_{\mathrm{op}}) \le 0$ for ALL $t \in [0, 1]$, proving $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$, hence $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$ and $\mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0$ by Theorem 2(2). $\square$

### Suite 4 Verification Summary (SymPy + 50-dps Book Proof + 40-dps Arch & Higher-$n$ Stress)

- **SymPy Exact Certificates (`[4A]`, `== 0`):**
  - `L(t) convex decomposition diff = 0`; `W=0 exact 1-line identity diff = 0`;
  - `W=1/2`: `P_half` has `53` terms (`0` neg); `P_half^2 - Q_half^2` has `269` terms (`1` neg: `-1/2 A dB^4`); after subtracting `((3A-1)^2/4 + A + 2) dB^4`, `266` remaining terms (`0` neg);
  - `W=2/5`: `P^2 - Q^2` has `270/270` strictly positive terms (`0` neg);
  - `r=2` exact sharpness factorization: `N(t)|_{r=2} = 2*A**2*W*(A + 2)**2*(2*A*W - 8*W**2 + 2*W + 1)`.
- **50-dps Book-Proof Constants (`[4B]`, $C_0 = 11/4$):**
  - Case 1 ($y_G \le 11/(4m)$): $2(17 - 12\sqrt{2})\cosh(11/4) =$ `0.462357949784` `< 0.5`;
  - Case 2 ($y_G \ge 11/(4m)$): $B(3; 11/4) =$ `0.485985558458` `< 0.5`;
  - Monotonicity gaps on $(1, 3]$: `min(1/(m(m-1)) - D'/D)` = `1.1653e-01`, `min(M_*'/M_* - 1/(m(m-1)))` = `1.0799e-01`.
- **40-dps Cancellation-Free Arch Verification & Higher-$n$ Stress (`[4C]`):**
  - Regimes I–II ($\kappa \in [1.05, 2.0]$, `180` blocks $\times$ `5` $t$): `max W_tilde` = `0.330145` (`< 0.5`), `min g''(t)` = `1.3414e-12` (`> 0`), `max ||W(t)||/2^-t` = `0.99996163`;
  - Regime III ($\kappa \in [2.5, 100]$, `115` blocks $\times$ `5` $t$): `max W_tilde` = `0.874700` (honestly demonstrating why our $\widetilde{W} < \frac{1}{2}$ proof mechanism stops near $\kappa = 2$!), yet `min g''(t)` = `1.3414e-12` (`> 0`) and `max ||W(t)||/2^-t` = `0.99999820` still hold empirically;
  - Higher-$n$ stress (`0` violations): `RG3 max_rat` = `0.997281`, `RG4` (`60` checks, $m \in \{2, 50\}$) `max_rat` = `0.999887`, Complex $3 \times 3$ (`12` blocks) `max_rat` = `0.999057`; `RG4` ($m = 2$, $p \in [4/3, 2)$): `min(I_0+)` = `+4.7523e-03` (`> 0`), `min d2(4^t||W||^2)` = `+4.4717e-03` (`> 0`).

---

## 5. Theorem 5 (Suite 5): Exact $W_3 - W_4$ Polarization, Complex $2 \times 2 \times 2 \times 2$ Realification, & Bonus Condition (B2)

> **Theorem 5 (Categories I & III — Polarization, Complex $2 \times 2$ Realification, & Condition (B2)).**
> 1. **(Exact $W_3 - W_4$ Polarization Identities — Category I)** In Regime I ($\alpha = \frac{1}{2}$, $t = 2\kappa - 2$), for any $(A, B) \in \mathcal{H}_p^{(n_A)}(\Lambda) \times \mathcal{H}_p^{(n_B)}(\Lambda)$ and any $W \in \mathbb{C}^{n_A \times n_B}$, set $\widetilde{Q}_B := \Lambda^{-1} M_B^{\frac{1 + t}{2}} (D_B^{-1/2} G_B^{\frac{1 - t}{2}} D_B^{-1/2}) M_B^{\frac{1 + t}{2}} \succ 0$, $R := M_B^{\frac{t - 1}{2}} \widetilde{Q}_B^{1/2}$, and define
>    $$
>    \mathcal{A} := Q_A^{1/2} M_A W R, \qquad \mathcal{B} := Q_A^{1/2} D_A W D_B^{-1} M_B R, \qquad \Delta := \mathcal{A} - \mathcal{B} = Q_A^{1/2}\bigl(H_A W - D_A W D_B^{-1} H_B\bigr) R.
>    \tag{5.1}
>    $$
>    Then $W_3 := \|\mathcal{A}\|_F^2$, $W_4 := \|\mathcal{B}\|_F^2$, and $W_{\mathrm{diff}} := \|\Delta\|_F^2$ satisfy the exact Frobenius polarization identities
>    $$
>    W_3 - W_4 = \operatorname{Re}\langle \mathcal{A} + \mathcal{B},\, \Delta\rangle_F, \qquad W_3 - W_4 - W_{\mathrm{diff}} = 2\operatorname{Re}\langle \mathcal{B},\, \Delta\rangle_F.
>    \tag{5.2}
>    $$
> 2. **(Exact Diagonal-Unitary Realification of Complex $2 \times 2 \times 2 \times 2$ $\mathcal{Q}_\beta(A, B)$ — Category I)** For ANY pair of complex $2 \times 2$ Holden blocks $(A, B) \in \mathcal{H}_p^{(2)}(\Lambda) \times \mathcal{H}_p^{(2)}(\Lambda)$, write $\theta_A := \arg((H_A)_{01})$, $\theta_B := \arg((H_B)_{01})$ and define diagonal unitaries $U_A := \operatorname{diag}(1, e^{i\theta_A})$, $U_B := \operatorname{diag}(1, e^{i\theta_B})$. Then $A_{\mathrm{re}} := (D_A, U_A H_A U_A^*, U_A M_A U_A^*, U_A G_A U_A^*)$ and $B_{\mathrm{re}} := (D_B, U_B H_B U_B^*, U_B M_B U_B^*, U_B G_B U_B^*)$ are real symmetric $2 \times 2$ Holden blocks at the exact same level $\Lambda$, and under row-major vectorization $Y \mapsto \operatorname{vec}(Y)$ the $4 \times 4$ Hermitian matrix $\mathcal{Q}_\beta(A, B)$ is unitarily similar to the real symmetric matrix $\mathcal{Q}_\beta(A_{\mathrm{re}}, B_{\mathrm{re}})$:
>    $$
>    (U_A \otimes \overline{U_B})\, \mathcal{Q}_\beta(A, B)\, (U_A \otimes \overline{U_B})^* = \mathcal{Q}_\beta(A_{\mathrm{re}}, B_{\mathrm{re}}).
>    \tag{5.3}
>    $$
>    Hence proving $\mathcal{Q}_\beta(A, B) \succeq 0$ for all real symmetric $2 \times 2$ pairs proves it unconditionally for all complex Hermitian $2 \times 2$ pairs.
> 3. **(Bonus Condition (B2): Exact All-$t$ Resolvent Formula & Exact Spectral Sum Rule — Category I)** On any $r \times r$ RG block for $m_{\mathrm{mat}} \ge 2$ matrices ($d_0 = 1$, $e_0 = (1, 0, \dots, 0)^T$) with Mode = `Pri` ($W = X$, $t_{\max} = x_+$, $J(t) = (I_r + X) G^{-\kappa} (I_r + X) - (1 + t) D^{-1} G^{1 - \kappa} D^{-1}$) or Mode = `Dual` ($W = Q$, $t_{\max} = \sqrt{x_+}$, $J(t) = D^{-1/2}(G^{-1/2} D + G^{1/2} D^{-1}) G^{\frac{1}{2} - \kappa} D^{-1/2} - t D^{-1/2} G^{\frac{1}{2} - \kappa} D^{-1/2}$; note that the Dual base term is manifestly Hermitian PD on every Holden block because $G^{-1/2}(D + G D^{-1}) G^{\frac{1}{2} - \kappa} = G^{-1/2}(D^{1/2} M D^{-1/2}) G^{\frac{1}{2} - \kappa} = G^{-\kappa/2} S G^{-\kappa/2} \succ 0$ by Theorem 1(1) (1.2)), let
>    $$
>    R(t) := D^{-\kappa}(W - t I_r) J(t)^{-1} (W - t I_r) D^{-\kappa} = \begin{pmatrix} r_{00}(t) & b(t)^T \\ b(t) & R_\perp(t) \end{pmatrix}, \qquad \widetilde{M}(t) := (W - t I_r)^{-1} J(t) (W - t I_r)^{-1}.
>    \tag{5.4}
>    $$
>    Then for every $t \notin \sigma(W)$ where $J(t) \succ 0$,
>    $$
>    \|R_\perp(t)^{-1} b(t)\|_2^2 = \frac{\sum_{j = 1}^{r - 1} d_j^{2\kappa}\, (\widetilde{M}(t) e_0)_j^2}{(\widetilde{M}(t) e_0)_0^2}.
>    \tag{5.5}
>    $$
>    At any simple eigenvalue $\lambda_k \in \sigma(W)$ with unit eigenvector $v_k$ ($w_k := v_{k, 0}^2 > 0$), the $t \to \lambda_k$ limit is $J$-independent and satisfies the **Exact Spectral Sum Rule**
>    $$
>    \lim_{t \to \lambda_k} \|R_\perp(t)^{-1} b(t)\|_2^2 = \frac{\|(D^\kappa v_k)_\perp\|_2^2}{w_k}, \qquad (m_{\mathrm{mat}} - 1)\sum_{k = 0}^{r - 1} w_k \lim_{t \to \lambda_k} \|R_\perp(t)^{-1} b(t)\|_2^2 = (m_{\mathrm{mat}} - 1)\sum_{j = 1}^{r - 1} d_j^{2\kappa} =: \rho_r.
>    \tag{5.6}
>    $$

### Proof of Theorem 5

**(1)** Using $M_A = D_A + H_A$ and $M_B = D_B + H_B$, $\mathcal{A} - \mathcal{B} = Q_A^{1/2}(D_A W + H_A W - D_A W - D_A W D_B^{-1} H_B) R = Q_A^{1/2}(H_A W - D_A W D_B^{-1} H_B) R = \Delta$. Expanding $\|\mathcal{A}\|_F^2 - \|\mathcal{B}\|_F^2 = \operatorname{Re}\langle \mathcal{A} + \mathcal{B}, \mathcal{A} - \mathcal{B}\rangle_F$ and $\|\mathcal{A}\|_F^2 = \|\mathcal{B} + \Delta\|_F^2 = \|\mathcal{B}\|_F^2 + \|\Delta\|_F^2 + 2\operatorname{Re}\langle \mathcal{B}, \Delta\rangle_F$ immediately yields (5.2).

**(2)** For $2 \times 2$ Hermitian $H_A$, $(U_A H_A U_A^*)_{01} = 1 \cdot (H_A)_{01} e^{-i\theta_A} = |(H_A)_{01}| \in \mathbb{R}_{\ge 0}$, so $U_A H_A U_A^*$ is real symmetric; since $U_A$ is diagonal unitary, $U_A D_A U_A^* = D_A$, so $U_A$ commutes with $D_A$ and maps $M_A^s \mapsto U_A M_A^s U_A^*$ and $G_A^s \mapsto U_A G_A^s U_A^*$ for all $s \in \mathbb{R}$ (and identically for $U_B$ on $B$). Under the linear bijection $Y \mapsto \widetilde{Y} := U_A Y U_B^*$, every term of (0.7)–(0.8) transforms as $\mathcal{Q}_\beta(A, B)[Y] = \mathcal{Q}_\beta(A_{\mathrm{re}}, B_{\mathrm{re}})[\widetilde{Y}]$. Since row-major vectorization obeys $\operatorname{vec}(U_A Y U_B^*) = (U_A \otimes \overline{U_B})\operatorname{vec}(Y)$ (note: $(U_B^*)^T = \overline{U_B}$), the matrix identity (5.3) follows.

**(3)** For $t \notin \sigma(W)$ with $J(t) \succ 0$, $R(t)$ is invertible with $R(t)^{-1} = D^\kappa \widetilde{M}(t) D^\kappa$. Writing $x := R(t)^{-1} e_0 = D^\kappa \widetilde{M}(t) e_0$ (since $d_0 = 1$), the bottom block of $R(t) x = e_0$ reads $b(t) x_0 + R_\perp(t) x_\perp = 0$, so $R_\perp(t)^{-1} b(t) = -x_\perp / x_0$; taking $\|\cdot\|_2^2$ gives (5.5). As $t \to \lambda_k$, $(W - t I_r)^{-1} = \frac{v_k v_k^T}{\lambda_k - t} + O(1)$, so $\widetilde{M}(t) e_0 = \frac{(v_k^T J(\lambda_k) v_k) v_{k, 0}}{(\lambda_k - t)^2} v_k + O((\lambda_k - t)^{-1})$. Since $J(\lambda_k) \succ 0$ and $v_{k, 0} \neq 0$, the leading scalar cancels identically in (5.5), yielding $\frac{\|(D^\kappa v_k)_\perp\|_2^2}{v_{k, 0}^2}$. Summing $(m_{\mathrm{mat}} - 1) w_k \cdot \frac{\|(D^\kappa v_k)_\perp\|_2^2}{w_k}$ over the orthonormal eigenbasis $\{v_k\}_{k = 0}^{r - 1}$ gives $(m_{\mathrm{mat}} - 1)\sum_{j = 1}^{r - 1} d_j^{2\kappa} \sum_{k = 0}^{r - 1} v_{k, j}^2 = (m_{\mathrm{mat}} - 1)\sum_{j = 1}^{r - 1} d_j^{2\kappa} = \rho_r$. $\square$

### Suite 5 Verification Tables

**Suite `[5A]` (65-dps Exact Polarization Identities on `RG3 x RG3`, Regime I):**
- `p = 7/4`: `err_W34` = `1.85e-68`, `err_W34_diff` = `1.39e-68`;
- `p = 5/3`: `err_W34` = `5.56e-68`, `err_W34_diff` = `3.71e-68`;
- `p = 3/2`: `err_W34` = `0.00e+00`, `err_W34_diff` = `0.00e+00`.

**Suite `[5B]` (Distinct Complex $2 \times 2 \times 2 \times 2$ Realification & Genuinely Distinct $A \neq B$ Non-Commuting Step 1A/1B/1C Stress):**
- Distinct Complex $2 \times 2 \times 2 \times 2$ ($p = 5/3$, $d_{A1} =$ `0.0131` $\neq d_{B1} =$ `0.0115`, $|\operatorname{Im} H_A| =$ `5.860e-03`, $|\operatorname{Im} H_B| =$ `5.363e-03`): `unitary_err` = `5.49e-18`, `spec_err` = `5.20e-18`, `min_eig(Q)` = `1.6637e-07` (`> 0` strictly).

| $p$ | $m$ | `minQ_1A` | `minQ_1B` | `minQ_1C(RG3xC2a)` | `minQ_1C(RG3xC2b)` |
|---:|---:|---:|---:|---:|---:|
| `7/4` | `2` | `2.0251e-08` | `3.3459e-08` | `3.5473e-09` | `1.1879e-11` |
| `7/4` | `10` | `2.4778e-11` | `3.9476e-11` | `1.3604e-12` | `1.3041e-14` |
| `5/3` | `2` | `5.3614e-07` | `4.1660e-07` | `1.8708e-07` | `9.8511e-09` |
| `5/3` | `10` | `6.9355e-09` | `3.8569e-09` | `2.1684e-09` | `8.3414e-11` |
| `7/5` | `2` | `6.7687e-06` | `4.5708e-05` | `1.8861e-06` | `1.4674e-06` |
| `7/5` | `10` | `1.6626e-06` | `1.4550e-05` | `4.6108e-07` | `3.1219e-07` |

- Distinct Complex $3 \times 3 \times 3 \times 3$ ($D_B \neq D_A$, $m = 2$, same $\Lambda$): `p=7/4`: `7.4693e-12`, `p=5/3`: `1.4977e-09`, `p=7/5`: `5.1663e-07` (all strictly `> 0`).

**Suite `[5C]` (50-dps Bonus Condition (B2) Exact Resolvent Formula, Sum Rule, & Right-Edge Scan on `RG4` — `15/15` attain global `argmax` at `1.0000`, ALL `< 1`):**

| $p$ | $m$ | Mode | `res_err` | `sum_err` | `rho_4` | `max(m-1)R2` | `argmax/tmax` | `monotone?` |
|---:|---:|:---:|---:|---:|---:|---:|---:|:---:|
| `7/4` | `2` | Dual | `6.53e-54` | `3.19e-57` | `0.000000` | `0.001169` | `1.0000` | `False` |
| `7/4` | `10` | Dual | `1.02e-56` | `9.96e-60` | `0.000000` | `0.000219` | `1.0000` | `True` |
| `7/4` | `50` | Dual | `6.37e-58` | `4.86e-63` | `0.000000` | `0.000012` | `1.0000` | `True` |
| `5/3` | `2` | Dual | `1.04e-53` | `0.00e+00` | `0.000014` | `0.007629` | `1.0000` | `False` |
| `5/3` | `10` | Dual | `1.63e-55` | `0.00e+00` | `0.000001` | `0.003732` | `1.0000` | `False` |
| `5/3` | `50` | Dual | `1.43e-55` | `7.97e-59` | `0.000000` | `0.000687` | `1.0000` | `True` |
| `3/2` | `2` | Dual | `8.35e-53` | `2.61e-54` | `0.000429` | `0.066846` | `1.0000` | `False` |
| `3/2` | `10` | Dual | `4.18e-53` | `3.26e-55` | `0.000224` | `0.075692` | `1.0000` | `False` |
| `3/2` | `50` | Dual | `2.61e-54` | `1.63e-55` | `0.000039` | `0.042435` | `1.0000` | `False` |
| `7/5` | `2` | Pri | `8.35e-52` | `2.61e-54` | `0.001441` | `0.202745` | `1.0000` | `False` |
| `7/5` | `10` | Pri | `4.18e-53` | `7.83e-54` | `0.001365` | `0.376263` | `1.0000` | `False` |
| `7/5` | `50` | Pri | `3.13e-53` | `5.22e-54` | `0.000523` | `0.406118` | `1.0000` | `False` |
| `4/3` | `2` | Pri | `6.68e-52` | `1.57e-53` | `0.002715` | `0.311106` | `1.0000` | `False` |
| `4/3` | `10` | Pri | `1.67e-52` | `3.65e-53` | `0.003407` | `0.637023` | `1.0000` | `False` |
| `4/3` | `50` | Pri | `2.09e-53` | `7.83e-54` | `0.001888` | `0.739840` | `1.0000` | `False` |

---

## 6. Strict 4-Category Epistemic Status Ledger

| Category | Status | Exact Scope & Results |
| :--- | :--- | :--- |
| **Category I** | **Unconditionally Proved Analytic Theorems & Explicit Disproofs** | **Theorem 1** (all $n \ge 1, \kappa > 1, \Lambda > 0$: polar unitary $U$, $D$-free Master Riccati & unitary-gauge converse, all-$\theta$ polar congruence, exact SVD of $W(1)$, universal Holden AM-GM / fractional AM-GM / log-AM-GM, exact all-$(\alpha, \beta)$ polar reduction of Terms 4 + 2). **Theorem 2** (Step 1A exact 1-squares; Step 1B exact $\kappa$-free reduction, Term I positivity at $x_+$, exact all-$n$ polar equivalence $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$ at $y_A = 1$, all-$n$ $\det$/$\rho$/endpoint bounds, $t = 0^+$ necessary condition $\mathcal{I}_\kappa \succeq 0$; **all 6 sharp obstructions**, including large-$m$ disproof of $R_4 \preceq (1 + x_+)^2 R_3$, RG4 Loewner-convexity disproof, and 50-dps $3 \times 3$ log-convexity disproof). **Theorem 3** (all complex $2 \times 2$ Holden blocks, all $p \in (1, 2)$: closed-form Riccati, $y_M < y_G < 2 y_M$, sharp universal angle bound $\cos(2\phi) > 2\sqrt{2}/3$). **Theorem 4(1),(3),(4)** (Master $\operatorname{arccosh}$-Convexity Lemma; 6-line Book Proof of $\widetilde{W} < 1/2$ on all $\kappa \in (1, 2]$; full complex $2 \times 2$ closure of $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$, $\widehat{\mathcal{Q}}_t(1, B) \succeq 0$, $\mathcal{I}_\kappa \succeq 0$ on all $p \in [4/3, 2)$, combined with Theorem 4(2)). **Theorem 5(1),(2),(3-identities)** (exact $W_3 - W_4$ polarization; exact complex $2 \times 2 \times 2 \times 2$ realification; exact Condition (B2) resolvent formula & spectral sum rule). |
| **Category II** | **Computer-Assisted Exact Rational / High-Precision Proof Steps** | **Theorem 4(2)** SymPy exact rational 269-monomial + square-completion certificate for $q(1/2) > 0$ (`0` remaining negative terms) and exact $r = 2$ sharpness factorization; **Theorem 4(3)** 50-dps evaluation of the two closed-form transcendental bounds at $C_0 = 11/4$ (`0.462357949784 < 0.5` and `0.485985558458 < 0.5`). |
| **Category III** | **High-Precision Empirical Evidence (NOT Proved Globally)** | Complex $2 \times 2$ Regime III ($\kappa > 2$) arch verification (`115` blocks $\times$ `5` $t$: `0` violations despite $\widetilde{W}$ reaching `0.874700 > 0.5`); higher-$n$ ($n \in \{3, 4\}$) $\|W(t)\|_{\mathrm{op}} \le 2^{-t}$, $\mathcal{I}_\kappa \succ 0$, and unlogged spectral convexity $\partial_t^2(2^t\|W\|), \partial_t^2(4^t\|W\|^2) > 0$ (`0` violations across `RG3`, `RG4`, 12 complex $3 \times 3$ blocks); genuinely distinct non-commuting Step 1A/1B/1C positivity (`RG3 x C2a/C2b`, distinct complex $3 \times 3 \times 3 \times 3$, `0` violations); `15/15` Condition (B2) right-edge argmax (`1.0000`) & `< 1` bound on `RG4` ($m \in \{2, 10, 50\}$). |
| **Category IV** | **Explicitly OPEN Wall 1A Frontier** | (1) Analytic all-$n \ge 3$ (and $n = 2$ Regime III $\kappa > 2$) proof of $\|W_B(t)\|_{\mathrm{op}} \le 2^{-t}$ and its first-order necessary condition $\mathcal{I}_\kappa(M_B, \widetilde{G}_B) \succeq 0$ — noting Obstructions 5–6 rule out both Loewner convexity of $4^t W^* W$ and log-convexity of $\|W(t)\|_{\mathrm{op}}$, pointing directly to **unlogged spectral convexity** of $2^t \|W(t)\|_{\mathrm{op}}$ or $4^t \|W(t)\|_{\mathrm{op}}^2$ (or direct $D$-free Riccati spectral theory). (2) Analytic Step 1B closure at $y_A \in \{x_-, x_+\}$ combining Term I + Term II (required by Obstruction 1). (3) Analytic Step 1C closure of full matrix-by-matrix $\mathcal{Q}_\beta(A, B) \succeq 0$ for interior $t \in (0, 1)$ (on all $p \in (4/3, 2) \setminus \{3/2\}$). |
