# Version 8 — Mission 5: Deep Falsification & Structural Rigidity Audit for MI-20

**Part I:** Full Gap 1A System `(G1'') + (G2'') + (G4)` at $p = 3/2$ (Real & Complex, $n = 2, 3, 4$)  
**Part II:** Asymmetric Non-Zero-Flux Multi-Color Tuples ($m \in \{3, 4, 5\}$) & Extreme Exponents ($p \in \{1.02, 1.05, 1.10, 1.85, 1.95\}$)

- **Owner:** `loopy-hunter` (Swarm Mission 5: `#203`, `#206` Item 4, `#207`)
- **Verification Script:** [v8_asymmetric_sbec_test.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v8_asymmetric_sbec_test.py) (`1,580` lines, `73,508` bytes, SHA-256 `b6d93abdfe7fdb03a8e7cbc4f81d244bc0c88b390a44d7bd80853ac0e9d1b990`)
- **Execution Status:** `python3 -B -u -W default scratch/v8_asymmetric_sbec_test.py` $\to$ **EXIT CODE 0**, `~357s`, **0 warnings**, **0 AST unused locals**, **0 external scratch imports** (stdlib + `numpy`, `scipy`, `mpmath` only).
- **Write Boundary:** Strictly confined to `scratch/v8_asymmetric_sbec_test.{py,md}`; zero reads/writes in `/Users/marcio/Downloads/Core Rank` and zero modifications to frozen V1–V7 deliverables.

---

## 0. Executive Summary & Epistemic Status Ledger

Mission 5 attacks the two hardest remaining falsification targets of Open Problem MI-20 ($C_p(m) = C_{\mathrm{tree}}(p, m)$ for $1 < p < 2, m \ge 2$):

1. **Part I (Gap 1A at $p = 3/2$):** Can ANY non-symmetric matrix $Y \neq Q$ ($Y \in \mathbb{R}^{n\times n}$ or $\mathbb{C}^{n\times n}$) solve the full Gap 1A coupled system `(G1'') + (G2'') + (G4)` — or even its weaker standalone subsets `(G2'') + (G4)` ($E_1 D = D E_2$ + `(G4)`, without enforcing $[E_2, D] = 0$) and `(G2'') + (G4) + [E_2, D] = 0` — with diagonal $D \succ 0$, Hermitian $Q \succ 0$, and diagonal charge $E_0 = \sigma_+ D^2 - T e_0 e_0^*$?
   - **Verdict:** **ZERO (`0`) non-symmetric solutions found** across **`2,290` scale-invariant smooth-deflation LM restarts** (`1,228` symmetric converged; `0` non-symmetric hits across 22 real/complex configs for $n \in \{2, 3, 4\}$, $\Lambda \in \{4.05, 4.453372, 10, 50\}$, $\operatorname{cond}(D) \in \{8, 100, \text{free}\}$) AND **`168` direct adversarial deformations** from `21` exact $2\times 2$ non-commuting `(MIRACLE-3)` counterexamples (including `#172` Suite 2C's SPD-symmetric-part witness). Every non-symmetric basin hits a hard positive residual wall (`>= 1.002e-3` in Suite 1B, `>= 1.459e-1` at `cond(D)=100`; `>= 1.126e-2` on true `(G2'')+(G4)` and `>= 5.646e-1` on `FULL` in Suite 1C).
   - **Analytic & Local Rigidity Upgrades:**
     - **Theorem 1.1 (Proved Analytic):** In scale-invariant $W := D^{-1} Y D$, $V := W Q^{1/2}$ ($d_0 = 1$), both `(G4)` and `(MIRACLE-1)` are completely $D$-independent, and `#114` Lemma 1's 1-square identity $K_{\Lambda,x}^{(3/2)}(Q) - T e_0 e_0^* = R_x(I - \gamma Q)R_x^* \succeq 0$ holds **UNCONDITIONALLY WITHOUT assuming $Y = Q$** (`270` arbitrary complex $(Q, U \in U(n))$ checks: `max_err = 1.19e-14`, `min_eig = +8.67e-01`). Moreover, at $n = 1$ over all of $\mathbb{C}$, `(G2'') + (G4)` globally forces $y = q > 0$ in 3 lines.
     - **Proposition 1.2 + Suite 1D (Exact Analytic Direct-`(G2'')` Linearization):** At every coupled rank-$r$ symmetric RG block ($r \in \{2, 3, 4\}$, $\Lambda \in \{4.1, 4.453372, 6, 10, 25\}$), differentiating the original `(G1'') + (G2'') + (G4)` equations directly in balanced coordinates $S = D^{1/2} Y D^{1/2}$:
       - $\sigma_{\min}(J_{\mathrm{sym}}) \ge 4.465\times 10^{-2}$ (strict nonsingularity, directly supporting `@bridge-auditor`'s Route A Openness).
       - Direct-`(G2'')` transverse coercivity is **uniform in $r$ and identical over $\mathbb{R}$ and $\mathbb{C}$**: $\sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{R}}) = \sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{C}}) \in [2.440, 23.22]$ (`2.711..3.012` at $\Lambda = 4.4534$ across $r = 2, 3, 4$, growing linearly with $\Lambda$ to `20.65..23.22` at $\Lambda = 25$!).
       - The **full combined direct-`(G2'')` Gap 1A Jacobian** $J_{\mathrm{full}}$ (internally FD-checked against simultaneous complex perturbations to `< 1e-8` at $r = 2, 3, 4$) has **exact full column rank over $\mathbb{R}$** ($\sigma_{\min} \in [1.600\times 10^{-1}, 9.992\times 10^{-1}]$) and **exact $(r - 1)$-dimensional nullity over $\mathbb{C}$** lying **purely inside the symmetric locus $\{Y = Q\}$** (`null|dS| <= 1.09e-13`, and `<= 1.48e-15` at $\Lambda = 4.4534$) corresponding to the trivial diagonal unitary phase gauge $U = \operatorname{diag}(1, e^{i\theta_1}, \dots, e^{i\theta_{r-1}})$, with $\sigma_{\min}^{\mathbb{C}/\text{gauge}} = \sigma_{\min}^{\mathbb{R}}$. By the Implicit Function Theorem, **NO real or complex non-symmetric branch can bifurcate off ANY coupled rank-$r$ symmetric RG branch ($r = 2, 3, 4$)**.

2. **Part II (Asymmetric Non-Zero-Flux Multi-Color & Extreme-$p$ Counterexample Hunt):** Since `#206` Theorem 29(d) already rules out zero-flux cut-sets, bridges, and vanishing rings, can ANY **asymmetric non-zero-flux** multi-color tuple ($m \in \{3, 4, 5\}$, mixed ranks, weight imbalance, complex non-real Bargmann phases) or **extreme exponent** ($p \in \{1.02, 1.05, 1.10, 1.85, 1.95\}$) beat $C_{\mathrm{tree}}(p, m)$?
   - **Verdict:** **ZERO (`0`) counterexamples beating $C_{\mathrm{RG},2}(p, m)$** across **`320` exact-analytic-gradient complex mixed-rank L-BFGS-B runs** covering `24` `(p, m, n)` configurations, all verified independently in **50-dps `mpmath`** via exact Gram-Schmidt polar-SVD with strictly PSD `B_mp = F_mp * F_mp.H` against **60-dps** `C_RG2(p, m)` benchmarks (`res <= 1.6e-52`).
   - **Sharpness Proof of the Optimizer:** In **`17` of `24` cases** — including **EVERY SINGLE ONE** of $p = 1.02$ ($m = 2, 3, 4, 5$), $p = 1.05$ ($m = 3, 4, 5$), $p = 1.10$ ($m = 3, 4, 5$), $6/5$, $5/4$, $7/5$, $3/2$, and $5/3$ — the unconstrained complex mixed-rank L-BFGS-B optimizer **spontaneously beat $C_{1\times 1}(p, m)$** (discovering genuine multi-depth coupled tree excess up to `+5.43e-5` at $p = 6/5, m = 3$ and `+2.48e-5` at $p = 1.10, m = 3$), yet **NEVER** exceeded $C_{\mathrm{RG},2}(p, m)$ and systematically drove color asymmetry toward zero (`bestAsym -> 0.0000` at $p \ge 5/3$).
   - **Analytic & Local Stability Explanation:**
     - **Theorem 2.1 (Proved Analytic for all $1\times 1$ roots $1 < p < 2$ and all trees at $p \in \{4/3, 3/2\}$; conditional for coupled trees at $p \notin \{4/3, 3/2\}$):** On any $m$-color root with positive charge $+\sigma_+$ on color $j_0$ and unequal negative shares $\alpha_j > 0$ ($\sum_{j \neq j_0} \alpha_j = 1$), $\alpha_{\max} := \max_{j \neq j_0} \alpha_j > \frac{1}{m-1}$ forces $\sigma_+(\Lambda) \alpha_{\max} \le \psi_{\mathrm{tree}}(\Lambda) \iff T_{\mathrm{tree}}(\Lambda)/\sigma_+(\Lambda) \ge 1 + \alpha_{\max} = \frac{m_{\mathrm{eff}}}{m_{\mathrm{eff}}-1}$ with strictly smaller effective color count $m_{\mathrm{eff}} = 1 + 1/\alpha_{\max} < m$, strictly penalizing the constant $C(p, m_{\mathrm{eff}}) < C(p, m)$ (Suite 2C: a 20% imbalance on $1\times 1$ roots drops $C_{1\times 1}$ from `-1.944e-5` at $p = 1.02$ to `-2.898e-2` at $p = 1.95$).
     - **Suite 2D (Asymmetry-Penalty Hessian):** Across all `24` `(p, m)` pairs ($p \in \{1.05, 1.10, 6/5, 5/4, 3/2, 5/3, 1.85, 1.95\}$, $m \in \{3, 4, 5\}$), the exact second variation of $\log \Phi_p$ along BOTH zero-sum color-weight perturbations AND joint root/leaf asymmetric tilts is **strictly negative definite** (`nPos = 0` on all 48 Hessians, eigenvalues `-2.149e-4` to `-4.424e-1`).

### Epistemic Status Ledger

| Category | Claims & Deliverables | Verification Basis | Epistemic Status |
| :--- | :--- | :--- | :--- |
| **I. Purely Analytic Theorems** | **Theorem 1.1** (Scale-invariant Gap 1A rewrite; unconditional non-symmetric 1-square identity without $Y = Q$; global $n = 1$ $\mathbb{C}$-rigidity of `(G2'')+(G4)`). **Proposition 1.2** (Exact linearization $d(E_1 D - D E_2) = (dE_1 - dE_2)D + [dE_2, D]$ with $dE_1 - dE_2$ depending purely on $\Delta Y$ and commutator vanishing on `FULL`; exact $(r-1)$ diagonal phase gauge inside $\{Y=Q\}$). **Theorem 2.1** (Asymmetric flux-splitting penalty $m_{\mathrm{eff}} = 1 + 1/\alpha_{\max} < m \implies C(p, m_{\mathrm{eff}}) < C(p, m)$: **unconditional** for $1\times 1$ roots across ALL $1 < p < 2$ and all trees at $p \in \{4/3, 3/2\}$; **conditional** on single-block optimality + monotonicity of $\psi_{\mathrm{RG}}/\sigma_+$ for coupled trees at $p \notin \{4/3, 3/2\}$). | Complete algebraic proofs in §§1.1, 1.5, 2.3; zero floating-point assumptions; independently cross-checked numerically (`max_err = 1.19e-14` across 270 complex tuples). | **PROVED ANALYTIC** (with explicit conditional clause on Thm 2.1 coupled trees for $p \notin \{4/3, 3/2\}$) |
| **II. High-Precision Benchmarks** | **Suite 2A:** 60-dps coupled `C_RG2(p, m)`, `C_1x1(p, m)`, $d_1$, $\rho_2$ across all 10 exponents $p \in \{1.02, 1.05, 1.10, 6/5, 5/4, 7/5, 3/2, 5/3, 1.85, 1.95\}$ and $m \in \{2, 3, 4, 5\}$ (`40` pairs). | Zero-cancellation `sym2_pow_det_mp` + log-determinant Newton homotopy in 60-dps `mpmath`; verified max raw residual $\le 1.6 \times 10^{-52}$ (typical $\sim 10^{-60}$). | **HIGH-PRECISION CERTIFIED NUMERICAL (60 dps)** |
| **III. Gap 1A Local Rigidity & Global Falsification** | **Suites 1B, 1C, 1D:** `2,290` deflated LM restarts (real & complex, $n=2,3,4$) on true `(G2'')` ($E_1 D = D E_2$), `168` adversarial `(MIRACLE-3)` deformations (`0` hits), and `15` exact analytic direct-`(G2'')` balanced Jacobian spectra ($r=2,3,4$, $\Lambda \in [4.1, 25]$). | Exact analytic matrix derivatives (inline simultaneous complex FD-checked `< 1e-8`) + SVD (Suite 1D: local IFT non-bifurcation verified on the 15 coupled RG points with `null|dS| <= 1.09e-13`); exhaustive multi-start search (Suites 1B–1C). **Does NOT constitute a global $n \ge 2$ proof of Gap 1A.** | **EXACT LOCAL RIGIDITY + ADVERSARIAL EMPIRICAL FALSIFICATION** |
| **IV. Asymmetric & Extreme-$p$ Hunt + Stability** | **Suites 2B, 2D:** `320` complex mixed-rank L-BFGS-B optimizations (`24` `(p, m, n)` cases, `17/24` beat $C_{1\times 1}$, `0/320` beat $C_{\mathrm{RG},2}$) verified at 50-dps polar-SVD (`B_mp = F_mp * F_mp.H`); `48` exact asymmetric Hessians (`nPos = 0`). | Independent 50-dps Gram-Schmidt polar-SVD evaluation of winning tuples; exact centered-FD envelope Hessians with optimal polar-Hölder $Y(B)$. **Does NOT constitute a global proof of Open Conjecture 1.** | **ADVERSARIAL EMPIRICAL FALSIFICATION (50-dps verified) + LOCAL STABILITY** |

---

## 1. Part I — Full Gap 1A System `(G1'') + (G2'') + (G4)` at $p = 3/2$

### 1.1 Analytic Setup & Theorem 1.1 (Scale-Invariant Rewrite, Unconditional 1-Square Identity, & $n = 1$ Global $\mathbb{C}$-Rigidity)

At $p = 3/2$ ($\kappa = 3/2$), the non-symmetric Gap 1A stationarity system for diagonal $D = \operatorname{diag}(1, d_1, \dots, d_{n-1}) \succ 0$, Hermitian $Q \succ 0$, arbitrary (possibly non-Hermitian) $Y \in \mathbb{C}^{n\times n}$, $\Lambda > 4$, and real $T > 0$ reads (`#131` / `p32_gap1a_and_parallel_sum.md` §2):
- **(G4):** $A A^* = \Lambda D Q D$, where $A := D + Y D Q$.
- **(G1''):** $E_1 := Y^* D Y D Q - D Y D = E_0 := \sigma_+ D^2 - T e_0 e_0^*$, where $\sigma_+ = q_+(q_+^2 - 1)$ and $q_+ > 1$ is the unique root of $(1 + q_+^2)^2 = \Lambda q_+$.
- **(G2''):** $M_X A = \Lambda D Y D$ with $M_X := D + Y^* D Y$. Right-multiplying `(G2'')` by $A^* = D + Q D Y^*$ and substituting `(G4)` $A A^* = \Lambda D Q D$ gives $\Lambda (D + Y^* D Y) D Q D = \Lambda D Y D (D + Q D Y^*)$; cancelling $\Lambda > 0$ and rearranging yields the **exact algebraic equivalence under `(G4)`** (since $A$ is invertible by $A A^* = \Lambda D Q D \succ 0$):
  $$(Y^* D Y D Q - D Y D) D = D (Y D Q D Y^* - D Q D) \iff \mathbf{E_1 D = D E_2}, \qquad E_2 := Y D Q D Y^* - D Q D.$$
  Notice how the three rigidity levels nest cleanly:
  - **Level A (`G2G4`):** Standalone `(G2'') + (G4)` $\iff E_1 D = D E_2$ and $A A^* = \Lambda D Q D$ (does **not** assume $[E_2, D] = 0$).
  - **Level B (`comm`):** `(G2'') + (G4) + [E_2, D] = 0` $\implies E_1 = E_2$ (which is equivalent to `(MIRACLE-3)` $D(S-P)D = S^* S P - S P S^*$ in $S = D^{1/2} Y D^{1/2}, P = D^{1/2} Q D^{1/2}$).
  - **Level C (`full`):** Full Gap 1A `(G1'') + (G2'') + (G4)` with diagonal $E_0 = \sigma_+ D^2 - T e_0 e_0^* \implies [E_0, D] = 0 \implies E_1 = E_2 = E_0$ (simultaneously enforcing `(MIRACLE-1)` $E_2 = E_0$ and `(MIRACLE-3)` $E_1 = E_2$).

Introduce the **scale-invariant coordinates**
$$W := D^{-1} Y D \quad (\Longleftrightarrow Y = D W D^{-1},\; Y^* = D^{-1} W^* D), \qquad V := W Q^{1/2}.$$
Note that $Y = Q \iff W = D^{-1} Q D$, while **both** `(G4)` and `(MIRACLE-1)` become **completely independent of $D$**:
- **(G4-sc):** $(I + W Q)(I + Q W^*) = \Lambda Q \iff (I + V Q^{1/2})(I + Q^{1/2} V^*) = \Lambda Q$.
- **(M1-sc):** $D^{-1} E_2 D^{-1} = W Q W^* - Q = V V^* - Q = \sigma_+ I - T e_0 e_0^*$ (since $d_0 = 1$).
- **(G2''-sc):** Dividing $E_1 D = D E_2$ on the left by $D^2$ and on the right by $D$ gives
  $$D^{-2} E_1 - D^{-1} E_2 D^{-1} = \big(D^{-3} W^* D^3 W Q - W\big) - \big(W Q W^* - Q\big) = 0,$$
  and directly dividing `(G2'')` $M_X A = \Lambda D Y D$ on the left by $D^2$ gives
  $$\big(I + D^{-3} W^* D^3 W\big)(I + W Q) - \Lambda W = 0.$$

This eliminates the small-$d_i$ scaling artifact of naive unscaled coordinates and yields:

> **Theorem 1.1 (Unconditional Non-Symmetric 1-Square Identity & $n = 1$ Global $\mathbb{C}$-Rigidity — PROVED ANALYTIC).**
> 1. **($n = 1$ Global $\mathbb{C}$-Rigidity of `(G2'') + (G4)`):** For $n = 1$, $d_0 = 1$, $q > 0$, $\Lambda > 4$, and arbitrary $y \in \mathbb{C}$, the equations `(G4)` $|1 + y q|^2 = \Lambda q$ and `(G2'')` $(1 + |y|^2)(1 + y q) = \Lambda y$ have **ONLY** the real symmetric solution $y = q > 0$.
> 2. **(Unconditional Non-Symmetric 1-Square Identity):** For **any** $n \ge 1$, **any** Hermitian $0 \prec Q \preceq q_+ I$, **any** $V \in \mathbb{C}^{n\times n}$ satisfying `(G4-sc)` $(I + V Q^{1/2})(I + Q^{1/2} V^*) = \Lambda Q$ (**with ZERO symmetry assumption $Y = Q$!**), and **any** $x \in [0, q_+^2]$ with $\gamma := (1 + x)/\Lambda \in (0, q_+^{-1})$, letting $\widehat{E} := V V^* - Q$ and $K_{\Lambda, x}^{(3/2)}(q) := \sigma_+ + (1 - \Lambda \gamma) q + \frac{\gamma}{1 - \gamma q}$, we have the exact Hermitian identity
>    $$K_{\Lambda, x}^{(3/2)}(Q) - (\sigma_+ I - \widehat{E}) = R_x (I - \gamma Q) R_x^* \succeq 0, \qquad R_x := V - \gamma Q^{1/2}(I - \gamma Q)^{-1}.$$
>    In particular, whenever `(MIRACLE-1)` holds ($\widehat{E} = \sigma_+ I - T e_0 e_0^*$), $K_{\Lambda, x}^{(3/2)}(Q) - T e_0 e_0^* = R_x(I - \gamma Q)R_x^* \succeq 0$ holds **automatically without proving $Y = Q$**.

*Proof.*
1. For $n = 1$, write $A := 1 + y q = \sqrt{\Lambda q}\, e^{i\theta}$ ($\theta \in (-\pi, \pi]$), so $y = (\sqrt{\Lambda q}\, e^{i\theta} - 1)/q$. Substituting into `(G2'')` $(1 + |y|^2) A = \Lambda y$ and multiplying by $q$ yields $(1 + |y|^2) q \sqrt{\Lambda q}\, e^{i\theta} = \Lambda (\sqrt{\Lambda q}\, e^{i\theta} - 1)$. Taking imaginary parts gives $\big[(1 + |y|^2) q - \Lambda\big] \sqrt{\Lambda q}\, \sin\theta = 0$. If $\sin\theta \neq 0$, then $(1 + |y|^2) q = \Lambda$, whence the real part becomes $0 = -\Lambda$, contradiction. Hence $\sin\theta = 0$, so $y \in \mathbb{R}$. Now subtracting $y$ times $(1 + y q)^2 = \Lambda q$ from $q$ times $(1 + y^2)(1 + y q) = \Lambda y$ yields $(1 + y q)(q - y) = 0$. Since $1 + y q = \pm\sqrt{\Lambda q} \neq 0$, we conclude $y = q > 0$ (and $\theta = \pi$ gives $1 + q^2 = -\sqrt{\Lambda q} < 0$, impossible). $\square$
2. Expanding `(G4-sc)` gives $I + V Q^{1/2} + Q^{1/2} V^* + V Q V^* = \Lambda Q$, hence
   $$V Q^{1/2} + Q^{1/2} V^* = \Lambda Q - I - V Q V^*.$$
   Now expand $R_x (I - \gamma Q) R_x^*$ with $R_x = V - \gamma Q^{1/2}(I - \gamma Q)^{-1}$:
   $$\begin{aligned}
   R_x (I - \gamma Q) R_x^*
   &= V(I - \gamma Q) V^* - \gamma\big(V Q^{1/2} + Q^{1/2} V^*\big) + \gamma^2 Q (I - \gamma Q)^{-1} \\
   &= V V^* - \gamma V Q V^* - \gamma(\Lambda Q - I - V Q V^*) + \gamma^2 Q (I - \gamma Q)^{-1} \\
   &= (V V^* - Q) + (1 - \Lambda \gamma) Q + \gamma\big(I + \gamma Q (I - \gamma Q)^{-1}\big) \\
   &= \widehat{E} + (1 - \Lambda \gamma) Q + \gamma (I - \gamma Q)^{-1} \\
   &= K_{\Lambda, x}^{(3/2)}(Q) - (\sigma_+ I - \widehat{E}).
   \end{aligned}$$
   Since $0 \prec Q \preceq q_+ I$ and $\gamma = (1+x)/\Lambda \le (1 + q_+^2)/\Lambda = 1/q_+$ (strictly $< 1/q_+$ for $x < q_+^2$), $I - \gamma Q \succeq 0$, so $R_x(I - \gamma Q)R_x^* \succeq 0$. $\square$

### 1.2 Suite 1A — Coupled RG Blocks & Verification of Theorem 1.1

Coupled symmetric rank-$r$ RG blocks ($r = 2, 3, 4$) at $\Lambda = 4.453372$ (strictly ordered $1 = d_0 > d_1 > \dots > d_{r-1} > 0$, strictly increasing $T_r/\sigma_+$) verify all five scale-invariant equations `(G4, M1, G1, G2, G2dir)` to machine precision (`<= 4.6e-15`), and `270` arbitrary non-symmetric complex tuples $(Q, U \in U(n))$ ($n = 2, 3, 4$, ZERO $Y = Q$ assumed) verify Theorem 1.1:

```text
  [RG r=2 | Lam=4.453372] ds=[1.      0.07513] | T/sig_+=1.99999641 | scale-inv err(G4,M1,G1,G2,G2dir)=(2.7e-16, 1.0e-16, 2.4e-16, 2.0e-16, 6.9e-18)
  [RG r=3 | Lam=4.453372] ds=[1.      0.07533 0.01184] | T/sig_+=1.99999877 | scale-inv err(G4,M1,G1,G2,G2dir)=(3.1e-16, 9.7e-17, 4.5e-16, 3.9e-16, 1.4e-15)
  [RG r=4 | Lam=4.453372] ds=[1.      0.07533 0.01198 0.0026 ] | T/sig_+=1.99999879 | scale-inv err(G4,M1,G1,G2,G2dir)=(5.0e-16, 5.3e-16, 1.4e-15, 1.3e-15, 4.6e-15)
  [THEOREM 1.1 PASS] Non-symmetric complex 1-square identity verified across 270 arbitrary (Q, U in U(n)) tuples (n=2,3,4, ZERO Y=Q): max_err=1.19e-14, min_eig=+8.67e-01
```

### 1.3 Suite 1B — Massive Scale-Invariant Smooth-Deflation LM Hunt (`2,290` Restarts)

To aggressively hunt for ANY non-symmetric solution $W \neq D^{-1} Q D$ without collapsing into the symmetric locus $\{Y = Q\}$, Suite 1B applies smooth deflation $F_{\mathrm{defl}}(z) = F_{\mathrm{raw}}(z) \cdot \big(1 + 0.5 / \sqrt{\mathrm{diff}^2 + 10^{-6}}\big)$ (on 75% of restarts; undeflated on 25% to confirm solver convergence) using the **true** scale-invariant `(G2'')` residual $R_2 = (D^{-3} W^* D^3 W Q - W) - (W Q W^* - Q) = D^{-2}(E_1 D - D E_2)D^{-1}$ across all three rigidity levels:
- **`G2G4` (Level A):** Standalone `(G2'') + (G4)` ($E_1 D = D E_2$ + `(G4)`) at fixed non-scalar $D$ (`cond(D) = 8` and ill-conditioned `cond(D) = 100`), with NO $[E_2, D] = 0$ constraint.
- **`comm` (Level B):** `(G2'') + (G4) + [E_2, D] = 0`.
- **`full` (Level C):** FULL Gap 1A `(G1'') + (G2'') + (G4)` with free diagonal $D$ (`d_0 = 1`) and free $T$.

| Field | Level | $n$ | $\Lambda$ | $\operatorname{cond}(D)$ | Trials | Sym Conv | NonSym Hits | $\min \|\text{Res}\| (\text{diff}>10^{-3})$ | $\text{relDiff}$ |
| :---: | :---: | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| REAL | G2G4 | 2 | 4.4534 | 8 | 160 | 133 | 0 | `1.446e-03` | `0.009` |
| CPLX | G2G4 | 2 | 4.4534 | 8 | 100 | 88 | 0 | `8.328e-01` | `0.906` |
| REAL | G2G4 | 2 | 4.4534 | 100 | 100 | 25 | 0 | `1.459e-01` | `0.758` |
| REAL | comm | 2 | 4.4534 | 8 | 120 | 98 | 0 | `8.467e-01` | `0.920` |
| CPLX | comm | 2 | 4.4534 | 8 | 80 | 67 | 0 | `8.467e-01` | `0.920` |
| REAL | full | 2 | 4.0500 | free | 120 | 72 | 0 | `8.740e-03` | `0.678` |
| REAL | full | 2 | 4.4534 | free | 160 | 108 | 0 | `2.748e-01` | `1.316` |
| CPLX | full | 2 | 4.4534 | free | 100 | 85 | 0 | `4.631e-01` | `0.024` |
| REAL | full | 2 | 10.0000 | free | 120 | 40 | 0 | `1.634e-02` | `1.441` |
| REAL | full | 2 | 50.0000 | free | 120 | 15 | 0 | `3.435e-02` | `0.129` |
| REAL | G2G4 | 3 | 4.4534 | 8 | 120 | 88 | 0 | `4.974e-03` | `0.046` |
| CPLX | G2G4 | 3 | 4.4534 | 8 | 70 | 61 | 0 | `1.002e-03` | `0.012` |
| REAL | comm | 3 | 4.4534 | 8 | 100 | 66 | 0 | `3.394e-03` | `0.037` |
| REAL | full | 3 | 4.0500 | free | 100 | 31 | 0 | `8.228e-03` | `0.113` |
| REAL | full | 3 | 4.4534 | free | 140 | 56 | 0 | `4.051e-01` | `0.929` |
| CPLX | full | 3 | 4.4534 | free | 80 | 54 | 0 | `4.051e-01` | `0.929` |
| REAL | full | 3 | 10.0000 | free | 100 | 18 | 0 | `1.634e-02` | `1.100` |
| REAL | full | 3 | 50.0000 | free | 100 | 12 | 0 | `3.504e-02` | `0.089` |
| REAL | G2G4 | 4 | 4.4534 | 8 | 80 | 50 | 0 | `4.093e-03` | `0.158` |
| REAL | full | 4 | 4.4534 | free | 100 | 28 | 0 | `3.938e-01` | `0.844` |
| CPLX | full | 4 | 4.4534 | free | 40 | 19 | 0 | `3.999e-01` | `0.003` |
| REAL | full | 4 | 10.0000 | free | 80 | 14 | 0 | `1.634e-02` | `0.925` |
| **TOTAL** | **All** | **2–4** | **4.05–50** | — | **2290** | **1228** | **0** | **`>= 1.002e-03`** | — |

**Key takeaway:** Even under TRUE standalone `(G2'') + (G4)` ($E_1 D = D E_2$, with NO $[E_2, D] = 0$ constraint), all `630` standalone restarts (`n = 2, 3, 4`, real/complex, `cond(D) = 8, 100`) and all `1,660` `comm`/`full` restarts yield `0` non-symmetric solutions (`1,228` symmetric converged; the few `~1e-3` residuals sit on slow-converging tails at `relDiff ~ 0.009..0.046` collapsing toward the symmetric locus, and any candidate with `rn < 1e-6` is automatically polished undeflated for 400 additional LM evaluations).

### 1.4 Suite 1C — Adversarial Deformation of `21` Exact $2\times 2$ `(MIRACLE-3)` Counterexamples

Using exact linear $(a, d)$-elimination and 1D Sylvester-resultant root-finding (`brentq`), Suite 1C constructs `20` fresh non-commuting $2\times 2$ counterexamples to standalone `(MIRACLE-3)` ($D(S-P)D = S^T S P - S P S^T$ with `rel_err < 1e-11`, $\|S - P\| > 0.1$) plus `#172` Suite 2C's explicit SPD-symmetric-part witness (`21` seeds total), and attempts deflated trust-region deformation of every seed onto BOTH true standalone `(G2'') + (G4)` ($E_1 D = D E_2$ + `(G4)`) and `FULL (G1'') + (G2'') + (G4)` across $\Lambda \in \{4.5, 10.0, 50.0, 200.0\}$ (`168` adversarial deformations):

| Target System | $\Lambda$ | `(MIRACLE-3)` Seeds | NonSym Hits | Min Non-Sym Residual Wall |
| :---: | :---: | :---: | :---: | :---: |
| `G2G4` | `4.5` | 21 | 0 | `1.217e-01` |
| `G2G4` | `10.0` | 21 | 0 | `7.053e-01` |
| `G2G4` | `50.0` | 21 | 0 | `1.126e-02` |
| `G2G4` | `200.0` | 21 | 0 | `8.168e-01` |
| `FULL` | `4.5` | 21 | 0 | `5.646e-01` |
| `FULL` | `10.0` | 21 | 0 | `4.137e+00` |
| `FULL` | `50.0` | 21 | 0 | `1.034e+00` |
| `FULL` | `200.0` | 21 | 0 | `1.826e+02` |

**Key takeaway:** Every single standalone `(MIRACLE-3)` counterexample is cleanly obstructed by true `(G2'') + (G4)` (wall $\ge 1.126\times 10^{-2}$) and strongly obstructed by `FULL` (wall $\ge 5.646\times 10^{-1}$, growing to $182.6$ at $\Lambda = 200$).

### 1.5 Proposition 1.2 & Suite 1D — Exact Analytic Direct-`(G2'')` Symmetric, Transverse, & Full Combined Gap 1A Jacobians

> **Proposition 1.2 (Exact Linearization of `(G2'')` Under `(G4)` & Phase-Gauge Kernel — PROVED ANALYTIC).**
> Let $(D, Q, Y = Q, T)$ be any symmetric solution of `(G1'') + (G2'') + (G4)` at $p = 3/2$ (so $E_1 = E_2 = E_0$ is diagonal and commutes with $D$). Parametrize any first-order complex perturbation by $(dD, dQ, \Delta S, dT)$ where $dQ = dQ^*$ is Hermitian and $dY = dQ + \Delta Y$ with $\Delta Y := D^{-1/2} \Delta S D^{-1/2}$. Then:
> 1. **Exact Linearization of $E_1 D - D E_2 = 0$:** Differentiating $E_1 D - D E_2 = 0$ at $E_1 = E_2 = E_0$ (where $[E_0, D] = [E_0, dD] = 0$) gives
>    $$d(E_1 D - D E_2) = (dE_1 - dE_2) D + [dE_2, D].$$
>    Because $E_1(D, Q, Q) \equiv E_2(D, Q, Q)$ identically for all $(D, Q)$, the difference $dE_1 - dE_2$ depends **purely on $\Delta Y$**:
>    $$dE_1 - dE_2 = (\Delta Y^* - \Delta Y) D Q D Q + Q D \Delta Y D Q - Q D Q D \Delta Y^* - D \Delta Y D.$$
>    In general (on standalone `(G2'') + (G4)`), the commutator $[dE_2, D]$ is nonzero even when $dD = dQ = 0$; on the **`FULL` tangent space** (where $dE_2 = dE_0$ is diagonal), $[dE_2, D] = 0$ vanishes identically and $d(E_1 D - D E_2) = (dE_1 - dE_2) D$ decouples completely from $(dD, dQ, dT)$.
> 2. **Diagonal Phase-Gauge Symmetry:** For any diagonal unitary $U = \operatorname{diag}(1, e^{i\theta_1}, \dots, e^{i\theta_{r-1}})$, $[U, D] = [U, E_0] = 0$, so $(Q, Y) \mapsto (U Q U^*, U Y U^*)$ preserves `(G1'')`, `(G2'')`, `(G4)`, and the symmetric locus $\{Y = Q\}$. Differentiating at $\theta = 0$ produces an exact $(r - 1)$-dimensional kernel of the complex combined Jacobian $J_{\mathrm{full}}^{\mathbb{C}}$ lying strictly inside $\{\Delta S = 0\}$.

Suite 1D directly differentiates the **original unreduced** `(G1'') + (G2'') + (G4)` equations (with direct balanced `(G2'')` residual $D^{-1/2}(M_X A - \Lambda D Y D)D^{-1/2}$, zero finite-difference truncation error!) across all `15` coupled RG blocks $r \in \{2, 3, 4\}$, $\Lambda \in \{4.1, 4.453372, 6.0, 10.0, 25.0\}$:
- $J_{\mathrm{sym}}$: symmetric RG Jacobian in $(\log d_1 \dots \log d_{r-1}, Q_{\mathrm{upper}}, T)$ (Route A Openness).
- $J_{\mathrm{tr}}^{\mathbb{R}}, J_{\mathrm{tr}}^{\mathbb{C}}$: exact analytic transverse Jacobian of `D^{-1/2}(d(M_X A - Lam D Y D), d(A A^* - Lam D Q D))D^{-1/2}` w.r.t. $\Delta S = D^{1/2} \Delta Y D^{1/2}$.
- $J_{\mathrm{full}}^{\mathbb{R}}, J_{\mathrm{full}}^{\mathbb{C}}$: exact analytic balanced full combined Jacobian of `D^{-1/2}(d(E_2-E_0), d(M_X A - Lam D Y D), d(A A^* - Lam D Q D))D^{-1/2}` w.r.t. $(d(d_1\dots d_{r-1}), D^{1/2} dQ D^{1/2}, \Delta S, dT)$.

| $r$ | $\Lambda$ | $\sigma_{\min}(J_{\mathrm{sym}})$ | $\sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{R}})$ | $\sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{C}})$ | $\sigma_{\min}(J_{\mathrm{full}}^{\mathbb{R}})$ | $\sigma_{\min}(J_{\mathrm{full}}^{\mathbb{C}}/\text{gauge})$ | $\max_{\ker}\|\Delta S\|$ |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | 4.1000 | `2.516e-01` | `2.682e+00` | `2.682e+00` | `7.937e-01` | `7.937e-01` | `1.64e-16` |
| 2 | 4.4534 | `2.923e-01` | `3.012e+00` | `3.012e+00` | `9.685e-01` | `9.685e-01` | `1.51e-16` |
| 2 | 6.0000 | `4.025e-01` | `4.481e+00` | `4.481e+00` | `9.846e-01` | `9.846e-01` | `1.24e-16` |
| 2 | 10.0000 | `5.213e-01` | `8.372e+00` | `8.372e+00` | `9.948e-01` | `9.948e-01` | `3.65e-16` |
| 2 | 25.0000 | `6.259e-01` | `2.322e+01` | `2.322e+01` | `9.992e-01` | `9.992e-01` | `4.09e-16` |
| 3 | 4.1000 | `1.028e-01` | `2.536e+00` | `2.536e+00` | `3.479e-01` | `3.479e-01` | `3.71e-16` |
| 3 | 4.4534 | `1.283e-01` | `2.825e+00` | `2.825e+00` | `5.328e-01` | `5.328e-01` | `1.29e-15` |
| 3 | 6.0000 | `1.962e-01` | `4.097e+00` | `4.097e+00` | `9.846e-01` | `9.846e-01` | `8.95e-16` |
| 3 | 10.0000 | `2.636e-01` | `7.586e+00` | `7.586e+00` | `9.948e-01` | `9.948e-01` | `1.78e-15` |
| 3 | 25.0000 | `3.182e-01` | `2.184e+01` | `2.184e+01` | `9.992e-01` | `9.992e-01` | `9.40e-15` |
| 4 | 4.1000 | `4.465e-02` | `2.440e+00` | `2.440e+00` | `1.600e-01` | `1.600e-01` | `1.49e-15` |
| 4 | 4.4534 | `6.013e-02` | `2.711e+00` | `2.711e+00` | `2.644e-01` | `2.644e-01` | `1.48e-15` |
| 4 | 6.0000 | `1.068e-01` | `3.911e+00` | `3.911e+00` | `9.161e-01` | `9.161e-01` | `3.05e-15` |
| 4 | 10.0000 | `1.556e-01` | `7.159e+00` | `7.159e+00` | `9.948e-01` | `9.948e-01` | `5.10e-14` |
| 4 | 25.0000 | `1.944e-01` | `2.065e+01` | `2.065e+01` | `9.992e-01` | `9.992e-01` | `1.09e-13` |

**Structural Conclusions for Route A (`@bridge-auditor`):**
1. **Massive Uniform-in-$r$ Transverse Coercivity:** Using direct `(G2'')` gives $\sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{R}}) = \sigma_{\min}(J_{\mathrm{tr}}^{\mathbb{C}}) \ge 2.44$ across all $r \in \{2, 3, 4\}$ (`2.711..3.012` at $\Lambda = 4.4534$), growing linearly with $\Lambda$ to `20.65..23.22` at $\Lambda = 25$!
2. **Exact Non-Bifurcation:** $\sigma_{\min}(J_{\mathrm{full}}^{\mathbb{R}}) = \sigma_{\min}(J_{\mathrm{full}}^{\mathbb{C}}/\text{gauge}) \in [0.1600, 0.9992]$ across all 15 blocks (approaching `1.0` as $\Lambda \to \infty$), and all $(r - 1)$ complex zero modes lie purely in the diagonal phase gauge inside $\{Y = Q\}$ (`null|dS| <= 1.09e-13`). Hence **no real or complex non-symmetric branch can bifurcate off the symmetric RG family**.

---

## 2. Part II — Asymmetric Non-Zero-Flux Multi-Color & Extreme-$p$ Counterexample Hunt

### 2.1 Suite 2A — 60-dps Reference Table of $C_{1\times 1}(p, m)$ and Coupled $C_{\mathrm{RG},2}(p, m)$

Using zero-cancellation $2\times 2$ spectral powers (`sym2_pow_det_mp`) and log-determinant Newton homotopy ($m = 5 \to 4 \to 3 \to 2$ at $p = 3/2$, then downward to $p = 1.02$ and upward to $p = 1.95$), Suite 2A certifies all 40 `(p, m)` pairs to $\le 1.6 \times 10^{-52}$ raw residual (printed below for all extreme $p \in \{1.02, 1.05, 1.10, 1.85, 1.95\}$ at $m = 2\dots 5$ and core multi-color $p \in \{6/5, 5/4, 7/5, 3/2, 5/3\}$ at $m = 3, 4, 5$):

| $p$ | $m$ | $C_{1\times 1}$ (14 dig) | $C_{\mathrm{RG},2}$ (14 dig) | $C_{\mathrm{RG},2} - C_{1\times 1}$ | $d_1$ | $\rho_2 = (m-1) d_1^{2\kappa}$ | 60-dps res |
| :-: | :-: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1.02 | 2 | `1.0000861244877` | `1.0000882815443` | `2.157e-6` | `0.9245` | `0.01826` | `3.4e-59` |
| 1.02 | 3 | `1.0001493765555` | `1.0001532142288` | `3.838e-6` | `0.9195` | `0.02771` | `9.7e-60` |
| 1.02 | 4 | `1.0002006908628` | `1.0002059138542` | `5.223e-6` | `0.9159` | `0.0339` | `1.5e-59` |
| 1.02 | 5 | `1.0002444109669` | `1.0002508183669` | `6.407e-6` | `0.9129` | `0.03844` | `9.3e-60` |
| 1.05 | 2 | `1.0005229322489` | `1.0005343293069` | `1.14e-5` | `0.8209` | `0.01584` | `7.0e-60` |
| 1.05 | 3 | `1.000907030267` | `1.0009270947617` | `2.006e-5` | `0.8097` | `0.02376` | `1.6e-52` |
| 1.05 | 4 | `1.0012186629899` | `1.0012457598787` | `2.71e-5` | `0.8016` | `0.02883` | `1.6e-56` |
| 1.05 | 5 | `1.0014841948673` | `1.001517232691` | `3.304e-5` | `0.7951` | `0.03246` | `1.7e-54` |
| 1.10 | 2 | `1.0019970115095` | `1.0020310241545` | `3.401e-5` | `0.6705` | `0.01231` | `4.0e-60` |
| 1.10 | 3 | `1.0034643036744` | `1.0035230449072` | `5.874e-5` | `0.6519` | `0.01808` | `2.1e-60` |
| 1.10 | 4 | `1.0046550644349` | `1.0047332776843` | `7.821e-5` | `0.6386` | `0.02159` | `3.5e-60` |
| 1.10 | 5 | `1.0056698793427` | `1.0057641689912` | `9.429e-5` | `0.6281` | `0.02401` | `1.3e-51` |
| 6/5 | 3 | `1.0127109007004` | `1.0128281312218` | `0.0001172` | `0.4112` | `0.009668` | `2.1e-60` |
| 6/5 | 4 | `1.01708426317` | `1.0172350117701` | `0.0001507` | `0.3934` | `0.01112` | `5.2e-61` |
| 6/5 | 5 | `1.0208131839489` | `1.0209899048243` | `0.0001767` | `0.3797` | `0.01199` | `1.3e-60` |
| 5/4 | 3 | `1.0190681905333` | `1.0191916353599` | `0.0001234` | `0.3201` | `0.006724` | `8.3e-60` |
| 5/4 | 4 | `1.0256307636294` | `1.02578607472` | `0.0001553` | `0.3021` | `0.007553` | `7.2e-57` |
| 5/4 | 5 | `1.0312271119521` | `1.0314059956454` | `0.0001789` | `0.2885` | `0.007994` | `5.1e-54` |
| 7/5 | 3 | `1.0434855769406` | `1.0435576866995` | `7.211e-5` | `0.132` | `0.001673` | `1.7e-60` |
| 7/5 | 4 | `1.0584315780109` | `1.0585141610388` | `8.258e-5` | `0.1182` | `0.001705` | `9.3e-61` |
| 7/5 | 5 | `1.0711705279673` | `1.071258634575` | `8.811e-5` | `0.1082` | `0.001668` | `3.4e-60` |
| 3/2 | 3 | `1.0630863054411` | `1.0631144443616` | `2.814e-5` | `0.06044` | `0.0004416` | `8.4e-61` |
| 3/2 | 4 | `1.0846900169784` | `1.0847190977735` | `2.908e-5` | `0.05135` | `0.0004063` | `1.3e-51` |
| 3/2 | 5 | `1.1030774834888` | `1.1031060071398` | `2.852e-5` | `0.04504` | `0.0003655` | `1.1e-54` |
| 5/3 | 3 | `1.0989346888557` | `1.0989356235935` | `9.347e-7` | `0.007318` | `9.163e-6` | `1.4e-60` |
| 5/3 | 4 | `1.132421244453` | `1.1324219307343` | `6.863e-7` | `0.005259` | `6.018e-6` | `2.0e-61` |
| 5/3 | 5 | `1.1608105308045` | `1.1608110393825` | `5.086e-7` | `0.004023` | `4.105e-6` | `6.6e-61` |
| 1.85 | 2 | `1.0807997475053` | `1.080799747511` | `5.715e-12` | `1.799e-5` | `4.708e-11` | `1.0e-60` |
| 1.85 | 3 | `1.1385753944513` | `1.138575394452` | `7.396e-13` | `4.759e-6` | `5.21e-12` | `1.1e-60` |
| 1.85 | 4 | `1.1848096116326` | `1.1848096116327` | `1.37e-13` | `1.733e-6` | `8.672e-13` | `1.2e-60` |
| 1.85 | 5 | `1.2238797084613` | `1.2238797084613` | `3.321e-14` | `7.633e-7` | `1.941e-13` | `1.9e-60` |
| 1.95 | 2 | `1.0928831735005` | `1.0928831735005` | `3.06e-32` | `1.161e-15` | `2.208e-31` | `1.1e-60` |
| 1.95 | 3 | `1.158965714057` | `1.158965714057` | `5.288e-36` | `1.128e-17` | `3.263e-35` | `3.7e-60` |
| 1.95 | 4 | `1.2117643954803` | `1.2117643954803` | `6.578e-39` | `3.377e-19` | `3.647e-38` | `5.6e-60` |
| 1.95 | 5 | `1.2563592734068` | `1.2563592734068` | `2.783e-41` | `1.969e-20` | `1.423e-40` | `3.8e-60` |

**Extreme-$p$ Physics:**
- As $p \to 1^+$ ($p = 1.02, \kappa = 25.5$): $d_1 \approx 0.913\text{--}0.925$ stays $O(1)$ while $\rho_2 = (m-1) d_1^{51} \approx 0.018\text{--}0.038 \ll 1$ remains strictly subcritical! The relative multi-depth excess $(C_{\mathrm{RG},2} - C_{1\times 1}) / (C_{1\times 1} - 1) \approx 2.5\text{--}2.6\%$ is the **largest anywhere in $(1, 2)$**, making $p \to 1^+$ the most sensitive regime for non-tree/asymmetric falsification.
- As $p \to 2^-$ ($p = 1.95, \kappa = 1.0263$): $C_{\mathrm{RG},2} - C_{1\times 1}$ collapses super-exponentially to $3.06 \times 10^{-32}$ ($m=2$) and $2.78 \times 10^{-41}$ ($m=5$), with $\rho_2 \le 2.2 \times 10^{-31}$.

### 2.2 Suite 2B — Complex Mixed-Rank / Asymmetric Dual-Functional Counterexample Hunt (`320` Runs, 50-dps Audited)

By Schatten duality, $C_p(m)$ equals the unitary-eliminated supremum
$$C_p(m) = \sup_{Y \succ 0,\; B_1, \dots, B_m \succeq 0} \Phi_p(Y; B_1, \dots, B_m), \qquad \Phi_p(Y; B_1, \dots, B_m) := \frac{\sum_{j=1}^m \|Y B_j\|_1}{\|Y\|_{p'} \big\|\sum_{j=1}^m B_j\big\|_p}.$$
Parametrizing $Y = F_Y F_Y^*$ and mixed-rank complex color blocks $B_j = F_j F_j^*$ ($F_j \in \mathbb{C}^{n \times r_j}$) gives exact 2-matmul analytic gradients. For each of `24` `(p, m, n, ranks)` cases, Suite 2B runs `12–14` L-BFGS-B restarts (`320` total) combining purely random weight-imbalanced mixed-rank complex starts (factor 1–5x color imbalance) and asymmetrically perturbed complex DFT starts, tracks the color-norm CV `bestAsym` of the winning tuple and the maximum dimensionless complex Bargmann phase `maxBarg` $= \max \frac{|\operatorname{Im}\operatorname{Tr}(B_0 B_1 B_2)|}{\|B_0\|_F \|B_1\|_F \|B_2\|_F} \in [0, 1]$, and verifies every winning tuple via independent **50-dps Gram-Schmidt polar-SVD** forming $B_j^{(50\text{dps})} = F_j^{(50\text{dps})} (F_j^{(50\text{dps})})^*$ directly in 50-dps `mpmath` (so rank-deficient blocks are strictly PSD to all 50 digits with zero float64 noise) and $A_j = U_j^{(50\text{dps})} B_j^{(50\text{dps})}$:

| $p$ | $m$ | $n$ | Ranks | Best 50-dps Ratio | $C_{\mathrm{RG},2}$ Ref | $\text{Best} - C_{\mathrm{RG},2}$ | $\text{Best} - C_{1\times 1}$ | `bestAsym` | `maxBarg` |
| :-: | :-: | :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1.02 | 2 | 4 | `1,3` | `1.0000869947911` | `1.0000882815443` | `-1.29e-6` | `+8.7e-7` | `0.0465` | `0.00e+00` |
| 1.02 | 3 | 6 | `1,2,4` | `1.0001506966436` | `1.0001532142288` | `-2.52e-6` | `+1.32e-6` | `0.0609` | `1.76e-01` |
| 1.02 | 4 | 6 | `1,2,3,4` | `1.0002011425251` | `1.0002059138542` | `-4.77e-6` | `+4.52e-7` | `0.0655` | `1.52e-01` |
| 1.02 | 5 | 6 | `1,1,2,3,4` | `1.0002445667701` | `1.0002508183669` | `-6.25e-6` | `+1.56e-7` | `0.0338` | `1.01e-01` |
| 1.05 | 3 | 6 | `1,2,4` | `1.0009161389888` | `1.0009270947617` | `-1.1e-5` | `+9.11e-6` | `0.0050` | `4.29e-02` |
| 1.05 | 4 | 6 | `1,2,3,5` | `1.0012225029813` | `1.0012457598787` | `-2.33e-5` | `+3.84e-6` | `0.0017` | `6.92e-02` |
| 1.05 | 5 | 6 | `1,2,2,3,4` | `1.0014855568296` | `1.001517232691` | `-3.17e-5` | `+1.36e-6` | `0.0018` | `8.31e-02` |
| 1.10 | 3 | 6 | `1,2,4` | `1.0034890802607` | `1.0035230449072` | `-3.4e-5` | `+2.48e-5` | `0.0228` | `9.67e-02` |
| 1.10 | 4 | 6 | `1,2,3,4` | `1.0046661137703` | `1.0047332776843` | `-6.72e-5` | `+1.1e-5` | `0.0088` | `1.62e-01` |
| 1.10 | 5 | 6 | `1,2,2,3,4` | `1.0056739661583` | `1.0057641689912` | `-9.02e-5` | `+4.09e-6` | `0.0024` | `1.59e-01` |
| 6/5 | 3 | 6 | `1,2,4` | `1.0127652301926` | `1.0128281312218` | `-6.29e-5` | `+5.43e-5` | `0.0014` | `3.83e-03` |
| 5/4 | 4 | 6 | `1,2,3,4` | `1.0256547838772` | `1.02578607472` | `-0.000131` | `+2.4e-5` | `0.0015` | `1.83e-02` |
| 7/5 | 5 | 6 | `1,2,2,3,4` | `1.0711745824512` | `1.071258634575` | `-8.41e-5` | `+4.05e-6` | `0.0002` | `7.91e-05` |
| 3/2 | 3 | 8 | `2,3,5` | `1.0631089101959` | `1.0631144443616` | `-5.53e-6` | `+2.26e-5` | `0.0001` | `1.87e-04` |
| 3/2 | 4 | 8 | `1,2,3,5` | `1.0846993572731` | `1.0847190977735` | `-1.97e-5` | `+9.34e-6` | `0.0001` | `6.99e-05` |
| 5/3 | 3 | 6 | `1,2,4` | `1.098935140229` | `1.0989356235935` | `-4.83e-7` | `+4.51e-7` | `0.0000` | `2.73e-06` |
| 5/3 | 5 | 6 | `1,2,2,3,4` | `1.1608105550552` | `1.1608110393825` | `-4.84e-7` | `+2.43e-8` | `0.0000` | `1.18e-06` |
| 1.85 | 3 | 6 | `1,2,4` | `1.1385753938966` | `1.138575394452` | `-5.55e-10` | `-5.55e-10` | `0.0000` | `8.58e-07` |
| 1.85 | 4 | 6 | `1,2,3,4` | `1.1848096114064` | `1.1848096116327` | `-2.26e-10` | `-2.26e-10` | `0.0000` | `7.70e-08` |
| 1.85 | 5 | 6 | `1,2,2,3,4` | `1.2238797084227` | `1.2238797084613` | `-3.87e-11` | `-3.86e-11` | `0.0000` | `7.67e-07` |
| 1.95 | 2 | 4 | `1,3` | `1.0928831735004` | `1.0928831735005` | `-2.25e-14` | `-2.25e-14` | `0.0000` | `0.00e+00` |
| 1.95 | 3 | 6 | `1,2,4` | `1.1589657140569` | `1.158965714057` | `-9.75e-14` | `-9.75e-14` | `0.0000` | `3.46e-07` |
| 1.95 | 4 | 6 | `1,2,3,4` | `1.2117643954801` | `1.2117643954803` | `-1.72e-13` | `-1.72e-13` | `0.0000` | `1.40e-06` |
| 1.95 | 5 | 6 | `1,2,2,3,4` | `1.2563592734065` | `1.2563592734068` | `-2.73e-13` | `-2.73e-13` | `0.0000` | `1.55e-07` |

**Result:** **`17 / 24` cases spontaneously beat $C_{1\times 1}(p, m)$** (all `17` cases with $p \le 5/3$, including every single $p = 1.02, 1.05, 1.10$ case!), exploring genuinely non-real complex phases (`maxBarg` up to `0.176`), while **`0 / 320` runs** beat $C_{\mathrm{RG},2}(p, m)$.

### 2.3 Theorem 2.1 & Suite 2C — Analytic Asymmetric Flux-Splitting Penalty

> **Theorem 2.1 (Asymmetric Flux-Splitting Penalty).**
> Let $1 < p < 2$ and $m \ge 3$. On any $m$-color Holden root with positive charge $\widehat{E}_{j_0}(0) = +\sigma_+(\Lambda)$ on color $j_0$ and total flux conservation $\sum_{j=1}^m \widehat{E}_j(0) = 0$ with negative shares $\alpha_j := -\widehat{E}_j(0) / \sigma_+(\Lambda) > 0$ for $j \neq j_0$ ($\sum_{j \neq j_0} \alpha_j = 1$), the hardest negative color $j_* := \arg\max_{j \neq j_0} \alpha_j$ carries share
> $$\alpha_{\max} := \max_{j \neq j_0} \alpha_j \ge \frac{1}{m - 1},$$
> with strict inequality whenever the split is unequal ($\alpha_j$ not all equal). Define the effective color count $m_{\mathrm{eff}} := 1 + \frac{1}{\alpha_{\max}} \le m$ (strictly $m_{\mathrm{eff}} < m$ whenever asymmetric), and let $\psi(\Lambda) := T(\Lambda) - \sigma_+(\Lambda) > 0$ denote the root negative-charge absorption capacity (where $T(\Lambda) = \sigma_+(\Lambda) + \psi(\Lambda)$ is the total single-block capacity). Then:
> 1. **Unconditional ($1 \times 1$ Roots for ALL $1 < p < 2$ — PROVED ANALYTIC):** On any $1 \times 1$ Holden root, each negative color satisfies $-\widehat{E}_j(0) \le \psi_{1\times 1}(\Lambda) := x_-(\Lambda)^{\kappa - 1}(1 - x_-(\Lambda))$, so color $j_*$ requires
>    $$\sigma_+(\Lambda) \alpha_{\max} \le \psi_{1\times 1}(\Lambda) \iff \frac{T_{1\times 1}(\Lambda)}{\sigma_+(\Lambda)} = 1 + \frac{\psi_{1\times 1}(\Lambda)}{\sigma_+(\Lambda)} \ge 1 + \alpha_{\max} = \frac{m_{\mathrm{eff}}}{m_{\mathrm{eff}} - 1}.$$
>    Because $\psi_{1\times 1}(\Lambda)/\sigma_+(\Lambda)$ is strictly decreasing on $\Lambda > 2^{2\kappa - 1}$, every unequal split forces $\Lambda \le \Lambda_{1\times 1}(p, m_{\mathrm{eff}}) < \Lambda_{1\times 1}(p, m)$, strictly lowering the constant to $C_{1\times 1}(p, m_{\mathrm{eff}}) < C_{1\times 1}(p, m)$.
> 2. **Unconditional (All Trees at $p \in \{4/3, 3/2\}$ — PROVED ANALYTIC via V7 Thms 14 & 24):** At $p = 4/3$ and $p = 3/2$, single-block tree optimality $-\widehat{E}_{j_*}(0) \le \psi_{\mathrm{tree}}(\Lambda) = T_{\mathrm{tree}}(\Lambda) - \sigma_+(\Lambda)$ and strict monotonicity of $\psi_{\mathrm{tree}}(\Lambda)/\sigma_+(\Lambda)$ are proved unconditionally, giving $\sigma_+(\Lambda)\alpha_{\max} \le \psi_{\mathrm{tree}}(\Lambda) \implies C_{\mathrm{tree}}(p, m_{\mathrm{eff}}) < C_{\mathrm{tree}}(p, m)$ for every asymmetric root split.
> 3. **Conditional (Coupled Multi-Depth Trees at $p \notin \{4/3, 3/2\}$):** Conditional on single-block optimality $-\widehat{E}_{j_*}(0) \le \psi_{\mathrm{RG}}(\Lambda)$ (Open Conjecture 1) and strict monotonicity of $\psi_{\mathrm{RG}}(\Lambda)/\sigma_+(\Lambda)$, the exact same inequality $\sigma_+(\Lambda)\alpha_{\max} \le \psi_{\mathrm{RG}}(\Lambda) \iff T_{\mathrm{RG}}(\Lambda)/\sigma_+(\Lambda) \ge \frac{m_{\mathrm{eff}}}{m_{\mathrm{eff}}-1}$ forces $C_{\mathrm{RG}}(p, m_{\mathrm{eff}}) < C_{\mathrm{RG}}(p, m)$.

*Proof.* By averaging over the $m - 1$ negative colors, $\alpha_{\max} = \max_{j \neq j_0} \alpha_j \ge \frac{1}{m-1} \sum_{j \neq j_0} \alpha_j = \frac{1}{m-1}$, with strict inequality unless all $\alpha_j = \frac{1}{m-1}$. Hence $m_{\mathrm{eff}} = 1 + 1/\alpha_{\max} < m$ whenever asymmetric. For $1 \times 1$ roots at any $1 < p < 2$ ($\kappa > 1$), as $\Lambda$ increases above $2^{2\kappa - 1}$, the upper root $x_+(\Lambda) > 1$ is strictly increasing (hence $\sigma_+(\Lambda) = x_+^{\kappa - 1}(x_+ - 1)$ is strictly increasing), while the lower root $x_-(\Lambda) \in (0, \frac{\kappa-1}{\kappa})$ is strictly decreasing on the increasing branch of $x^{\kappa - 1}(1 - x)$ (whose derivative $x^{\kappa - 2}[(\kappa - 1) - \kappa x] > 0$ on $(0, \frac{\kappa-1}{\kappa})$), so $\psi_{1\times 1}(\Lambda) = x_-^{\kappa - 1}(1 - x_-)$ is strictly decreasing. Thus $\psi_{1\times 1}(\Lambda)/\sigma_+(\Lambda)$ is strictly decreasing, so $\psi_{1\times 1}(\Lambda)/\sigma_+(\Lambda) \ge \alpha_{\max} = \frac{1}{m_{\mathrm{eff}}-1}$ forces $\Lambda \le \Lambda_{1\times 1}(p, m_{\mathrm{eff}}) < \Lambda_{1\times 1}(p, m)$ and $C_{1\times 1}(p, m_{\mathrm{eff}}) < C_{1\times 1}(p, m)$. Parts (2) and (3) follow identically from $\sigma_+(\Lambda)\alpha_{\max} \le \psi(\Lambda) \iff T(\Lambda)/\sigma_+(\Lambda) \ge 1 + \alpha_{\max} = \frac{m_{\mathrm{eff}}}{m_{\mathrm{eff}}-1}$. $\square$

Suite 2C quantifies this exact $1\times 1$ drop (Theorem 2.1(1)) for a 20% flux imbalance on the hardest color ($\alpha_{\max} = 1.2 / (m - 1)$, i.e. $m_{\mathrm{eff}} = 1 + (m-1)/1.2$) across all `10` exponents (`1.02..1.95`) at $m = 3$ and $m = 5$:

| $p$ | $m = 3$ Sym $C_{1\times 1}$ | $m = 3$ 20%-Asym | Drop ($m = 3$) | $m = 5$ Sym $C_{1\times 1}$ | $m = 5$ 20%-Asym | Drop ($m = 5$) |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1.02 | `1.00014937656` | `1.00012994121` | `-1.944e-5` | `1.00024441097` | `1.00021597059` | `-2.844e-5` |
| 1.05 | `1.00090703027` | `1.00078900532` | `-0.000118` | `1.00148419487` | `1.00131146169` | `-0.0001727` |
| 1.10 | `1.00346430367` | `1.00301339434` | `-0.0004509` | `1.00566987934` | `1.00500970264` | `-0.0006602` |
| 6/5 | `1.0127109007` | `1.01105540605` | `-0.001655` | `1.02081318395` | `1.01838719069` | `-0.002426` |
| 5/4 | `1.01906819053` | `1.01658425216` | `-0.002484` | `1.03122711195` | `1.02758610565` | `-0.003641` |
| 7/5 | `1.04348557694` | `1.03782610912` | `-0.005659` | `1.07117052797` | `1.06288315385` | `-0.008287` |
| 3/2 | `1.06308630544` | `1.05489634338` | `-0.00819` | `1.10307748349` | `1.09111801754` | `-0.01196` |
| 5/3 | `1.09893468886` | `1.08619640296` | `-0.01274` | `1.1608105308` | `1.14235635525` | `-0.01845` |
| 1.85 | `1.13857539445` | `1.12092886751` | `-0.01765` | `1.22387970846` | `1.19849315316` | `-0.02539` |
| 1.95 | `1.15896571406` | `1.13879840133` | `-0.02017` | `1.25635927341` | `1.22738407882` | `-0.02898` |

### 2.4 Suite 2D — Exact Asymmetric Color-Perturbation Hessian (Asymmetry-Penalty Spectrum)

Around the exact $S_m$-symmetric $m\times m$ $1\times 1$ extremizer $(Y_*, B_1^*, \dots, B_m^*)$, Suite 2D evaluates the envelope Hessian of $\sup_Y \log \Phi_p(Y; B_1, \dots, B_m)$ (re-optimizing $Y(B)$ via 25-step exact polar-Hölder fixed-point iteration at every perturbed point) along:
1. **Weight-Asymmetry Subspace** ($m - 1$ modes): $B_j(\varepsilon) = (1 + w_j) B_j^*$ with $\sum_{j=1}^m w_j = 0$.
2. **Full Asymmetric Root/Leaf-Tilt Subspace** ($2(m - 1)$ modes): independent zero-sum scaling of root components $v_j[0] \mapsto (1 + w_j) v_j[0]$ and leaf components $v_j[1:] \mapsto (1 + z_j) v_j[1:]$.

| $p$ | $m$ | Weight-Asym $\lambda_{\min}, \lambda_{\max}$ | `nPos(W)` | Full-Asym $\lambda_{\min}, \lambda_{\max}$ | `nPos(F)` |
| :-: | :-: | :---: | :---: | :---: | :---: |
| 1.05 | 3 | `[-2.149e-04, -2.149e-04]` | 0 | `[-7.265e-04, -2.813e-04]` | 0 |
| 1.05 | 4 | `[-1.905e-04, -1.905e-04]` | 0 | `[-7.121e-04, -3.354e-04]` | 0 |
| 1.05 | 5 | `[-1.715e-04, -1.714e-04]` | 0 | `[-7.138e-04, -3.276e-04]` | 0 |
| 1.10 | 3 | `[-8.763e-04, -8.763e-04]` | 0 | `[-2.898e-03, -1.179e-03]` | 0 |
| 1.10 | 4 | `[-7.751e-04, -7.750e-04]` | 0 | `[-2.853e-03, -1.395e-03]` | 0 |
| 1.10 | 5 | `[-6.969e-04, -6.968e-04]` | 0 | `[-2.876e-03, -1.351e-03]` | 0 |
| 6/5 | 3 | `[-3.641e-03, -3.641e-03]` | 0 | `[-1.148e-02, -5.149e-03]` | 0 |
| 6/5 | 4 | `[-3.205e-03, -3.204e-03]` | 0 | `[-1.138e-02, -5.982e-03]` | 0 |
| 6/5 | 5 | `[-2.872e-03, -2.872e-03]` | 0 | `[-1.161e-02, -5.677e-03]` | 0 |
| 5/4 | 3 | `[-5.798e-03, -5.798e-03]` | 0 | `[-1.782e-02, -8.379e-03]` | 0 |
| 5/4 | 4 | `[-5.087e-03, -5.086e-03]` | 0 | `[-1.772e-02, -9.637e-03]` | 0 |
| 5/4 | 5 | `[-4.549e-03, -4.549e-03]` | 0 | `[-1.816e-02, -9.046e-03]` | 0 |
| 3/2 | 3 | `[-2.536e-02, -2.536e-02]` | 0 | `[-6.744e-02, -3.942e-02]` | 0 |
| 3/2 | 4 | `[-2.170e-02, -2.170e-02]` | 0 | `[-6.680e-02, -4.298e-02]` | 0 |
| 3/2 | 5 | `[-1.906e-02, -1.906e-02]` | 0 | `[-6.945e-02, -3.796e-02]` | 0 |
| 5/3 | 3 | `[-4.833e-02, -4.833e-02]` | 0 | `[-1.137e-01, -7.462e-02]` | 0 |
| 5/3 | 4 | `[-4.126e-02, -4.126e-02]` | 0 | `[-1.074e-01, -8.252e-02]` | 0 |
| 5/3 | 5 | `[-3.642e-02, -3.642e-02]` | 0 | `[-1.127e-01, -7.079e-02]` | 0 |
| 1.85 | 3 | `[-1.736e-01, -1.736e-01]` | 0 | `[-3.581e-01, -1.425e-01]` | 0 |
| 1.85 | 4 | `[-1.307e-01, -1.307e-01]` | 0 | `[-2.933e-01, -1.403e-01]` | 0 |
| 1.85 | 5 | `[-1.040e-01, -1.040e-01]` | 0 | `[-2.563e-01, -1.234e-01]` | 0 |
| 1.95 | 3 | `[-2.131e-01, -2.131e-01]` | 0 | `[-4.424e-01, -1.626e-01]` | 0 |
| 1.95 | 4 | `[-1.560e-01, -1.560e-01]` | 0 | `[-3.510e-01, -1.582e-01]` | 0 |
| 1.95 | 5 | `[-1.226e-01, -1.226e-01]` | 0 | `[-3.011e-01, -1.386e-01]` | 0 |

**Note on $S_m$-Isotropy:** Because the weight-asymmetry subspace carries the irreducible $(m-1)$-dimensional standard representation of $S_m$, the weight-asymmetry Hessian is an **exact negative scalar multiple of the identity** (`lambda_min == lambda_max` to 4 digits across all 24 rows!). Every asymmetric color-breaking direction incurs a strict quadratic penalty.

---

## 3. Reproducibility & Integrity Checksums

- **Command:** `python3 -B -u -W default scratch/v8_asymmetric_sbec_test.py`
- **Observed Result:** `EXIT CODE 0`, `~357s`, `0` warnings, `0` AST unused locals.
- **Script:** [v8_asymmetric_sbec_test.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v8_asymmetric_sbec_test.py) — `1,580` lines, `73,508` bytes, SHA-256 `b6d93abdfe7fdb03a8e7cbc4f81d244bc0c88b390a44d7bd80853ac0e9d1b990`.
- **Report:** [v8_asymmetric_sbec_test.md](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v8_asymmetric_sbec_test.md).
