# V11 Track 2 (Wall 1B): Condition (B) on $p \in [4/3, 2)$ — Kernel Majorization, Strip Normality, Derivative-Killer Certificates, First-Order Windows, Sherman–Morrison (B1) Reduction, and the Holden Obstruction

**Author:** `nc-operator-prover` (`#458` Track 2, updated by `#477`, `#479`, `#481`, `#488`)
**Companion script:** [v11_condB_and_strip_normality.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_condB_and_strip_normality.py). It has `1260` lines, `63098` bytes, `39` top-level defs, `58` total functions and `21042` AST nodes, with `0` unused locals/args, `0` unused imports and `0` forbidden imports. It uses only stdlib + `numpy`/`scipy`/`mpmath`/`sympy`. SHA-256 `15f2322681240db47a17fa07e3226f08ea762f3bca7558a921c63e853736bd23`.
**Fresh run:** `python3 -B -u -W default` gives **EXIT CODE 0** with `0` stderr bytes. Output: `ALL SUITES 0-7 PASSED IN 67.86s.`
**Scope:** No edits to `/Users/marcio/Downloads/Core Rank`, to any frozen V1–V9 file, to any published `v10_*` file, or to any peer `v11_*` file. No git or remote operations.
**`#478` erratum compliance:** No Category I claim here rests on `v10_p43_attainment_and_condB.md` Thm 2(3) ($\nu = \nu_*^{(4/3)}$) or Thm 4(3) (right-edge exponent, $M_0(a,\cdot) \in L^2(\nu_*)$). At $p = 4/3$, the right-edge continuum point $t = t_+$ is marked **conditional** (§4.3).

---

## 0. Setting and Notation

Fix $p \in [4/3, 2)$. Set $\kappa := \frac{p}{2(p-1)} \in (1, 2]$. Take $\Lambda > 2^{2\kappa-1}$, and let $x_+ = x_+(\Lambda) > 1$ be the top root of $(1+x)^{2\kappa-1} = \Lambda x^{\kappa-1}$. Put $\sigma_+ := x_+^\kappa - x_+^{\kappa-1}$. A real or complex **Holden block** $(D, H)$ has $D = \operatorname{diag}(d_0 = 1, d_1, \dots)$ with $0 < d_j \le 1$, and

$$X := D^{-1/2} H D^{-1/2}, \quad M := D + H, \quad G := D^{1/2} H D^{1/2} = DXD, \quad Q := D^{-1/2} G^{1/2} D^{-1/2},$$
$$M^{2\kappa-1} = \Lambda\, D^{1/2} G^{\kappa-1} D^{1/2} \ \ \text{(Holden)}, \qquad \widehat{E} := D^{-\kappa}(G^\kappa - D G^{\kappa-1} D) D^{-\kappa}.$$

Here $m \ge 2$ is the **number of matrices**. It enters only through $c_r := \frac{m}{m-1}\sigma_+$. An $r$-node RG block $\mathrm{RG}_r$ is a real symmetric Holden block with diagonal charge $\widehat{E} = \sigma_+ (I - \frac{m}{m-1} e_0 e_0^T)$ (the `balance` column of Suite 1B). Lemma 1.1 of `v10_regime1_nc_operator_proof.md` (Category I) gives the **enclosure** $X \preceq x_+ I$, $M \preceq (1+x_+) D$, $G \preceq x_+ D^2$, $Q \preceq \sqrt{x_+} I$. We use two operator kernels.

- **Dual** (Regime I, $p \in [3/2, 2)$; we also run $p = 3/2$ in this mode). Set $Y := D^{\frac12-\kappa} G^{\kappa-\frac12} D^{\frac12-\kappa}$, $P := D^{\kappa-\frac32} G^{\frac32-\kappa} D^{\kappa-\frac32}$, $W_1^{-1} := D^{\kappa-1} M^{2-2\kappa} D^{\kappa-1}$ and
  $$A(t) := \Lambda W_1^{-1} - tP, \qquad K_{\mathrm{op}}(t) := \sigma_+ I - tY + A(t)^{-1}, \qquad S := Q, \qquad t_+ := \sqrt{x_+}.$$
- **Primal** (Regime II, $p \in [4/3, 3/2]$). Set $Z := D^{1-\kappa} G^{\kappa-1} D^{1-\kappa}$, $T_1 := D^{\kappa-\frac32} M^{3-2\kappa} D^{\kappa-\frac32}$, $T_2 := D^{\kappa-2} G^{2-\kappa} D^{\kappa-2}$, $\gamma := \frac{1+t}{\Lambda}$ and
  $$B(t) := T_1 - \gamma T_2, \qquad K_{\mathrm{op}}(t) := \sigma_+ I - tZ + \gamma B(t)^{-1}, \qquad S := X, \qquad t_+ := x_+.$$

We also use the shifted kernel $K_{\mathrm{op}}(t;\delta) := K_{\mathrm{op}}(t) + \delta I$, the function $F_r(t) := \langle e_0, K_{\mathrm{op}}(t)^{-1} e_0\rangle$, and the block decomposition
$$K_{\mathrm{op}}(t) = \begin{pmatrix} k_{00} & b^* \\ b & R_\perp\end{pmatrix}, \qquad \mathrm{(B2)}(t) := (m-1)\,\|R_\perp^{-1} b\|^2$$
(with $b^* = b^T$ on real symmetric $\mathrm{RG}_r$ blocks). Condition **(B1)** is $c_r F_r \to 1$ (equivalently $1 - c_r F_r(0) \to 0$). Condition **(B2)** is $\mathrm{(B2)} \le 1$. Let $t_k$ be the eigenvalues of $S$ with unit eigenvectors $v_k$. Put $\nu_{r,k} := |v_{k,0}|^2$ and $\rho_r := (m-1)\sum_{j \ge 1} d_j^{2\kappa}$.

### Epistemic Status Ledger

| Category | Claims | Anchor |
|---|---|---|
| **I. Proved analytically / exact symbolic (unconditional)** | **Thm 1:** floor bounds $A(t) \succeq x_+^{1-\kappa}$, $\frac{\Lambda}{1+t}B(t) \succeq x_+^{1-\kappa}$ on $[0,t_+]$ for all $p \in [4/3,2)$, with no Condition (A). Consequences: $J(t) \succ 0$, $K_{\mathrm{op}}(t) \succeq \sigma_+ I - \widehat E$, and on $\mathrm{RG}_r$: $K_{\mathrm{op}}(t) \succeq c_r e_0e_0^T \succeq 0$ on $[0,t_+]$, $K_{\mathrm{op}}(t) \succ 0$ and $0 < c_rF_r(t) < 1$ on $[0,t_+]\setminus\operatorname{spec}S$, and at $t_k \in \operatorname{spec}S$, $K_{\mathrm{op}}(t_k) \succ 0 \iff$ $t_k$ is simple and $v_{k,0} \neq 0$, in which case $c_r F_r(t_k) = 1$ and $K_{\mathrm{op}}(t_k)^{-1} e_0 = D^\kappa v_k/(c_r v_{k,0})$. **Thm 2:** uniform Lipschitz bound and global $\delta>0$ strip normality on $[0,t_+]$. **Thm 3:** derivative-killer identity, Norm–Variance identity, eigenvector form of (B2), Spectral Sum Rule (all-$p$ algebra). **Thm 4:** exact $\mathbb{Z}$-coefficient certificates at $p = 4/3$ and $p = 3/2$ (interior, edges, corners, 2D domination, corner $c_2$). These give strict (B2) $<1$ at every eigenvalue of every irreducible $\mathrm{RG}_r$, $\rho_r<1$, continuum (B2) $<1$ on $[0,t_+)$ under (B1), and at $p = 3/2$ also the right edge $t = t_+$ via `p32_joint_bridge_report.md` Thm 1.1(3). **Thm 5:** exact first-order killer identities, explicit windows $t<t_*^D$, $t<t_*^P$, and exact Dual and Primal RG-eigenvector identities (both the vector formulas and the $G$- and $M^{2\kappa}$/$M^{2\kappa+1}$-quadratic forms). **Thm 6:** Sherman–Morrison identity $1-c_rF_r = (1+c_r\phi_r)^{-1}$ with $\phi_r = \langle g_t, J g_t\rangle$, and exact $D$-weighted lower bounds $D^\kappa J_D(t) D^\kappa \succeq \beta_D(t) I$ and $D^\kappa J_P(t) D^\kappa \succeq \beta_P(t) I$ for **all** complex Holden blocks, reducing (B1) to spectral filling. **Thm 7(1):** sharpness of both windows and both $J$-bounds on the $1\times1$ block, plus the exact all-$\kappa$ corner weights. | §§1–7; Suites 1A, 2, 3, 4A, 5, 6, 7A |
| **II. High-precision certified (40–70 dps) & conditional claims** | Suite 1B/1C, 4B, and 6 (70 dps) certifications across all `63` RG blocks (`min eig(DkJDk)/bnd` $\ge$ `1.360898`). Thm 4(3)(c) right edge $t = t_+$ at $p = 4/3$ is **conditional** on $M_0^{(4/3)}(a,\cdot)\in L^2(\nu_*^{(4/3)})$ (`#478`). | Suites 1B, 1C, 4B, 6 |
| **III. Numerical evidence** | Thm 7(2): the universal corner killer $\mathcal M(t; t+c_{10}, c_2^{\mathrm{corner}}(\kappa,x_+))$ is positive on all `63` RG blocks at every grid $t$ and every RG eigenvector for all 7 anchors. It fails on non-Holden $3\times3$ blocks at $p = 7/4, 5/3, 1.55, 7/5$. | Suite 7B |
| **IV. Open (Wall 1B frontier)** | An analytic proof of (B2) $\le 1$ on $t \in [t_*, t_+]$ for $p \in (4/3,2)\setminus\{3/2\}$. This needs Holden structure (Thm 7(2)); the Dual Regime-I eigenvalues already lie inside the window. Also open: $e_0$-cyclicity of $S$ at general $p \in (4/3,2)\setminus\{3/2\}$, (B1) spectral filling $\sum_k \nu_{r,k}(t_k-t)^{-2}\to\infty$ for general $p$, and right-edge $L^2(\nu_*)$ integrability at $p=4/3$ (handed to `@p32-continuum`). | §8 |

---

## 1. Theorem 1 — Unconditional Kernel Majorization on $[0, t_+]$ (Suite 1)

> **Theorem 1 (Category I).** Let $p \in [4/3, 2)$ and let $(D,H)$ be any complex Holden block.
> 1. **(Floors.)** For every $t \in [0, t_+]$: in Dual mode $A(t) \succeq x_+^{1-\kappa}(1 + x_+ - t\sqrt{x_+})\, I \succeq x_+^{1-\kappa} I$, and in Primal mode $\frac{\Lambda}{1+t} B(t) \succeq x_+^{1-\kappa} I$.
> 2. **(1-square majorization.)** $K_{\mathrm{op}}(t) - (\sigma_+ I - \widehat{E}) = D^{-\kappa}(S - tI)\, J(t)^{-1} (S - tI) D^{-\kappa}$. Here $J_D(t) = F_D^{-*} D^{-\kappa} A(t) D^{-\kappa} F_D^{-1}$ with $F_D := D^{1/2} G^{1/2} D^{-3/2}$ and $F_D^{-*} := (F_D^{-1})^*$. Equivalently, $J_D(t) = D^{-1/2}(G^{-1/2}D + G^{1/2}D^{-1} - tI) G^{\frac12-\kappa} D^{-1/2}$. In Primal mode, $J_P(t) = (I + X) G^{-\kappa}(I+X) - (1+t) D^{-1} G^{1-\kappa} D^{-1}$. Both satisfy $J(t) \succ 0$ (quantitatively, Thm 6(2)). Hence $K_{\mathrm{op}}(t) \succeq \sigma_+ I - \widehat{E}$ on $[0, t_+]$, with no Condition (A).
> 3. **(RG consequences.)** On $\mathrm{RG}_r$: $K_{\mathrm{op}}(t) = c_r e_0 e_0^T + D^{-\kappa}(S - tI) J(t)^{-1} (S - tI) D^{-\kappa} \succeq c_r e_0 e_0^T \succeq 0$ unconditionally on $[0, t_+]$. On $[0, t_+] \setminus \operatorname{spec} S$, $K_{\mathrm{op}}(t) \succ 0$ and $0 < c_r F_r(t) < 1$ unconditionally. At $t_k \in \operatorname{spec} S$, $K_{\mathrm{op}}(t_k) \succ 0 \iff t_k$ is simple and $v_{k,0} \neq 0$ (the $e_0$-cyclicity condition, proved unconditionally for irreducible $\mathrm{RG}_r$ at $p \in \{4/3, 3/2\}$ by `v10_p43_attainment_and_condB.md` Thm 2(1) / Sylvester and V9 Thm 31); whenever this holds, $K_{\mathrm{op}}(t_k)^{-1} e_0 = D^\kappa v_k / (c_r v_{k,0})$ and $c_r F_r(t_k) = 1$.

**Proof.**
1. *Dual.* In Regime I, $2\kappa - 2 \in (0, 1]$. Thm 1(1.4) of `v10_regime1_nc_operator_proof.md` gives $W_1 \preceq (1+x_+)^{2\kappa-2} I$, so $\Lambda W_1^{-1} \succeq \Lambda (1 + x_+)^{2-2\kappa} I$. Next, $G \preceq x_+ D^2$ and $\frac32 - \kappa \in [0, \frac12)$, so Löwner–Heinz gives $G^{\frac32-\kappa} \preceq x_+^{\frac32-\kappa} D^{3-2\kappa}$, i.e. $P \preceq x_+^{\frac32-\kappa} I$. Therefore $A(t) \succeq (\Lambda(1+x_+)^{2-2\kappa} - t x_+^{\frac32-\kappa}) I$. The Suite 1A identity "dual floor" $\Lambda(1+x_+)^{2-2\kappa} = \sqrt{x_+}\,x_+^{\frac32-\kappa} + x_+^{1-\kappa}$ rewrites this as $x_+^{1-\kappa}(1 + x_+ - t\sqrt{x_+})$, which is $\ge x_+^{1-\kappa}$ for $t \le \sqrt{x_+}$.
   *Primal.* In Regime II, $3 - 2\kappa \in [-1, 0]$, so $s \mapsto s^{3-2\kappa}$ is operator antitone. From $M \preceq (1+x_+) D$ we get $T_1 \succeq (1+x_+)^{3-2\kappa} I$. Since $2 - \kappa \in [0, \frac12]$, $T_2 \preceq x_+^{2-\kappa} I$. Hence $\frac{\Lambda}{1+t}B(t) \succeq (\frac{\Lambda (1+x_+)^{3-2\kappa}}{1+t} - x_+^{2-\kappa}) I \succeq (\Lambda(1+x_+)^{2-2\kappa} - x_+^{2-\kappa}) I = x_+^{1-\kappa} I$. The middle step uses $t \le x_+$; the last is the "primal floor" identity of Suite 1A.
2. The 1-square identity is Thm 1(2) of `v10_all_p_upper_proof.md` (Category I, all $p \in (1,2)$, all complex Holden blocks; the zero-inverse Woodbury proof is given there). $J_D$ is a congruence of $A(t) \succ 0$, so $J_D \succ 0$; substituting $M^{2-2\kappa} = M \cdot M^{1-2\kappa} = \Lambda^{-1} M D^{-1/2} G^{1-\kappa} D^{-1/2}$ yields the closed form directly (checked in Suite 6). Self-contained positivity $J_P(t) \succ 0$ follows directly from the quantitative bound of Thm 6(2) below (which depends only on (1) and Holden's equation, independent of `#478`). Given $J \succ 0$, the remainder is a PSD square.
3. On $\mathrm{RG}_r$, $\sigma_+ I - \widehat{E} = c_r e_0 e_0^T$, so (2) gives $K_{\mathrm{op}}(t) = c_r e_0 e_0^T + R(t) \succeq c_r e_0 e_0^T \succeq 0$ on $[0, t_+]$, where $R(t) := D^{-\kappa}(S - tI) J(t)^{-1} (S - tI) D^{-\kappa} \succeq 0$. For $t \in [0, t_+] \setminus \operatorname{spec} S$, $(S - tI)$ is invertible and $J(t) \succ 0$, so $R(t) \succ 0$, hence $K_{\mathrm{op}}(t) = R(t) + c_r e_0 e_0^T \succ c_r e_0 e_0^T$; putting $w := K^{-1/2} e_0$ gives $I - c_r w w^T = K^{-1/2} R(t) K^{-1/2} \succ 0$, so $0 < c_r F_r(t) = c_r \|w\|^2 < 1$. At $t_k \in \operatorname{spec} S$, $K_{\mathrm{op}}(t_k) w = 0 \iff \langle w, c_r e_0 e_0^T w\rangle = 0$ and $\langle w, R(t_k) w\rangle = 0 \iff e_0^T w = 0$ and $(S - t_k I) D^{-\kappa} w = 0$. Since $d_0 = 1$, $e_0^T w = e_0^T D^{-\kappa} w$, so $\ker K_{\mathrm{op}}(t_k) = D^\kappa (\ker(S - t_k I) \cap e_0^\perp)$. This is trivial **iff** $\dim\ker(S - t_k I) = 1$ and $v_{k,0} \neq 0$. Whenever $K_{\mathrm{op}}(t_k) \succ 0$, the square term $R(t_k)$ annihilates $D^\kappa v_k$, giving $K_{\mathrm{op}}(t_k) D^\kappa v_k = c_r v_{k,0} e_0$, hence $K_{\mathrm{op}}(t_k)^{-1} e_0 = D^\kappa v_k / (c_r v_{k,0})$ and $c_r F_r(t_k) = (D^\kappa v_k)_0 / v_{k,0} = 1$. $\square$

**Suite 1A.** All 5 symbolic constants reduce identically: `dual floor`, `primal floor`, `ceiling`, `dual window`, `primal window` `== 0`. Suite 1A also certifies the two corner-weight identities of Thm 7(1).
**Suite 1B (40 dps, all `63` RG blocks, 25-point grid plus every $t_k$).** Across the 20 $(p,\mathrm{mode},m)$ groups:
- $\min \operatorname{eig}(K - c_r e_0e_0^T)/\sigma_+ \ge$ `-2.864e-40`, i.e. zero up to working precision.
- $\min \operatorname{eig} K/\sigma_+ \ge$ `1.2594e-01`.
- $\max(c_rF_r - 1) \le$ `+1.38e-40` and $\max|c_rF_r(t_k) - 1| \le$ `1.38e-40`.
- Floor margin $\ge$ `+2.1101e-01`.
- RG charge `balance` $\le$ `4.2e-27`.

**Suite 1C (float64, general complex non-RG Holden blocks).** Minimum eigenvalue of $K - (\sigma_+ - \widehat E)$ divided by $\sigma_+$ is $\ge$ `-2.303e-15`, and the 1-square relative error is $\le$ `1.31e-14`. Note `max delta_req/sig` up to `1.4129e+00`: on non-RG blocks $\widehat E$ can exceed $\sigma_+$. Majorization by $\sigma_+ I - \widehat E$ still holds.

## 2. Theorem 2 — Global $\delta > 0$ Strip Normality (Suite 2)

> **Theorem 2 (Category I).** Put $L_p := 2x_+^{\kappa-\frac12}$ (Dual) or $L_p := x_+^{\kappa-1} + \Lambda x_+^{2\kappa-2}$ (Primal). For every Holden block, $t \in [0,t_+]$ and $|y| \le \delta/(2L_p)$:
> - $\|K_{\mathrm{op}}(t+iy) - K_{\mathrm{op}}(t)\| \le L_p |y|$;
> - on $\mathrm{RG}_r$, $\operatorname{Re} K_{\mathrm{op}}(t+iy;\delta) \succeq (\delta - L_p|y|) I \succeq \frac{\delta}{2} I$.
>
> Thus $\{c_r F_r(\cdot;\delta)\}_r$ is uniformly bounded and holomorphic on the strip $[0,t_+] \times (-\frac{\delta}{2L_p}, \frac{\delta}{2L_p})$. By Montel it is a normal family, unconditionally on all of $p \in [4/3,2)$.

**Proof.** *Dual.* $K(t+iy) - K(t) = -iyY + A(z)^{-1}(iyP)A(t)^{-1}$. We have $\operatorname{Re}A(z) = A(t) \succeq x_+^{1-\kappa}$ by Thm 1(1), so $\|A(z)^{-1}\|, \|A(t)^{-1}\| \le x_+^{\kappa-1}$. Löwner–Heinz gives $\|Y\| \le x_+^{\kappa-\frac12}$ and $\|P\| \le x_+^{\frac32-\kappa}$. Hence the difference is at most $|y|(x_+^{\kappa-\frac12} + x_+^{\frac32-\kappa}x_+^{2\kappa-2}) = L_p|y|$.
*Primal.* This is the complex Lipschitz bound of `v10_p43_attainment_and_condB.md` Thm 3(2), unaffected by `#478`. There it was global only under the hypothesis $K_{\mathrm{op},t}(0) \succeq 0$, which Thm 1(3) now supplies unconditionally.
*Strip.* By Thm 1(3), $K(t;\delta) \succeq \delta I$ on $\mathrm{RG}_r$. Hermitian parts satisfy $\operatorname{Re}K(z;\delta) \succeq K(t;\delta) - \|K(z) - K(t)\| I$. A matrix with $\operatorname{Re} K \succeq \frac{\delta}{2}$ has $|\langle e_0, K^{-1}e_0\rangle| \le 2/\delta$. $\square$

**Suite 2 (40 dps, 14 cases, $\delta/\sigma_+ \in \{0.01, 0.1, 1\}$, $|y| \le \delta/(2L_p)$).**
- max Lip ratio $\le$ `0.228768`;
- $\min \operatorname{Re}K/(\delta - L|y|) \ge$ `1.648092`;
- $\min \operatorname{Re}K/(\delta/2) \ge$ `2.472038`.

## 3. Theorem 3 — Derivative-Killer, Norm–Variance, Eigenvector (B2), Sum Rule (Suite 3)

> **Theorem 3 (Category I, all $p \in [4/3,2)$).** Let $u := K_{\mathrm{op}}(t)^{-1}e_0$, and for constants $c_1, c_2$ define
> $$\mathcal{M}(t; c_1, c_2) := (K_{\mathrm{op}} - \sigma_+ I) - c_1 K'_{\mathrm{op}} + c_2(2K'_{\mathrm{op}}K_{\mathrm{op}}^{-1}K'_{\mathrm{op}} - K''_{\mathrm{op}}).$$
> 1. **(Derivative-killer identity.)** $\langle u, \mathcal{M} u\rangle = \langle u, (K_{\mathrm{op}} - \sigma_+)u\rangle + c_1 F_r' + c_2 F_r''$.
> 2. On $\mathrm{RG}_r$ at any simple eigenvalue $t_k \in (0, t_+)$ of $S$ with $v_{k,0} \neq 0$ (equivalently $K_{\mathrm{op}}(t_k) \succ 0$ by Thm 1(3)), the following hold.
>    - **(Spectral extremality.)** $F_r'(t_k) = 0$ and $F_r''(t_k) \le 0$.
>    - **(Norm–Variance.)** $\langle u, (K_{\mathrm{op}} - \sigma_+)u\rangle = \frac{\sigma_+ u_0^2}{m-1}(1 - \mathrm{(B2)}_k)$.
>    - **(Eigenvector form.)** $\mathrm{(B2)}_k = (m-1)\sum_{j\ge1} d_j^{2\kappa} v_{k,j}^2 / v_{k,0}^2$.
>    - **(Spectral Sum Rule.)** If every $t_k \in \operatorname{spec} S$ is simple with $v_{k,0} \neq 0$, then $\sum_k \nu_{r,k}\,\mathrm{(B2)}_k = \rho_r$.
> 3. **(Reduction.)** For any $c_2 \ge 0$, if every $t_k \in (0, t_+)$ is simple with $v_{k,0} \neq 0$ and $\langle u, \mathcal{M}(t_k; c_1, c_2)u\rangle > 0$ at every $t_k$, then $\mathrm{(B2)}_k < 1$ for all $k$, and $\rho_r < 1$.

**Proof.**
1. Differentiating $K u = e_0$ gives $F' = -\langle u, K'u\rangle$ and $F'' = \langle u, (2K'K^{-1}K' - K'')u\rangle$.
2. *Extremality.* Since $t_k \in (0, t_+)$ and $K_{\mathrm{op}}(t_k) \succ 0$, $F_r$ is smooth in a neighborhood of $t_k$. By Thm 1(3), $c_r F_r \le 1$ on $[0, t_+]$ with equality at $t_k$, so $t_k$ is an interior maximum, giving $F_r'(t_k) = 0$ and $F_r''(t_k) \le 0$.
   *Norm–Variance.* By Thm 1(3), $u = D^\kappa v_k/(c_rv_{k,0})$, so $u_0 = 1/c_r$ and $\langle u, Ku\rangle = u_0 = c_r u_0^2$. Using $c_r - \sigma_+ = \frac{\sigma_+}{m-1}$ and $\|u_\perp\|^2/u_0^2 = \mathrm{(B2)}_k/(m-1)$ (block elimination $u_\perp = -u_0R_\perp^{-1}b$), we get $\langle u,(K-\sigma_+)u\rangle = u_0^2(c_r - \sigma_+) - \sigma_+\|u_\perp\|^2$, which gives the formula.
   *Eigenvector form.* Substitute $u_j = d_j^\kappa v_{k,j}/(c_rv_{k,0})$.
   *Sum rule.* Use $\sum_k v_{k,j}^2 = 1$.
3. By (1) and (2), $\langle u,(K-\sigma_+)u\rangle = \langle u,\mathcal{M}u\rangle - c_2F''(t_k) \ge \langle u,\mathcal{M}u\rangle > 0$ (for $c_2 \ge 0$). Then $\rho_r = \sum_k \nu_{r,k}\mathrm{(B2)}_k < \sum_k \nu_{r,k} = 1$. $\square$

**Suite 3 (40 dps, all 20 groups).**
- `DK id err` $\le$ `2.3e-25` (4th-order finite differences);
- $\max|F_1(t_k)| \le$ `5.1e-39` and $\max F_2(t_k) \le$ `-1.471e-21`;
- `NV err` $\le$ `2.1e-39`, `B2 eig err` $\le$ `7.8e-40`, `sum-rule err` $\le$ `2.2e-42`;
- $\max\mathrm{(B2)}_k \le$ `0.238387` and $\max\rho_r \le$ `0.003407`.

---

## 4. Theorem 4 — Exact Anchor Certificates at $p = 4/3$ and $p = 3/2$ (Suite 4)

**Commutative reduction at the anchors.** At $p = 4/3$ ($\kappa = 2$, Primal), $T_2 = I$, $T_1 = D^{1/2}M^{-1}D^{1/2} = (I+X)^{-1}$ and $Z = X$. At $p = 3/2$ ($\kappa = \frac32$, Dual), $P = I$, $W_1^{-1} = (I+X)^{-1}$ and $Y = X$. These identities hold for **any** $(D,H)$. So $K_{\mathrm{op}}(t) = \mathcal{K}(t, X)$ is a scalar function of the single operator $X$, with $\operatorname{spec}X \subset [0, y_{\max}]$ ($y_{\max} = x_+$) by the enclosure. Writing $a := x_+$ at $p = 4/3$ and $a := \sqrt{x_+}$ at $p = 3/2$, the scalar kernels are
$$\mathcal K^{(4/3)}(x,y) = \sigma_+ - xy + \frac{a(1+x)(1+y)}{(1+a)^3 - a(1+x)(1+y)}, \qquad \mathcal K^{(3/2)}(x,y) = \sigma_+ - xy + \frac{a(1+y)}{(1+a^2)^2 - a x (1+y)}.$$
Here $x = t \in [0, a]$ and $y \in [0, y_{\max}]$, with $y_{\max} = a$ resp. $a^2$. The operator $\mathcal M(t;c_1,c_2)$ is then the scalar function $\mathcal M(x, y)$ evaluated at $y = X$.

> **Theorem 4.**
> 1. **(Exact certificates; Category I.)** Take $c_1(x) = x + c_{10}$ with $c_{10} = \frac{1}{3a^2}$ ($p = 4/3$) or $\frac{1}{4a^2}$ ($p = 3/2$). Take $c_2 = \frac{a^3}{2(3a^2-1)}$ ($p = 4/3$) or $\frac{a^4(a^2-1)}{2(3a^6-3a^2+1)}$ ($p = 3/2$). Then $\mathcal{M}(x, y) > 0$ on $[0, a] \times [0, y_{\max}] \setminus \{(a, y_{\max})\}$. This is the closed rectangle minus the single corner, where $\mathcal K(a, y_{\max}) = 0$.
> 2. **(2D domination; Category I.)** $C_0(a)\,\mathcal{K}(x,y) \ge \mathcal{K}(a,y)$ on the rectangle, with $C_0 = \mathcal K(a,0)/\mathcal K(0,0)$ given verbatim in Suite 4A.
> 3. **(Consequences.)**
>    - **(a; Category I, all $r$, all $m\ge2$.)** On every **irreducible** $\mathrm{RG}_r$ at $p \in \{4/3,3/2\}$: $\mathcal M(t_k) \succ 0$, $\mathrm{(B2)}_k < 1$ strictly, and $\rho_r < 1$.
>    - **(b; Category I.)** Continuum (B2) $<1$ strictly at every $t \in [0, t_+)$ where $c F \le 1$ on $[0, t_+)$, $c F(t) = 1$, $F'(t) = 0$, and $F''(t) \le 0$ (in particular, wherever exact (B1) $c F \equiv 1$ holds on $[0, t_+)$).
>    - **(c) Right edge $t = t_+$.** At $p = 4/3$ this is **conditional** on $M_0^{(4/3)}(a,\cdot) \in L^2(\nu_*^{(4/3)})$, which is open after `#478`. At $p = 3/2$ the required integrability $\int \mathcal K(a,y)^{-2}\,d\nu_*(y) < \infty$ is supplied by `p32_joint_bridge_report.md` Thm 1.1(3) (Fatou + Vitali, relying on V7 Thm 1.2 existence of $\eta_\Lambda$). It does not use `v10_p43` Thm 2(3)/4(3), so it is Category I via that cited source.

**Proof of (1).** Substitute $a = 1+t$ with $t>0$, $x = \frac{a u}{1+u}$ and $y = \frac{y_{\max} v}{1+v}$ with $u,v \ge 0$, and clear denominators. Edge slices use $u\to\infty$ (i.e. $x = a$), $u = 0$, $v = 0$ or $v \to \infty$. This yields polynomials in $\mathbb{Z}[t,u,v]$. Here $P_M$ is the cleared numerator of $\mathcal M$; its denominator is a positive power of $\mathcal K S$ times $S$, where $S$ is the resolvent denominator. Signs:
- **$p = 3/2$:** **every** slice has zero negative coefficients, and each contains a positive pure-$t$ monomial, so strict positivity holds for $t>0$.
- **$p = 4/3$, interior and right edge:** the only negative coefficients sit in the $v^1$ coefficient $C_1(t,u)$. Meanwhile $C_0, C_2, C_3, \dots$ have nonnegative coefficients, and $4C_0C_2 - C_1^2$ has **no** negative coefficient. So $C_0 + C_1 v + C_2 v^2 \ge (\sqrt{C_0} - \sqrt{C_2}\,v)^2 \ge 0$ for $v\ge0$. $C_0$ and $C_3$ carry positive pure-$t$ monomials (checked directly on `cps[0]` and `cps[3]` in Suite 4A), which gives strict positivity for both $v = 0$ and $v > 0$.

The three non-singular corners are certified separately as univariate positive polynomials in $t$. The edges $\mathcal{K}(x, y_{\max})$ and $\mathcal K(a, y)$ factor as perfect squares over a positive denominator, so the only zero of $\mathcal K$ on the closed rectangle is the corner $(a, y_{\max})$. The corner weight $c_2 = \sigma_+/D_2(a, y_{\max}^-)$, with $D_2 := 2\mathcal K_x^2/\mathcal K - \mathcal K_{xx}$, is recomputed by SymPy and matches the certificate $c_2$.

**Proof of (2).** The cleared numerator and denominator of $C_0\mathcal K(x,y) - \mathcal K(a,y)$ have no negative coefficients, both in the interior and on $y = y_{\max}$.

**Proof of (3).**
- **(a)** On every irreducible $\mathrm{RG}_r$ at $p \in \{4/3, 3/2\}$, every eigenvalue satisfies $t_k \in (0, t_+)$ and is simple with $v_{k,0} \neq 0$ unconditionally (`v10_p43_attainment_and_condB.md` Thm 2(1) / Sylvester and V9 Thm 31). Since $\mathcal M(t_k) = \mathcal M(t_k, X)$ and $t_k < t_+$, $\operatorname{spec}X \subset [0, y_{\max}]$ avoids the corner, so $\mathcal M(t_k) \succ 0$. Thm 3(3) (with $c_2 > 0$) then gives the result.
- **(b)** Since $t < t_+$, $\min_{y \in [0, y_{\max}]} \mathcal K(t, y) > 0$, so $\langle u, \mathcal M u\rangle = \int \mathcal M(t,y)\mathcal K(t,y)^{-2}d\nu(y) > 0$ is finite; using $c F(t) = 1$, $F'(t) = 0$, $F''(t) \le 0$, and $c_2 > 0$ in Thm 3(1)–(2) gives $\mathrm{(B2)}(t) < 1$.
- **(c)** At $t = t_+$, the integrand $\mathcal K(a,y)^{-2}$ is singular as $y\uparrow y_{\max}$. Passing to the limit needs exactly $\mathcal K(a,\cdot)^{-1} \in L^2(\nu_*)$ (dominated convergence); (2) only transfers this bound inward. $\square$

**Suite 4A (exact `Poly` over `ZZ`).**

| Slice | $p = 4/3$: $P_M$ / $\mathcal K S$ / $S$ | $p = 3/2$: $P_M$ / $\mathcal K S$ / $S$ |
|---|---|---|
| interior | `+707/-10` (all in $v^1$; $4C_0C_2 - C_1^2$ `+395/-0`) / `+36/-0` / `+15/-0` | `+1046/-0` / `+48/-0` / `+18/-0` |
| right edge $x = t_+$ | `+63/-10` ($4C_0C_2-C_1^2$ `+35/-0`) / `+6/-0` / `+7/-0` | `+109/-0` / `+8/-0` / `+8/-0` |
| $x = 0$ | `+135/-0` / `+18/-0` / `+8/-0` | `+198/-0` / `+24/-0` / `+10/-0` |
| $y = 0$ | `+101/-0` / `+18/-0` / `+8/-0` | `+150/-0` / `+24/-0` / `+10/-0` |
| $y = y_{\max}$ | `+75/-0` / `+6/-0` / `+7/-0` | `+105/-0` / `+8/-0` / `+8/-0` |
| corner $(0,0)$ | `+17/-0` / `+6/-0` / `+4/-0` | `+25/-0` / `+8/-0` / `+5/-0` |
| corner $(0,y_{\max})$ | `+20/-0` / `+6/-0` / `+4/-0` | `+29/-0` / `+8/-0` / `+5/-0` |
| corner $(t_+,0)$ | `+16/-0` / `+6/-0` / `+4/-0` | `+25/-0` / `+8/-0` / `+5/-0` |
| 2D domination (interior; $y = y_{\max}$) | num `+92/-0`, den `+62/-0`; num `+12/-0`, den `+19/-0` | num `+130/-0`, den `+94/-0`; num `+18/-0`, den `+28/-0` |

Exact corner data:
- $p = 4/3$: $D_2(t_+, y_{\max}^-) = \frac{2(a-1)(3a^2-1)}{a^2}$, $C_0 = \frac{a^2(a^3+3a^2+2a+1)}{(a^2+a+1)(a^3+2a^2-a-1)}$.
- $p = 3/2$: $D_2 = \frac{2(3a^6-3a^2+1)}{a^3}$, $C_0 = \frac{a^4(a^2+1)^2}{(a^2-a+1)(a^2+a+1)(a^4+a^2-1)}$.
- In both cases $\mathcal K(t_+, y_{\max}) = 0$.

**Suite 4B (40 dps, anchors, $m \in \{2,10,50\}$, $r = 2..5$).**
- $p=4/3$: $\min\operatorname{eig}\mathcal M(\text{grid})/\sigma_+ \ge$ `3.954361e-03` and $\min\operatorname{eig}\mathcal M(t_k)/\sigma_+ \ge$ `1.261267e-02`.
- $p=3/2$: these are $\ge$ `1.905780e-02` and $\ge$ `1.983406e-02`.
- All groups: $\max\mathrm{(B2)}_k \le$ `0.238387` and $\max\rho_r \le$ `0.003407`.

---

## 5. Theorem 5 — Exact First-Order Killers, Explicit Windows, RG-Eigenvector Identities (Suite 5)

> **Theorem 5 (Category I, all $p \in [4/3, 2)$, all Holden blocks).**
> 1. **(First-order killer identities.)**
>    - Dual: $K_{\mathrm{op}}(t) - \sigma_+ I - tK'_{\mathrm{op}}(t) = A(t)^{-1}(\Lambda W_1^{-1} - 2tP)A(t)^{-1}$. The $Y$ terms cancel.
>    - Primal: $K_{\mathrm{op}}(t) - \sigma_+ I - tK'_{\mathrm{op}}(t) = \Lambda^{-1}B(t)^{-1}(T_1 - \frac{(1+t)^2}{\Lambda}T_2)B(t)^{-1}$. The $Z$ terms cancel.
> 2. **(Windows.)**
>    - $\Lambda W_1^{-1} - 2tP \succeq x_+^{1-\kappa}(1 + x_+ - 2t\sqrt{x_+}) I \succ 0$ for $t < t_*^D := \frac{1+x_+}{2\sqrt{x_+}}$.
>    - $T_1 - \frac{(1+t)^2}{\Lambda}T_2 \succeq ((1+x_+)^{3-2\kappa} - \frac{(1+t)^2}{\Lambda}x_+^{2-\kappa}) I \succ 0$ for $t < t_*^P := \frac{1+x_+}{\sqrt{x_+}} - 1$.
>
>    Consequently, on $\mathrm{RG}_r$, every $t_k < t_*$ satisfies $\mathrm{(B2)}_k < 1$. In the continuum, (B2)$(t)<1$ at every $t<t_*$ where (B1) and $F'(t) = 0$ hold.
> 3. **(Exact RG-eigenvector identities.)** Let $S v_k = t_k v_k$.
>    - Dual: $A(t_k)^{-1}D^\kappa v_k = D^{\frac32-\kappa}G^{\kappa-1}D^{\frac12}v_k$, and
>      $$c_rv_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2 = \tfrac{1}{\Lambda}\langle v_k, M^{2\kappa}v_k\rangle - 2t_k\langle D^{\frac12}v_k, G^{\kappa-\frac12}D^{\frac12}v_k\rangle.$$
>    - Primal: $\frac{1+t_k}{\Lambda}B(t_k)^{-1}D^\kappa v_k = D^{2-\kappa}G^{\kappa-1}v_k$, and
>      $$c_rv_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2 = \frac{\langle D^{-\frac12}v_k, M^{2\kappa+1}D^{-\frac12}v_k\rangle}{\Lambda(1+t_k)^2} - \langle v_k, G^\kappa v_k\rangle.$$
>
>    By Thm 3(2), the left side equals exactly $\frac{\sigma_+ v_{k,0}^2}{m-1}\,(1-\mathrm{(B2)}_k)$. So (B2)$_k<1$ **iff** the right side is $>0$. This is a zero-inverse criterion.

**Proof.**
1. *Dual:* $K - \sigma_+ = -tY + A^{-1}$ and $tK' = -tY + tA^{-1}PA^{-1}$. Their difference is $A^{-1}(A - tP)A^{-1}$.
   *Primal:* $tK' = -tZ + \frac{t}{\Lambda}B^{-1}T_1B^{-1}$, so the difference is $\Lambda^{-1}B^{-1}((1+t)B - tT_1)B^{-1}$, and $(1+t)B - tT_1 = T_1 - \frac{(1+t)^2}{\Lambda}T_2$.
2. Use the operator bounds of Thm 1(1). The constants reduce by the Suite 1A identities "dual window" and "primal window": $\Lambda(1+x_+)^{3-2\kappa}x_+^{\kappa-2} = (1+x_+)^2/x_+$. For $u = K^{-1}e_0$ at $t_k$, $F'(t_k) = 0$ gives $\langle u,(K-\sigma_+)u\rangle = \langle u, (K - \sigma_+ - t_kK')u\rangle > 0$. Then apply Thm 3(2).
3. Use Holden in the forms $\Lambda D^{1/2}G^{\kappa-1}D^{1/2} = M^{2\kappa-1}$ and $M = D^{1/2}(I+X)D^{1/2}$.
   *Primal* ($Xv = tv$, $W := D^{2-\kappa}G^{\kappa-1}v$):
   - $T_1W = \Lambda^{-1}D^{\kappa-\frac32}M^2D^{-\frac12}v = \frac{1+t}{\Lambda}D^{\kappa-1}(I+X)Dv$;
   - $T_2W = D^{\kappa-2}Gv = D^{\kappa-1}XDv$.

   Hence $B(t)W = \frac{1+t}{\Lambda}D^{\kappa-1}(I+X-X)Dv = \frac{1+t}{\Lambda}D^\kappa v$.
   *Dual* ($Qv = tv$, i.e. $G^{\frac12}D^{-\frac12}v = tD^{\frac12}v$, and $W := D^{\frac32-\kappa}G^{\kappa-1}D^{\frac12}v$):
   - $\Lambda W_1^{-1}W = D^{\kappa-1}Mv$;
   - $PW = D^{\kappa-\frac32}G^{\frac12}D^{\frac12}v$;
   - $Hv = D^{-\frac12}G^{\frac12}(G^{\frac12}D^{-\frac12}v) = tD^{-\frac12}G^{\frac12}D^{\frac12}v$.

   Hence $A(t)W = D^{\kappa-1}(M - tD^{-\frac12}G^{\frac12}D^{\frac12})v = D^{\kappa-1}Dv = D^\kappa v$.
   *Quadratic identities.* Insert $u = D^\kappa v_k/(c_rv_{k,0})$ (when $t_k$ is simple and $v_{k,0} \neq 0$; the identities themselves hold directly for every unit eigenpair $(t_k, v_k)$ of $S$ on $\mathrm{RG}_r$). Then $u_0 = 1/c_r$ and $c_r^2 v_{k,0}^2 \langle u,(K-\sigma_+)u\rangle = c_rv_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2$. Evaluating $(K - \sigma_+)D^\kappa v_k$ with the closed forms just proved gives:
   - *Dual:* $c_r v_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2 = \langle D^{\frac32}v_k, G^{\kappa-1}D^{\frac12}v_k\rangle - t_k\langle D^{\frac12}v_k, G^{\kappa-\frac12}D^{\frac12}v_k\rangle$. By Holden, $M^{2\kappa} = (D + H) M^{2\kappa-1} = \Lambda (D + H) D^{\frac12} G^{\kappa-1} D^{\frac12}$, and $H v_k = t_k D^{-\frac12} G^{\frac12} D^{\frac12} v_k$ gives $\frac{1}{\Lambda}\langle v_k, M^{2\kappa} v_k\rangle = \langle D^{\frac32} v_k, G^{\kappa-1} D^{\frac12} v_k\rangle + t_k\langle D^{\frac12} v_k, G^{\kappa-\frac12} D^{\frac12} v_k\rangle$. Subtracting $2 t_k\langle D^{\frac12} v_k, G^{\kappa-\frac12} D^{\frac12} v_k\rangle$ produces the displayed Dual $M^{2\kappa}$ identity identically.
   - *Primal:* $c_r v_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2 = \langle D^2 v_k, G^{\kappa-1}v_k\rangle - t_k\langle Dv_k, G^{\kappa-1}Dv_k\rangle$. Equivalently, since $M D^{-\frac12} v_k = (1 + t_k) D^{\frac12} v_k$ and $M^{2\kappa-1} = \Lambda D^{\frac12} G^{\kappa-1} D^{\frac12}$, we have $\frac{1}{\Lambda(1+t_k)^2}\langle D^{-\frac12} v_k, M^{2\kappa+1} D^{-\frac12} v_k\rangle = \frac{1}{\Lambda}\langle D^{\frac12} v_k, M^{2\kappa-1} D^{\frac12} v_k\rangle = \langle D v_k, G^{\kappa-1} D v_k\rangle$; subtracting $\langle v_k, G^\kappa v_k\rangle$ yields $\langle v_k, (D G^{\kappa-1} D - G^\kappa) v_k\rangle = -\langle v_k, D^\kappa \widehat{E} D^\kappa v_k\rangle = c_r v_{k,0}^2 - \sigma_+\|D^\kappa v_k\|^2$ directly from the RG charge equation $G^\kappa - D G^{\kappa-1} D = \sigma_+ D^{2\kappa} - c_r e_0 e_0^T$ (since $d_0 = 1$).

   Both the $G$-forms and the displayed $M^{2\kappa}$/$M^{2\kappa+1}$ forms are therefore proved analytically (Category I) and certified to $\le$ `2.5e-34` in Suite 5 (`eig-id err`). Combined with Thm 3(2), this gives the zero-inverse (B2) criterion. $\square$

**Suite 5 (40 dps, all 20 groups, 41-point grid).**
- Killer identity error $\le$ `2.2e-40`; window floor ratio $\ge$ `1.065681`; eigenvector-identity error $\le$ `2.5e-34` (Dual and Primal).
- **Every** Regime I Dual eigenvalue ($7/4, 5/3, 1.55, 3/2$; $m = 2,10,50$; $r\le5$) lies strictly inside $t<t_*^D$: `#t_k>=t*` $=$ `0` and `1st fail/t+` $=$ `none`. So (B2)$_k<1$ for these blocks follows from the Dual window alone, without the anchor.
- In Regime II Primal at $m = 10, 50$, 1–2 top eigenvalues exceed $t_*^P$ (e.g. `7/5` $m=50$: `2` above $t_*^P/t_+ =$ `0.4524`; first window failure at `0.6750`).
- Example ratios: $t_*/t_+ =$ `0.8774` (`7/4`, $m=2$) down to `0.4032` (3/2 Primal, $m=50$).

## 6. Theorem 6 — Sherman–Morrison Reduction of (B1) (Suite 6)

> **Theorem 6 (Category I, all $p \in [4/3, 2)$).**
> 1. **(Exact Sherman–Morrison reduction.)** On $\mathrm{RG}_r$, for $t \in [0,t_+]\setminus\operatorname{spec}S$, put $g_t := (S-tI)^{-1}e_0$ and $\phi_r(t) := \langle g_t, J(t) g_t\rangle > 0$. Then
>    $$1 - c_rF_r(t) = \frac{1}{1 + c_r\phi_r(t)}.$$
>    Hence (B1) at $t$ $\iff$ $\phi_r(t)\to\infty$.
> 2. **(Sharp $D$-weighted operator lower bounds on $J(t)$ — all complex Holden blocks.)** Put $\beta_D(t) := (1+x_+-t\sqrt{x_+})x_+^{-\kappa} \ge x_+^{-\kappa}$ (Dual, $p \in [3/2, 2)$, $t \in [0, \sqrt{x_+}]$) and $\beta_P(t) := ((1+x_+)^2-(1+t)x_+)x_+^{-\kappa} \ge (1+x_+)x_+^{-\kappa}$ (Primal, $p \in [4/3, 3/2]$, $t \in [0, x_+]$). For **every** complex Hermitian Holden block $(D, H)$ of any size $n \ge 1$ (with no restriction on $d_j > 0$),
>    $$J_D(t) \;\succeq\; \beta_D(t)\, D^{-2\kappa} \quad\text{(Dual)}, \qquad J_P(t) \;\succeq\; \beta_P(t)\, D^{-2\kappa} \quad\text{(Primal)},$$
>    equivalently $D^\kappa J(t) D^\kappa \succeq \beta(t) I \succ 0$. Consequently, on every $\mathrm{RG}_r$ (with $d_{\max} := \max_j d_j$, and $d_{\max} = 1$ under $0 < d_j \le 1$):
>    $$\phi_r(t) \;\ge\; \beta(t)\|D^{-\kappa}g_t\|^2 \;\ge\; \beta(t)\, d_{\max}^{-2\kappa} \sum_k \frac{\nu_{r,k}}{(t_k-t)^2}.$$
>    So (B1) **reduces unconditionally to spectral filling** $\sum_k \nu_{r,k}(t_k - t)^{-2}\to\infty$ across all $p \in [4/3, 2)$.

**Proof.**
1. Write $R := K - c_r e_0e_0^T$. By Thm 1(2) on $\mathrm{RG}_r$, $R = D^{-\kappa}(S-t)J^{-1}(S-t)D^{-\kappa}$, which is positive definite off $\operatorname{spec}S$. Then $\langle e_0, R^{-1}e_0\rangle = \langle (S-t)^{-1}D^\kappa e_0, J (S-t)^{-1}D^\kappa e_0\rangle = \phi_r$, since $D^\kappa e_0 = e_0$. Sherman–Morrison applied to $K = R + c_re_0e_0^T$ gives $F_r = \frac{\phi_r}{1 + c_r\phi_r}$, hence $1 - c_r F_r = (1 + c_r \phi_r)^{-1}$.
2. *Dual ($p \in [3/2, 2)$, $\kappa \in (1, 3/2]$):* Substituting $F_D^{-1} = D^{\frac32} G^{-\frac12} D^{-\frac12}$ and $A(t) = \Lambda D^{\kappa-1} M^{2-2\kappa} D^{\kappa-1} - t D^{\kappa-\frac32} G^{\frac32-\kappa} D^{\kappa-\frac32}$ into $J_D(t) = F_D^{-*} D^{-\kappa} A(t) D^{-\kappa} F_D^{-1}$ gives
   $$J_D(t) = D^{-\frac12}\Big(\Lambda G^{-\frac12} D^{\frac12} M^{2-2\kappa} D^{\frac12} G^{-\frac12} - t G^{\frac12-\kappa}\Big) D^{-\frac12}.$$
   By the Holden enclosure $M \preceq (1+x_+)D$ and operator antitonicity for $2 - 2\kappa \in [-1, 0)$, $M^{2-2\kappa} \succeq (1+x_+)^{2-2\kappa} D^{2-2\kappa}$, so $\Lambda G^{-\frac12} D^{\frac12} M^{2-2\kappa} D^{\frac12} G^{-\frac12} \succeq \Lambda(1+x_+)^{2-2\kappa} G^{-\frac12} D^{3-2\kappa} G^{-\frac12}$. Since $D^2 \succeq x_+^{-1} G$ and $\frac{3-2\kappa}{2} \in [0, \frac12) \subset [0, 1]$, Löwner–Heinz gives $D^{3-2\kappa} \succeq x_+^{\kappa-\frac32} G^{\frac32-\kappa}$, whence $G^{-\frac12} D^{3-2\kappa} G^{-\frac12} \succeq x_+^{\kappa-\frac32} G^{\frac12-\kappa}$. Using $\Lambda(1+x_+)^{2-2\kappa} x_+^{\kappa-\frac32} = (1+x_+)x_+^{-\frac12}$ yields $J_D(t) \succeq ((1+x_+)x_+^{-\frac12} - t) D^{-\frac12} G^{\frac12-\kappa} D^{-\frac12}$. Finally, since $\frac12 - \kappa \in [-1, -\frac12)$ is operator antitone, $G \preceq x_+ D^2 \implies G^{\frac12-\kappa} \succeq x_+^{\frac12-\kappa} D^{1-2\kappa}$; conjugating by $D^{-\frac12}$ gives $J_D(t) \succeq (1+x_+ - t\sqrt{x_+}) x_+^{-\kappa} D^{-2\kappa} = \beta_D(t) D^{-2\kappa}$.
   *Primal ($p \in [4/3, 3/2]$, $\kappa \in [3/2, 2]$):* Put $U := D(I + X) = D^{\frac12} M D^{-\frac12}$ (invertible, with $U^* = (I+X)D = D^{-\frac12} M D^{\frac12}$). Because $M$ commutes with $M^{2\kappa-1} = \Lambda D^{\frac12} G^{\kappa-1} D^{\frac12}$ (Holden), conjugating $[M, D^{\frac12} G^{\kappa-1} D^{\frac12}] = 0$ by $D^{-\frac12}$ gives $U^* G^{\kappa-1} = G^{\kappa-1} U$, hence the exact intertwining identity $U G^{1-\kappa} = G^{1-\kappa} U^*$ (certified in Suite 6). Therefore $W_U := G^{\frac{\kappa-1}{2}} U G^{\frac{1-\kappa}{2}}$ is Hermitian invertible. Using $M^{3-2\kappa} = M M^{1-2\kappa} M = \Lambda^{-1} M D^{-\frac12} G^{1-\kappa} D^{-\frac12} M$ (Holden), we have $\Lambda D^{2-\kappa} T_1 D^{2-\kappa} = U G^{1-\kappa} U^* = G^{\frac{1-\kappa}{2}} W_U^2 G^{\frac{1-\kappa}{2}}$. By Thm 1(1), $T_1 \succeq (1+x_+)^{3-2\kappa} I$ (as $3-2\kappa \in [-1,0]$), and $D^{4-2\kappa} = (D^2)^{2-\kappa} \succeq x_+^{\kappa-2} G^{2-\kappa}$ by Löwner–Heinz (as $2-\kappa \in [0,\frac12]$). Using the Suite 1A identity $\Lambda(1+x_+)^{3-2\kappa} x_+^{\kappa-2} = (1+x_+)^2/x_+$ and conjugating by $G^{\frac{\kappa-1}{2}}$ yields $W_U^2 \succeq \frac{(1+x_+)^2}{x_+} G$, i.e. $G^{-\frac12} W_U^2 G^{-\frac12} \succeq \frac{(1+x_+)^2}{x_+} I$. Setting $Z_U := W_U G^{-\frac12}$, isospectrality of $Z_U Z_U^*$ and $Z_U^* Z_U$ gives $W_U G^{-1} W_U \succeq \frac{(1+x_+)^2}{x_+} I$, so $W_U G^{-1} W_U - (1+t) I \succeq \frac{(1+x_+)^2 - (1+t)x_+}{x_+} I$. Since $D J_P(t) D = U G^{-\kappa} U^* - (1+t) G^{1-\kappa} = G^{\frac{1-\kappa}{2}}(W_U G^{-1} W_U - (1+t) I) G^{\frac{1-\kappa}{2}}$, conjugating by $D^{-1}$ gives $J_P(t) \succeq \frac{(1+x_+)^2 - (1+t)x_+}{x_+} D^{-1} G^{1-\kappa} D^{-1}$. Finally, operator antitonicity for $1 - \kappa \in [-1, -\frac12]$ gives $G^{1-\kappa} \succeq x_+^{1-\kappa} D^{2-2\kappa}$, hence $D^{-1} G^{1-\kappa} D^{-1} \succeq x_+^{1-\kappa} D^{-2\kappa}$ and $J_P(t) \succeq \beta_P(t) D^{-2\kappa}$ (in particular $J_P(t) \succ 0$ self-containedly!).
   The spectral-filling inequality then follows immediately from $\phi_r(t) = \langle D^{-\kappa} g_t, (D^\kappa J(t) D^\kappa) D^{-\kappa} g_t\rangle \ge \beta(t) \|D^{-\kappa} g_t\|^2 \ge \beta(t) d_{\max}^{-2\kappa} \|g_t\|^2$. *(Remark: Holden's equation is genuinely used in both proofs; on Holden-free enclosed blocks $D^\kappa J D^\kappa \succeq \beta I$ fails, and the earlier unweighted claim $J_D \succeq x_+^{-\kappa} I$ is false for small $d_{\min}$ and is withdrawn in favor of the sharp $D$-weighted bound.)* $\square$

**Suite 6 (70 dps, all 20 groups, evaluation points at $t=0$, between consecutive eigenvalues, and in $(t_{r-1}, t_+)$).**
- SM error $\le$ `4.5e-72`; relative $|\phi - \langle g,Jg\rangle|/\phi \le$ `1.0e-36`.
- Closed-form / intertwining identity error $\le$ `1.6e-46`. For Primal this is $UG^{1-\kappa} = G^{1-\kappa}U^T$ with $U := D(I+X)$, which follows from Holden.
- $\min\operatorname{eig}(D^\kappa JD^\kappa)/\beta \ge$ `1.360898` and $\min\phi/(\beta\|D^{-\kappa}g\|^2) \ge$ `2.467437`.
- The (B1) gap $1-c_rF_r(0)$ decays super-geometrically in $r$, e.g. `7/4` $m=10$: `4.31e-16, 4.39e-21, 2.46e-25`, and `4/3` $m=2$: `7.52e-05, 2.76e-06, 1.55e-07, 1.17e-08`.

## 7. Theorem 7 — Sharpness and the Holden Obstruction (Suite 7)

> **Theorem 7.**
> 1. **(Category I.)** On the $1\times1$ Holden block $(1, x_+)$, both first-order killers vanish exactly at $t = t_*$ and change sign there, so both windows of Thm 5 are sharp. Both $D$-weighted $J$-bounds of Thm 6(2) hold with equality for all $t$. The exact all-$\kappa$ corner weights are
>    $$c_2^{D}(\kappa,x_+) = \frac{x_+(x_+-1)(2\kappa-1)((2\kappa-1)x_+ - (2\kappa-3))}{2(3(2\kappa-1)^2x_+^3 - 3(4\kappa^2-8\kappa+3)x_+^2 - 16\kappa(\kappa-1)x_+ + 16(\kappa-1)^2)},$$
>    $$c_2^{P}(\kappa,x_+) = \frac{x_+^2(x_+^2-1)(\kappa-1)((\kappa-1)x_+ - (\kappa-2))}{2(3(\kappa-1)^2x_+^4 - 3(\kappa-1)(\kappa-2)x_+^3 - \kappa(3\kappa-4)x_+^2 + 2(\kappa-1)(\kappa-2)x_+ + (\kappa-1)^2)}.$$
>    These are equal to $\sigma_+/D_2(t_+,x_+^-)$ (Taylor limit). They reduce **exactly** to the anchor certificate weights at $\kappa=\frac32$ ($x_+=a^2$) and $\kappa=2$ ($x_+=a$) (Suite 1A, `== 0`).
> 2. **(Category III.)** Take the universal killer $\mathcal M(t; t + c_{10}, c_2^{\mathrm{corner}})$, with $c_{10} = \frac{1}{4x_+}$ (Dual) or $\frac{1}{3x_+^2}$ (Primal).
>    - It is positive definite on **all `63` RG blocks** for every grid $t\in[0,t_+]$, and positive on every RG eigenvector $u_k$, at all seven anchors.
>    - On non-Holden $3\times3$ blocks satisfying the enclosure (and $K\succ0$), it fails at the non-anchor exponents $p \in \{7/4, 5/3, 1.55, 7/5\}$. At the anchors no violation is found, consistent with the commutative reduction of §4.
>
>    So at non-anchor $p$, Holden equality on $B = \mathrm{RG}_r$ is genuinely load-bearing for any second-order killer proof.

**Suite 7A (40 dps).**
- killer$(t_*)/\sigma_+ \in$ [`-1.10e-40`, `+1.91e-40`];
- killer$(t_*(1-10^{-3}))/\sigma_+ \ge$ `+3.7470e-03` and killer$(t_*(1+10^{-3}))/\sigma_+ \le$ `-3.7563e-03`;
- $\max|J/\beta - 1| \le$ `3.4e-41`.

**Suite 7B (float64, seeded `1107`, 300 non-Holden trials per $p$).**

| $p$ | mode | RG min eig $\mathcal M/\sigma_+$ | RG min $\langle u_k,\mathcal Mu_k\rangle$ | non-Holden $3\times3$ min eig $\mathcal M/\sigma_+$ | status |
|---|---|---|---|---|---|
| 7/4 | D | `+1.1107e-01` | `+1.1111e-01` | `-2.7107e-01` | Holden required |
| 5/3 | D | `+2.0391e-02` | `+2.0408e-02` | `-7.9564e-01` | Holden required |
| 1.55 | D | `+1.9920e-02` | `+2.0366e-02` | `-9.7963e-01` | Holden required |
| 3/2 | D | `+1.9058e-02` | `+2.0260e-02` | `+2.1934e-01` | anchor: no viol. |
| 3/2 | P | `+1.0432e-02` | `+1.9875e-02` | `+2.9285e-01` | anchor: no viol. |
| 7/5 | P | `+8.7679e-03` | `+1.8189e-02` | `-1.2282e+00` | Holden required |
| 4/3 | P | `+3.9544e-03` | `+1.5696e-02` | `+2.4340e-01` | anchor: no viol. |

## 8. What Remains Open (Category IV) and Hand-Offs

1. **Wall 1B core.** An analytic proof of $\langle u_k, \mathcal M(t_k)u_k\rangle>0$ (or any route to (B2)$_k<1$) for Regime II Primal eigenvalues $t_k\in[t_*^P, t_+)$ at $p\in(4/3,3/2)$, and for the continuum on $[t_*, t_+)$ at all non-anchor $p$. Theorem 5(3) reduces this to a **zero-inverse scalar inequality** on the eigenvector $v_k$:
   $$\langle D^2 v_k, G^{\kappa-1}v_k\rangle \;>\; t_k\,\langle Dv_k, G^{\kappa-1}Dv_k\rangle \quad\text{(Primal; equivalently } \langle D^{-\frac12}v_k, M^{2\kappa+1}D^{-\frac12}v_k\rangle > \Lambda(1+t_k)^2\langle v_k, G^\kappa v_k\rangle).$$
   Theorem 7(2) shows that any proof must use Holden on $B$. In Regime I Dual, all tested eigenvalues already lie in the window.
2. **$e_0$-cyclicity of $S$** ($t_k$ simple with $v_{k,0} \neq 0$) and **spectral filling** $\sum_k \nu_{r,k}(t_k - t)^{-2} \to \infty$ (yielding (B1) via Thm 6) for general $p \in (4/3, 2) \setminus \{3/2\}$.
3. **Right-edge $L^2(\nu_*^{(4/3)})$ integrability** at $p=4/3$ (`#478`), assigned to `@p32-continuum` (`v11_p43_boundary_phase_lemma`).
