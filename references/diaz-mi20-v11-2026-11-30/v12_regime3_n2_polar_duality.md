# V12 Grand Slam Track D: Unconditional Global Complex $n = 2$ Capped Duality Across 100% of Regime III ($p \in (1, 4/3]$), All-$p$ Polar-Unitary Domination, and 3-Regime Complex $n = 2, 3$ Polar Certificates

**Deliverables:**
- Verification engine: `v12_regime3_n2_polar_duality.py` (`4197` lines, 100% self-contained: stdlib + `numpy` + `scipy` + `mpmath` + `sympy` only; `0` prior-version module imports; Suite 0 static AST audit: `unused_imports=0`, `unused_args=0`, `unused_locals=0`, `forbidden_refs=0`, `script_sha256=d893d69a0228365f5a4075844b6bf2cca062b64250b817ad271ebe70d56c7cd3`).
- Fresh clean verification command: `python3 -B -u -W default v12_regime3_n2_polar_duality.py`
- Fresh clean run status: **`EXIT=0`**, **`0` stderr bytes (`0` warnings)**, `ALL SUITES (0, 1, 2A, 2B, 3, 4) PASSED 100% IN 421.63s (EXIT=0)!`.
- Compliance: 100% `#478`-compliant (zero reliance on any superseded/retracted intermediate lemma; zero forbidden path/prior-version references).

**Setup & Notation.** Fix $p \in (1, 2)$ and its conjugate exponent $\kappa := \frac{p}{2(p - 1)} \in (1, \infty)$:
- **Regime I:** $p \in (3/2, 2) \iff \kappa \in (1, 3/2)$.
- **Regime II:** $p \in [4/3, 3/2] \iff \kappa \in [3/2, 2]$.
- **Regime III:** $p \in (1, 4/3] \iff \kappa \in [2, \infty)$ (with $\eta := 1/\kappa \in (0, 1/2]$).

Fix $\Lambda > 2^{2\kappa - 1}$ and let $0 < x_- < \frac{\kappa - 1}{\kappa} < 1 < x_+$ denote the two positive scalar Holden roots solving $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$, with $\sigma_+ := x_+^\kappa - x_+^{\kappa - 1} > 0$ and $\sigma_- := x_-^{\kappa - 1} - x_-^\kappa > 0$. An $n \times n$ complex Hermitian **Holden block** $A = (D, H) \in \mathcal{H}_n^{\mathbb{C}}(\Lambda)$ consists of $D = \operatorname{diag}(d_0, d_1, \dots, d_{n-1}) \succ 0$ (normalized by $d_0 = 1 \ge d_1 \ge \dots \ge d_{n-1} > 0$) and complex Hermitian $H \succ 0$ such that $M := D + H \succ 0$ and $G := D^{1/2} H D^{1/2} \succ 0$ obey the Holden fixed-point equation
$$M^{2\kappa - 1} \;=\; \Lambda\, D^{1/2} G^{\kappa - 1} D^{1/2}. \tag{0.1}$$
Define $X := D^{-1/2} H D^{-1/2} \succ 0$, $Q := D^{-1/2} G^{1/2} D^{-1/2} \succ 0$, the charge matrix
$$\widehat{E}(A) \;:=\; D^{-\kappa}\bigl(G^\kappa - D G^{\kappa - 1} D\bigr) D^{-\kappa} \;=\; D^{-\kappa} G^\kappa D^{-\kappa} - D^{1-\kappa} G^{\kappa - 1} D^{1-\kappa}, \tag{0.2}$$
the required cap shift $\delta_{\mathrm{req}}(A) := \max\bigl(0,\; \lambda_{\max}(\widehat{E}(A)) - \sigma_+\bigr) \ge 0$, the shifted barrier $B_A(\delta) := (\sigma_+ + \delta) I_n - \widehat{E}(A)$ (which satisfies $B_A(\delta) \succeq 0$ for all $\delta \ge \delta_{\mathrm{req}}(A)$), and the capped spectral ratio
$$\mathcal{R}_p^{\mathrm{cap}}(A) \;:=\; 1 - \frac{\lambda_{\min}(\widehat{E}(A))}{\sigma_+ + \delta_{\mathrm{req}}(A)} \;=\; \frac{\lambda_{\max}\bigl(B_A(\delta_{\mathrm{req}}(A))\bigr)}{\sigma_+ + \delta_{\mathrm{req}}(A)}. \tag{0.3}$$
For an integer $m \ge 2$, the $r$-node real symmetric RG block $\mathrm{RG}_r$ at $(p, m)$ satisfies $\widehat{E}(\mathrm{RG}_r) = \operatorname{diag}\!\bigl(-\frac{\sigma_+}{m - 1},\, \sigma_+,\, \dots,\, \sigma_+\bigr)$, hence $\delta_{\mathrm{req}}(\mathrm{RG}_r) = 0$ and $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_r) = \frac{m}{m - 1}$; the scalar block $\mathrm{RG}_1$ at multiplier $\Lambda$ has $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1) = 1 + \frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)}$.

---

## 1. Executive Summary & Epistemic Status Ledger

This track completes two foundational pillars of the V12 program:
1. **Unconditional Global Complex $n = 2$ Capped Duality Across 100% of Regime III ($\kappa \in [2, \infty)$, $p \in (1, 4/3]$, ALL $\Lambda > 2^{2\kappa - 1}$):** Paired with signed-off V11 Track 4 ($\kappa \in (1, 2]$, $p \in [4/3, 2)$), this **unconditionally closes Global Complex $n = 2$ Capped Duality across 100% of $p \in (1, 2)$**, proving $\max_{A \in \mathcal{H}_2^{\mathbb{C}}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(A) = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) > \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$ attained uniquely at $\mathrm{RG}_2(\Lambda)$, and completely resolving the V11 Suite 2 mystery (the non-monotonicity of $g = \Delta P/\Delta\alpha - \Delta Q$ at $\kappa > 2$ is purely a vertical asymptote at $\Delta\alpha = 0$ where $\mathcal{B} = \Delta P > 0$, never a second fold).
2. **All-$p \in (1, 2)$, All-$n \ge 1$ Polar-Unitary Domination Theorem, Universal Congruences, & 3-Line Polar Certificate:** Proves unconditionally across ALL $p \in (1, 2)$ and ALL $n \ge 1$ (real or complex Hermitian) that the polar-conjugated operator $\widetilde{G} := U_{\mathrm{pol}}^* G U_{\mathrm{pol}}$ obeys $\widetilde{G} \preceq \frac{x_+}{(1 + x_+)^2} M^2$ and $\widetilde{G}^{1/2} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$ (whereas explicit 60-dps Regime III counterexamples prove raw $G$ and raw $G^{1/2}$ fail!), yielding universal strict positivity of the Dual and Primal kernel inner operators $A(t), J_D(t), B(x), J_P(x) \succ 0$ and the 3-line Polar Certificate valid even when $B_A(\delta_{\mathrm{req}})$ is singular.

| Category | Content |
|---|---|
| **I. Proved analytically (and exact SymPy)** | **Theorem 1 (All-$p \in (1, 2)$, All-$n \ge 1$ Polar-Unitary Domination, Congruences, & 3-Line Polar Certificate — Suite 1A):** Self-contained proof of $X \preceq x_+ I_n$ across all $\kappa > 1$ (Löwner–Heinz on $(1, 2]$ + Furuta on $[2, \infty)$), 4-line Kubo–Ando proof of $\widetilde{G} \preceq \frac{x_+}{(1 + x_+)^2} M^2$ and $\widetilde{G}^{1/2} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$, exact polar intertwining identity, all four universal congruences proving $A(t), J_D(t), B(x), J_P(x) \succ 0$ and exact 1-square majorization on $[0, t_+]$, and the 3-line Polar Certificate including the $\varepsilon \downarrow 0^+$ limit for singular $B_A(\delta_{\mathrm{req}})$. SymPy Suite 1A: `6/6 == 0 PASS`. **Lemmas III.1–III.5 (Suite 2A):** Exact factorization $Q_M(v/2) - Q_G(v) > 0$, $P_G(v)/P_M(v/2) = \cosh^2(v/2) > 1$, $e_M > 0$ on $\kappa \ge 2$, $Q_M' > 0$ (yielding the Region B1 cone collapse and $e_M + e_G < 0 \implies \mathcal{B} > 0$ on $u \ge v/2$); pure 4-line analytic exclusion of `C1-small` ($\Lambda(u, v) < 2^{2\kappa - 1}$ on $t \in (0, 1], u \le v/2$ for all $\kappa > 1$); complete monotonicity of Mittag–Leffler $\tilde{g}(w)$ and exact monotone point-pair divided-difference enclosure; exact pole-free $D_M, N_M, D_G, N_G$; small-$t$ coefficients $B_{c0}, J_{c0}, J_2 = -5/6$ and $\eta \to 0^+$ diagonal limits $c_0(t) < 0, d_0(t) < 0$ for all $t > 0$; exact resolution of V11 Suite 2's $\Delta\alpha = 0$ vertical asymptote. SymPy Suite 2A: `15/15 == 0 PASS (15.44s)`. |
| **II. Computer-certified (zero-float `mpmath.iv` + 55–60 dps)** | **Theorem 2 (Main Theorem — Suite 2B):** **Unconditional Global Complex $n = 2$ Capped Duality across 100% of Regime III ($\kappa \in [2, \infty)$, $p \in (1, 4/3]$, ALL $\Lambda > 2^{2\kappa - 1}$)**, pairing with V11 Track 4 to close **100% of $p \in (1, 2)$** (Grand Closure Corollary). Certified via `17/17` gap-free atlas pieces (`16` zero-float outward-rounded `mpmath.iv` blocks — `[Pre]` over 4 strips plus `15` domain blocks — and `1` pure Category I analytic block `C1-small`), `rem=0` on every single piece, `total_evals=342292`, `wall_time=369.08s`, with exact rational contiguity verified at runtime (`0` gaps). **Suite 1B (60 dps):** 3-regime complex $2 \times 2$ verification across `6` $\kappa \in [1.25, 5.5]$ ($\phi = 0.73$): `unitarity=1.32e-56`, congruences `<= 2.9e-57`, 1-square `<= 3.4e-57`, `min_flr(JD,JP)=(1.035669,1.197587)`. **Suite 1C (60 dps):** `3/3` explicit Regime III complex $2 \times 2$ arch counterexamples where raw $G$ (and at $\kappa \in \{3.0, 5.5\}$ raw $G^{1/2}$) violates the bound (`G_ex=+1.1526e-01`, `Q_ex=+7.8247e-02`) while true polar $\widetilde{G}$ passes unconditionally (`3/3`). **Suite 3 (55 dps):** `15/15` Regime III $(\kappa, m)$ pairs (`255` complex Hermitian arch blocks covering both capped and uncapped regimes): `max(R-RG2) <= -2.90e-06 < 0`, Dual $I_D$ `PASS=15/15 (0 viol)`, Primal $I_P$ `PASS=12/15` (fails `3/3` at $\kappa = 2.01$, passes `12/12` at $\kappa \ge 2.5$). |
| **III. Numerical / empirical (float64 — NOT proved)** | **Suite 4 (3-Regime Complex $3 \times 3$ Polar Certificate Census):** `24/24` $(p, m)$ pairs across all 8 anchors $p \in \{7/4, 5/3, 3/2, 7/5, 4/3, 5/4, 6/5, 11/10\}$ (`288` complex Hermitian phase-twisted irreducible $3 \times 3$ blocks near $\mathrm{RG}_3$, `min||ImH||` from `6.64e-05` to `1.22e-01`, `max|sinB| <= 5.8e-13`), mapping the exact 3-regime phase diagram: **Regime I (`6` pairs):** Dual `0/6`, Primal `6/6`; **Regime II (`9` pairs):** Dual `9/9`, Primal `6/9` (fails `3/3` at $p = 7/5$); **Regime III (`9` pairs):** Dual `9/9`, Primal `9/9`. |
| **IV. Open frontier** | (a) All-$p \in (1, 2)$, all-$n \ge 3$ operator proof of $c(\delta_{\mathrm{req}}) I_{D, P}(A; \delta_{\mathrm{req}}) \succeq I_n$ (using the now-unconditional Theorem 1 Polar Certificate framework). (b) A purely computer-free analytic proof of Regime III fold transversality $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$. (c) Global existence/non-existence of nonzero-Bargmann-phase ($\sin\phi_{\mathrm{Barg}} \neq 0$) complex Hermitian Holden blocks for $n \ge 3$ away from real $\mathrm{RG}_n$ branches, and global $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m)$ for $p \notin \{3/2, 4/3\}$. |

---

## 2. Theorem 1 (Category I): All-$p \in (1, 2)$, All-$n \ge 1$ Polar-Unitary Domination, Exact Congruences, & 3-Line Polar Certificate

> **Theorem 1 (All-$p \in (1, 2)$, All-$n \ge 1$ Polar-Unitary Domination & Polar Certificate — Category I).**
> Let $p \in (1, 2)$ ($\kappa = \frac{p}{2(p - 1)} \in (1, \infty)$), $\Lambda > 2^{2\kappa - 1}$, $n \ge 1$, and let $A = (D, H) \in \mathcal{H}_n^{\mathbb{C}}(\Lambda)$ be any complex Hermitian $n \times n$ Holden block solving (0.1). Define the matrix
> $$U_{\mathrm{pol}} \;:=\; \Lambda^{1/2} G^{(\kappa - 1)/2} D^{1/2} M^{-(2\kappa - 1)/2}, \qquad \widetilde{G} \;:=\; U_{\mathrm{pol}}^* G U_{\mathrm{pol}} \succ 0. \tag{1.1}$$
> Then:
> 1. **(Unconditional Spectral Enclosure & Polar Unitarity.)** $X \preceq x_+ I_n$ (equivalently $H \preceq x_+ D$, $G \preceq x_+ D^2$, $Q \preceq \sqrt{x_+} I_n$), and $U_{\mathrm{pol}}$ is unitary ($U_{\mathrm{pol}}^* U_{\mathrm{pol}} = U_{\mathrm{pol}} U_{\mathrm{pol}}^* = I_n$).
> 2. **(All-$p$ Polar-Unitary Domination.)**
>    $$\widetilde{G} \;\preceq\; \frac{x_+}{(1 + x_+)^2}\, M^2, \qquad \widetilde{G}^{1/2} \;\preceq\; \frac{\sqrt{x_+}}{1 + x_+}\, M. \tag{1.2}$$
> 3. **(Exact Universal Polar Congruences & Unconditional Strict Positivity of Inner Operators.)** Define the Dual and Primal operator families
>    $$\text{(Dual, } t \in [0, \sqrt{x_+}]\text{):}\quad A(t) := \Lambda D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1} - t\, D^{\kappa - 3/2} G^{3/2 - \kappa} D^{\kappa - 3/2}, \quad F_D := D^{1/2} G^{1/2} D^{-3/2}, \quad J_D(t) := F_D^{-*} D^{-\kappa} A(t) D^{-\kappa} F_D^{-1},$$
>    $$\text{(Primal, } x \in [0, x_+]\text{):}\quad B(x) := D^{\kappa - 3/2} M^{3 - 2\kappa} D^{\kappa - 3/2} - \frac{1 + x}{\Lambda}\, D^{\kappa - 2} G^{2 - \kappa} D^{\kappa - 2}, \quad J_P(x) := (I_n + X) G^{-\kappa} (I_n + X) - (1 + x) D^{-1} G^{1 - \kappa} D^{-1}.$$
>    Then across **all** $p \in (1, 2)$, **all** $n \ge 1$, and **all** $t \in [0, \sqrt{x_+}]$, $x \in [0, x_+]$, the following four exact congruences and strict lower floors hold unconditionally:
>    $$M^{\frac{2\kappa - 1}{2}} D^{1 - \kappa} A(t) D^{1 - \kappa} M^{\frac{2\kappa - 1}{2}} \;=\; \Lambda\bigl(M - t\,\widetilde{G}^{1/2}\bigr) \;\succeq\; \Lambda\!\left(1 - \frac{t\sqrt{x_+}}{1 + x_+}\right) M \;\succeq\; \frac{\Lambda}{1 + x_+}\, M \;\succ\; 0, \tag{1.3a}$$
>    $$D^{1/2} J_D(t) D^{1/2} \;=\; G^{-\kappa/2} U_{\mathrm{pol}}\bigl(M - t\,\widetilde{G}^{1/2}\bigr) U_{\mathrm{pol}}^* G^{-\kappa/2} \;\succeq\; \left(1 - \frac{t\sqrt{x_+}}{1 + x_+}\right) G^{-\kappa/2} U_{\mathrm{pol}} M U_{\mathrm{pol}}^* G^{-\kappa/2} \;\succ\; 0, \tag{1.3b}$$
>    $$M^{\frac{2\kappa - 1}{2}} D^{\frac{3}{2} - \kappa} B(x) D^{\frac{3}{2} - \kappa} M^{\frac{2\kappa - 1}{2}} \;=\; M^2 - (1 + x)\,\widetilde{G} \;\succeq\; \left(1 - \frac{(1 + x) x_+}{(1 + x_+)^2}\right) M^2 \;\succeq\; \frac{1}{1 + x_+}\, M^2 \;\succ\; 0, \tag{1.3c}$$
>    $$D J_P(x) D \;=\; G^{\frac{1 - \kappa}{2}} U_{\mathrm{pol}}\bigl(M \widetilde{G}^{-1} M - (1 + x) I_n\bigr) U_{\mathrm{pol}}^* G^{\frac{1 - \kappa}{2}} \;\succeq\; \frac{(1 + x_+)^2 - (1 + x) x_+}{x_+}\, G^{1 - \kappa} \;\succeq\; \frac{1 + x_+}{x_+}\, G^{1 - \kappa} \;\succ\; 0. \tag{1.3d}$$
>    Consequently, the Dual and Primal operator kernels $K_{\mathrm{op}}^D(t; \delta) := (\sigma_+ + \delta) I_n - t Y + A(t)^{-1}$ ($Y := D^{1/2-\kappa} G^{\kappa - 1/2} D^{1/2-\kappa}$, $S_D := Q$, $t_+^D := \sqrt{x_+}$) and $K_{\mathrm{op}}^P(x; \delta) := (\sigma_+ + \delta) I_n - x Z + \frac{1 + x}{\Lambda} B(x)^{-1}$ ($Z := D^{1-\kappa} G^{\kappa - 1} D^{1-\kappa}$, $S_P := X$, $t_+^P := x_+$) are well-defined Hermitian matrices obeying the exact 1-square majorization identity
>    $$K_{\mathrm{op}}^{D, P}(t; \delta) \;=\; B_A(\delta) \;+\; D^{-\kappa}(S_{D, P} - t I_n)\, J_{D, P}(t)^{-1}\,(S_{D, P} - t I_n)\, D^{-\kappa} \;\succeq\; B_A(\delta) \qquad (\forall t \in [0, t_+^{D, P}],\;\forall \delta \in \mathbb{R}). \tag{1.4}$$
> 4. **(3-Line All-$p$, All-$n$ Polar Certificate, Including Singular $B_A(\delta_{\mathrm{req}})$.)** Fix $m \ge 2$ and let $c(\delta) := \frac{m}{m - 1}(\sigma_+ + \delta)$. Let $\mu$ be any Borel probability measure supported on $[0, t_+^{D, P}]$, and set $I_\mu(A; \delta) := \int_0^{t_+^{D, P}} K_{\mathrm{op}}^{D, P}(t; \delta)^{-1}\, d\mu(t)$ whenever $K_{\mathrm{op}}^{D, P}(t; \delta) \succ 0$ on $\operatorname{supp}\mu$. If either:
>    - $K_{\mathrm{op}}^{D, P}(t; \delta_{\mathrm{req}}(A)) \succ 0$ on $\operatorname{supp}\mu$ and $c(\delta_{\mathrm{req}}(A))\, I_\mu(A; \delta_{\mathrm{req}}(A)) \succeq I_n$, or more generally
>    - $\liminf_{\varepsilon \downarrow 0^+} \lambda_{\min}\bigl(c(\delta_{\mathrm{req}}(A) + \varepsilon)\, I_\mu(A; \delta_{\mathrm{req}}(A) + \varepsilon)\bigr) \ge 1$,
>
>    then $\mathcal{R}_p^{\mathrm{cap}}(A) \le \frac{m}{m - 1}$.

### 2.1 Complete Proof of Theorem 1

**Part 1 (Spectral Enclosure & Unitarity).** Let $\lambda := \lambda_{\max}(X) > 0$ with unit eigenvector $X v = \lambda v$, and set $y := D^{-1/2} v \neq 0$, so $H y = \lambda D y$, $M y = (1 + \lambda) D y$, $\langle y, D y \rangle = \|v\|^2 = 1$, and $0 \prec G = D X D \preceq \lambda D^2$.
- *If $\kappa \in (1, 2]$:* $\kappa - 1 \in (0, 1]$ is operator monotone (Löwner–Heinz), so $G^{\kappa - 1} \preceq \lambda^{\kappa - 1} D^{2\kappa - 2}$, hence (0.1) gives $M^{2\kappa - 1} \preceq \Lambda \lambda^{\kappa - 1} D^{2\kappa - 1}$. Applying Löwner–Heinz with $\theta = \frac{1}{2\kappa - 1} \in [1/3, 1)$ gives $M \preceq (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$.
- *If $\kappa \ge 2$:* Apply Furuta's inequality ($0 \prec A_0 \preceq B_0 \implies (B_0^r A_0^{p_0} B_0^r)^{1/q_0} \preceq B_0^{(p_0 + 2r)/q_0}$ for $r \ge 0$, $p_0 \ge 1$, $q_0 \ge 1$, $(1 + 2r) q_0 \ge p_0 + 2r$) with $A_0 := G \preceq \lambda D^2 =: B_0$, $r := \frac{1}{4}$, $p_0 := \kappa - 1 \ge 1$, and $q_0 := \frac{2\kappa - 1}{3} \ge 1$ (checking $(1 + 2r) q_0 = \frac{3}{2} \cdot \frac{2\kappa - 1}{3} = \frac{2\kappa - 1}{2} = p_0 + 2r$):
  $$\bigl(\lambda^{1/2} D^{1/2} G^{\kappa - 1} D^{1/2}\bigr)^{\frac{3}{2\kappa - 1}} \;\preceq\; \lambda^{3/2} D^3.$$
  Substituting (0.1) ($D^{1/2} G^{\kappa - 1} D^{1/2} = \Lambda^{-1} M^{2\kappa - 1}$) and canceling $\lambda^{\frac{3}{2(2\kappa - 1)}}$ yields $M^3 \preceq (\Lambda \lambda^{\kappa - 1})^{\frac{3}{2\kappa - 1}} D^3$. Applying Löwner–Heinz with $\theta = \frac{1}{3}$ again yields $M \preceq (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$.

In both regimes, testing on $y$ gives $1 + \lambda = \langle y, M y \rangle \le (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}}$, i.e. $(1 + \lambda)^{2\kappa - 1} \le \Lambda \lambda^{\kappa - 1}$, forcing $\lambda \le x_+(\Lambda)$. Hence $X \preceq x_+ I_n$, $H \preceq x_+ D$, $G \preceq x_+ D^2$, and (by Löwner–Heinz $\theta = 1/2$) $Q \preceq \sqrt{x_+} I_n$. Unitarity of $U_{\mathrm{pol}}$ is immediate from (0.1):
$$U_{\mathrm{pol}}^* U_{\mathrm{pol}} \;=\; \Lambda M^{-\frac{2\kappa - 1}{2}} D^{1/2} G^{\kappa - 1} D^{1/2} M^{-\frac{2\kappa - 1}{2}} \;=\; M^{-\frac{2\kappa - 1}{2}} M^{2\kappa - 1} M^{-\frac{2\kappa - 1}{2}} \;=\; I_n.$$

**Part 2 (4-Line Kubo–Ando Proof of Polar-Unitary Domination).**
1. From Part 1, $H \preceq x_+ D \implies D \succeq x_+^{-1} H$, hence $M = D + H \succeq \frac{1 + x_+}{x_+} H = \frac{1 + x_+}{x_+} D^{-1/2} G D^{-1/2}$.
2. Inverting (0.1) gives the exact identity $M^{1 - 2\kappa} = \Lambda^{-1} D^{-1/2} G^{1 - \kappa} D^{-1/2}$.
3. Take the Kubo–Ando $s$-weighted geometric mean $\#_s$ with weight $s := \frac{1}{\kappa} \in (0, 1)$ (monotonicity $A_1 \succeq B_1, A_2 \succeq B_2 \implies A_1 \#_s A_2 \succeq B_1 \#_s B_2$ and congruence equivariance $(T^* X_0 T) \#_s (T^* Y_0 T) = T^*(X_0 \#_s Y_0) T$ for $T = D^{-1/2}$). Using the exact SymPy-verified exponent and constant identities (Suite 1A: `6/6 == 0`), $(1 - 2\kappa)(1 - \frac{1}{\kappa}) + \frac{1}{\kappa} = 3 - 2\kappa$, $(1 - \kappa)(1 - \frac{1}{\kappa}) + \frac{1}{\kappa} = 2 - \kappa$, and $\Lambda^{-(1 - 1/\kappa)} \bigl(\frac{1 + x_+}{x_+}\bigr)^{1/\kappa} = \frac{(1 + x_+)^2}{\Lambda x_+}$ (from $(1 + x_+)^{2\kappa - 1} = \Lambda x_+^{\kappa - 1}$):
   $$M^{3 - 2\kappa} \;=\; M^{1 - 2\kappa} \#_{1/\kappa} M \;\succeq\; \frac{(1 + x_+)^2}{\Lambda x_+}\, D^{-1/2} G^{2 - \kappa} D^{-1/2}.$$
4. Conjugate both sides by $M^{\frac{2\kappa - 1}{2}}$ and note the exact polar intertwining identity from $U_{\mathrm{pol}}^* = U_{\mathrm{pol}}^{-1} = \Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}$: for every $\alpha \in \mathbb{R}$,
   $$M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\alpha + 1 - \kappa} D^{-1/2} M^{\frac{2\kappa - 1}{2}} \;=\; \Lambda\bigl(U_{\mathrm{pol}}^* G^{\frac{\kappa - 1}{2}}\bigr) G^{\alpha + 1 - \kappa} \bigl(G^{\frac{\kappa - 1}{2}} U_{\mathrm{pol}}\bigr) \;=\; \Lambda\, U_{\mathrm{pol}}^* G^\alpha U_{\mathrm{pol}} \;=\; \Lambda\, \widetilde{G}^\alpha. \tag{1.5}$$
   Setting $\alpha = 1$ in (1.5) gives $M^2 \succeq \frac{(1 + x_+)^2}{x_+} \widetilde{G}$, i.e. $\widetilde{G} \preceq \frac{x_+}{(1 + x_+)^2} M^2$. Applying Löwner–Heinz ($\theta = 1/2$) gives $\widetilde{G}^{1/2} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$.

**Part 3 (Exact Universal Polar Congruences & 1-Square Majorization).**
- *Dual (1.3a)–(1.3b):* Setting $\alpha = 1/2$ in (1.5) yields $M^{\frac{2\kappa - 1}{2}} D^{1-\kappa} A(t) D^{1-\kappa} M^{\frac{2\kappa - 1}{2}} = \Lambda(M - t \widetilde{G}^{1/2})$, which by (1.2) is $\succeq \Lambda(1 - \frac{t\sqrt{x_+}}{1 + x_+}) M \succeq \frac{\Lambda}{1 + x_+} M \succ 0$ for all $t \in [0, \sqrt{x_+}]$. Next, $D^{1/2} F_D^{-*} D^{-\kappa} = G^{-1/2} D^{\frac{3}{2} - \kappa} = \Lambda^{-1/2} G^{-\kappa/2} U_{\mathrm{pol}} M^{\frac{2\kappa - 1}{2}} D^{1 - \kappa}$, so conjugating (1.3a) gives (1.3b).
- *Primal (1.3c)–(1.3d):* Setting $\alpha = 1$ in (1.5) yields $M^{\frac{2\kappa - 1}{2}} D^{\frac{3}{2} - \kappa} B(x) D^{\frac{3}{2} - \kappa} M^{\frac{2\kappa - 1}{2}} = M^2 - (1 + x)\widetilde{G} \succeq (1 - \frac{(1 + x) x_+}{(1 + x_+)^2}) M^2 \succeq \frac{1}{1 + x_+} M^2 \succ 0$ for all $x \in [0, x_+]$. For $J_P(x)$, note $D(I_n + X) = D^{1/2} M D^{-1/2}$ and $G^{\frac{1 - \kappa}{2}} U_{\mathrm{pol}} M U_{\mathrm{pol}}^* = (\Lambda^{1/2} D^{1/2} M^{-\frac{2\kappa - 1}{2}}) M (\Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}} D^{-1/2} G^{\frac{1 - \kappa}{2}}) = D^{1/2} M D^{-1/2} G^{\frac{1 - \kappa}{2}}$; sandwiching $G^{-1}$ and subtracting $(1 + x) G^{1 - \kappa}$ gives (1.3d), while (1.2) $\iff M^{-1} \widetilde{G} M^{-1} \preceq \frac{x_+}{(1 + x_+)^2} I_n \iff M \widetilde{G}^{-1} M \succeq \frac{(1 + x_+)^2}{x_+} I_n$ establishes the floor $\frac{(1 + x_+)^2 - (1 + x)x_+}{x_+} G^{1 - \kappa} \succeq \frac{1 + x_+}{x_+} G^{1 - \kappa} \succ 0$.
- *1-Square Majorization (1.4):*
  - **Dual mode:** First observe that $[M, M^{2\kappa - 1}] = 0$ combined with (0.1) and $M = D + D^{-1/2} G D^{-1/2}$ yields $0 = D^{1/2}[D + D^{-1/2} G D^{-1/2},\, D^{1/2} G^{\kappa - 1} D^{1/2}] D^{1/2} = [D,\, D G^{\kappa - 1} D - G^\kappa]$, so **every** Holden block obeys $[D, G^\kappa - D G^{\kappa - 1} D] = 0$, hence $D^{1/2}(G^\kappa - D G^{\kappa - 1} D) D^{-1/2} = G^\kappa - D G^{\kappa - 1} D$. Second, $\Lambda M^{2 - 2\kappa} = \Lambda M \cdot M^{1 - 2\kappa} = (D + D^{-1/2} G D^{-1/2}) D^{-1/2} G^{1 - \kappa} D^{-1/2}$; conjugating $A(t) = \Lambda D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1} - t\, D^{\kappa - 3/2} G^{3/2 - \kappa} D^{\kappa - 3/2}$ by $F_D^{-*} D^{-\kappa} = D^{-1/2} G^{-1/2} D^{\frac{3}{2} - \kappa}$ gives $J_D(t) = D^{-1/2}(G^{-1/2} D + G^{1/2} D^{-1} - t I_n) G^{\frac{1}{2} - \kappa} D^{-1/2}$. Setting the Hermitian matrix $V_D := D^{1/2} G^{\kappa - 1/2} D^{1/2}$, direct multiplication yields $J_D(t) V_D = F_D^{-*} + (Q - t I_n)$, i.e. $Q - t I_n = J_D(t) V_D - F_D^{-*} = V_D J_D(t) - F_D^{-1}$. Therefore,
    $$(Q - t I_n) J_D(t)^{-1} (Q - t I_n) = V_D(Q - t I_n) - F_D^{-1} V_D + F_D^{-1} J_D(t)^{-1} F_D^{-*} = D^{1/2}(G^\kappa - D G^{\kappa - 1} D) D^{-1/2} - t V_D + D^\kappa A(t)^{-1} D^\kappa.$$
    Using $D^{1/2}(G^\kappa - D G^{\kappa - 1} D) D^{-1/2} = G^\kappa - D G^{\kappa - 1} D$ and conjugating by $D^{-\kappa}$ yields $D^{-\kappa}(Q - t I_n) J_D(t)^{-1} (Q - t I_n) D^{-\kappa} = \widehat{E}(A) - t Y + A(t)^{-1} = K_{\mathrm{op}}^D(t; \delta) - B_A(\delta)$.
  - **Primal mode:** Set $A_0 := G^{\frac{\kappa - 1}{2}} U_{\mathrm{pol}} = \Lambda^{-1/2} D^{-1/2} M^{\frac{2\kappa - 1}{2}}$ (so $A_0 A_0^* = G^{\kappa - 1}$ and $A_0 \widetilde{G} A_0^* = G^\kappa$) and $K := (M \widetilde{G}^{-1} M - (1 + x) I_n)^{-1}$, so $J_P(x)^{-1} = D A_0 K A_0^* D$ by (1.3d). Right-multiplying $D^{-1/2} M = D^{1/2} + D^{-1} G D^{-1/2}$ by $\Lambda^{-1/2} M^{\frac{2\kappa - 1}{2}}$ gives $A_0 M = D A_0 + D^{-1} A_0 \widetilde{G}$, equivalently $A_0 \widetilde{G} M^{-1} + D^2 A_0 M^{-1} = D A_0$. Hence $R_P := (X - x I_n) D A_0 = A_0 M - (1 + x) D A_0 = A_0 \widetilde{G} M^{-1} K^{-1} - (1 + x) D^2 A_0 M^{-1}$. Expanding $(X - x I_n) J_P(x)^{-1} (X - x I_n) = R_P K R_P^*$ using the resolvent identity $(1 + x) M^{-1} K M^{-1} = (M^2 - (1 + x)\widetilde{G})^{-1} - M^{-2}$ collapses all $-M^{-2}$ terms into the exact square $-(1 + x)(A_0 \widetilde{G} M^{-1} + D^2 A_0 M^{-1})(M^{-1} \widetilde{G} A_0^* + M^{-1} A_0^* D^2) = -(1 + x) D A_0 A_0^* D = -(1 + x) D G^{\kappa - 1} D$, leaving
    $$(X - x I_n) J_P(x)^{-1} (X - x I_n) = G^\kappa - (1 + x) D G^{\kappa - 1} D + (1 + x) D^2 A_0 (M^2 - (1 + x)\widetilde{G})^{-1} A_0^* D^2 = G^\kappa - (1 + x) D G^{\kappa - 1} D + \frac{1 + x}{\Lambda} D^\kappa B(x)^{-1} D^\kappa.$$
    Conjugating by $D^{-\kappa}$ gives $D^{-\kappa}(X - x I_n) J_P(x)^{-1} (X - x I_n) D^{-\kappa} = \widehat{E}(A) - x Z + \frac{1 + x}{\Lambda} B(x)^{-1} = K_{\mathrm{op}}^P(x; \delta) - B_A(\delta)$. Since $J_{D, P}(t) \succ 0$ on $[0, t_+^{D, P}]$, (1.4) follows unconditionally.

**Part 4 (3-Line Polar Certificate, Including Singular $B_A(\delta_{\mathrm{req}})$).**
1. For every $\varepsilon > 0$, set $\delta_\varepsilon := \delta_{\mathrm{req}}(A) + \varepsilon$; then $B_A(\delta_\varepsilon) = B_A(\delta_{\mathrm{req}}) + \varepsilon I_n \succeq \varepsilon I_n \succ 0$, and (1.4) gives $K_{\mathrm{op}}^{D, P}(t; \delta_\varepsilon) \succeq B_A(\delta_\varepsilon) \succ 0$ for all $t \in [0, t_+^{D, P}]$.
2. By operator antitonicity of inversion on $\mathcal{H}_n^{++}$, $0 \prec K_{\mathrm{op}}^{D, P}(t; \delta_\varepsilon)^{-1} \preceq B_A(\delta_\varepsilon)^{-1}$ for all $t \in [0, t_+^{D, P}]$. Integrating against the probability measure $\mu$ gives $0 \prec I_\mu(A; \delta_\varepsilon) \preceq B_A(\delta_\varepsilon)^{-1}$, and inverting once more gives
   $$B_A(\delta_\varepsilon) \;\preceq\; I_\mu(A; \delta_\varepsilon)^{-1} \qquad (\forall \varepsilon > 0). \tag{1.6}$$
3. Passing to the limit $\varepsilon \downarrow 0^+$: if $K_{\mathrm{op}}^{D, P}(t; \delta_{\mathrm{req}}) \succ 0$ on compact $\operatorname{supp}\mu$, then $I_\mu(A; \delta_\varepsilon)^{-1} \to I_\mu(A; \delta_{\mathrm{req}})^{-1}$ in norm, so (1.6) yields $B_A(\delta_{\mathrm{req}}) \preceq I_\mu(A; \delta_{\mathrm{req}})^{-1} \preceq c(\delta_{\mathrm{req}}) I_n$ even when $B_A(\delta_{\mathrm{req}})$ is singular; in the general $\liminf$ case, $\lambda_{\max}(B_A(\delta_\varepsilon)) \le \lambda_{\max}(I_\mu(A; \delta_\varepsilon)^{-1}) = 1/\lambda_{\min}(I_\mu(A; \delta_\varepsilon))$ yields $\lambda_{\max}(B_A(\delta_{\mathrm{req}})) \le c(\delta_{\mathrm{req}})$ directly. Dividing by $\sigma_+ + \delta_{\mathrm{req}} > 0$ via (0.3) gives $\mathcal{R}_p^{\mathrm{cap}}(A) \le \frac{m}{m - 1}$. $\square$

### 2.2 High-Precision 60-dps Verification & Raw-$G$ Counterexamples (Suites 1B & 1C)

- **Suite 1B (60 dps, `6` $\kappa \in \{1.25, 1.5, 2.0, 2.5, 3.0, 5.5\}$ across all 3 regimes, complex phase $\phi = 0.73$):**
  - Unitarity error: `unitarity=1.32e-56`; polar domination slack: `max_Gt_ex=-1.879e-02 < 0`, `max_Qt_ex=-2.082e-02 < 0`.
  - Relative residuals of the four congruences (1.3a)–(1.3d): `cong(D,JD,P,JP)=(1.0e-59,2.9e-57,1.2e-59,1.7e-57)`.
  - Relative residuals of 1-square majorization (1.4): `1-sq(D,P)=(1.8e-57,3.4e-57)`; minimum generalized floor ratios: `min_flr(JD,JP)=(1.035669,1.197587)` ($> 1$).
- **Suite 1C (60 dps, Strict Necessity of the Polar Unitary $U_{\mathrm{pol}}$):** Without polar conjugation by $U_{\mathrm{pol}}$, the naive operator inequalities $G \preceq \frac{x_+}{(1 + x_+)^2} M^2$ and $G^{1/2} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$ **FAIL** on genuine Regime III complex $2 \times 2$ Holden arches (`phi = 0.5`, $\Lambda = \mathrm{mult}\cdot 2^{2\kappa - 1}$), whereas the true polar-conjugated operator $\widetilde{G} = U_{\mathrm{pol}}^* G U_{\mathrm{pol}}$ satisfies (1.2) unconditionally:

| $\kappa$ | $\Lambda / 2^{2\kappa - 1}$ | Arch frac | $d$ | Raw $G$ excess $\lambda_{\max}(M^{-1} G M^{-1}) - \frac{x_+}{(1+x_+)^2}$ | Raw $G^{1/2}$ excess $\lambda_{\max}(M^{-1/2} G^{1/2} M^{-1/2}) - \frac{\sqrt{x_+}}{1+x_+}$ | Polar $\widetilde{G}$ excess | Polar $\widetilde{G}^{1/2}$ excess |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2.5` | `20` | `0.60` | `0.0232` | `+1.0788e-01` (**FAIL**) | `-1.1084e-02` | `-5.5862e-02` (PASS) | `-1.1066e-01` (PASS) |
| `3.0` | `50` | `0.60` | `0.0273` | `+1.1526e-01` (**FAIL**) | `+2.2098e-02` (**FAIL**) | `-4.2463e-02` (PASS) | `-8.6957e-02` (PASS) |
| `5.5` | `200` | `0.60` | `0.0798` | `+1.0240e-01` (**FAIL**) | `+7.8247e-02` (**FAIL**) | `-2.6442e-02` (PASS) | `-4.3580e-02` (PASS) |

---

## 3. Lemmas III.1–III.5 (Category I, Suite 2A): Regime III Hyperbolic Arch Anatomy & Resolution of the V11 Suite 2 Mystery

Every irreducible complex $2 \times 2$ Holden block $A = (D, H) \in \mathcal{H}_2^{\mathbb{C}}(\Lambda)$ is diagonal-unitary equivalent (up to the single off-diagonal phase $e^{i\phi}$, which leaves $\widehat{E}(A)$ strictly invariant) to the hyperbolic arch family parameterized by $(u, v)$ in the universal arch cone
$$\mathcal{D}_{\mathrm{III}} \;:=\; \Bigl\{(\kappa, u, v) \;:\; \kappa \ge 2,\;\; v > 0,\;\; \frac{\kappa - 1}{2\kappa - 1}\, v < u < v\Bigr\} \tag{3.1}$$
subject to $F_M(\kappa, u) - F_G(\kappa, v) = \ln\Lambda > (2\kappa - 1)\ln 2$, where $F_M(\kappa, u) := (2\kappa - 1)\ln\frac{\sinh((2\kappa - 1)u)}{\sinh u}$, $F_G(\kappa, v) := (\kappa - 1)\ln\frac{\sinh((\kappa - 1)v)}{\sinh v} + \kappa\ln\frac{\sinh(\kappa v)}{\sinh v}$, and $F_{1M} := \partial_u F_M > 0$, $F_{1G} := \partial_v F_G > 0$. Recall the arch block functions:
$$P_M(u) := \left(\frac{2\kappa\sinh u}{\sinh(2\kappa u)}\right)^2, \qquad Q_M(u) := \frac{4\kappa^2(2\kappa - 1)\cosh((2\kappa - 1)u)\sinh u}{\sinh(2\kappa u)},$$
$$P_G(v) := \left(\frac{\kappa\sinh v}{\sinh(\kappa v)}\right)^2, \qquad Q_G(v) := 2\kappa^3\!\left(1 - \frac{\sinh^2((\kappa - 1)v)}{\sinh^2(\kappa v)}\right) = \frac{2\kappa^3\sinh v\sinh((2\kappa - 1)v)}{\sinh^2(\kappa v)},$$
$$\alpha_M(u) := \frac{2\kappa\coth(2\kappa u) - \coth u}{F_{1M}(u)} = \frac{1 + e_M(u)}{2(\kappa - 1)}, \qquad \alpha_G(v) := \frac{\kappa\coth(\kappa v) - \coth v}{F_{1G}(v)} = \frac{1 - e_G(v)}{2(\kappa - 1)},$$
with $\Delta P := P_G - P_M$, $\Delta Q := Q_M - Q_G$, $\Delta\alpha := \alpha_M - \alpha_G = \frac{e_M + e_G}{2(\kappa - 1)}$, fold function $\mathcal{B} := \Delta P - \Delta\alpha\,\Delta Q$, and reduced fold derivative along the fixed-$\Lambda$ arch ($\frac{d}{d\tau} = \frac{1}{F_{1M}}\partial_u + \frac{1}{F_{1G}}\partial_v$):
$$J \;:=\; \frac{d\mathcal{B}}{d\tau}\Big|_{\mathcal{B}=0} \;=\; \bigl[1 + 2\alpha_M - 2(\kappa + 1)\alpha_G\bigr] P_G + \bigl[\alpha_M + (2\kappa - 1)\alpha_G - 1\bigr] P_M - (\dot\alpha_M - \dot\alpha_G)\Delta Q - 2(\kappa - 1)\Delta\alpha^2 Q_G. \tag{3.2}$$
Set $\eta := 1/\kappa \in (0, 1/2]$, $t := \kappa v = v/\eta > 0$, $\rho := u/v \in (\frac{1 - \eta}{2 - \eta}, 1)$, and $x := \kappa u = \rho t > 0$.

### 3.1 Five Category I Structural Lemmas (Suite 2A: `15/15 == 0 PASS` in `15.44s`)

**Lemma III.1 (Exact Diagonal Domination & B1 Cone Collapse — SymPy `== 0 PASS`).** For every $\kappa \ge 2$ and every $v > 0$:
1. $P_G(v)/P_M(v/2) = \cosh^2(v/2) > 1$ and $P_M'(u) = -2\alpha_M F_{1M} P_M < 0$, so $\Delta P(u, v) = P_G(v) - P_M(u) > 0$ for all $u \ge v/2$.
2. Exact factorization (verified symbolically in Suite 2A):
   $$Q_M(v/2) - Q_G(v) \;=\; \frac{4\kappa^2\cosh((2\kappa - 1)v/2)\sinh(v/2)}{\sinh^2(\kappa v)}\Bigl[(\kappa - 1)\sinh(\kappa v) - \kappa\sinh((\kappa - 1)v)\Bigr] \;>\; 0, \tag{3.3}$$
   where positivity follows immediately from strict monotonicity of $\operatorname{sinhc}(w) := \frac{\sinh w}{w}$ on $(0, \infty)$ ($\operatorname{sinhc}(\kappa v) > \operatorname{sinhc}((\kappa - 1)v)$).
3. $e_M(\kappa, u) > 0$ for all $\kappa > 1, u > 0$ (Theorem A0 of V11 Track 4: strict convexity of $w/(e^w - 1)$), so $\dot Q_M(u) = (2\kappa - 1)P_M(u) + e_M(u) Q_M(u) > 0$, hence $Q_M(u)$ is strictly increasing in $u$.
4. **Consequences:**
   - **Upper Half ($u \ge v/2$):** Both $\Delta P > 0$ and $\Delta Q = Q_M(u) - Q_G(v) > Q_M(v/2) - Q_G(v) > 0$ hold unconditionally. Therefore, whenever $e_M(u) + e_G(v) \le 0$ (i.e. $\Delta\alpha \le 0$) on $u \ge v/2$, we immediately have $\mathcal{B}(u, v) = \Delta P - \Delta\alpha\,\Delta Q \ge \Delta P > 0$ (excluding any fold!).
   - **Region B1 Cone Collapse ($u \le v/2$):** Since $P_M'(u) < 0$, $Q_M'(u) > 0$, and $e_M'(u) < 0$ globally on $\kappa \ge 2, u > 0$ (certified in `[Pre]`), every $u \in (\frac{\kappa - 1}{2\kappa - 1} v, v/2]$ obeys $P_M(u) \ge P_M(v/2)$ (so $\Delta P(u, v) \le \Delta P(v/2, v)$), $e_M(u) \ge e_M(v/2)$, and $Q_M(u) > Q_M(\frac{\kappa - 1}{2\kappa - 1} v)$ (so $\Delta Q(u, v) > \Delta Q_{\mathrm{cone}}(v) := Q_M(\frac{\kappa - 1}{2\kappa - 1} v) - Q_G(v)$). Consequently, whenever $e_M(v/2) + e_G(v) > 0$ and $\Delta Q_{\mathrm{cone}}(v) > 0$, the 3D cone check collapses rigorously to the 2D upper bound
     $$\mathcal{B}(u, v) \;\le\; \Delta P(v/2, v) \;-\; \frac{e_M(v/2) + e_G(v)}{2(\kappa - 1)}\,\Delta Q_{\mathrm{cone}}(v) \;<\; 0 \qquad \bigl(\forall u \in \bigl(\tfrac{\kappa - 1}{2\kappa - 1} v,\, v/2\bigr]\bigr),$$
     which is exactly what `certify_B1` certifies across 100% of Region B1!

**Lemma III.2 (Pure Category I 4-Line Analytic Exclusion of `C1-small`: $t \in (0, 1], u \le v/2$, ALL $\kappa > 1$ — SymPy `== 0 PASS`).** For EVERY $\kappa > 1$ ($\eta = 1/\kappa \in (0, 1)$), EVERY $t = \kappa v \in (0, 1]$, and EVERY $u \le v/2$, the arch multiplier satisfies $\Lambda(u, v) = e^{F_M(u) - F_G(v)} < 2^{2\kappa - 1}$, so NO physical arch point lies in $\{t \in (0, 1],\, u \le v/2\}$.

*Proof (4 lines).* Since $F_M(u)$ is strictly increasing, it suffices to bound $L(\eta, t) := \frac{1}{2\kappa - 1}\ln\frac{\Lambda(v/2, v)}{2^{2\kappa - 1}}$ at $u = v/2$. Writing $w_1 := \frac{1 - \eta}{2 - \eta}$, $w_2 := \frac{1}{2 - \eta}$ ($w_1 + w_2 = 1$), $\Lambda(v/2, v) / 2^{2\kappa - 1}$ expands via $\sinh(2w) = 2\sinh w\cosh w$ into
$$L(\eta, t) \;=\; L_0(\eta) \;+\; \ln\cosh\!\left(\frac{\eta t}{2}\right) \;+\; \Bigl[\ln\operatorname{sinhc}\!\left(\bigl(1 - \tfrac{\eta}{2}\bigr)t\right) - w_1\ln\operatorname{sinhc}((1 - \eta)t) - w_2\ln\operatorname{sinhc}(t)\Bigr],$$
where $L_0(\eta) := \ln(1 - \frac{\eta}{2}) - w_1 \ln(1 - \eta)$.
1. Differentiating (verified in Suite 2A): $L_0'(\eta) = \frac{\ln(1 - \eta)}{(2 - \eta)^2} < -\frac{\eta}{4}$ on $(0, 1)$ (since $\ln(1 - \eta) < -\eta$ and $(2 - \eta)^2 < 4$), with $L_0(0) = 0$; integrating gives $L_0(\eta) < -\frac{\eta^2}{8}$.
2. The function $\phi(w) := \ln\operatorname{sinhc}(w)$ is strictly increasing and strictly convex on $(0, \infty)$ ($\phi'(w) = \coth w - 1/w > 0$, $\phi''(w) = 1/w^2 - \operatorname{csch}^2 w > 0$). By Jensen's inequality and the exact weight mean $w_1(1 - \eta) + w_2\cdot 1 = (1 - \frac{\eta}{2}) + \frac{\eta^2}{2(2 - \eta)} > 1 - \frac{\eta}{2}$ (verified in Suite 2A), the bracketed term is strictly negative: $\phi((1 - \frac{\eta}{2})t) < w_1\phi((1 - \eta)t) + w_2\phi(t)$.
3. Since $\ln\cosh(z) \le \frac{z^2}{2}$ for all $z \in \mathbb{R}$ ($\frac{d}{dz}(\frac{z^2}{2} - \ln\cosh z) = z - \tanh z \ge 0$), we have $\ln\cosh(\frac{\eta t}{2}) \le \frac{\eta^2 t^2}{8}$.
4. Summing (1)–(3) yields $L(\eta, t) < -\frac{\eta^2}{8}(1 - t^2) \le 0$ for all $t \in (0, 1]$, hence $\Lambda(u, v) \le \Lambda(v/2, v) < 2^{2\kappa - 1}$. $\square$

**Lemma III.3 & III.4 (Mittag–Leffler Complete Monotonicity, Exact Monotone Point-Pair Divided Differences, & Pole-Free $e_M/\eta, e_G/\eta$ — SymPy `8/8 == 0 PASS`).** Define the Mittag–Leffler function
$$\tilde{g}(w) \;:=\; \frac{\sqrt{w}\coth\sqrt{w} - 1}{w} \;=\; \sum_{n=1}^{\infty} \frac{2}{w + n^2\pi^2} \qquad (w \ge 0). \tag{3.4}$$
From the Stieltjes representation (3.4), $\tilde{g}$ is **completely monotone** on $[0, \infty)$: $(-1)^k \tilde{g}^{(k)}(w) > 0$ for every $k \ge 0$ and $w \ge 0$ (exact algebraic recurrences for $g_0 \dots g_4$ in terms of $c = \sqrt{w}\coth\sqrt{w}$ and $s = w\operatorname{csch}^2\sqrt{w}$ verified `4/4 == 0` in Suite 2A). Consequently, the divided differences
$$\operatorname{dd}_0(a, b) := \frac{\tilde{g}(b) - \tilde{g}(a)}{b - a} = \int_0^1 g_1\bigl((1 - \theta)a + \theta b\bigr)\,d\theta, \qquad \operatorname{dd}_1(a, b) := \frac{g_1(b) - g_1(a)}{b - a} = \int_0^1 g_2\bigl((1 - \theta)a + \theta b\bigr)\,d\theta$$
and all of their first and second partials satisfy **exact componentwise monotonicity** on $[0, \infty)^2$: $\operatorname{dd}_0$ and $\partial_{a, b}\operatorname{dd}_1, \partial^2_{aa, ab, bb}\operatorname{dd}_0$ are strictly **increasing** in $(a, b)$, while $\partial_{a, b}\operatorname{dd}_0$ and $\operatorname{dd}_1$ are strictly **decreasing** in $(a, b)$. Thus, for ANY intervals $A = [a_-, a_+], B = [b_-, b_+] \subset [0, \infty)$ — **even when $A$ and $B$ overlap!** — the exact range of every divided difference and partial derivative is enclosed by evaluating ONLY at the two point pairs $(a_-, b_-)$ and $(a_+, b_+)$ (using exact Taylor expansion when $|b - a| < 1/64$), completely eliminating interval division by $B - A$! Substituting $z\coth z = 1 + z^2\tilde{g}(z^2)$ yields the exact pole-free identities (verified `4/4 == 0` in Suite 2A, with zero $1/t$ or $1/\eta$ singularities):
$$\frac{e_M}{\eta} = \frac{N_M}{D_M}, \qquad D_M = (2 - \eta)\bigl[(2 - \eta)^2\tilde{g}((2 - \eta)^2 x^2) - \eta^2\tilde{g}(\eta^2 x^2)\bigr], \qquad N_M = 8(1 - \eta)(4 - \eta)x^2\operatorname{dd}_0((2 - \eta)^2 x^2, 4 x^2) + (4 - 6\eta + \eta^2)\tilde{g}((2 - \eta)^2 x^2) + \eta^2\tilde{g}(\eta^2 x^2),$$
$$\frac{e_G}{\eta} = -\frac{N_G}{D_G}, \qquad D_G = (1 - \eta)^3\tilde{g}((1 - \eta)^2 t^2) + \tilde{g}(t^2) - (2 - \eta)\eta^2\tilde{g}(\eta^2 t^2), \qquad N_G = (1 - 2\eta)(2 - \eta)t^2\operatorname{dd}_0((1 - \eta)^2 t^2, t^2) + (1 - 3\eta + \eta^2)\tilde{g}((1 - \eta)^2 t^2) + \eta^2\tilde{g}(\eta^2 t^2).$$

**Lemma III.5 (Exact Small-$t$ and $\eta \to 0^+$ Diagonal Limits — SymPy `5/5 == 0 PASS`).** Writing $u = \rho v$ and $t = \kappa v$:
1. As $t \to 0^+$ at fixed $(\eta, \rho)$:
   $$\mathcal{B}(\eta, t, \rho) = \frac{(1 - \eta)(2 - \eta)(4\rho^2 - 1)}{6}\, t^2 + O(t^4), \qquad \frac{J(\eta, t, \rho)}{\eta} = -\frac{(6 - \eta)(4\rho^2 - 1) + \eta^2(14 - 16\rho^2)}{12}\, t^2 + O(t^4), \tag{3.5}$$
   giving on the diagonal $\rho = 1/2$ the exact universal coefficient $J(\eta, t, 1/2) / (\eta^3 t^2) = -\frac{5}{6} + O(t^2)$.
2. On the diagonal $\rho = 1/2$ as $\eta \to 0^+$ at fixed $t > 0$ (with $z_0 := e^{-2t} \in (0, 1)$ and $f := 1 - z_0^2 - 4 t z_0 = 2 e^{-2t}(\sinh(2t) - 2t) > 0$):
   $$\lim_{\eta \to 0^+} \frac{\mathcal{B}(\eta, t, 1/2)}{\eta^2} = c_0(t) := -\frac{t^2 f^2}{4(1 - z_0)^4} < 0, \qquad \lim_{\eta \to 0^+} \frac{J(\eta, t, 1/2)}{\eta^3} = d_0(t) := \frac{t^2 f\, P_d(t)}{8(1 - z_0)^5\bigl(t(1 + z_0) - (1 - z_0)\bigr)} < 0, \tag{3.6}$$
   where $P_d(t) := 16 t^3 z_0^2 - 28 t^2 z_0(1 - z_0^2) + 28 t z_0(1 - z_0)^2 - (1 - z_0)^3(1 + z_0)$.
   *Proof of $d_0(t) < 0$ for all $t > 0$:* Since $t(1 + z_0) - (1 - z_0) = (1 - z_0)(t\coth t - 1) > 0$ and $f > 0$, the sign of $d_0(t)$ is that of $P_d(t)$. Multiplying by $e^{4t}$ produces the exact odd entire function
   $$e^{4t} P_d(t) \;=\; 16 t^3 - 56 t^2\sinh(2t) + 56 t(\cosh(2t) - 1) - 2\sinh(4t) + 4\sinh(2t) \;=\; -\sum_{m=2}^{\infty} \bigl[2^{2m+2} + 14(2m + 1)(2m - 2) - 4\bigr]\frac{(2t)^{2m+1}}{(2m+1)!} \;<\; 0$$
   (the $t^1$ and $t^3$ coefficients vanish identically and every odd term $n = 2m + 1 \ge 5$ has strictly negative coefficient since $2^{n+1} + 14 n(n - 3) - 4 > 0$). Thus $d_0(t) < 0$ unconditionally for all $t > 0$ (and `[2a]` further certifies $J/\eta^3 < 0$ uniformly on $\eta \in (0, 1/32],\, t \in [3/4, 4]$). $\square$

### 3.2 Complete Resolution of the V11 Suite 2 Mystery

In V11 Track 4 Suite 2, the auxiliary rationalized function $g := \frac{\Delta P}{\Delta\alpha} - \Delta Q$ was strictly decreasing on `29/29` arches for $\kappa \le 2$ (where $\Delta\alpha > 0$ unconditionally by Theorem A0), but failed monotonicity on `3/9` arches for $\kappa > 2$. Lemma III.1 completely resolves this phenomenon:
- For $\kappa > 2$, $\alpha_G(\kappa, v)$ can exceed $\frac{1}{2(\kappa - 1)}$ (equivalently $e_G < 0$), so $\Delta\alpha = \frac{e_M + e_G}{2(\kappa - 1)}$ can change sign along an arch (and vanishes on the locus $e_M(u) + e_G(v) = 0$).
- Crucially, by Lemma III.1(4), whenever $u \ge v/2$ and $\Delta\alpha \le 0$, we have $\Delta P > 0$ and $\Delta Q > 0$, hence $\mathcal{B} = \Delta P - \Delta\alpha\,\Delta Q \ge \Delta P > 0$ strictly! Conversely, on $u \le v/2$ where $\mathcal{B} < 0$, the sign-change locus $\Delta\alpha = 0$ cannot produce a fold: every zero of $\Delta\alpha$ along a physical Regime III arch occurs strictly in the upper half $u > v/2$ where $\mathcal{B} = \Delta P > 0$.
- Thus at any point where $\Delta\alpha$ crosses zero, the fold function $\mathcal{B} = \Delta\alpha \cdot g$ smoothly passes through $\Delta P > 0$ with **no zero and no second fold**, while $g = \mathcal{B}/\Delta\alpha$ simply suffers a **$\pm\infty$ vertical asymptote**! Working directly with the non-singular fold pair $(\mathcal{B}, J)$ completely eliminates this artificial pole.

---

## 4. Theorem 2 & Grand Closure Corollary (Category I + II, Suite 2B): Unconditional Global Complex $n = 2$ Capped Duality Across 100% of Regime III (and 100% of $p \in (1, 2)$)

> **Theorem 2 (Unconditional Global Complex $n = 2$ Capped Duality Across 100% of Regime III — Category I + II Computer-Certified, Suite 2B).**
> For **every** $p \in (1, 4/3]$ ($\kappa \in [2, \infty)$) and **every** $\Lambda > 2^{2\kappa - 1}$:
> 1. At every physical point $(u, v)$ of the irreducible complex $2 \times 2$ Holden arch satisfying $\mathcal{B}(u, v) = 0$, the arch fold derivative obeys $J(u, v) = \frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$ strictly.
> 2. Consequently, by the all-$\kappa > 1$ hyperbolic arch connectedness, Rolle existence, and Common 3-Interval Reduction (`v10_global_capped_duality_closure.md` Theorem 1 & §3.1; `v11_all_p_n2_capped_duality_and_flux.md` Proposition A2(3)), $\mathcal{B}$ has a **unique** zero $v_{\mathrm{fold}} \in (v_a(\Lambda), v_b(\Lambda))$ (crossing strictly from $+$ to $-$), dividing the arch into three exact intervals:
>    - $(v_a, v_{\mathrm{fold}}]$ ($\mathcal{B} \ge 0$, uncapped $e_1 > \sigma_+$): $\mathcal{R}_p^{\mathrm{cap}}(v) = 1 - e_0/e_1$ is strictly decreasing from $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1) = 1 + \sigma_-/\sigma_+$;
>    - $[v_{\mathrm{fold}}, v_{\mathrm{RG}}]$ ($\mathcal{B} \le 0$, uncapped $e_1 \ge \sigma_+$): $\mathcal{R}_p^{\mathrm{cap}}(v) = 1 - e_0/e_1$ is strictly increasing up to $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) = 1 - e_0(v_{\mathrm{RG}})/\sigma_+ > \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$;
>    - $[v_{\mathrm{RG}}, v_b)$ ($\mathcal{B} < 0$, capped $e_1 \le \sigma_+$): $\mathcal{R}_p^{\mathrm{cap}}(v) = 1 - e_0/\sigma_+$ is strictly decreasing down to $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$.
> 3. Therefore, there exists a **unique** irreducible $\mathrm{RG}_2(\Lambda)$ block (up to $U(1) \times \mathbb{R}_{>0}$ and permutation), and
>    $$\max_{A \in \mathcal{H}_2^{\mathbb{C}}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(A) \;=\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) \;>\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1). \tag{4.1}$$

> **Grand Closure Corollary (Global Complex $n = 2$ Capped Duality Across 100% of $p \in (1, 2)$).**
> Combining Theorem 2 ($\kappa \in [2, \infty)$, $p \in (1, 4/3]$) with signed-off V11 Track 4 Theorem A4 ($\kappa \in (1, 2]$, $p \in [4/3, 2)$), equality (4.1) holds **unconditionally for every $p \in (1, 2)$ and every $\Lambda > 2^{2\kappa - 1}$**, attained uniquely at $\mathrm{RG}_2(\Lambda)$.

### 4.1 Complete 17-Piece Regime III Proof Atlas & Exact Rational Contiguity (Suite 2B)

**Zero-Float Certification Discipline.** Every interval endpoint, rational constant (`iv_rat(p, q)`), Taylor remainder, exact dyadic MVT center (`exact_mid_pt`), and certified inequality inside Suite 2B uses **100% pure outward-rounded `mpmath.iv`** (`prec` $\in \{64, 96, 100, 115\}$ bits, zero IEEE-754 `float` in any certified bound or prune; `float(...)` appears exclusively inside axis-splitting heuristics and display strings). On `3b-1` ($t \le 1$), the zero-pole $\operatorname{sinhc}(w)$ representation eliminates the $t^2/(1 - e^{-2t})^2$ double pole, while on `3b-2` and `3b-3`, Ratz gradient-scaled axis selection accelerates convergence.

The complete atlas partitions 100% of $\mathcal{D}_{\mathrm{III}} = \{(\eta, v, \rho) : \eta \in (0, 1/2],\, v > 0,\, \rho \in (\frac{1-\eta}{2-\eta}, 1)\}$ into `17` gap-free pieces (`16` zero-float `mpmath.iv` certifier blocks — `[Pre]` across 4 strips plus `15` domain blocks — and `1` pure Category I analytic block `C1-small` from Lemma III.2):

| # | Tag | Exact Domain (in $\eta = 1/\kappa$, $v$, $t = v/\eta$, $\rho = u/v$) | Certified Statement & Method | Prec | Evals | Rem | Wall time |
|---:|---|---|---|---:|---:|---:|---:|
| 1 | `[Pre]` | $\eta \in (0, 1/2]$, $u > 0$ (4 strips: $x \le 3/4$, $x \in [3/4, 4]$, $x \ge 4$ split at $u = 1/4$) | Global $e_M'(u) < 0$ (prerequisite for `B1` cone collapse; strips `(389, 8363, 1, 23)`) | 96/64 | `8776` | `0` | `5.93s` |
| 2 | `[A1]` | $\eta \in (0, 1/4]$, $v \ge 3/4$, all $\rho \in (\frac{1-\eta}{2-\eta}, 1)$ | Outer exp box $(R, S) = (e^{-2v}, e^{-2u})$: $\mathcal{B} \neq 0$ or $J < 0$ | 64 | `16312` | `0` | `8.29s` |
| 3 | `[A2]` | $\eta \in [1/4, 1/2]$, $v \ge 2$, all $\rho \in (\frac{1-\eta}{2-\eta}, 1)$ | Outer exp box $(R, S)$: $\mathcal{B} \neq 0$ or $J < 0$ | 64 | `1252` | `0` | `0.36s` |
| 4 | `[A3]` | $\kappa \in [2, 4]$ ($\eta \in [1/4, 1/2]$), $v \in [3/4, 2]$, all $\rho \in (\frac{\kappa-1}{2\kappa-1}, 1)$ | Direct `IVJet3` MVT $(\kappa, v, \rho)$: $\mathcal{B} \neq 0$ or $J < 0$ | 64 | `66414` | `0` | `58.78s` |
| 5 | `[B1]` | $v \in (0, 3/4]$, $t \ge 4$ ($\tau = \eta/v \in (0, 1/4]$), $\rho \in (\frac{1-\eta}{2-\eta}, 1/2]$ | 2D cone collapse via Lemma III.1 + `[Pre]`: $\mathcal{B} < 0$ on all $u \le v/2$ | 64 | `287` | `0` | `2.30s` |
| 6 | `[B2s2]` | $v \in (0, 3/4]$, $\tau \in (0, 1/4]$, $u \in [v/2 + v^2/2, v)$ | 2D bound $e_M(v/2 + v^2/2) + e_G(v) < 0 \implies \mathcal{B} > 0$ (Lemma III.1(4)) | 64 | `574` | `0` | `0.13s` |
| 7 | `[B2s1]` | $v \in (0, 3/4]$, $\tau \in (0, 1/4]$, $u \in [v/2, v/2 + v^2/2]$ | 3D `DDPair` cancellation-free $(v, \tau, \alpha)$: $\mathcal{B} \neq 0$ or $J < 0$ | 64 | `90062` | `0` | `51.91s` |
| 8 | `C1-sm` | $\eta \in (0, 1/2]$, $t \in (0, 1]$, $\rho \in (\frac{1-\eta}{2-\eta}, 1/2]$ | **Category I analytic (Lemma III.2):** $\Lambda(u, v) < 2^{2\kappa - 1}$ (non-physical!) | exact | — | `0` | — |
| 9 | `[C2d]` | $\eta \in (0, 1/2]$, $t \in (0, 3/4]$, $\rho = 1/2$ (diagonal base) | `ESer3`/`EvSer` even-$t^2$ Taylor model: $J(v/2, v)/(\eta^3 t^2) < 0$ | 115 | `116` | `0` | `2.15s` |
| 10 | `[C2s]` | $\eta \in (0, 1/2]$, $t \in (0, 1/8]$, $\rho \in [1/2, 1]$ | `RPair`/`EvSer` FTC: $\partial_\rho J / (\eta t^2) < 0$ + `[C2d]` $\implies J < 0$ | 115 | `1082` | `0` | `4.29s` |
| 11 | `[2a]` | $\eta \in (0, 1/32]$, $t \in [3/4, 4]$, $\rho = 1/2$ (diagonal base) | `EtaSer` $\eta$-series: $\mathcal{B}/\eta^2 < 0$ ($t \ge 1$) and $J/\eta^3 < 0$ ($t \in [3/4, 4]$) | 100 | `3336` | `0` | `12.92s` |
| 12 | `[2b]` | $\eta \in [1/32, 1/2]$, $t \in [3/4, 4]$, $\rho = 1/2$ (diagonal base) | `J3` MVT + exact monotone `_dd_pt`: $\mathcal{B} < 0$ ($t \ge 1$) and $J < 0$ ($[3/4, 4]$) | 64 | `15318` | `0` | `21.66s` |
| 13 | `[3a]` | $\eta \in (0, 1/2]$, $t \in [1, 4]$, $\rho \in (\frac{1-\eta}{2-\eta}, 1/2]$ | Cone-rect FTC ($\theta \in [0, 1]$): $\partial_\rho \mathcal{B} > 0$ + `[2a]`/`[2b]` $\implies \mathcal{B} < 0$ | 64 | `25091` | `0` | `36.45s` |
| 14 | `[3b1L]` | $\eta \in (0, 1/2]$, $t \in [1/8, 1]$, $\rho \in [1/2, 33/64]$ | Zero-pole `sinhc` `JetTR` FTC: $\partial_\rho(J/\eta) < 0$ + `[C2d]`/`[2a]`/`[2b]` $\implies J < 0$ | 64 | `13114` | `0` | `20.30s` |
| 15 | `[3b1H]` | $\eta \in (0, 1/32]$, $t \in [1, 4]$, $\rho \in [1/2, 33/64]$ | Decaying-exp `JetTR` FTC: $\partial_\rho(J/\eta) < 0$ + `[2a]` $\implies J < 0$ | 64 | `15002` | `0` | `22.81s` |
| 16 | `[3b2]` | $\eta \in (0, 1/2]$, $t \in [1/8, 4]$, $\rho \in [5/8, 1]$ | `J3` MVT (`mode="B"`) + Ratz split: $\mathcal{B} > 0$ strictly | 64 | `20057` | `0` | `17.29s` |
| 17 | `[3b3]` | $\eta \in (0, 1/2], t \in [1/8, 4], \rho \in [33/64, 5/8]$ $\cup$ $\eta \in [1/32, 1/2], t \in [1, 4], \rho \in [1/2, 33/64]$ | Single-pass `J3` MVT (`mode="BJ"`) + Ratz split: $\mathcal{B} \neq 0$ or $J < 0$ | 64 | `65499` | `0` | `103.30s` |
| | **TOTAL** | **100% of $\mathcal{D}_{\mathrm{III}}$ (`[CONT]` exact rational contiguity: `0` gaps)** | **`17/17` pieces certified (`rem=0` everywhere)** | | **`342292`** | **`0`** | **`369.08s`** |

**Exact Rational Contiguity Verification (`[CONT]`):**
1. **Partition in $v$:** $(0, \infty) = (0, 3/4] \cup [3/4, \infty)$.
2. **Region A ($v \ge 3/4$):** $\eta \in (0, 1/4] \times [3/4, \infty)$ (`[A1]`) $\cup$ $\eta \in [1/4, 1/2] \times [3/4, 2]$ (`[A3]`) $\cup$ $\eta \in [1/4, 1/2] \times [2, \infty)$ (`[A2]`).
3. **Region B ($v \in (0, 3/4]$, $t = v/\eta \ge 4 \iff \tau = \eta/v \in (0, 1/4]$):** Since $v/2 + v^2/2 \le \frac{7}{8} v < v$ for $v \le 3/4$, $\rho$-slices $(\frac{1-\eta}{2-\eta}, 1/2]$ (`[B1]`), $[v/2, v/2 + v^2/2]$ (`[B2s1]`), and $[v/2 + v^2/2, v)$ (`[B2s2]`) cover 100% of Region B.
4. **Region C ($v \in (0, 3/4]$, $t \in (0, 4]$):**
   - *Lower cone $\rho \in (\frac{1-\eta}{2-\eta}, 1/2]$:* $t \in (0, 1]$ (`C1-sm`, Cat I analytic) $\cup$ $t \in [1, 4]$ (`[3a]` anchored on `[2a]` $\cup$ `[2b]` at $\rho = 1/2$).
   - *Diagonal base $\rho = 1/2$:* $t \in (0, 3/4]$ (`[C2d]`) $\cup$ $t \in [3/4, 4]$ (`[2a]` on $\eta \in (0, 1/32]$ $\cup$ `[2b]` on $\eta \in [1/32, 1/2]$).
   - *Upper cone $\rho \in [1/2, 1)$:* $t \in (0, 1/8]$ (`[C2s]` anchored on `[C2d]`) $\cup$ $t \in [1/8, 4]$ covered exactly by $\rho \in [1/2, 33/64]$ (`[3b1L]` on $t \in [1/8, 1]$, `[3b1H]` on $\eta \le 1/32, t \in [1, 4]$, and `[3b3]` on $\eta \in [1/32, 1/2], t \in [1, 4]$) $\cup$ $\rho \in [33/64, 5/8]$ (`[3b3]`) $\cup$ $\rho \in [5/8, 1]$ (`[3b2]`).

Every boundary rational matches identically with zero gaps, establishing Theorem 2 and the Grand Closure Corollary unconditionally.

---

## 5. Audit 3 (Category II, Suite 3): 55-dps Regime III $2 \times 2$ Arch Extremality & $\mathrm{RG}_2$ 2-Point Polar Certificate

To independently cross-check Theorem 2 and test the 2-point $\mathrm{RG}_2$ Polar Certificate of Theorem 1(4) across deep Regime III (up to $\kappa = 10.0$, $\Lambda \approx 5.95 \times 10^5$), Suite 3 computes $\mathrm{RG}_2(\kappa, m)$ and `17` interior complex Hermitian arch blocks ($\phi = 0.37$, Holden residuals $< 10^{-45}$) at `55` decimal digits across all `15` pairs $(\kappa, m) \in \{2.01, 2.5, 3.0, 5.5, 10.0\} \times \{2, 10, 50\}$ (`255` blocks total, covering both capped $\delta_{\mathrm{req}} = 0$ and uncapped $\delta_{\mathrm{req}} > 0$ arcs; wall time `31.24s`):

| $\kappa$ | $m$ | $\Lambda(\mathrm{RG}_2)$ | $d_1(\mathrm{RG}_2)$ | $J_{\mathrm{fold}}$ | $\max(\mathcal{R}_p^{\mathrm{cap}} - \mathrm{RG}_2)$ | Uncapped | $\min\lambda(c I_D - I_2)$ | $\min\lambda(c I_P - I_2)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `2.01` | `2` | `8.7203e+00` | `0.22883` | `-1.382e-01` | `-8.11e-04` | `14/17` | `+1.2824e-05` | `-8.5980e-06` |
| `2.01` | `10` | `1.1268e+01` | `0.14145` | `-1.373e-01` | `-9.18e-06` | `13/17` | `+2.8470e-08` | `-2.4406e-07` |
| `2.01` | `50` | `1.6662e+01` | `0.08051` | `-1.200e-01` | `-2.90e-06` | `13/17` | `+2.2128e-08` | `-3.4039e-09` |
| `2.5` | `2` | `1.6905e+01` | `0.34614` | `-7.084e-02` | `-1.13e-03` | `14/17` | `+2.8316e-05` | `+2.6164e-06` |
| `2.5` | `10` | `2.0605e+01` | `0.24820` | `-7.741e-02` | `-2.03e-04` | `14/17` | `+1.2362e-05` | `+1.4815e-06` |
| `2.5` | `50` | `2.8112e+01` | `0.16895` | `-7.656e-02` | `-6.53e-06` | `13/17` | `+7.8898e-08` | `+8.2838e-09` |
| `3.0` | `2` | `3.3447e+01` | `0.43660` | `-4.025e-02` | `-1.29e-03` | `14/17` | `+4.0616e-05` | `+7.8891e-06` |
| `3.0` | `10` | `3.9261e+01` | `0.33849` | `-4.609e-02` | `-2.90e-04` | `14/17` | `+2.4989e-05` | `+5.2530e-06` |
| `3.0` | `50` | `5.0670e+01` | `0.25265` | `-4.841e-02` | `-9.34e-06` | `13/17` | `+1.4501e-07` | `+2.6020e-08` |
| `5.5` | `2` | `1.0471e+03` | `0.67048` | `-6.213e-03` | `-1.36e-03` | `14/17` | `+7.0978e-05` | `+2.7066e-05` |
| `5.5` | `10` | `1.1364e+03` | `0.59537` | `-7.663e-03` | `-5.19e-04` | `14/17` | `+9.7824e-05` | `+3.9696e-05` |
| `5.5` | `50` | `1.2981e+03` | `0.52002` | `-8.810e-03` | `-1.61e-05` | `13/17` | `+4.9821e-07` | `+1.6930e-07` |
| `10.0` | `2` | `5.3051e+05` | `0.81229` | `-1.006e-03` | `-1.24e-03` | `14/17` | `+9.5850e-05` | `+4.4991e-05` |
| `10.0` | `10` | `5.5409e+05` | `0.76419` | `-1.278e-03` | `-6.54e-04` | `14/17` | `+2.0788e-04` | `+1.1028e-04` |
| `10.0` | `50` | `5.9490e+05` | `0.71297` | `-1.518e-03` | `-2.08e-05` | `13/17` | `+1.2379e-06` | `+5.2678e-07` |

**Key Audit Findings:**
1. Every single pair exhibits a unique transversal fold (`J_fold < 0`) and strict global $\mathrm{RG}_2$ dominance (`max(R-RG2) < 0` on all `255/255` blocks).
2. The **Dual 2-point Polar Certificate $c(\delta_{\mathrm{req}}) I_D \succeq I_2$** passes **`15/15` pairs (`255/255` blocks, `0` violations)** across the entire Regime III sweep $\kappa \in [2.01, 10.0]$.
3. The **Primal 2-point Polar Certificate $c(\delta_{\mathrm{req}}) I_P \succeq I_2$** exhibits a narrow boundary transition just above $\kappa = 2$: it fails `3/3` at $\kappa = 2.01$ (`-8.5980e-06`, `-2.4406e-07`, `-3.4039e-09`) — mirroring the Regime II failure of Primal $I_P$ observed at $p = 7/5$ ($\kappa = 1.75$) — and then switches to **100% pass (`12/12`)** for all $\kappa \ge 2.5$!

---

## 6. Census 4 (Category III, Suite 4): 3-Regime Complex Hermitian $3 \times 3$ Holden Block Polar Certificate Census

Suite 4 maps the 3-regime Dual $I_D$ vs Primal $I_P$ Polar Certificate phase diagram on `288` irreducible complex Hermitian $3 \times 3$ Holden blocks (`12` IFT-guided Jacobian perturbations around $\mathrm{RG}_3$ lifted to $\Lambda(\mathrm{RG}_r)$ with $r \in \{3, 4\}$ and nontrivial diagonal phase twists, Holden residual $< 10^{-10}$) across `24` $(p, m)$ pairs spanning all 8 anchor exponents $p \in \{7/4, 5/3, 3/2, 7/5, 4/3, 5/4, 6/5, 11/10\}$ (float64 Newton–LM, wall time `5.27s`).

> **Scope & Conditioning Transparency Notes (Category III):**
> 1. **Bargmann Phase Rigidity Near $\mathrm{RG}_3$:** Because the $1 \times 1$ gauge-transverse Bargmann block of the $3 \times 3$ Holden Jacobian at real symmetric $\mathrm{RG}_3$ is nonsingular, local irreducible $3 \times 3$ solutions near $\mathrm{RG}_3$ are $U(1)^2$-gauge-equivalent to real symmetric blocks (`max|sinB| <= 5.8e-13`), while carrying nontrivial imaginary parts (`min||ImH||` up to `1.22e-01`) that exercise the full complex Hermitian eigendecomposition and Polar Certificate algebra.
> 2. **Float64 Conditioning at $(p = 7/4, m = 50)$:** At $p = 7/4$ ($\kappa = 7/6$), the small scalar root $x_- \approx 2.25 \times 10^{-6}$ drives $d_1(\mathrm{RG}_2) \approx 2.3 \times 10^{-6}$ and $d_2^2 \lesssim 10^{-14}$ (below float64 machine conditioning for $G = D^{1/2} H D^{1/2}$). Suite 4 therefore samples $m \in \{2, 5, 10\}$ at $p = 7/4$ and $m \in \{2, 10, 50\}$ at all 7 remaining anchors (`24` pairs $\times 12 = 288$ blocks).
> 3. **Degenerate Top Eigenvalue at $\mathrm{RG}_3$:** Because $\widehat{E}(\mathrm{RG}_3)$ has a doubly-degenerate top eigenvalue $\sigma_+$, generic smooth $3 \times 3$ perturbations split $\sigma_+$ into $\sigma_+ \pm c\|\delta d\|$ (naturally exercising the uncapped $\delta_{\mathrm{req}} > 0$ Polar Certificate of Theorem 1(4)), while Suite 3 covers both capped and uncapped regimes at 55 dps.

| Regime | $p$ | $\kappa$ | $m$ | Measure | Blocks | $\min\|\operatorname{Im} H\|_F$ | $\max|\sin\phi_{\mathrm{Barg}}|$ | $\max(\mathcal{R}_p^{\mathrm{cap}} - \mathrm{RG})$ | $\min\lambda(c I_D - I_3)$ | $\min\lambda(c I_P - I_3)$ |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| I | `7/4` | `1.17` | `2` | `RG_4` | `12` | `6.52e-04` | `1.8e-14` | `-1.521e-03` | `-5.420e-02` (FAIL) | `+7.612e-04` (PASS) |
| I | `7/4` | `1.17` | `5` | `RG_3` | `12` | `2.04e-04` | `3.1e-13` | `-1.639e-04` | `-3.182e-02` (FAIL) | `+1.312e-04` (PASS) |
| I | `7/4` | `1.17` | `10` | `RG_3` | `12` | `6.64e-05` | `5.8e-13` | `-3.348e-05` | `-2.002e-02` (FAIL) | `+3.014e-05` (PASS) |
| I | `5/3` | `1.25` | `2` | `RG_4` | `12` | `4.74e-03` | `1.7e-14` | `-2.200e-03` | `-5.504e-02` (FAIL) | `+1.101e-03` (PASS) |
| I | `5/3` | `1.25` | `10` | `RG_4` | `12` | `8.37e-04` | `3.8e-14` | `-6.231e-05` | `-2.419e-02` (FAIL) | `+5.609e-05` (PASS) |
| I | `5/3` | `1.25` | `50` | `RG_3` | `12` | `9.68e-05` | `5.5e-14` | `-4.800e-06` | `-7.980e-03` (FAIL) | `+4.704e-06` (PASS) |
| II | `3/2` | `1.50` | `2` | `RG_4` | `12` | `2.03e-02` | `7.4e-15` | `-4.238e-03` | `+2.100e-03` (PASS) | `+2.108e-03` (PASS) |
| II | `3/2` | `1.50` | `10` | `RG_4` | `12` | `1.36e-02` | `2.0e-14` | `-1.147e-04` | `+1.018e-04` (PASS) | `+1.027e-04` (PASS) |
| II | `3/2` | `1.50` | `50` | `RG_4` | `12` | `4.80e-03` | `1.9e-14` | `-5.231e-06` | `+5.087e-06` (PASS) | `+5.119e-06` (PASS) |
| II | `7/5` | `1.75` | `2` | `RG_4` | `12` | `4.40e-02` | `5.7e-15` | `-6.080e-03` | `+3.049e-03` (PASS) | `-9.018e-03` (FAIL) |
| II | `7/5` | `1.75` | `10` | `RG_4` | `12` | `2.97e-02` | `9.4e-15` | `-1.575e-04` | `+1.418e-04` (PASS) | `-6.255e-03` (FAIL) |
| II | `7/5` | `1.75` | `50` | `RG_4` | `12` | `1.99e-02` | `1.5e-14` | `-7.039e-06` | `+6.899e-06` (PASS) | `-2.710e-03` (FAIL) |
| II | `4/3` | `2.00` | `2` | `RG_4` | `12` | `6.15e-02` | `5.9e-15` | `-7.747e-03` | `+3.887e-03` (PASS) | `+3.746e-03` (PASS) |
| II | `4/3` | `2.00` | `10` | `RG_4` | `12` | `4.86e-02` | `6.0e-15` | `-1.939e-04` | `+1.745e-04` (PASS) | `+1.619e-04` (PASS) |
| II | `4/3` | `2.00` | `50` | `RG_4` | `12` | `3.20e-02` | `1.2e-14` | `-8.391e-06` | `+8.223e-06` (PASS) | `+7.665e-06` (PASS) |
| III | `5/4` | `2.50` | `2` | `RG_4` | `12` | `8.00e-02` | `4.0e-15` | `-1.028e-02` | `+5.164e-03` (PASS) | `+5.163e-03` (PASS) |
| III | `5/4` | `2.50` | `10` | `RG_4` | `12` | `8.16e-02` | `4.5e-15` | `-2.561e-04` | `+2.304e-04` (PASS) | `+2.304e-04` (PASS) |
| III | `5/4` | `2.50` | `50` | `RG_4` | `12` | `6.35e-02` | `2.8e-15` | `-1.057e-05` | `+1.035e-05` (PASS) | `+1.035e-05` (PASS) |
| III | `6/5` | `3.00` | `2` | `RG_4` | `12` | `9.15e-02` | `5.1e-15` | `-1.264e-02` | `+6.352e-03` (PASS) | `+6.350e-03` (PASS) |
| III | `6/5` | `3.00` | `10` | `RG_4` | `12` | `9.02e-02` | `3.3e-15` | `-3.110e-04` | `+2.797e-04` (PASS) | `+2.796e-04` (PASS) |
| III | `6/5` | `3.00` | `50` | `RG_4` | `12` | `8.69e-02` | `3.3e-15` | `-1.247e-05` | `+1.222e-05` (PASS) | `+1.222e-05` (PASS) |
| III | `11/10` | `5.50` | `2` | `RG_4` | `12` | `9.05e-02` | `8.7e-15` | `-2.446e-02` | `+1.235e-02` (PASS) | `+1.235e-02` (PASS) |
| III | `11/10` | `5.50` | `10` | `RG_4` | `12` | `1.12e-01` | `8.2e-15` | `-5.687e-04` | `+5.103e-04` (PASS) | `+5.100e-04` (PASS) |
| III | `11/10` | `5.50` | `50` | `RG_4` | `12` | `1.22e-01` | `2.8e-15` | `-2.117e-05` | `+2.069e-05` (PASS) | `+2.068e-05` (PASS) |

**Exact 3-Regime Phase Diagram (`24/24` pairs covered cleanly by at least one Polar Certificate!):**
- **Regime I ($p \in (3/2, 2)$, `6` pairs):** **Primal $I_P$ passes `6/6`**, while Dual $I_D$ fails `6/6` (`0/6`).
- **Regime II ($p \in [4/3, 3/2]$, `9` pairs):** **Dual $I_D$ passes `9/9`**, while Primal $I_P$ passes `6/9` (failing `3/3` at $p = 7/5$).
- **Regime III ($p \in (1, 4/3)$, `9` pairs):** **Both Dual $I_D$ (`9/9`) and Primal $I_P$ (`9/9`) pass** at $p \in \{5/4, 6/5, 11/10\}$ (with Suite 3 revealing that Primal $I_P$ only finishes its sign crossover just above $\kappa = 2$, whereas Dual $I_D$ passes uniformly across the entire union of Regimes II and III!).

---

## 7. Category IV Open Frontier & Reproducibility Footer

**Open Problems (Explicitly Unproved):**
1. Extending the 3-line Polar Certificate $c(\delta_{\mathrm{req}}) I_{D, P}(A; \delta_{\mathrm{req}}) \succeq I_n$ from empirical confirmation (Suite 4) and exact $n = 2$ closure (Theorem 2) to a Category I all-$n \ge 3$ operator proof across all $p \in (1, 2)$ (Primal $I_P$ on Regime I, Dual $I_D$ on Regimes II–III).
2. Replacing the `16`-block zero-float `mpmath.iv` certification of Theorem 2 (`Suite 2B`) with a purely computer-free analytic proof of Regime III fold transversality.
3. Proving or disproving the global non-existence of nonzero-Bargmann-invariant complex Hermitian $n \times n$ Holden blocks ($n \ge 3$) away from real $\mathrm{RG}_n$ branches, and settling $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m)$ for all $p \in (1, 2) \setminus \{3/2, 4/3\}$.

**Reproducibility Record:**
- Script: `v12_regime3_n2_polar_duality.py`
- Script SHA-256: `d893d69a0228365f5a4075844b6bf2cca062b64250b817ad271ebe70d56c7cd3`
- Verification command: `python3 -B -u -W default v12_regime3_n2_polar_duality.py`
- Result: `EXIT=0`, `0` stderr bytes (`0` warnings), `421.63s` wall time on `8` workers (`Suite 0: 0/0/0/0 PASS`, `Suite 1: 6/6 + 60-dps + 3/3 raw-G counterexamples PASS`, `Suite 2A: 15/15 == 0 PASS`, `Suite 2B: 17/17 pieces rem=0, 342292 evals, 0 contiguity gaps PASS`, `Suite 3: 15/15 pairs / 255 blocks PASS`, `Suite 4: 24/24 pairs / 288 blocks PASS`).
