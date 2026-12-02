# All-$p$ $n = 2$ Hyperbolic Connectedness, Exact Global Complex $n = 2$ Capped Duality & `RG2` Uniqueness at $p = 3/2$ and $p = 4/3$, 3-Line $3\times 3$ Zero-Bargmann-Flux Theorem on $p \in [4/3, 2)$, All-$n$ Type-II Spectral Barrier, & $\mathcal{C}_3/\mathcal{C}_4$ Arch Anatomy

**Deliverable Package (V10 Closure Track — `#408`):**
- **Verification Script:** [v10_global_capped_duality_closure.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_global_capped_duality_closure.py) (`1429` lines, `62771` bytes, `24` top-level / `36` total functions, `18037` AST nodes, `0` AST unused imports, `0` AST unused locals, `0` forbidden references; 100% self-contained stdlib + `numpy` + `scipy` + `mpmath` + `sympy` only; SHA-256 `06262b7ce2ca289d179d712e22018f8a7a6d679ab0c367c955358e46b388ff44`)
- **Fresh Execution (`python3 -B -u -W default`):** **EXIT CODE `0`** in `50.27s` (`Suite 0: 1.78s`, `Suite 1: 0.73s`, `Suite 2: 3.37s`, `Suite 3: 0.38s`, `Suite 4: 44.01s`), `0` stderr bytes (`0` warnings), **Suites 0–4 ALL PASS with `0` violations**.
- **Scope Compliance:** Zero edits to `/Users/marcio/Downloads/Core Rank`, zero edits to frozen V1–V9 or already-signed / peer V10 files, zero external file I/O.

---

## Executive Summary & Strict 4-Category Epistemic Status Ledger

Fix any Schatten exponent $p \in (1, 2)$ and set the Holden exponent $\kappa := \frac{p}{2(p - 1)} \in (1, \infty)$. For $\Lambda > 2^{2\kappa - 1}$, the scalar Holden equation $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ has two roots $0 < x_-(\Lambda) < \frac{\kappa - 1}{\kappa} < 1 < x_+(\Lambda)$ with charges $\sigma_+(\Lambda) := x_+^{\kappa - 1}(x_+ - 1) > 0$ and $\sigma_-(\Lambda) := x_-^{\kappa - 1}(1 - x_-) > 0$. On the complex Hermitian $n\times n$ Holden manifold
$$\mathcal{H}_p^{(n)}(\Lambda) \;:=\; \Big\{(D, H) \in \operatorname{Diag}_{++}(n) \times \mathbb{H}_{++}^n \;:\; M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}\Big\}, \qquad M := D + H,\;\; G := D^{1/2} H D^{1/2},$$
the charge matrix $E := D^{-1/2} G^\kappa D^{-1/2} - \Lambda^{-1} M^{2\kappa - 1}$ commutes with $D$, so $\widehat{E} := D^{1 - 2\kappa} E$ is diagonal whenever $d_0, \dots, d_{n-1}$ are pairwise distinct (and diagonalizable by a $D$-commuting unitary in general), yielding the capped duality ratio
$$\mathcal{R}_p^{\mathrm{cap}}(D, H) \;:=\; 1 - \frac{\lambda_{\min}(\widehat{E})}{\max\!\big(\sigma_+(\Lambda),\, \lambda_{\max}(\widehat{E})\big)}.$$
For rank-1 reducible blocks ($H = \operatorname{diag}(x_i) D$ with $x_i \in \{x_-, x_+\}$), $\mathcal{R}_p^{\mathrm{cap}} \le 1 + \frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)} =: \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$. On any $(1, n - 1)$ 2-level regular Clarke stationary point (ordered $d_0 = 1 > d_1 > \dots > d_{n-1} > 0$, $\hat e_1 = \dots = \hat e_{n-1} =: e$, $W_\perp := \sum_{k=1}^{n-1} d_k^{2\kappa}$), **Type I** is the unique RG balance $e = \sigma_+$, while a hypothetical **Type II** stationary point satisfies $e > \sigma_+$ and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = \hat e_0 + W_\perp e = 0$.

This closure deliverable proves **three complete, unconditional, zero-gap analytic theorems** (matching Suites 0–3 one-to-one) together with **one 120-dps extreme-arch certification and one $n \in \{3, 4\}$ global Type-II / complex-flux empirical probe** (Suites 2C & 4):

| Category | Claims & Exact Scope | Verification Anchor |
|---|---|---|
| **1. Proved Analytically (Unconditional, Zero Gaps)** | **(a) Theorem 1 (All $1 < p < 2$, all $\Lambda > 2^{2\kappa - 1}$):** Exact triangle-inequality $|z|^2$ formula on $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$, 1-line positivity of $\cosh y_M - \cosh(y_G - \delta)$, exact connectedness $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda) / (U(1)\times\mathbb{R}_{>0}) \cong (y_{G,\min}, y_{G,\max})$ via double-Rolle palindromic uniqueness at $(x_-, x_+)$ ($d_1 = q^\kappa$, $w_{G,\min} = w_{M,\min} = -\frac{1}{2}\ln q$) and $\sinh/\cosh$ uniqueness at $(x_-, x_-)$ ($d_2 \in (x_-, 1)$), 2-line proof $d_2 < d_1 \implies y_{G,\min} = \frac{1}{2}\ln\frac{1+x_+}{1+x_-} < y_{G,\max}$, exact $\delta$-symmetry $\hat e_1(\delta) = \hat e_0(-\delta)$, Gibbs–Duhem $U' = 2\kappa(\ln\cosh\delta)' V$, exact $W$-identity $(\ln W)' = (\ln F_M)' / (\kappa S_M)$, and $\Lambda$-free universal fold equation $(\alpha_M - \alpha_G)(Q_M - Q_G) = \Psi_G^2 - \Psi_M^2$.<br>**(b) Theorem 2 (Exact $p = 3/2$ for all $\Lambda > 4$, AND exact $p = 4/3$ for all $\Lambda > 8$):** Two complete 5-line *Book* proofs of global uniqueness of `RG2` and exact global complex $n = 2$ Capped Duality $\max_{\mathcal{H}_p^{(2)}(\Lambda)}\mathcal{R}_p^{\mathrm{cap}} = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2)$ (strictly beating `RG1`), via exact genus-0 $4\Lambda - R(u)$ ($p = 3/2$) and exact palindromic $R_2(v) - \Lambda$ ($p = 4/3$), with 1-line polynomial factorizations of strict fold interiority ($|z_*|^2 > 0$, $d_* \in (0, 1)$).<br>**(c) Theorem 3 (3-Line $3\times 3$ Zero-Bargmann-Flux & All-$n$ Type-II Spectral Barrier):** (i) For **every** $p \in [4/3, 2)$ ($1 < \kappa \le 2$), **every** $\Lambda > 0$, and **every** $D \succ 0$, every complex Hermitian $3\times 3$ Holden block $(D, H) \in \mathcal{H}_p^{(3)}(\Lambda)$ satisfies $\operatorname{Im}(H_{01}H_{12}H_{20}) = 0$ and is diagonally unitarily equivalent to a real symmetric matrix (3-line Genocchi–Hermite proof). (ii) For **every** $1 < p < 2, n \ge 2$, the exact Equal-Charge Envelope Law $\dot{\hat e}_0 = -W_\perp \dot e$ holds along $\mathcal{C}_n(\Lambda)$, with sharp Clarke local maximality of `RG_n` iff $\rho_n < 1$. (iii) For **every** $1 < p < 2, n \ge 2, \Lambda > 2^{2\kappa - 1}$, every complex block with $\lambda_{\min}(\widehat{E}) = \hat e_0 < 0$ on a maximal-weight coordinate $d_0 = \max_k d_k = 1$ and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \ge 0$ satisfies $\mathcal{R}_p^{\mathrm{cap}} \le 1 + W_\perp \le n$ (strict $< n$ whenever $d_{n-1} < 1$, with equality $\mathcal{R}_p^{\mathrm{cap}} = 1 + W_\perp$ at maximal-weight Type II), unconditionally excluding maximal-weight Type II from exceeding `RG1` whenever $\frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)} \ge n - 1$ and forcing $W_\perp > \frac{1}{m - 1}$ to beat `RG_n`. | Suite 0 (`S1`–`S8` SymPy `EXACT 0`), Suite 1 (`24/24` 100-dps), Suite 2A (`8/8` 60-dps), Suite 2B (`8/8` 60-dps), Suite 3 (`3A`/`3A'`/`3B`) |
| **2. Computer-Certified Algebraically (Exact Symbolic)** | Exact SymPy `EXACT 0` algebraic verifications `S1`–`S8` in Suite 0: `S1`–`S3` ($p = 3/2$ genus-0 parametrization, $|z|^2$, $\frac{d\hat e_0}{du}|_\Lambda$, Gibbs–Duhem, $R'(u)$, and fold interiority factorizations), `S4`–`S5` ($p = 4/3$ palindromic $\frac{d\hat e_0}{dv}|_\Lambda$, $R_2'(v)$, $R_2(1) = \frac{27}{4}$, and fold interiority factorizations), `S6` (symbolic-$\kappa$ $W$-identity, $G$-twin identity, $\kappa S_G - 1 = \frac{\sinh((2\kappa-1)w)}{\sinh w}$), `S7` (endpoint-ordering $q$-identity & $d$-monotonicity), and `S8` (gauge-free $3\times 3$ Bargmann-flux quadratic identity over $\mathbb{C}$). | Suite 0 (`8/8` SymPy `EXACT 0`, `1.78s`) |
| **3. High-Precision Numerical & Empirical Discovery (NOT Proved Globally)** | **(a) Suite 2C (120-dps All-$p$ Extreme-Arch Convexity):** Across `40/40` extreme $(\kappa, x_+) \in [1.03, 10.0] \times [1.005, 25.0]$ arches (spanning $d \in [2.545\times 10^{-49}, 0.8624]$), $b = H_{11}$ is strictly decreasing, $\frac{d^2\hat e_0}{db^2} > 0$ strictly (`global min = 3.748e-16`), and $\hat e_1$ has a unique fold peak (`fold_cnt = 1`, $\hat e_1^* > \sigma_+$); by contrast, $d(y_G)$ is **non-monotone** on `4/40` large-$\kappa$ arches (`3.00/25.0`, `5.00/25.0`, `10.0/5.00`, `10.0/25.0`), showing $b$ (not $d$) is the universal convex coordinate.<br>**(b) Suite 4A ($\mathcal{C}_3, \mathcal{C}_4$ Inductive Single-Arch Trace):** Across `13/13` $(n, p, m)$ arches ($n = 3$: all 6 anchors at $m = 2$ plus $m = 10, 50$; $n = 4$: $\{5/3, 3/2, 4/3, 6/5\}$ at $m = 2$), $\mathcal{C}_n(\Lambda)/\mathbb{Z}_2^{n-1}$ forms a single open arch connecting $\mathrm{RG}_{n-1}\oplus(x_+)$ (`+1.0000`) over a unique supercritical fold peak (`1.0621..1.5449`) through unique `RG_n` down to $(x_-, \dots, x_-)$ (`-sig_-/sig_+`), with `max_Tr <= -9.400e-02 < 0`, `maxR/RG = 1.0000000`, `0` Type-II points.<br>**(c) Suite 4B (Complex $3\times 3$ Global Explorer & $\kappa > 2$ Flux Refusal):** Across `450` bounded complex starts yielding `33` genuine irreducible $3\times 3$ blocks (`2`–`10` per row), `0` Type-II, `0` $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \ge 0$, `0` complex-flux (`max_barg <= 3.44e-10`), and `0/25` starts at each $\kappa \in \{2.5, 3.0, 5.0\}$ retained $|\operatorname{Im}(H_{01}H_{12}H_{20})| > 10^{-5}$ under forced $\operatorname{Im}(L_{21}) \ge 0.05$. | Suite 2C (`40/40`), Suite 3A' (`6/6`), Suite 4A (`13/13`), Suite 4B (`450` starts / `33` irr blocks) |
| **4. Open Problems & Honest Scope Boundaries** | **(a)** Analytic proof of $n = 2$ unimodality ($\hat e_0'(y_G) = 0$ unique, or $\frac{d^2\hat e_0}{db^2} > 0$) for general $p \in (1, 2) \setminus \{4/3, 3/2\}$ remains open.<br>**(b)** Analytic proof excluding hypothetical Type-II stationary points on $\mathcal{H}_p^{(n),\mathrm{irr}}(\Lambda)$ for $n \ge 3$ above the near-threshold barrier $\frac{\sigma_-}{\sigma_+} < n - 1$ (including $m = 2$ with $d_1 > 2^{-1/(2\kappa)}$) remains open.<br>**(c)** Analytic proof of $3\times 3$ zero Bargmann flux for $\kappa > 2$ ($p \in (1, 4/3)$, where $f_G'' > 0$) and for $n \ge 4$ (where multiple triangle cycles can carry opposite fluxes) remains open. | Explicitly separated from Category 1–2 throughout |

---

## 1. Suite 0: AST Hygiene Self-Audit & Exact SymPy Certifications (`S1`–`S8`)

`run_suite_0_ast_and_sympy()` parses its own AST and executes eight exact symbolic proofs over $\mathbb{Q}$ / $\mathbb{C}$ (all certified `EXACT 0` in `1.78s`):

- **AST Hygiene:** `1429` lines, `62771` bytes, `24` top-level / `36` total functions, `18037` AST nodes, `unused_imports=0`, `unused_locals=0`, `forbidden_hits=0`, SHA-256 `06262b7ce2ca289d179d712e22018f8a7a6d679ab0c367c955358e46b388ff44`.
- **SymPy Certifications (`8/8` `EXACT 0`):**
  - `[S1]` $p = 3/2$ genus-0 parametrization, $\det(M) = \Lambda\sqrt{dq}$, and exact $|z|^2 = \frac{T^4(1+u^2)}{(1-d)^2} F_1(-F_2)$ factorization.
  - `[S2]` $p = 3/2$ fold derivative $\frac{d\hat e_0}{du}\big|_\Lambda = \frac{T^4 u^3}{1-d}(4\Lambda - R(u))$, Gibbs–Duhem $\frac{d\hat e_0}{du} + d^3\frac{d\hat e_1}{du} = 0$, and $R'(u) = \frac{3(u^2+1)(3u^2-1)(5u^4+2u^2+1)}{u^4}$.
  - `[S3]` $p = 3/2$ fold interiority factorizations $F_1/T$, $-F_2/T$, and $(\Lambda - u(1+u^2))^2 - 4(1+u^2)$ at $\Lambda = R(u)/4$.
  - `[S4]` $p = 4/3$ palindromic fold derivative $\frac{d\hat e_0}{dv}\big|_\Lambda = \frac{4 d^2(1+d)(12 v^4 - 8 v^2 - 1)}{v(1-d)(4 v^2 - 1)^4(2 v^2 - 1)}(R_2(v) - \Lambda)$, $\mu = \Lambda\gamma$, and Gibbs–Duhem $\frac{d\hat e_0}{dv} + d^4\frac{d\hat e_1}{dv} = 0$.
  - `[S5]` $p = 4/3$ $R_2'(v)$, $R_2(1) = \frac{27}{4}$, and exact 1-line interiority factorizations for $|z_*|^2 > 0$ and $\cosh^2\delta_* - 1 > 0$.
  - `[S6]` General-$\kappa$ symbolic proofs of $\frac{d}{dw_M}\ln W = \frac{1}{\kappa S_M}\frac{d}{dw_M}\ln F_M$, $\kappa S_G' + 2\kappa(\kappa S_G - 1)(\ln\Psi_G)' = (2 - \kappa S_G)(\ln F_G)'$, and $\kappa S_G - 1 = \frac{\sinh((2\kappa-1)w_G)}{\sinh w_G}$.
  - `[S7]` General-$\kappa$ endpoint-ordering $q$-identity $(1 + q^{a+1})(1 - q^a) = (1 - q^{2a+1}) - q^a(1 - q)$ and exact derivative $\frac{d}{dd}\!\left(\frac{d(1 - d x_-)}{d - x_-}\right) = -\frac{x_-((d - x_-)^2 + (1 - x_-^2))}{(d - x_-)^2}$.
  - `[S8]` Gauge-free $3\times 3$ complex Hermitian Bargmann-flux identity $\operatorname{Im}(\overline{H_{01}}(c_0 I_3 + c_1 H + c_2 H^2)_{01}) = -c_2\operatorname{Im}(H_{01}H_{12}H_{20})$.

---

## 2. Theorem 1: All-$p$ $n = 2$ Connectedness, Exact Triangle-Inequality $|z|^2$ Law, & Universal Fold Equation

For any irreducible complex $2\times 2$ Holden block $(D, H) \in \mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ normalized to $D = \operatorname{diag}(1, d)$ ($0 < d < 1$) and $H = \begin{pmatrix} a & z \\ \bar z & b \end{pmatrix} \succ 0$ ($z \neq 0$), let $0 < m_1 < \frac{2\kappa - 1}{2\kappa}(1 + d) < m_2 < 1 + d$ and $0 < g_1 < \frac{\kappa - 1}{\kappa} d < g_2 < d$ be the eigenvalues of $M$ and $G$, and set
$$\xi_1 := 1 - \frac{m_2}{1 + d} < \xi_2 := 1 - \frac{m_1}{1 + d}, \qquad \eta_1 := 1 - \frac{g_2}{d} < \eta_2 := 1 - \frac{g_1}{d},$$
$$y_M := \frac{1}{2}\ln\!\left(\frac{\xi_2}{\xi_1}\right) > 0, \qquad y_G := \frac{1}{2}\ln\!\left(\frac{\eta_2}{\eta_1}\right) > 0, \qquad w_M := \frac{y_M}{2\kappa - 1}, \qquad w_G := \frac{y_G}{\kappa - 1}, \qquad \delta := -\frac{1}{2}\ln d > 0.$$
Recall the hyperbolic profile functions (for $r > 1$, $y > 0$, $w = y/(r - 1)$)
$$\Psi(r, y) := \frac{r\sinh(w)}{\sinh(r w)}, \qquad F_M(y_M) := \left(\frac{\sinh y_M}{\sinh w_M}\right)^{\!2\kappa - 1}, \qquad F_G(y_G) := \frac{\sinh(y_G)^{\kappa - 1}\sinh(\kappa w_G)^\kappa}{\sinh(w_G)^{2\kappa - 1}},$$
which satisfy the exact $2\times 2$ hyperbolic reduction $F_M(y_M) = \Lambda F_G(y_G)$ (strictly increasing $C^\infty$ diffeomorphisms) and $\cosh\delta = \frac{1 + d}{2\sqrt{d}} = \frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)} > 1$ — forcing $y_M > y_G > 0$ because $\partial_r\ln\Psi(r, y) = \frac{w}{r - 1}(L(r w) - L(w)) > 0$ (where $L(t) := \coth t - 1/t$ is strictly increasing on $(0, \infty)$) yields $\Psi(2\kappa, y_G) > \Psi(\kappa, y_G) > \Psi(2\kappa, y_M)$ while $y \mapsto \Psi(2\kappa, y)$ is strictly decreasing, and immediately $S_M / S_G = \frac{\cosh y_M}{\cosh y_G}\cosh\delta > 1$ — together with $S_M := \frac{2\cosh y_M}{\Psi(2\kappa, y_M)} > S_G := \frac{2\cosh y_G}{\Psi(\kappa, y_G)} > 2$, $\alpha_G(w_G) := -\frac{\partial_{w_G}\ln\Psi(\kappa, y_G)}{\partial_{w_G}\ln F_G(y_G)}$, $\alpha_M(w_M) := -\frac{\partial_{w_M}\ln\Psi(2\kappa, y_M)}{\partial_{w_M}\ln F_M(y_M)}$, $Q_G := 2\kappa(\kappa S_G - 1)\Psi(\kappa, y_G)^2$, and $Q_M := \kappa(2\kappa - 1) S_M \Psi(2\kappa, y_M)^2$.

> **Theorem 1 (All-$1 < p < 2$ Connectedness, Triangle-Inequality $|z|^2$ Law, & Universal Fold Equation — PROVED ANALYTICALLY, Suite 1).**
> For **every** $p \in (1, 2)$ ($\kappa > 1$) and **every** $\Lambda > 2^{2\kappa - 1}$:
> 1. **(Exact Triangle-Inequality $|z|^2$ Identity & Single-Inequality Feasibility):** Every point on the curve $F_M(y_M) = \Lambda F_G(y_G)$ with $\cosh\delta = \frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)} > 1$ obeys
>    $$|z|^2 \;=\; \frac{d\,\Psi(\kappa, y_G)^2}{\kappa^2\sinh^2\delta}\Big(\cosh y_M - \cosh(y_G - \delta)\Big)\Big(\cosh(y_G + \delta) - \cosh y_M\Big). \tag{1.1}$$
>    The first factor $\cosh y_M - \cosh(y_G - \delta)$ is **strictly positive identically** for all $\kappa > 1, y_M > y_G > 0$. Hence irreducibility $|z|^2 > 0$ holds **if and only if** $\delta > y_M - y_G$, equivalently
>    $$h(y_G) \;:=\; \ln\!\left(\frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)\cosh(y_M - y_G)}\right) \;>\; 0, \tag{1.2}$$
>    with $h(0^+) < 0$ and $h(+\infty) = -\ln(1 + \Lambda^{-\frac{1}{\kappa - 1}}) < 0$.
> 2. **(Exact Connectedness & Exact Endpoint Ordering):** The equation $h(y_G) = 0$ has **EXACTLY TWO** roots $0 < y_{G,\min} < y_{G,\max} < \infty$:
>    - **Left endpoint $(x_-, x_+)$:** $d_1 = q^\kappa = \frac{x_-(1 + x_+)}{x_+(1 + x_-)}$ ($q := (x_- / x_+)^{\frac{1}{2\kappa - 1}} \in (0, 1)$, $v_q := -\frac{1}{2}\ln q > 0$), with closed-form coordinates
>      $$w_{G,\min} \;=\; w_{M,\min} \;=\; v_q, \qquad y_{G,\min} \;=\; \frac{1}{2}\ln\!\left(\frac{1 + x_+}{1 + x_-}\right), \qquad y_{M,\min} \;=\; \frac{1}{2}\ln\!\left(\frac{x_+}{x_-}\right), \qquad \delta_{\min} \;=\; \kappa v_q. \tag{1.3}$$
>    - **Right endpoint $(x_-, x_-)$:** $d_2 \in (x_-, 1)$ is the unique root of $g_\kappa(d) := \frac{d(1 - d^{2\kappa - 2})}{(1 + d)(1 - d^{2\kappa - 1})} = \frac{x_-}{1 + x_-}$, with $y_{G,\max} = \frac{1}{2}\ln\!\left(\frac{1 - d_2 x_-}{1 - x_- / d_2}\right)$.
>    - **Strict Ordering:** $x_- < d_2 < d_1 < 1$ and $y_{G,\min} < y_{G,\max}$ hold unconditionally. Consequently,
>      $$\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda) / \big(U(1) \times \mathbb{R}_{>0}\big) \;\cong\; (y_{G,\min},\, y_{G,\max})$$
>      is a **single connected open interval** for every $1 < p < 2$ and every $\Lambda > 2^{2\kappa - 1}$.
> 3. **(Exact $\delta$-Symmetry & $\Lambda$-Free Universal Fold Equation):** Setting $A_G(y_G) := \frac{\Psi(\kappa, y_G)^\kappa}{\kappa^\kappa}\!\left(\frac{\sinh y_G}{\sinh w_G}\right)^{\!\kappa - 1}$, $U := A_G[1 + \kappa(S_M - S_G)]$, $V := \kappa A_G S_M$, and $W(y_M) := \Psi(2\kappa, y_M)^{2\kappa - 1} F_M(y_M)\cosh y_M$, we have the exact identities
>    $$\hat e_0(\delta) \;=\; -e^{-2\kappa\delta}\big(U + \tanh(\delta) V\big), \qquad \hat e_1(\delta) \;=\; \hat e_0(-\delta), \tag{1.4}$$
>    $$U' \;=\; 2\kappa(\ln\cosh\delta)'\,V, \qquad \frac{d}{dw_M}\ln W \;=\; \frac{1}{\kappa S_M}\,\frac{d}{dw_M}\ln F_M, \tag{1.5}$$
>    $$\frac{d\hat e_0}{dy_G}\Big|_\Lambda \;=\; -\frac{e^{-2\kappa\delta}\,V\,(\ln F_G)'}{\kappa S_M\,\Psi(\kappa, y_G)^2\,\tanh\delta}\Big[\big(\Psi(\kappa, y_G)^2 - \Psi(2\kappa, y_M)^2\big) - \big(\alpha_M(w_M) - \alpha_G(w_G)\big)\big(Q_M - Q_G\big)\Big]. \tag{1.6}$$
>    In particular, $\hat e_0'(y_G) = 0$ (equivalently $\hat e_1'(y_G) = 0$) holds **if and only if** $(\alpha_M - \alpha_G)(Q_M - Q_G) = \Psi(\kappa, y_G)^2 - \Psi(2\kappa, y_M)^2$.

### 2.1 Complete Proof of Theorem 1

1. **Proof of (1):** From the eigenvalue-sum relations $(1 - d)(1 - b) = (1 + d)(\xi_1 + \xi_2) - d(\eta_1 + \eta_2)$ and $(1 - d)(d - a) = d(\eta_1 + \eta_2) - d(1 + d)(\xi_1 + \xi_2)$ with $\xi_1 + \xi_2 = \frac{\Psi(2\kappa, y_M)}{\kappa}\cosh y_M$, $\eta_1 + \eta_2 = \frac{2\Psi(\kappa, y_G)}{\kappa}\cosh y_G$, $\eta_1\eta_2 = \frac{\Psi(\kappa, y_G)^2}{\kappa^2}$, and $\Psi(2\kappa, y_M) = \frac{2\sqrt{d}}{1 + d}\Psi(\kappa, y_G) = \frac{\Psi(\kappa, y_G)}{\cosh\delta}$, substituting $d = e^{-2\delta}$ and $1 - d = 2\sqrt{d}\sinh\delta$ yields
   $$1 - b \;=\; \frac{\Psi(\kappa, y_G)}{\kappa\sinh\delta}\big(\cosh y_M - e^{-\delta}\cosh y_G\big), \qquad d - a \;=\; \frac{d\,\Psi(\kappa, y_G)}{\kappa\sinh\delta}\big(e^{\delta}\cosh y_G - \cosh y_M\big).$$
   Since $|z|^2 = a b - \frac{g_1 g_2}{d} = a b - d(1 - (\eta_1 + \eta_2) + \eta_1\eta_2) = (1 - b)(d - a) - d(1 - b) - (d - a) + d(\eta_1 + \eta_2) - d\eta_1\eta_2$, noting that $d(1 - b) + (d - a) = d(\eta_1 + \eta_2)$ cancels identically! Hence
   $$|z|^2 \;=\; (1 - b)(d - a) - d\,\eta_1\eta_2 \;=\; \frac{d\,\Psi(\kappa, y_G)^2}{\kappa^2\sinh^2\delta}\Big[\big(\cosh y_M - e^{-\delta}\cosh y_G\big)\big(e^{\delta}\cosh y_G - \cosh y_M\big) - \sinh^2\delta\Big].$$
   Expanding the bracket via $(e^\delta + e^{-\delta})\cosh y_G = 2\cosh\delta\cosh y_G$ and $\cosh^2 y_G + \sinh^2\delta = \cosh(y_G - \delta)\cosh(y_G + \delta)$ gives
   $$2\cosh\delta\cosh y_G\cosh y_M - \cosh^2 y_M - \cosh(y_G - \delta)\cosh(y_G + \delta) \;=\; \big(\cosh y_M - \cosh(y_G - \delta)\big)\big(\cosh(y_G + \delta) - \cosh y_M\big),$$
   proving (1.1). Now, because $2\kappa - 1 > 1$ and $t \mapsto \frac{\tanh t}{t}$ is strictly decreasing on $(0, \infty)$, $\frac{\tanh((2\kappa - 1)w_M)}{\tanh w_M} < 2\kappa - 1$, hence
   $$\Psi(2\kappa, y_M)\cosh y_M \;=\; \frac{2\kappa\sinh(w_M)\cosh((2\kappa - 1)w_M)}{\sinh((2\kappa - 1)w_M)\cosh(w_M) + \cosh((2\kappa - 1)w_M)\sinh(w_M)} \;=\; \frac{2\kappa}{\frac{\tanh((2\kappa - 1)w_M)}{\tanh w_M} + 1} \;>\; 1.$$
   Since $\Psi(\kappa, y_G) < 1$ on $y_G > 0$, this gives $\cosh\delta = \frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)} < \frac{1}{\Psi(2\kappa, y_M)} < \cosh y_M < \cosh(y_M + y_G)$, so $0 < \delta < y_M + y_G$. Coupled with $y_M > y_G > 0$ and $\delta > 0$, we have $-y_M < y_G - \delta < y_M$, proving $\cosh y_M > \cosh(y_G - \delta)$ unconditionally! Therefore $|z|^2 > 0 \iff \cosh(y_G + \delta) > \cosh y_M \iff \delta > y_M - y_G \iff h(y_G) > 0$. As $y_G \to 0^+$, $y_M \to y_{M,0} > 0$ and $\Psi(\kappa, 0^+) = 1$, so $h(0^+) = -\ln(\Psi(2\kappa, y_{M,0})\cosh y_{M,0}) < 0$. As $y_G \to +\infty$, $\ln F_M(y_M) = 2(\kappa - 1)y_M + o(1)$ and $\ln F_G(y_G) = 2(\kappa - 1)y_G + o(1)$, so $y_M - y_G \to \frac{\ln\Lambda}{2(\kappa - 1)} > 0$, while $\frac{\Psi(\kappa, y_G)}{\Psi(2\kappa, y_M)} \sim \frac{1}{2} e^{y_M - y_G}$, giving $h(+\infty) = \lim \ln\frac{e^{y_M - y_G}}{e^{y_M - y_G} + e^{-(y_M - y_G)}} = -\ln(1 + \Lambda^{-\frac{1}{\kappa - 1}}) < 0$.

2. **Proof of (2):** At any root $y_G > 0$ of $h(y_G) = 0$ ($\delta = y_M - y_G > 0$, $d = e^{-2\delta} \in (0, 1)$, $z = 0$), substituting $y_M = y_G + \delta$ into the closed-form identities in Proof of (1) gives $e^\delta\cosh y_G - \cosh(y_G + \delta) = e^{-y_G}\sinh\delta$ and $\cosh(y_G + \delta) - e^{-\delta}\cosh y_G = e^{y_G}\sinh\delta$, directly pinning $d - a = \frac{d\Psi(\kappa, y_G)}{\kappa} e^{-y_G} = d\eta_1 \implies a = g_2 < d$ and $1 - b = \frac{\Psi(\kappa, y_G)}{\kappa} e^{y_G} = \eta_2 \implies d b = g_1 < g_2$ (with $m_2 = 1 + a > d + b = m_1$). Hence the level-set identities $m_i^{2\kappa - 1}(1 + d - m_i) = \mu = \Lambda\gamma = \Lambda g_i^{\kappa - 1}(d - g_i)$ cancel the strictly positive factors $1 + d - m_2 = d - a = d - g_2$ and $1 + d - m_1 = 1 - b = (d - g_1)/d$ to yield $(1 + x_a)^{2\kappa - 1} = \Lambda x_a^{\kappa - 1}$ and $(1 + x_b)^{2\kappa - 1} = \Lambda x_b^{\kappa - 1}$ for $(x_a, x_b) := (a, b/d) \in \{x_-, x_+\}^2$, while $g_2^{\kappa - 1}(d - g_2) = g_1^{\kappa - 1}(d - g_1)$ rearranges (after multiplying by $1 - d$ and using $x_a = g_2, d^2 x_b = g_1$) directly to the exact Daleckii–Krein off-diagonal bifurcation equation
   $$\frac{x_a^{\kappa - 1} - d^{2\kappa - 1} x_b^{\kappa - 1}}{(1 + x_a) - d(1 + x_b)} \;=\; d\,\frac{x_a^{\kappa - 1} - d^{2\kappa - 2} x_b^{\kappa - 1}}{x_a - d^2 x_b}, \tag{1.7}$$
   with $g_2 = x_a < d$ and $g_1 = d^2 x_b < g_2$ (since $a < d \implies x_a < d < 1 < x_+$, immediately excluding $x_a = x_+$, which is also excluded by the no-bifurcation theorem for $(x_+, x_+)$ and $(x_+, x_-)$ on $(0, 1)$!). Thus only $(x_-, x_+)$ and $(x_-, x_-)$ can occur:
   - *Case $(x_-, x_+)$:* Direct cross-multiplication of (1.7) gives $F(d) = (1 - d) P(d) = 0$, where
     $$P(d) \;:=\; x_-^\kappa - x_-^{\kappa - 1} d + x_+^{\kappa - 1} d^{2\kappa - 1} - x_+^\kappa d^{2\kappa}.$$
     Dividing by $d > 0$ and differentiating gives $d^2 (P(d)/d)' = -x_-^\kappa + (2\kappa - 2) x_+^{\kappa - 1} d^{2\kappa - 1} - (2\kappa - 1) x_+^\kappa d^{2\kappa}$, whose derivative is $(2\kappa - 1)(2\kappa - 2) x_+^{\kappa - 1} d^{2\kappa - 2}\!\left(1 - \frac{2\kappa}{2\kappa - 2} x_+ d\right)$, which has **exactly one** positive root. By Rolle's theorem applied twice, $P(d)$ has **at most 3** roots in $(0, \infty)$. With $q := (x_- / x_+)^{\frac{1}{2\kappa - 1}} \in (0, 1)$, scalar Holden gives $\frac{1 + x_-}{1 + x_+} = q^{\kappa - 1}$, and direct substitution verifies all 3 roots explicitly: $0 < q^\kappa < q^{\kappa - 1/2} < q^{\kappa - 1} < 1$. Here $q^{\kappa - 1/2} = \sqrt{x_- / x_+}$ and $q^{\kappa - 1} = \frac{1 + x_-}{1 + x_+}$ are the removable zeros of the two denominators of (1.7), leaving **$d_1 := q^\kappa = \frac{x_-(1 + x_+)}{x_+(1 + x_-)}$ as the unique root** of (1.7) (and the only one satisfying $g_1 = d^2 x_+ < x_- = g_2$). Moreover, for $x_+ > 1$, $f(x) := (1 + x)^{2\kappa - 1}/x^{\kappa - 1}$ satisfies $f(1/x_+) = \Lambda / x_+ < \Lambda$, forcing $1/x_+ \in (x_-, x_+)$, i.e., $x_- x_+ < 1$. Hence $1 - x_-/d_1 = \frac{1 - x_- x_+}{1 + x_+} > 0$, $1 - d_1 x_+ = \frac{1 - x_- x_+}{1 + x_-} > 0$, $\eta_2 / \eta_1 = \frac{1 + x_+}{1 + x_-} = q^{-(\kappa - 1)}$, and $\xi_2 / \xi_1 = \frac{1 - d_1 x_+}{d_1 - x_-} = \frac{x_+}{x_-} = q^{-(2\kappa - 1)}$, giving (1.3)!
   - *Case $(x_-, x_-)$:* Cancelling $x_-^{\kappa - 1}$, (1.7) becomes $g_\kappa(d) := \frac{d(1 - d^{2\kappa - 2})}{(1 + d)(1 - d^{2\kappa - 1})} = \frac{x_-}{1 + x_-}$. Setting $d = e^{-2w}$ ($w > 0$) gives $g_\kappa(e^{-2w}) = \frac{\sinh(2(\kappa - 1)w)}{2\cosh(w)\sinh((2\kappa - 1)w)}$, whose log-derivative is
     $$\frac{d}{dw}\ln g_\kappa(e^{-2w}) \;=\; \frac{B\coth B - A\coth A}{w} - \tanh w \;<\; 0 \qquad \big(B := 2(\kappa - 1)w < A := (2\kappa - 1)w\big)$$
     (as $t\mapsto t\coth t$ is strictly increasing). Thus $g_\kappa$ increases strictly from $0$ to $\frac{\kappa - 1}{2\kappa - 1} > \frac{x_-}{1 + x_-}$ (since $x_- < \frac{\kappa - 1}{\kappa}$), yielding a **unique root $d_2 \in (0, 1)$**. At $d = x_-$, $1 - x_-^{2\kappa - 2} < 1 - x_-^{2\kappa - 1} \implies g_\kappa(x_-) < \frac{x_-}{1 + x_-} = g_\kappa(d_2) \implies d_2 > x_-$.
   - *2-Line Strict Ordering Proof ($d_2 < d_1$ and $y_{G,\min} < y_{G,\max}$):* Set $a := \kappa - 1 > 0$ and $r := d_1 = q^{a + 1} \in (0, q)$. Solving $\frac{x_-}{x_+} = q^{2a + 1}$ and $\frac{1 + x_-}{1 + x_+} = q^a$ yields $\frac{x_-}{1 + x_-} = \frac{q^{a+1}(1 - q^a)}{1 - q^{2a + 1}}$. Cancelling $r = q^{a+1} > 0$, multiplying by $1 + r$, using $(1 + q^{a+1})(1 - q^a) = (1 - q^{2a+1}) - q^a(1 - q)$ (`[S7]`), and subtracting from $1$:
     $$g_\kappa(d_1) > \frac{x_-}{1 + x_-} \;\Longleftrightarrow\; \frac{r^{2a}(1 - r)}{1 - r^{2a + 1}} < \frac{q^a(1 - q)}{1 - q^{2a + 1}}.$$
     With $v_r := -\frac{1}{2}\ln r = (a + 1) v_q > v_q := -\frac{1}{2}\ln q > 0$, since $r^{2a} < r^a$ and $v \mapsto \frac{\sinh v}{\sinh((2a + 1)v)}$ is strictly decreasing on $(0, \infty)$:
     $$\frac{r^{2a}(1 - r)}{1 - r^{2a + 1}} \;<\; \frac{r^a(1 - r)}{1 - r^{2a + 1}} \;=\; \frac{\sinh v_r}{\sinh((2a + 1)v_r)} \;<\; \frac{\sinh v_q}{\sinh((2a + 1)v_q)} \;=\; \frac{q^a(1 - q)}{1 - q^{2a + 1}}.$$
     Thus $g_\kappa(d_1) > g_\kappa(d_2) \implies d_2 < d_1$. Finally, by `[S7]`, $d \mapsto \frac{d(1 - d x_-)}{d - x_-}$ is strictly decreasing on $(x_-, 1)$, so
     $$\frac{1 - d_2 x_-}{1 - x_- / d_2} \;>\; \frac{1 - d_1 x_-}{1 - x_- / d_1} \;>\; \frac{1 - d_1 x_+}{1 - x_- / d_1} \;=\; \frac{1 + x_+}{1 + x_-} \;\Longrightarrow\; y_{G,\max} > y_{G,\min}.$$
   Since $h(y_G)$ is continuous on $(0, \infty)$ with $h(0^+) < 0$, $h(+\infty) < 0$, and **exact** zero set $\{y_{G,\min}, y_{G,\max}\}$, we have $h < 0$ on $(0, y_{G,\min}) \cup (y_{G,\max}, \infty)$ and $h$ has constant sign on $(y_{G,\min}, y_{G,\max})$. Moreover, our double-Rolle count on $P(d)/d$ shows that $(P(d)/d)'$ has at most two positive roots, so all three positive roots $q^\kappa < q^{\kappa - 1/2} < q^{\kappa - 1}$ of $P(d)$ are **simple** ($P'(d_1) \neq 0$). Hence the off-diagonal Daleckii–Krein linearization at $(x_-, x_+, d_1)$ crosses zero **transversely**, and by the $\mathbb{Z}_2$-equivariant Crandall–Rabinowitz pitchfork theorem ($z \mapsto -z$) on the real $2\times 2$ Holden equation (fixing the diagonal entries by the implicit function theorem, as the diagonal scalar derivatives $(2\kappa - 1)(1+x_\pm)^{2\kappa-2} - (\kappa - 1)\Lambda x_\pm^{\kappa-2} = \Lambda x_\pm^{\kappa-2}(x_\pm - \frac{\kappa-1}{\kappa})\frac{\kappa}{1+x_\pm} \neq 0$ are nonzero since $x_- < \frac{\kappa-1}{\kappa} < 1 < x_+$), a nontrivial branch of irreducible solutions ($z \neq 0$) bifurcates from $(x_-, x_+, d_1)$, furnishing a point with $h(y_G) > 0$. Therefore $\{y_G > 0 : h(y_G) > 0\} = (y_{G,\min}, y_{G,\max})$ identically!

3. **Proof of (3):** Using $\frac{2}{1 + d} = 1 + \tanh\delta$, $\frac{2 d}{1 + d} = 1 - \tanh\delta$, and $\gamma = d^\kappa A_G = e^{-2\kappa\delta} A_G$, the exact charge formulas $\Lambda\hat e_0 = -\mu[1 + \kappa(\frac{2}{1+d}S_M - S_G)]$ and $\Lambda(\hat e_0 + d^{2\kappa}\hat e_1) = -2\mu[1 + \kappa(S_M - S_G)]$ immediately rewrite as (1.4). Substituting (1.4) into Gibbs–Duhem $e^{2\kappa\delta}\hat e_0' + e^{-2\kappa\delta}\hat e_1' = 0$ yields $2 U' - 4\kappa\tanh(\delta)\delta' V = 0$, proving the first identity of (1.5), and eliminating $U'$ from $\hat e_0'$ cancels the $\pm 2\kappa\tanh(\delta)\delta' V$ terms identically:
   $$\hat e_0' \;=\; -e^{-2\kappa\delta}\Big[\tanh(\delta)\,V' + \big(\operatorname{sech}^2(\delta)\,V - 2\kappa U\big)\delta'\Big].$$
   Since $A_G = \frac{\Psi_G^{2\kappa}}{\kappa^{2\kappa}} F_G = \frac{\cosh(\delta)^{2\kappa}}{\Lambda\kappa^{2\kappa}} \Psi_M^{2\kappa} F_M$, we have $V = \frac{2\kappa}{\Lambda\kappa^{2\kappa}}\cosh(\delta)^{2\kappa} W(y_M)$, so $\frac{V'}{V} = 2\kappa\tanh(\delta)\delta' + (\ln W)' y_M'$. By the SymPy-certified identity `[S6]`, $\frac{d}{dw_M}\ln W = \frac{1}{\kappa S_M}\frac{d}{dw_M}\ln F_M$, whence $(\ln W)' y_M' = \frac{(\ln F_G)'}{\kappa S_M}$. Substituting $\frac{U}{V} = 1 + \frac{1 - \kappa S_G}{\kappa S_M}$, $\operatorname{sech}^2\delta = (\Psi_M / \Psi_G)^2$, and $\tanh(\delta)\delta' = (\alpha_M - \alpha_G)(\ln F_G)'$ yields (1.6) identically! $\square$

### 2.2 100-dps Verification Table (Suite 1)

**Table 1** (`Suite 1`, 100-dps verification across `24` $(\kappa, x_+)$ pairs; representative `15`-row slice):

| `kap` | `xp` | `d1` | `d2` | `yG_min` | `yG_max` | `z2_err` | `end_err` | `de0_err` | `fold_at_*` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.05` | `1.001` | `4.7186e-07` | `3.0378e-07` | `0.34682` | `0.75035` | `4.27e-95` | `5.71e-101` | `7.19e-53` | `2.19e-107` |
| `1.05` | `1.50` | `4.3980e-09` | `3.0714e-09` | `0.45815` | `0.98006` | `1.31e-92` | `1.14e-100` | `7.32e-49` | `5.54e-109` |
| `1.05` | `10.0` | `1.3513e-22` | `1.2364e-22` | `1.19895` | `2.52223` | `1.76e-79` | `4.57e-100` | `7.18e-23` | `3.29e-123` |
| `1.50` | `1.001` | `1.6042e-01` | `9.6479e-02` | `0.30500` | `1.16921` | `4.23e-100` | `4.29e-101` | `1.92e-63` | `5.71e-103` |
| `1.50` | `1.50` | `7.3236e-02` | `4.8288e-02` | `0.43568` | `1.51529` | `6.58e-100` | `3.21e-101` | `2.79e-64` | `2.37e-103` |
| `1.50` | `10.0` | `7.5286e-04` | `6.8536e-04` | `1.19861` | `3.64279` | `1.67e-99` | `8.57e-101` | `3.57e-60` | `2.20e-104` |
| `2.00` | `1.001` | `3.8141e-01` | `2.5060e-01` | `0.24097` | `1.38390` | `4.07e-100` | `2.86e-101` | `6.50e-63` | `2.50e-101` |
| `2.00` | `1.50` | `2.0924e-01` | `1.4666e-01` | `0.39107` | `1.91967` | `9.42e-101` | `2.14e-101` | `3.49e-64` | `2.49e-103` |
| `2.00` | `10.0` | `8.3920e-03` | `7.6882e-03` | `1.19512` | `4.86807` | `8.93e-100` | `4.57e-100` | `1.86e-62` | `4.81e-103` |
| `3.00` | `1.001` | `6.0986e-01` | `4.5455e-01` | `0.16484` | `1.57690` | `1.06e-100` | `6.07e-101` | `1.39e-63` | `3.93e-101` |
| `3.00` | `1.50` | `3.6766e-01` | `2.8475e-01` | `0.33353` | `2.51227` | `0.00e+00` | `8.57e-101` | `3.13e-63` | `1.76e-101` |
| `3.00` | `10.0` | `2.8511e-02` | `2.6609e-02` | `1.18582` | `7.25300` | `5.07e-100` | `5.11e-98` | `4.08e-63` | `3.92e-103` |
| `10.0` | `1.001` | `8.9399e-01` | `8.1619e-01` | `0.05043` | `1.82793` | `2.82e-99` | `2.42e-100` | `3.42e-63` | `2.25e-100` |
| `10.0` | `1.50` | `5.8267e-01` | `5.3753e-01` | `0.24306` | `5.58698` | `9.00e-101` | `9.45e-99` | `5.10e-64` | `3.09e-101` |
| `10.0` | `10.0` | `7.5360e-02` | `7.3548e-02` | `1.16346` | `23.48833` | `2.70e-100` | `3.53e-84` | `7.36e-63` | `1.33e-101` |

- **Global 100-dps Summary (`24/24` pairs):** `d2<d1=ALL`, `yG_min<yG_max=ALL`, `max_z2_err=1.76e-79`, `max_end_err=3.53e-84`, `max_de0_err=7.18e-23`, `max_fold_err=2.25e-100`.

---

## 3. Theorem 2: Complete Global Complex $n = 2$ Capped Duality & `RG2` Uniqueness at $p = 3/2$ and $p = 4/3$ (+ 120-dps All-$p$ Extreme-Arch Convexity)

> **Theorem 2 (Unconditional Global Complex $n = 2$ Capped Duality & `RG2` Uniqueness at $p \in \{3/2, 4/3\}$ — PROVED ANALYTICALLY, Suites 2A–2B).**
> For **$p = 3/2$ ($\kappa = 3/2$) and every $\Lambda > 4$**, AND for **$p = 4/3$ ($\kappa = 2$) and every $\Lambda > 8$**:
> 1. On the connected irreducible moduli arch $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda) / (U(1)\times\mathbb{R}_{>0}) \cong (y_{G,\min}, y_{G,\max})$, $\hat e_0(y_G)$ has a **unique** critical point $y_* \in (y_{G,\min}, y_{G,\max})$ (strict global minimum of $\hat e_0$, strict global maximum of $\hat e_1$ with $\hat e_1(y_*) > \sigma_+(\Lambda)$).
> 2. There exists a **unique** irreducible `RG2` block $y_{\mathrm{RG2}} \in (y_*, y_{G,\max})$ (up to $U(1)\times\mathbb{R}_{>0}$ and coordinate permutation), and it satisfies $\hat e_0(y_{\mathrm{RG2}}) < -\sigma_-(\Lambda)$.
> 3. **Exact Global Complex $n = 2$ Capped Duality:** Over the entire complex Hermitian $2\times 2$ Holden manifold $\mathcal{H}_p^{(2)}(\Lambda)$ (irreducible and reducible combined),
>    $$\max_{(D, H) \in \mathcal{H}_p^{(2)}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(D, H) \;=\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) \;>\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1), \tag{2.1}$$
>    attained **uniquely** (up to $U(1)\times\mathbb{R}_{>0}$ and permutation) at `RG2`.

### 3.1 Complete 5-Line Proofs of Theorem 2

**Common Reduction (3-Interval Monotonicity):** Once we prove that $\hat e_0'(y_G)$ has a unique zero $y_* \in (y_{G,\min}, y_{G,\max})$ with $\hat e_0' < 0$ on $(y_{G,\min}, y_*)$ and $\hat e_0' > 0$ on $(y_*, y_{G,\max})$:
- By Gibbs–Duhem $\hat e_1' = -d^{-2\kappa}\hat e_0'$, $\hat e_1$ increases strictly from $\hat e_1(y_{G,\min}) = \sigma_+(\Lambda)$ to $\hat e_1(y_*) > \sigma_+(\Lambda)$ on $(y_{G,\min}, y_*)$, then decreases strictly from $\hat e_1(y_*) > \sigma_+(\Lambda)$ to $\hat e_1(y_{G,\max}) = -\sigma_-(\Lambda) < 0$ on $(y_*, y_{G,\max})$. Thus $\hat e_1(y_G) = \sigma_+(\Lambda)$ has a **unique** interior root $y_{\mathrm{RG2}} \in (y_*, y_{G,\max})$.
- Since $\hat e_0$ is strictly increasing on $(y_{\mathrm{RG2}}, y_{G,\max})$ and $\hat e_0(y_{G,\max}) = -\sigma_-(\Lambda)$ (from endpoint $(x_-, x_-)$), we get in half a line $\hat e_0(y_{\mathrm{RG2}}) < -\sigma_-(\Lambda)$, hence $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) = 1 - \frac{\hat e_0(y_{\mathrm{RG2}})}{\sigma_+} > 1 + \frac{\sigma_-}{\sigma_+} = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$!
- By the exact supercritical derivative $\frac{d}{dy_G}(1 - \frac{\hat e_0}{\hat e_1}) = \frac{\operatorname{Tr}(D^{2\kappa}\widehat{E})}{\hat e_1^2}\hat e_1'$ with $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = \hat e_0 + e^{-4\kappa\delta}\hat e_1 = -2 e^{-2\kappa\delta} U = -2 e^{-2\kappa\delta} A_G[1 + \kappa(S_M - S_G)] < 0$ everywhere on $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)$ directly from (1.4):
  1. On $(y_{G,\min}, y_*]$: $\hat e_1 > \sigma_+$ and $\hat e_1' \ge 0 \implies \mathcal{R}_p^{\mathrm{cap}} < \mathcal{R}_p^{\mathrm{cap}}(y_{G,\min}) = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1) < \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2)$.
  2. On $[y_*, y_{\mathrm{RG2}})$: $\hat e_1 > \sigma_+$ and $\hat e_1' < 0 \implies \mathcal{R}_p^{\mathrm{cap}}$ is strictly increasing to $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2)$.
  3. On $(y_{\mathrm{RG2}}, y_{G,\max})$: $\hat e_1 < \sigma_+$ and $\hat e_0' > 0 \implies \mathcal{R}_p^{\mathrm{cap}} = 1 - \frac{\hat e_0}{\sigma_+}$ is strictly decreasing from $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2)$.
  Every reducible $2\times 2$ block has $\mathcal{R}_p^{\mathrm{cap}} \le \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1) < \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2)$, establishing (2.1)!

**Part A — Exact $p = 3/2$ ($\kappa = 3/2$, ALL $\Lambda > 4$) Genus-0 Proof:**
Set $P := G^{1/2} \succ 0$ with $s := \operatorname{Tr}(P)$ and $q := \det(P) > 0$. Since $P^2 - s P + q I_2 = 0$, the level-set identity $P^3 - d P = -\gamma I_2$ forces $d = s^2 - q$ and $\gamma = s q$. Since $P$ has distinct positive eigenvalues, $s^2 > 4 q \iff 3 q < d$; setting $u := \sqrt{q/d} \in (0, 1/\sqrt{3})$ and $T := d/s > 0$ gives $s = (1 + u^2) T$, $d = (1 + u^2) T^2 \in (0, 1)$, and $q = u^2(1 + u^2) T^2$. Reading the $(0, 1)$ entry of $M^2 = \Lambda D^{1/2} P D^{1/2}$ yields $1 + d + a + b = \Lambda T$, while $\operatorname{Tr}(G) = a + d b = d - q$. Solving for $a, b$ and equating $|z|^2$ from $(M^2)_{00} = \Lambda(a + q)/s$ and $\det(G) = q^2$ (selecting the unique $\det(M) = +\Lambda\sqrt{dq} > 0$ branch, certified in `[S1]`) yields
$$\Lambda \;=\; \frac{1}{T} + (1 + u^2)(T + u), \qquad |z|^2 \;=\; \frac{T^4(1 + u^2)}{(1 - d)^2}\big(\Lambda u - (1 + u^2)^2\big)\big(1 - u^2 - u^4 + u^6 - \Lambda u^3\big), \tag{2.2}$$
$$\hat e_0(u, T) \;=\; -T\big(1 - u(1 + u^2) T + u^4(1 + u^2) T^2\big), \qquad \frac{d\hat e_0}{du}\Big|_\Lambda \;=\; \frac{T^4 u^3}{1 - d}\Big(4\Lambda - R(u)\Big), \tag{2.3}$$
where $R(u) := u^{-3} + 6 u + 16 u^3 + 9 u^5$ (certified `EXACT 0` in `[S2]`). Notice $u$ is strictly decreasing in $y_G$ (as $\eta_1\eta_2 = u^2(1 + u^2) = \frac{4}{9}\Psi(3/2, y_G)^2$), and by `[S2]`,
$$R'(u) \;=\; \frac{3(u^2 + 1)(3 u^2 - 1)(5 u^4 + 2 u^2 + 1)}{u^4} \;<\; 0 \quad \forall u \in \!\left(0, \frac{1}{\sqrt{3}}\right), \qquad R\!\left(\frac{1}{\sqrt{3}}\right) \;=\; \frac{64\sqrt{3}}{9} < 16 < 4\Lambda.$$
Hence $4\Lambda = R(u)$ has a **unique** root $u_* \in (0, 1/\sqrt{3})$, with $\frac{d\hat e_0}{dy_G} = \frac{du}{dy_G}\frac{d\hat e_0}{du} < 0$ for $y_G < y_*$ ($u > u_*$) and $> 0$ for $y_G > y_*$ ($u < u_*$). Finally, by `[S3]`, at $\Lambda = R(u_*)/4$ all three strict interiority inequalities hold identically for every $u_* \in (0, 1/\sqrt{3})$:
$$(\Lambda - u_*(1+u_*^2))^2 - 4(1+u_*^2) \;=\; \frac{(u_*^2+1)(1-3u_*^2)(1-u_*^2-u_*^4-3u_*^6)(9u_*^6+15u_*^4+3u_*^2+1)}{16 u_*^6} \;>\; 0$$
(as $1 - w - w^2 - 3w^3 > \frac{4}{9} > 0$ on $w = u_*^2 \in (0, 1/3)$), giving a unique $T_* \in (0, (1+u_*^2)^{-1/2})$ with $d_* \in (0, 1)$, and
$$|z_*|^2 \;=\; \frac{T_*^4(1 + u_*^2)^4(1 - 3 u_*^2)^3(3 u_*^4 + 2 u_*^2 + 3)}{16 u_*^2(1 - d_*)^2} \;>\; 0,$$
with $a_*, b_* > 0$ since $a_* + d_* b_* = d_*(1 - u_*^2) > 0$ and $a_* b_* = |z_*|^2 + q_*^2/d_* > 0$. Thus $y_* \in (y_{G,\min}, y_{G,\max})$ strictly! $\square$

**Part B — Exact $p = 4/3$ ($\kappa = 2$, ALL $\Lambda > 8$) Palindromic Proof:**
Set $v := \cosh(y_M/3) > 1$ and $r := \sqrt{d} \in (0, 1)$. At $\kappa = 2$, $\Psi(2, y_G) = 1/\cosh y_G$, $\Psi(4, y_M) = \frac{1}{v(2 v^2 - 1)}$, $F_G(y_G) = 4\cosh^2 y_G$, and $F_M(y_M) = (4 v^2 - 1)^3$. From $\frac{2 r}{1 + r^2} = \frac{\cosh y_G}{v(2 v^2 - 1)}$ we obtain rational expressions
$$\cosh y_G \;=\; \frac{2 r v(2 v^2 - 1)}{1 + r^2}, \qquad \Lambda(r, v) \;=\; \frac{(1 + r^2)^2(4 v^2 - 1)^3}{16 r^2 v^2(2 v^2 - 1)^2},$$
and implicit differentiation of $\hat e_0(r, v)$ along $\Lambda(r, v) = \mathrm{const}$ produces a palindromic numerator in $r^2$ that eliminates $r + r^{-1}$ via $\Lambda(r, v)$ completely (certified `EXACT 0` in `[S4]`):
$$\frac{d\hat e_0}{dv}\Big|_\Lambda \;=\; \frac{4 d^2(1 + d)(12 v^4 - 8 v^2 - 1)}{v(1 - d)(4 v^2 - 1)^4(2 v^2 - 1)}\Big(R_2(v) - \Lambda\Big), \qquad R_2(v) \;:=\; \frac{(4 v^2 - 1)^4}{4(12 v^4 - 8 v^2 - 1)}. \tag{2.4}$$
On $v > 1$, $12 v^4 - 8 v^2 - 1 > 3 > 0$, $v$ is strictly increasing in $y_G$, and by `[S5]`:
$$R_2'(v) \;=\; \frac{12 v(v^2 - 1)(4 v^2 - 1)^3(4 v^2 + 1)}{(12 v^4 - 8 v^2 - 1)^2} \;>\; 0 \quad (\forall v > 1), \qquad R_2(1) \;=\; \frac{27}{4} \;<\; 8 \;<\; \Lambda, \qquad \lim_{v \to \infty} R_2(v) = +\infty.$$
Hence $R_2(v) = \Lambda$ has a **unique** root $v_* > 1$, with $\frac{d\hat e_0}{dv} < 0$ for $v < v_*$ and $> 0$ for $v > v_*$. At $v = v_*$, $\cosh^2 y_G^* = \frac{12 v_*^4 - 8 v_*^2 - 1}{4 v_*^2 - 1}$, $\sinh^2 y_G^* = \frac{12 v_*^2(v_*^2 - 1)}{4 v_*^2 - 1}$, and by `[S5]` both strict interiority inequalities hold identically for every $v_* > 1$:
$$\cosh^2\delta_* - 1 \;=\; \frac{(v_*^2 - 1)(2 v_*^2 + 1)(8 v_*^4 - 6 v_*^2 - 1)}{12 v_*^4 - 8 v_*^2 - 1} \;>\; 0 \quad (\Longrightarrow d_* \in (0, 1)),$$
$$(\sinh y_M^*\sinh y_G^*\cosh y_G^*)^2 - \big(\cosh y_M^*\cosh^2 y_G^* - v_*(2 v_*^2 - 1)\big)^2 \;=\; \frac{16 v_*^2(v_*^2 - 1)^3(8 v_*^2 + 1)}{(4 v_*^2 - 1)^2} \;>\; 0$$
(forcing $\cosh\delta_* > \cosh(y_M^* - y_G^*)$, i.e., $|z_*|^2 > 0$ by Theorem 1(1)!). Thus $y_* \in (y_{G,\min}, y_{G,\max})$ strictly! $\square$

### 3.2 Verification Tables (Suites 2A, 2B, & 2C)

**Table 2A** (`Suite 2A`, 60-dps exact $p = 3/2$ genus-0 closure, max rel err vs hyperbolic `3.76e-54`):

| `xp` | `Lambda` | `u_*` | `T_*` | `\|z_*\|^2` | `e1*/sig+` | `RG2/RG1` | `maxR/RG2` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.001` | `4.0020` | `0.438160` | `0.323151` | `2.4912e-03` | `155.14813` | `1.00101188` | `1.00000000` |
| `1.05` | `4.1012` | `0.432232` | `0.310596` | `2.3266e-03` | `4.59423` | `1.00079570` | `1.00000000` |
| `1.216` | `4.4532` | `0.414102` | `0.274208` | `1.8331e-03` | `2.30467` | `1.00037520` | `1.00000000` |
| `1.50` | `5.1031` | `0.388419` | `0.227574` | `1.2184e-03` | `2.02574` | `1.00012283` | `1.00000000` |
| `2.00` | `6.3640` | `0.353831` | `0.173285` | `6.2041e-04` | `2.09614` | `1.00002423` | `1.00000000` |
| `5.00` | `16.0997` | `0.251819` | `0.063434` | `3.4306e-05` | `3.36463` | `1.00000006` | `1.00000000` |
| `10.0` | `38.2636` | `0.187451` | `0.026287` | `2.1489e-06` | `5.68802` | `1.00000000` | `1.00000000` |
| `25.0` | `135.2000` | `0.122799` | `0.007404` | `3.4880e-08` | `12.75104` | `1.00000000` | `1.00000000` |

**Table 2B** (`Suite 2B`, 60-dps exact $p = 4/3$ palindromic closure, max rel err vs hyperbolic `1.66e-60`):

| `xp` | `Lambda` | `v_*` | `r_*` | `\|z_*\|^2` | `e1*/sig+` | `RG2/RG1` | `maxR/RG2` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.001` | `8.0040` | `1.105780` | `0.555035` | `9.0157e-03` | `89.76006` | `1.00451551` | `1.00000000` |
| `1.05` | `8.2049` | `1.115537` | `0.537185` | `9.0072e-03` | `3.15710` | `1.00349782` | `1.00000000` |
| `1.142` | `8.6058` | `1.133612` | `0.507060` | `8.8328e-03` | `2.04768` | `1.00223456` | `1.00000000` |
| `1.50` | `10.4167` | `1.201180` | `0.418991` | `7.3688e-03` | `1.74162` | `1.00051594` | `1.00000000` |
| `2.00` | `13.5000` | `1.289301` | `0.340079` | `5.3119e-03` | `1.84780` | `1.00010486` | `1.00000000` |
| `5.00` | `43.2000` | `1.723369` | `0.164687` | `1.0632e-03` | `2.94292` | `1.00000040` | `1.00000000` |
| `10.0` | `133.1000` | `2.267108` | `0.089818` | `2.1510e-04` | `4.85903` | `1.00000000` | `1.00000000` |
| `25.0` | `703.0400` | `3.411540` | `0.038200` | `1.9217e-05` | `10.62950` | `1.00000000` | `1.00000000` |

**Table 2C** (`Suite 2C`, **Category 3 — 120-dps Empirical Discovery**, `40/40` extreme arches strictly convex $\frac{d^2\hat e_0}{db^2} > 0$, `global min = 3.748e-16`, `40/40` unimodal `fold_cnt = 1`, `4` non-monotone-$d$ arches):

| `kap` | `xp` | `d_mid` | `b_mono` | `d_mono` | `min_d2e0/db2` | `e1*/sig+` | `fold_cnt` |
|---:|---:|---:|:---:|:---:|---:|---:|---:|
| `1.03` | `1.005` | `3.289e-11` | `DEC` | `DEC` | `1.8898e-02` | `146.30748` | `1` |
| `1.03` | `1.50` | `1.754e-14` | `DEC` | `DEC` | `8.6313e-03` | `4.44096` | `1` |
| `1.03` | `25.0` | `2.545e-49` | `DEC` | `DEC` | `5.4712e-06` | `23.60882` | `1` |
| `1.25` | `1.005` | `2.483e-02` | `DEC` | `DEC` | `2.2446e-01` | `53.12217` | `1` |
| `1.25` | `1.50` | `8.112e-03` | `DEC` | `DEC` | `9.4390e-02` | `2.50138` | `1` |
| `1.25` | `25.0` | `8.127e-08` | `DEC` | `DEC` | `8.2946e-06` | `15.62705` | `1` |
| `1.50` | `1.005` | `1.231e-01` | `DEC` | `DEC` | `8.0511e-02` | `32.23150` | `1` |
| `1.50` | `1.50` | `5.771e-02` | `DEC` | `DEC` | `9.5494e-02` | `2.02574` | `1` |
| `1.50` | `25.0` | `5.486e-05` | `DEC` | `DEC` | `9.1158e-06` | `12.75104` | `1` |
| `2.00` | `1.005` | `3.148e-01` | `DEC` | `DEC` | `4.9443e-02` | `19.04971` | `1` |
| `2.00` | `1.50` | `1.746e-01` | `DEC` | `DEC` | `5.9497e-02` | `1.74162` | `1` |
| `2.00` | `25.0` | `1.439e-03` | `DEC` | `DEC` | `1.4585e-05` | `10.62950` | `1` |
| `3.00` | `25.0` | `7.517e-03` | `DEC` | `NON` | `1.5660e-06` | `9.38950` | `1` |
| `5.00` | `1.005` | `7.256e-01` | `DEC` | `DEC` | `5.9689e-02` | `6.53772` | `1` |
| `5.00` | `1.50` | `4.591e-01` | `DEC` | `DEC` | `5.6815e-03` | `1.54317` | `1` |
| `5.00` | `25.0` | `1.735e-02` | `DEC` | `NON` | `3.7013e-09` | `8.75284` | `1` |
| `10.0` | `1.005` | `8.624e-01` | `DEC` | `DEC` | `6.3788e-02` | `3.70172` | `1` |
| `10.0` | `1.50` | `5.621e-01` | `DEC` | `DEC` | `2.8877e-04` | `1.53855` | `1` |
| `10.0` | `5.00` | `1.583e-01` | `DEC` | `NON` | `6.4949e-09` | `2.66066` | `1` |
| `10.0` | `25.0` | `2.764e-02` | `DEC` | `NON` | `3.7475e-16` | `8.38363` | `1` |

---

## 4. Theorem 3: 3-Line $3\times 3$ Zero-Bargmann-Flux Theorem on $p \in [4/3, 2)$ & All-$n$ Type-II Spectral Barrier

> **Theorem 3 ($3\times 3$ Automatic Real-Symmetric Reduction & All-$n$ Type-II Spectral Barrier — PROVED ANALYTICALLY, Suite 3).**
> 1. **(3-Line $3\times 3$ Zero-Bargmann-Flux Theorem on $p \in [4/3, 2)$):** Fix any $p \in [4/3, 2)$ ($1 < \kappa \le 2$), any $\Lambda > 0$, and any $D = \operatorname{diag}(d_0, d_1, d_2) \succ 0$. Every complex Hermitian $3\times 3$ Holden block $(D, H) \in \mathcal{H}_p^{(3)}(\Lambda)$ satisfies
>    $$\operatorname{Im}\!\big(H_{01} H_{12} H_{20}\big) \;=\; 0, \tag{3.1}$$
>    and is therefore diagonally unitarily equivalent to a **real symmetric** $3\times 3$ Holden block ($U H U^* \in \mathbb{R}_{\mathrm{sym}}^{3\times 3}$ for a diagonal unitary $U \in U(1)^3$).
> 2. **(All-$n$ Equal-Charge Envelope Law on $\mathcal{C}_n(\Lambda)$):** For every $p \in (1, 2)$, $n \ge 2$, and $\Lambda > 2^{2\kappa - 1}$, along any smooth branch of the $(1, n - 1)$ equal-charge curve $\mathcal{C}_n(\Lambda) := \{(D, H) \in \mathcal{H}_p^{(n),\mathrm{irr}}(\Lambda) : d_0 = 1 > d_1 > \dots > d_{n-1} > 0,\; \hat e_1 = \dots = \hat e_{n-1} = e\}$ with $W_\perp := \sum_{k=1}^{n-1} d_k^{2\kappa}$, Gibbs–Duhem gives $\dot{\hat e}_0 = -W_\perp \dot e$, hence (where $\hat e_0 < \min(e, \sigma_+)$)
>    $$\frac{d\mathcal{R}_p^{\mathrm{cap}}}{de}\Big|_{e < \sigma_+} \;=\; +\frac{W_\perp}{\sigma_+} \;>\; 0, \qquad \frac{d\mathcal{R}_p^{\mathrm{cap}}}{de}\Big|_{e > \sigma_+} \;=\; \frac{\hat e_0 + W_\perp e}{e^2} \;=\; \frac{\operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big)}{e^2}. \tag{3.2}$$
>    At `RG_n` ($e = \sigma_+$, $\hat e_0 = -\psi_n = -\sigma_+/(m - 1)$), the right derivative equals $\frac{\psi_n}{\sigma_+^2}(\rho_n - 1)$, where $\rho_n := (m - 1) W_\perp$; thus `RG_n` is a strict sharp Clarke local maximum along $\mathcal{C}_n(\Lambda)$ **if and only if** $\rho_n < 1 \iff \operatorname{Tr}(D^{2\kappa}\widehat{E}) < 0$.
> 3. **(All-$n$ Type-II Spectral Barrier & Unconditional Near-Threshold Exclusion):** For every $p \in (1, 2)$, $n \ge 2$, $\Lambda > 2^{2\kappa - 1}$, and every complex Hermitian Holden block $(D, H) \in \mathcal{H}_p^{(n)}(\Lambda)$ normalized to $d_0 = 1 \ge d_1 \ge \dots \ge d_{n-1} > 0$ with $\lambda_{\min}(\widehat{E}) = \hat e_0 < 0$ (sitting on a maximal-weight coordinate $d_0 = \max_k d_k$) and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \ge 0$,
>    $$\mathcal{R}_p^{\mathrm{cap}}(D, H) \;\le\; 1 + \sum_{k=1}^{n-1} d_k^{2\kappa} \;=\; 1 + W_\perp \;\le\; n, \tag{3.3}$$
>    with strict inequality $1 + W_\perp < n$ whenever $d_{n-1} < 1$ (in particular for every non-scalar $D$), and **exact equality** $\mathcal{R}_p^{\mathrm{cap}} = 1 + W_\perp$ at every hypothetical maximal-weight Type-II regular stationary point ($e > \sigma_+$, $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = 0$). Consequently:
>    - Any maximal-weight Type-II stationary point beating `RG1` must satisfy $W_\perp > \frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)}$ (and beating `RG_n` requires $W_\perp > \frac{1}{m - 1}$, forcing $d_1 > \big(\frac{1}{(n - 1)(m - 1)}\big)^{\frac{1}{2\kappa}}$).
>    - Since $\lim_{\Lambda \downarrow 2^{2\kappa - 1}} \frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)} = +\infty$, for every fixed $n \ge 2$ and every $p \in (1, 2)$, let $\Lambda_{\mathrm{crit}}^{(n)}(p) > 2^{2\kappa - 1}$ be the unique threshold where $\frac{\sigma_-(\Lambda)}{\sigma_+(\Lambda)} = n - 1$; then for **all** $\Lambda \in (2^{2\kappa - 1}, \Lambda_{\mathrm{crit}}^{(n)}(p)]$, **no** maximal-weight Type-II stationary point (irreducible or reducible, with $\lambda_{\min}(\widehat{E})$ on a maximal-weight coordinate $d_0 = \max_k d_k$) can exceed $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$.

### 4.1 Complete Proof of Theorem 3

1. **Proof of (1) (3-Line Genocchi–Hermite Proof):** For any $3\times 3$ Hermitian PD matrix $A \succ 0$ with eigenvalues $\lambda_1, \lambda_2, \lambda_3 > 0$ (distinct or repeated) and any $f \in C^2(0, \infty)$, Hermite–Lagrange quadratic interpolation yields $f(A) = c_0 I_3 + c_1 A + f[\lambda_1, \lambda_2, \lambda_3]\, A^2$, where the Genocchi–Hermite formula gives
   $$f[\lambda_1, \lambda_2, \lambda_3] \;=\; \int_0^1\!\int_0^{1 - t_1} f''\!\big((1 - t_1 - t_2)\lambda_1 + t_1\lambda_2 + t_2\lambda_3\big)\,dt_2\,dt_1.$$
   By `[S8]`, $\operatorname{Im}(\overline{A_{01}}(c_0 I_3 + c_1 A + c_2 A^2)_{01}) = -c_2\operatorname{Im}(A_{01} A_{12} A_{20})$. Applying this to $M = D + H$ (which has identical off-diagonals $M_{ij} = H_{ij}$) and $G = D^{1/2} H D^{1/2}$ (for which $G_{01} G_{12} G_{20} = d_0 d_1 d_2 H_{01} H_{12} H_{20}$ and $\overline{H_{01}}\sqrt{d_0 d_1}(G^{\kappa - 1})_{01} = \overline{G_{01}}(G^{\kappa - 1})_{01}$), multiplying the $(0, 1)$ entry of $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$ by $\overline{H_{01}}$ and taking imaginary parts yields
   $$\Big(f_M[\lambda(M)] \;-\; \Lambda d_0 d_1 d_2\, f_G[\lambda(G)]\Big)\,\operatorname{Im}\!\big(H_{01} H_{12} H_{20}\big) \;=\; 0, \qquad f_M(u) := u^{2\kappa - 1},\;\; f_G(u) := u^{\kappa - 1}. \tag{3.4}$$
   Since $f_M''(u) = (2\kappa - 1)(2\kappa - 2) u^{2\kappa - 3} > 0$ for all $\kappa > 1$ and $f_G''(u) = (\kappa - 1)(\kappa - 2) u^{\kappa - 3} \le 0$ for all $1 < \kappa \le 2$, we have $f_M[\lambda(M)] > 0 \ge f_G[\lambda(G)]$, so the prefactor in (3.4) is strictly positive, forcing $\operatorname{Im}(H_{01} H_{12} H_{20}) = 0$. Finally, set $U = \operatorname{diag}(1, e^{i\theta_1}, e^{i\theta_2})$: if $H_{01} H_{02} \neq 0$, choose $e^{i\theta_1} = H_{01}/|H_{01}|$ and $e^{i\theta_2} = H_{02}/|H_{02}|$, giving $(U H U^*)_{01} = |H_{01}| \in \mathbb{R}$, $(U H U^*)_{02} = |H_{02}| \in \mathbb{R}$, and $(U H U^*)_{12} = e^{i(\theta_1 - \theta_2)} H_{12} \in \mathbb{R}$ since $H_{01} H_{12} H_{20} = |H_{01}||H_{02}| e^{i(\theta_1 - \theta_2)} H_{12} = |H_{01}||H_{02}|(U H U^*)_{12} \in \mathbb{R}$; if $H_{01} = 0$, choose $e^{i\theta_2} = H_{02}/|H_{02}|$ (or $1$ if $H_{02} = 0$) and $e^{i\theta_1} = e^{i\theta_2}\overline{H_{12}}/|H_{12}|$ (or $1$ if $H_{12} = 0$); if $H_{01} \neq 0$ and $H_{02} = 0$, choose $e^{i\theta_1} = H_{01}/|H_{01}|$ and $e^{i\theta_2} = e^{i\theta_1} H_{12}/|H_{12}|$ (or $1$ if $H_{12} = 0$). In every case $U H U^* \in \mathbb{R}_{\mathrm{sym}}^{3\times 3}$. $\square$

2. **Proof of (2):** Along $\mathcal{C}_n(\Lambda)$, $\sum_{k=0}^{n-1} d_k^{2\kappa}\dot{\hat e}_k = \dot{\hat e}_0 + W_\perp \dot e = 0$. Differentiating $\mathcal{R}_p^{\mathrm{cap}} = 1 - \hat e_0 / \sigma_+$ on $e < \sigma_+$ and $\mathcal{R}_p^{\mathrm{cap}} = 1 - \hat e_0 / e$ on $e > \sigma_+$ immediately gives (3.2), and substituting $\hat e_0 = -\psi_n$, $e = \sigma_+$, $W_\perp\sigma_+ = \rho_n\psi_n$ gives the sharp Clarke local-maximality criterion $\rho_n < 1$. $\square$

3. **Proof of (3):** Set $M_{\mathrm{cap}} := \max(\sigma_+(\Lambda), \lambda_{\max}(\widehat{E})) > 0$. Since $\hat e_k \le M_{\mathrm{cap}}$ for every $k \ge 1$ and $d_0 = 1$,
   $$0 \;\le\; \operatorname{Tr}\!\big(D^{2\kappa}\widehat{E}\big) \;=\; \hat e_0 + \sum_{k=1}^{n-1} d_k^{2\kappa}\hat e_k \;\le\; \hat e_0 + M_{\mathrm{cap}}\,W_\perp \;\Longrightarrow\; -\frac{\hat e_0}{M_{\mathrm{cap}}} \;\le\; W_\perp,$$
   yielding $\mathcal{R}_p^{\mathrm{cap}} = 1 - \frac{\hat e_0}{M_{\mathrm{cap}}} \le 1 + W_\perp \le 1 + (n - 1) = n$ (strict $< n$ whenever $d_{n-1} < 1$, with exact equality $\mathcal{R}_p^{\mathrm{cap}} = 1 + W_\perp$ whenever $\hat e_1 = \dots = \hat e_{n-1} = e \ge \sigma_+$ and $\operatorname{Tr}(D^{2\kappa}\widehat{E}) = 0$). Comparing with $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1) = 1 + \frac{\sigma_-}{\sigma_+}$ and $\mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_n) = 1 + \frac{1}{m - 1}$ yields both spectral barriers; as $x_+ \downarrow 1^+$, $x_-(\Lambda) \to x_-(2^{2\kappa - 1}) \in (0, \frac{\kappa - 1}{\kappa})$ gives $\sigma_-(\Lambda) \to \sigma_-(2^{2\kappa - 1}) > 0$ while $\sigma_+(\Lambda) \to 0^+$, so $\frac{\sigma_-}{\sigma_+}$ strictly decreases from $+\infty$ to $0$ on $(2^{2\kappa - 1}, \infty)$, defining the unique threshold $\Lambda_{\mathrm{crit}}^{(n)}(p)$ below which $1 + W_\perp \le n \le \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$. $\square$

### 4.2 Verification Tables (Suites 3A, 3A', & 3B)

**Table 3A** (`Suite 3A`, Genocchi–Hermite $3\times 3$ Bargmann-flux identity at random complex PD $H$ with $\operatorname{Im}(H_{01}H_{12}H_{20}) = -0.164028$):

| `kap` | `fM[lam(M)]` | `fG[lam(G)]` | `id_err_M` | `id_err_G` | `opp_sign` |
|---:|---:|---:|---:|---:|:---:|
| `1.10` | `+4.42839e-02` | `-2.84535e-02` | `1.49e-18` | `2.86e-18` | `YES` |
| `1.25` | `+1.98794e-01` | `-5.68198e-02` | `2.30e-18` | `2.69e-18` | `YES` |
| `1.50` | `+1.00000e+00` | `-7.30689e-02` | `9.62e-18` | `4.87e-18` | `YES` |
| `1.75` | `+3.65793e+00` | `-5.50745e-02` | `1.86e-17` | `6.68e-18` | `YES` |
| `2.00` | `+1.17475e+01` | `+0.00000e+00` | `2.72e-17` | `7.04e-18` | `YES` |
| `2.50` | `+1.01406e+02` | `+2.77532e-01` | `4.33e-17` | `8.88e-18` | `SAME(>2)` |
| `3.00` | `+7.83566e+02` | `+1.00000e+00` | `5.01e-17` | `1.02e-17` | `SAME(>2)` |

**Table 3A' & 3B** (`Suites 3A' & 3B`, Bargmann-flux Jacobian rigidity & All-$n$ Type-II Spectral Barrier at $n = 3, m = 2$):

| `p` | `kap` | `d1(RG3)` | `d2(RG3)` | `sv1(flux)` | `sv2(gauge)` | `W_perp(RG3)` | `d_req(T-II)` | `d_req/d1` | `xp_crit(n=3)` | `Lam_crit/2^(2k-1)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `7/4` | `1.167` | `0.001920` | `0.000027` | `5.8004e+03` | `4.559e-02` | `4.5806e-07` | `0.742997` | `387.03` | `1.177316` | `1.08986625` |
| `5/3` | `1.250` | `0.011324` | `0.000500` | `6.6967e+02` | `1.758e-05` | `1.3650e-05` | `0.757858` | `66.93` | `1.158601` | `1.08076202` |
| `3/2` | `1.500` | `0.075327` | `0.011840` | `1.0974e+02` | `1.970e-09` | `4.2907e-04` | `0.793701` | `10.54` | `1.118929` | `1.06113710` |
| `4/3` | `2.000` | `0.227360` | `0.077538` | `6.5914e+01` | `2.983e-12` | `2.7083e-03` | `0.840896` | `3.70` | `1.078487` | `1.04072777` |
| `5/4` | `2.500` | `0.348401` | `0.161161` | `7.8730e+01` | `4.817e-12` | `5.2420e-03` | `0.870551` | `2.50` | `1.058448` | `1.03046969` |
| `6/5` | `3.000` | `0.439491` | `0.240290` | `1.1609e+02` | `5.551e-12` | `7.3986e-03` | `0.890899` | `2.03` | `1.046538` | `1.02432808` |

---

## 5. Suite 4 (Category 3 Empirical Discovery): Inductive Single-Arch Anatomy of $\mathcal{C}_3, \mathcal{C}_4$ & Bounded Complex $3\times 3$ Global Type-II / Flux Hunter

### 5.1 Inductive Open-Arch Topology of $\mathcal{C}_n(\Lambda)/\mathbb{Z}_2^{n-1}$ (`Suite 4A`)

Using scale-invariant pseudo-arclength continuation from genuine `RG_n` (built via deterministic inductive bootstrap $\mathrm{RG}_2 \to \mathrm{RG}_3 \to \mathrm{RG}_4$) and halting cleanly on the first sign-zero of the mode-$(n - 1)$ scale-invariant coupling (so the trace never wraps across the $\operatorname{diag}(1, \dots, 1, -1)$ reflection), **all `13/13` traced curves** for $n = 3$ and $n = 4$ exhibit the exact inductive single-arch topology matching Theorem 1 at $n = 2$:
$$\underbrace{\mathrm{RG}_{n-1} \oplus (x_+)}_{e/\sigma_+ = +1.0000,\;\text{mode } n-1 \text{ decoupled}} \;\xrightarrow{\;\text{unique fold peak } e_{\mathrm{pk}}/\sigma_+ > 1\;}\; \underbrace{\mathrm{RG}_n}_{\text{unique interior } e/\sigma_+ = +1.0000} \;\xrightarrow{\;\text{monotone } e \downarrow -\sigma_-\;}\; \underbrace{(x_-, \dots, x_-)}_{e/\sigma_+ = -\sigma_-/\sigma_+}.$$
Every point along every traced arch satisfies $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \le -9.400\times 10^{-2} < 0$, the Equal-Charge Envelope Law $\dot{\hat e}_0 / (-W_\perp\dot e) = 1$ holds to `2.77e-06..5.32e-04`, and `maxR/RG = 1.0000000` with **`0` Type-II stationary points**.

**Table 4A** (`Suite 4A`, `13/13` single open arches $\mathcal{C}_3, \mathcal{C}_4$):

| `n` | `p` | `m` | `pts` | `e_dn/sp` | `e_pk/sp` | `e_up/sp` | `max_Tr` | `env_err` | `maxR/RG` |
|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| `3` | `7/4` | `2` | `44+42` | `-1.0000` | `1.5449` | `+1.0000` | `-3.405e-01` | `4.68e-06` | `1.0000000` |
| `3` | `5/3` | `2` | `33+34` | `-1.0000` | `1.4354` | `+1.0000` | `-3.090e-01` | `1.25e-05` | `1.0000000` |
| `3` | `3/2` | `2` | `23+27` | `-0.9992` | `1.3041` | `+1.0000` | `-2.382e-01` | `5.67e-05` | `1.0000000` |
| `3` | `4/3` | `2` | `17+22` | `-0.9955` | `1.2321` | `+1.0000` | `-1.612e-01` | `2.27e-04` | `1.0000000` |
| `3` | `5/4` | `2` | `17+18` | `-0.9915` | `1.2100` | `+1.0000` | `-1.215e-01` | `4.03e-04` | `1.0000000` |
| `3` | `6/5` | `2` | `14+17` | `-0.9882` | `1.1961` | `+1.0000` | `-9.736e-02` | `5.32e-04` | `1.0000000` |
| `3` | `3/2` | `10` | `31+32` | `-0.1111` | `1.2737` | `+1.0000` | `-1.602e-01` | `1.14e-05` | `1.0000000` |
| `3` | `4/3` | `10` | `22+23` | `-0.1107` | `1.1780` | `+1.0000` | `-1.126e-01` | `5.68e-05` | `1.0000000` |
| `3` | `3/2` | `50` | `35+46` | `-0.0204` | `1.4283` | `+1.0000` | `-9.400e-02` | `2.77e-06` | `1.0000000` |
| `4` | `5/3` | `2` | `59+37` | `-1.0000` | `1.1677` | `+1.0000` | `-3.090e-01` | `2.98e-06` | `1.0000000` |
| `4` | `3/2` | `2` | `39+29` | `-0.9992` | `1.1068` | `+1.0000` | `-2.382e-01` | `1.33e-05` | `1.0000000` |
| `4` | `4/3` | `2` | `28+26` | `-0.9955` | `1.0760` | `+1.0000` | `-1.613e-01` | `5.82e-05` | `1.0000000` |
| `4` | `6/5` | `2` | `20+20` | `-0.9882` | `1.0621` | `+1.0000` | `-9.752e-02` | `2.28e-04` | `1.0000000` |

### 5.2 Bounded Complex $3\times 3$ Global Type-II, $\operatorname{Tr} \ge 0$, & Bargmann-Flux Hunt (`Suite 4B`)

Across `450` bounded `trf` least-squares starts (`6` $(\kappa, x_+)$ pairs $\times$ `3` targeting modes: pure Holden, $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \ge 0$, and Type-II $\hat e_1 = \hat e_2, \operatorname{Tr} = 0$), **`33` genuine irreducible $3\times 3$ Holden blocks** were discovered (`2`–`10` per row): **`0` Type-II**, **`0` blocks with $\operatorname{Tr}(D^{2\kappa}\widehat{E}) \ge 0$**, and **`0` complex-Bargmann-flux blocks** (`max_barg <= 3.44e-10`). In the forced complex-flux refusal test (`[4B']`, `25` starts per $\kappa \in \{2.5, 3.0, 5.0\}$ at $x_+ = 1.20$ with $\operatorname{Im}(L_{21}) \ge 0.05$ constrained), **`0/25` starts at each $\kappa$ retained $|\operatorname{Im}(H_{01}H_{12}H_{20})| > 10^{-5}$ at convergence** (each converged trajectory collapsed an edge of the triangle so the Bargmann invariant vanished, leaving the minimum-residual accumulator at its sentinel `1.000e+09`).

**Table 4B** (`Suite 4B`, `450` bounded complex $3\times 3$ starts -> `33` genuine irreducible blocks):

| `kap` | `xp` | `irr_sols` | `type2` | `tr>=0` | `cplx` | `max_barg` | `max_Tr_irr` | `max_Rcap` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.25` | `1.290` | `6` | `0` | `0` | `0` | `1.05e-11` | `-3.090e-01` | `1.999688` |
| `1.50` | `1.216` | `10` | `0` | `0` | `0` | `3.44e-10` | `-2.381e-01` | `1.996165` |
| `2.00` | `1.142` | `3` | `0` | `0` | `0` | `8.03e-11` | `-1.613e-01` | `1.995659` |
| `3.00` | `1.084` | `2` | `0` | `0` | `0` | `3.47e-14` | `-9.754e-02` | `1.844496` |
| `1.50` | `2.000` | `8` | `0` | `0` | `0` | `1.46e-10` | `-1.613e-01` | `1.114104` |
| `2.00` | `2.000` | `4` | `0` | `0` | `0` | `1.55e-13` | `-8.805e-02` | `1.037746` |

---

## 6. Reproducibility & Verification Manifest

- **Script:** [v10_global_capped_duality_closure.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_global_capped_duality_closure.py) (`1429` lines, `62771` bytes, `24` top-level / `36` total fns, `18037` AST nodes, SHA-256 `06262b7ce2ca289d179d712e22018f8a7a6d679ab0c367c955358e46b388ff44`).
- **Command:** `python3 -B -u -W default /Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_global_capped_duality_closure.py`
- **Observed Result:** `EXIT_CODE=0` in `50.27s`, `0` stderr bytes (`0` warnings), `ALL SUITES 0-4 PASSED WITH ZERO VIOLATIONS`.
