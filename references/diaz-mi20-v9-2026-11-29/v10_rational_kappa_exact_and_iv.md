# Step-2 Track 4: Exact Non-Collapse Rational-$\kappa$ Operator Algebra, Analytic Proof of Scalar $\mathcal{Q}_\beta \ge 0$, Universal All-$p$ Polar & Lagrange Parallel-Sum Identities, 38–42+ Digit Pure Zero-Float `mpmath.iv` `ONE-BLOCK-TAU` Lower Bounds, and Pure-Polynomial Rational-$\kappa$ Interval-Krawczyk Certificates Across All Six Anchors

- **Verification script:** [v10_rational_kappa_exact_and_iv.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_rational_kappa_exact_and_iv.py) (`2,110` lines, `84,753` bytes, `47` top-level / `60` total functions, `25,843` AST nodes, `4` `iv_cert_*` entry points / `31` audited transitive pure-`iv` symbols, `0` float violations, `0` AST unused locals, `0` `numpy`/`scipy` references — 100% self-contained stdlib + `mpmath` + `sympy` only; SHA-256 `d55b2ee8edae3da2a85433bb9806db44f4e293f51b43302e7905a3721bc7d36f`).
- **Fresh clean execution (`python3 -B -u -W default`):** **EXIT CODE `0`** in `64.22s` (`Phase A: 62.20s`, `Suite 1: 0.79s`, `Suite 2: 0.19s`, `Suite 3: 0.40s`, `Suite 4: 0.56s`), `0` stderr bytes (`0` warnings), zero hardcoded high-precision RG witnesses (all 18 `(p, m)` pairs solved ab initio via birth-of-a-mode continuation + analytic Daleckii–Krein Fréchet Newton and certified strictly inside Section B's zero-float `mpmath.iv` kernel).
- **Convention:** For $p \in (1, 2)$, set $\kappa := \frac{p}{2p - 2} \in (1, \infty)$ (so $p = \frac{2\kappa}{2\kappa - 1}$) and $s := \frac{\kappa}{\kappa - 1} = \frac{p}{2 - p} \in (1, \infty)$. The six non-collapse anchors span all three regimes: **Regime III** ($p \in (1, 4/3)$, $\kappa > 2$): $p = 6/5$ ($\kappa = 3$), $p = 5/4$ ($\kappa = 5/2$); **Regime II** ($p \in (4/3, 3/2)$, $\kappa \in (3/2, 2)$): $p = 7/5$ ($\kappa = 7/4$), $p = \sqrt{2}$ ($\kappa = \frac{\sqrt{2}}{2\sqrt{2}-2} \approx 1.7071$); **Regime I** ($p \in (3/2, 2)$, $\kappa \in (1, 3/2)$): $p = 5/3$ ($\kappa = 5/4$), $p = 7/4$ ($\kappa = 7/6$).

---

## Epistemic Status Ledger

| Category | Exact Claim Scope | Method / Verification Gate |
|---|---|---|
| **I. Purely Analytic / Symbolic Theorems (Unconditional)** | **Thm 1(1):** Exact 3-line proof of `#364` scalar $\mathcal{Q}_\beta(1, \widetilde{Z}_{\mathrm{A1}}) \ge 0$ for all $\kappa \in (1, \infty)$, $\Lambda \ge 2^{2\kappa - 1}$, $\beta \in [\frac{1}{2}, 1]$ (+ quantitative lower bound on $w > 1$, exact SymPy $\mathbb{Z}_{>0}[u]$ certificates at $p \in \{5/3, 7/5, 7/4\}$, and sharp counterexample at $\Lambda < 2^{2\kappa - 1}$).<br>**Thm 1(2):** Universal all-$1 < p < 2$, all-$n$ $\kappa$-free Primal Unitary Polar Identity ($\Lambda K_{\mathrm{op}, x}^{(p)}$, $\Lambda \widehat{E} = A M A^* - B A^* - A B^*$), 1-line Dual 1-square identity, 4-line all-$\kappa$ spectral enclosure $H \preceq x_+ D$ (Löwner–Heinz + Furuta), and 3-line Kubo–Ando Polar Domain Positivity $\widetilde{G} \preceq \frac{x_+}{(1+x_+)^2} M^2$, $\widetilde{Q} \preceq \frac{\sqrt{x_+}}{1+x_+} M$ (crediting `#376` Item 2).<br>**Thm 2(1)–(2):** Exact SymPy free-algebra NC proofs over $\mathbb{Z}$ of the $\kappa = 3$ ($p = 6/5$) square-root-free Woodbury / $D^{3/2} K_x D^{3/2}$ / $D^{5/2} K_x D^{5/2}$ / degree-3 domain positivity algebra, and the **5-Anchor Free-Algebra Commutator Theorem** $[E, D] = 0$ over $\mathbb{Z}$ for all five rational-$p$ polynomial systems $\{6/5, 5/4, 7/5, 5/3, 7/4\}$.<br>**Thm 2(3):** Exact algebraic proof of the **Closed-Form Lagrange Polynomial-Weight Parallel Sum Identity** ($\sum_k f_k(X) \equiv I_r$ and $S_{\mathrm{poly}} e_0 \equiv c_{\mathrm{RG}} e_0$ whenever $K_{x_k}$ are invertible, $e_0$ is strictly cyclic for $X$, and $\sum_k w_k K_{x_k}^{-1} e_0 = c_{\mathrm{RG}}^{-1} e_0$). | Complete line-by-line analytic proofs + exact SymPy symbolic reductions (`== 0` over $\mathbb{Q}/\mathbb{Z}$), Suites 1A & 2A. |
| **II. Rigorous Pure Zero-Float `mpmath.iv` Computer-Assisted Proofs** | **Thm 3 (Suite 3):** Unconditional 38–42+ digit certified infinite-tree lower bounds $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m) \ge C_{\mathrm{LB}}(r = 6)$ across **all 18 `(p, m)` pairs** ($p \in \{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\} \times m \in \{2, 3, 4\}$) with zero interval eigendecomposition (Gram–Schmidt $Q, V \in O(r)$, Weyl Cholesky, single $r\times r$ $R_\tau$ Cholesky, $\rho < 1$, Vigier SOT limit, Realification Lemma) + strict monotone `r = 2..6` certified ladder at `(6/5, 2)` and `(5/3, 2)`.<br>**Thm 4 (Suite 4):** Pure zero-float `mpmath.iv` Interval-Krawczyk existence, local uniqueness ($\|I - Y J(B)\|_\infty \le 5.93\times 10^{-31}$ at `r = 2`, $\le 3.01\times 10^{-30}$ at `r = 3`, on `rad = 1e-35` boxes), strict $D$-separation, positive definiteness, $0 \prec G \prec x_+ D^2$, connected-graph irreducibility, and `<= 5.5e-35`-width enclosures for **all 18 `(p, m)` pairs at `r = 2`** (15 pure polynomial over $\mathbb{Z}$ + 3 exact closed-form $2\times 2$ spectral at $\sqrt{2}$) and `r = 3` pure-polynomial showcase at `{6/5, 5/4, 7/5, 5/3}, m = 2`, plus **strict separation** $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m) \ge C_{\mathrm{LB}}(r=6) > C_{\mathrm{RG}, 2}^{(p)}(m) > C_{1\times 1}^{(p)}(m)$ across all 18 pairs (and $C_{\mathrm{LB}}(r=6) > C_{\mathrm{RG}, 3}^{(p)}(2) > C_{\mathrm{RG}, 2}^{(p)}(2)$ across all 4 `r = 3` anchors). | Section B audited by Module 0 AST + transitive call-graph gate (`0` float/complex literals, `0` `float()`/`complex()`, `0` `mp`/`sympy`/`numpy`/`scipy` in all 31 audited symbols), Suites 3 & 4. |
| **III. High-Precision Numerical Diagnostics (Non-Interval `mpmath.mp`)** | Phase A ab-initio birth-of-a-mode solver residuals (`1.4e-59`–`1.2e-66`); Suite 1B 62–78 dps polar & Kubo–Ando gap checks (`<= 1.3e-58`); Suite 2A 54-dps `K32/K52` (`4.1e-56`) & degree-3 domain positivity checks; Suite 2B 32-dps Closed-Form Lagrange $e_0^\perp$ spectral gap & `DelOp < 2` audit on $\mathrm{RG}_2$–$\mathrm{RG}_4$ (documenting exact Regime I/III Primal zero-excess vs Regime II Primal sign-flip / Dual zero-excess complementarity). | Multi-precision `mpmath.mp` (`32`–`78` dps), Phase A and Suites 1B, 2A, 2B. |
| **IV. Open Frontiers (Explicitly Unclaimed)** | (1) Non-commuting matrix proof of `#364` Condition (A) ($\mathcal{Q}_\beta(Y, \widetilde{Z}_{\mathrm{A1}}) \ge 0$ for arbitrary complex Holden blocks $A, B$); (2) global off-$\mathrm{RG}_r$ operator upper bound $S_{\mathrm{poly}}(A) \preceq c_{\mathrm{RG}} I_n$ across all $A \in \mathcal{H}_p(\Lambda)$ in Regime III ($p \in (1, 4/3)$); (3) certified 40-digit upper bounds matching Theorem 3's lower bounds at non-collapse $p \notin \{4/3, 3/2\}$. | Explicitly separated from Categories I–II; no unproved claims made. |

---

## 0. Module 0: AST & Transitive Call-Graph Zero-Float Purity Gate

Before executing any mathematical suite, `run_module_0_audit()` parses `v10_rational_kappa_exact_and_iv.py` via Python's `ast` module, constructs the complete transitive call graph rooted at the four Section B entry points (`iv_cert_1x1_bracket`, `iv_cert_all_p_one_block_tau`, `iv_cert_krawczyk_rg`, `iv_cert_strict_separation`), and verifies:

- **Lines / Bytes / SHA-256:** `2110` lines / `84753` bytes / `d55b2ee8edae3da2a85433bb9806db44f4e293f51b43302e7905a3721bc7d36f`.
- **Functions / AST nodes:** `47` top-level / `60` total functions / `25843` AST nodes.
- **Section B transitive closure:** `4` entry points, `31` audited symbols; **`0`** float/complex literals, **`0`** calls/references to `float`, `complex`, `mp`, `sp`, `sympy`, `math`, `numpy`, `scipy`, `np` (`[PASS]`).
- **Whole-file hygiene:** **`0`** AST unused locals/parameters, **`0`** `numpy`/`scipy` imports (`[PASS]`).
- **Clean serialization boundary:** Phase A computes approximate witnesses in `mpmath.mp`, converts all numerical inputs strictly to base-10 strings (`str`), and passes only strings and integers into Section B's `iv_cert_*` functions.

---

## 1. Theorem 1 (Suite 1): Complete Analytic Proof of Scalar $\mathcal{Q}_\beta \ge 0$ & Universal All-$p$ $\kappa$-Free Primal Unitary Polar Identity

Recall from `#364` that for $\alpha + \beta = \kappa$ and $t := 2\beta - 1 \in [0, 1]$, the inverse-free completion-of-square quadratic form $\mathcal{Q}_\beta(Y, \widetilde{Z}_{\mathrm{A1}})$ on a pair of Holden blocks $A = (D_A, H_A), B = (D_B, H_B) \in \mathcal{H}_p(\Lambda)$ is defined by $\widetilde{Z}_{\mathrm{A1}}(Y) := \Lambda^{-1} D_A^{-1/2} M_A^{2\kappa - 1 - t} D_A^{-1/2} Y D_B^{1/2} M_B^t D_B^{-1/2}$ and
$$\mathcal{Q}_\beta(Y, \widetilde{Z}_{\mathrm{A1}}) = \operatorname{Tr}\!\bigl(Y^* D_A^{-\beta} E_A D_A^{-\beta} Y D_B^{2\beta}\bigr) - \operatorname{Tr}\!\bigl(Y^* G_A^\alpha Y G_B^\beta\bigr) + \Lambda^{-1}\operatorname{Tr}\!\bigl(Y^* D_A^{-1/2}(D_A M_A^{2\kappa-1-t} + M_A^{2\kappa-1-t} D_A - M_A^{2\kappa-t}) D_A^{-1/2} Y D_B^{1/2} M_B^t D_B^{1/2}\bigr) + \bigl\|G_A^{(1-\alpha)/2}\widetilde{Z}_{\mathrm{A1}}(Y) G_B^{(1-\beta)/2}\bigr\|_F^2. \tag{1.1}$$
For any Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$ ($D \succ 0, H \succ 0, G = D^{1/2} H D^{1/2}, M = D + H, M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$), let $E := G^\kappa - D G^{\kappa - 1} D$, $\widehat{E} := D^{-\kappa} E D^{-\kappa}$, and $\sigma_+ := x_+^\kappa - x_+^{\kappa - 1}$ where $x_+ \ge 1$ is the larger root of $f_\kappa(x) := \frac{(1+x)^{2\kappa - 1}}{x^{\kappa - 1}} = \Lambda$.

> **Theorem 1 (Scalar $\mathcal{Q}_\beta \ge 0$ & Universal All-$p$ $\kappa$-Free Primal Unitary Polar Identity — PROVED ANALYTICALLY + SYMPY EXACT, Suite 1).**
> 1. **(Complete 3-Line Analytic Proof of Scalar $\mathcal{Q}_\beta \ge 0$ & Sharpness of $\Lambda \ge 2^{2\kappa - 1}$):** Let $\kappa \in (1, \infty)$, $\theta := \frac{\kappa - 1}{2\kappa - 1} \in (0, \frac{1}{2})$, $\Lambda \ge 2^{2\kappa - 1}$ (so $f_\kappa(x) = \Lambda$ has roots $0 < x_- < \frac{\kappa - 1}{\kappa} < 1 \le x_+$), and $\beta \in [\frac{1}{2}, 1]$ ($t = 2\beta - 1 \in [0, 1]$). For every scalar Holden pair $(x_A, x_B) \in \{x_-, x_+\}^2$ ($D_A = D_B = 1$, $M_A = 1 + x_A$, $M_B = 1 + x_B$, $w := x_B / x_A$), setting $Q(t) := \mathcal{Q}_\beta(1, \widetilde{Z}_{\mathrm{A1}})$:
>    $$x_A^{1 - \kappa}\, Q(t) \;=\; (1 - x_A)\bigl(w^{\theta t} - 1\bigr) \;+\; x_A\, w^{\frac{1 + t}{2}}\bigl(w^{(2\theta - 1)t} - 1\bigr) \;\ge\; 0. \tag{1.2}$$
>    Moreover, on $x_A = x_- < 1 \le x_+ = x_B$ ($w > 1$) we have the strict quantitative lower bound (which holds even for all $\Lambda > L_0 := f_\kappa(\frac{\kappa - 1}{\kappa})$):
>    $$Q(t) \;\ge\; t\, x_A^\kappa \left(\frac{1 + x_B}{1 + x_A}\right)^t \frac{(x_B - x_A)^2}{(1 + x_A)(1 + x_B)} \;>\; 0 \qquad (\forall\, t \in (0, 1]). \tag{1.3}$$
>    Conversely, the physical threshold $\Lambda \ge 2^{2\kappa - 1}$ is **sharp**: below $2^{2\kappa - 1}$ (where $x_+ < 1$), $Q(t)$ takes strictly negative values on $(x_A, x_B) = (x_+, x_-)$ ($w < 1$).
> 2. **(Universal All-$1 < p < 2$ $\kappa$-Free Primal Unitary Polar Identity, Dual 1-Square, & Kubo–Ando Domain Positivity):** On every complex or real $n \times n$ Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$ ($\Lambda > 2^{2\kappa - 1}$), define
>    $$U := \Lambda^{1/2} G^{(\kappa - 1)/2} D^{1/2} M^{1/2 - \kappa} \in U(n), \quad \widetilde{G} := U^* G U, \quad \widetilde{Q} := \widetilde{G}^{1/2} = U^* G^{1/2} U, \quad A := D^{-\kappa} M^{\kappa - 1/2}, \quad B := D A.$$
>    Then unconditionally for **all** $\kappa \in (1, \infty)$ and **all** $n \ge 1$:
>    - **(i) Spectral Enclosure & Polar Domain Positivity (`#376` Item 2):** $H \preceq x_+ D$ holds unconditionally, and by Kubo–Ando geometric means at $\theta = \frac{1}{\kappa}$ and $\theta = \frac{1}{2\kappa}$,
>      $$\widetilde{G} \;\preceq\; \frac{x_+}{(1 + x_+)^2}\, M^2, \qquad \widetilde{Q} \;\preceq\; \frac{\sqrt{x_+}}{1 + x_+}\, M, \tag{1.4}$$
>      giving uniform strict spectral gaps $M^2 - (1 + x)\widetilde{G} \succeq \frac{1}{1 + x_+} M^2 \succ 0$ ($\forall x \in [0, x_+]$) and $M - s\widetilde{Q} \succeq \frac{1}{1 + x_+} M \succ 0$ ($\forall s \in [0, \sqrt{x_+}]$).
>    - **(ii) $\kappa$-Free Primal Polar Identity & Charge Identity:** With $Z := D^{1-\kappa} G^{\kappa - 1} D^{1-\kappa}$, $T_1 := D^{\kappa - 3/2} M^{3 - 2\kappa} D^{\kappa - 3/2}$, $T_2 := D^{\kappa - 2} G^{2 - \kappa} D^{\kappa - 2}$, and $K_{\mathrm{op}, x}^{(p)} := \sigma_+ I_n - x Z + \frac{1 + x}{\Lambda}\bigl(T_1 - \frac{1 + x}{\Lambda} T_2\bigr)^{-1}$:
>      $$\Lambda\, K_{\mathrm{op}, x}^{(p)} \;=\; \Lambda\sigma_+ I_n \;-\; x\,(D^{1/2} A)(D^{1/2} A)^* \;+\; (1 + x)\,(D^{3/2} A)\bigl(M^2 - (1 + x)\widetilde{G}\bigr)^{-1}(D^{3/2} A)^*, \tag{1.5}$$
>      $$\Lambda\,\widehat{E} \;=\; (D^{-1/2} A)\,\widetilde{G}\,(D^{-1/2} A)^* \;-\; (D^{1/2} A)(D^{1/2} A)^* \;=\; A M A^* - B A^* - A B^*. \tag{1.6}$$
>    - **(iii) 1-Line Dual 1-Square Identity:** With $\widetilde{K}_{\mathrm{dual}, s}^{(p)} := \sigma_+ I_n - s D^{\frac{1}{2} - \kappa} G^{\kappa - \frac{1}{2}} D^{\frac{1}{2} - \kappa} + \frac{1}{\Lambda}\bigl(D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1} - \frac{s}{\Lambda} D^{\kappa - \frac{3}{2}} G^{\frac{3}{2} - \kappa} D^{\kappa - \frac{3}{2}}\bigr)^{-1}$, for all $s \in [0, \sqrt{x_+}]$:
>      $$\Lambda\,\widetilde{K}_{\mathrm{dual}, s}^{(p)} \;-\; \Lambda\bigl(\sigma_+ I_n - \widehat{E}\bigr) \;=\; \bigl(A (M - s\widetilde{Q})^{1/2} - B (M - s\widetilde{Q})^{-1/2}\bigr)\bigl(A (M - s\widetilde{Q})^{1/2} - B (M - s\widetilde{Q})^{-1/2}\bigr)^* \;\succeq\; 0. \tag{1.7}$$

**Proof.**
1. *Proof of (1.2)–(1.3):* On scalars with $M_A = 1 + x_A$, $M_B = 1 + x_B$, Holden gives $\frac{M_B}{M_A} = \bigl(\frac{x_B}{x_A}\bigr)^\theta = w^\theta$ and $\Lambda^{-1} M_A^{2\kappa - 1} = x_A^{\kappa - 1}$. Thus $\widetilde{Z}_{\mathrm{A1}}(1) = x_A^{\kappa - 1} w^{\theta t}$ and $2 M_A^{2\kappa - 1 - t} - M_A^{2\kappa - t} = M_A^{2\kappa - 1 - t}(2 - M_A) = M_A^{2\kappa - 1 - t}(1 - x_A)$. Substituting into (1.1) and simplifying exponents ($\alpha + \beta = \kappa$, $\beta = \frac{1 + t}{2}$, $1 - \beta = \frac{1 - t}{2}$) gives the identity in (1.2) (`Suite 1A.1`: SymPy exact `diff == 0`). Now check all pairs in $\{x_-, x_+\}^2$:
   - If $x_A = x_B$, then $w = 1$ and $Q(t) \equiv 0$.
   - If $x_A = x_+ \ge 1 > x_- = x_B$, then $w < 1$, $1 - x_A \le 0$, $w^{\theta t} - 1 \le 0$ (since $\theta t \ge 0$), and $2\theta - 1 = -\frac{1}{2\kappa - 1} < 0 \implies w^{(2\theta - 1)t} - 1 \ge 0$. Hence **both** summands in (1.2) are individually $\ge 0$.
   - If $x_A = x_- < 1 \le x_+ = x_B$, then $w > 1$ and $1 - x_A > 0$. Multiply (1.2) by $w^{-\theta t} = \bigl(\frac{1 + x_A}{1 + x_B}\bigr)^t > 0$ and observe $\frac{1}{2} - \theta = \frac{1}{2(2\kappa - 1)} > 0$:
     $$h(t) \;:=\; w^{-\theta t} x_A^{1 - \kappa} Q(t) \;=\; (1 - x_A)\bigl(1 - w^{-\theta t}\bigr) \;-\; 2 x_A w^{1/2}\sinh\!\bigl((\tfrac{1}{2} - \theta) t \log w\bigr).$$
     Differentiating twice with respect to $t$ yields (`Suite 1A.1`: exact SymPy match)
     $$h''(t) \;=\; -(1 - x_A)(\theta \log w)^2 w^{-\theta t} \;-\; 2 x_A w^{1/2}\bigl((\tfrac{1}{2} - \theta)\log w\bigr)^2\sinh\!\bigl((\tfrac{1}{2} - \theta) t \log w\bigr) \;<\; 0 \quad (\forall\, t \in (0, 1]).$$
     Clearly $h(0) = 0$. At $t = 1$, using the exact Holden parameterization $w^\theta = \frac{1 + w x_A}{1 + x_A} \iff x_A = \frac{w^\theta - 1}{w - w^\theta}$, a direct rational expansion (`Suite 1A.1`: `sp.cancel == 0`) yields
     $$h(1) \;=\; (1 - x_A)\bigl(1 - w^{-\theta}\bigr) + x_A\bigl(w^\theta - w^{1 - \theta}\bigr) \;=\; \frac{x_A(x_B - x_A)^2}{(1 + x_A)(1 + x_B)} \;>\; 0.$$
     Strict concavity of $h$ on $[0, 1]$ therefore implies $h(t) \ge (1 - t) h(0) + t\, h(1) = t\, h(1) > 0$ for all $t \in (0, 1]$, proving (1.3) and (1.2). Sharpness of $\Lambda \ge 2^{2\kappa - 1}$ is witnessed explicitly in `Suite 1A.3`: at $\kappa = 1.05$, $\Lambda = 1.05 L_0 = 1.28684 < 2^{2\kappa - 1} = 2.14355$, where $x_+ = 0.155732 < 1$ flips $1 - x_+ > 0$ and gives $Q(1/2) = -0.0075582 < 0$.
2. *Proof of Part 2:*
   - *Unitarity of $U$:* By Holden $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}$, $U^* U = \Lambda M^{1/2 - \kappa} D^{1/2} G^{\kappa - 1} D^{1/2} M^{1/2 - \kappa} = I_n$; since $U$ is square, $U \in U(n)$ and $U^{-1} = U^*$, so $M^{\kappa - 1/2} D^{-1/2} = \Lambda^{1/2} U^* G^{(\kappa - 1)/2}$.
   - *All-$\kappa$ Spectral Enclosure $H \preceq x_+ D$:* Let $\alpha := \lambda_{\max}(D^{-1/2} H D^{-1/2}) > 0$, so $G \preceq \alpha D^2$ and $M u = (1 + \alpha) D u$ for a nonzero eigenvector $u = D^{-1/2} v$. For $\kappa \in (1, 2]$, $\kappa - 1 \in (0, 1]$ so Löwner–Heinz gives $M^{2\kappa - 1} = \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} \preceq \Lambda \alpha^{\kappa - 1} D^{2\kappa - 1}$; applying Löwner–Heinz for $\frac{1}{2\kappa - 1} \in (0, 1)$ gives $M \preceq (\Lambda \alpha^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$. For $\kappa > 2$, apply Furuta's inequality (1987) to $\alpha D^2 \succeq G \succ 0$ with $r_F = \frac{1}{4}$, $p_F = \kappa - 1 > 1$, $q_F = \frac{2\kappa - 1}{3} > 1$ (checking $(1 + 2 r_F) q_F = \kappa - \frac{1}{2} = p_F + 2 r_F$): $(\alpha^{\kappa - 1/2} D^{2\kappa - 1})^{1/q_F} \succeq (\alpha^{1/2} D^{1/2} G^{\kappa - 1} D^{1/2})^{1/q_F} = (\alpha^{1/2}\Lambda^{-1} M^{2\kappa - 1})^{1/q_F}$, i.e. $M^3 \preceq (\Lambda \alpha^{\kappa - 1})^{\frac{3}{2\kappa - 1}} D^3$; applying Löwner–Heinz for $\frac{1}{3} \in (0, 1)$ again gives $M \preceq (\Lambda \alpha^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$. Pairing with $u$ yields $1 + \alpha \le (\Lambda \alpha^{\kappa - 1})^{\frac{1}{2\kappa - 1}} \iff f_\kappa(\alpha) \le \Lambda$, forcing $\alpha \le x_+$ and hence $H \preceq x_+ D$ for all $\kappa \in (1, \infty)$.
   - *Kubo–Ando Polar Domain Positivity (1.4):* From $H \preceq x_+ D$ we have $M = D + H \succeq \frac{1 + x_+}{x_+} H = \frac{1 + x_+}{x_+} D^{-1/2} G D^{-1/2}$. Applying the jointly operator-monotone, congruence-invariant Kubo–Ando geometric mean $\#_\theta$ with $\theta = \frac{1}{\kappa} \in (0, 1)$ to $M^{1 - 2\kappa} = \Lambda^{-1} D^{-1/2} G^{1 - \kappa} D^{-1/2}$ and $M \succeq \frac{1 + x_+}{x_+} D^{-1/2} G D^{-1/2}$ gives
     $$M^{3 - 2\kappa} = M^{1 - 2\kappa} \#_{\frac{1}{\kappa}} M \;\succeq\; \Lambda^{\frac{1}{\kappa} - 1}\!\left(\frac{1 + x_+}{x_+}\right)^{\frac{1}{\kappa}} D^{-1/2} G^{2 - \kappa} D^{-1/2} \;=\; \frac{(1 + x_+)^2}{\Lambda x_+} D^{-1/2} G^{2 - \kappa} D^{-1/2}$$
     (using $\Lambda \frac{1 + x_+}{x_+} = \frac{(1 + x_+)^{2\kappa}}{x_+^\kappa}$). Conjugating by $M^{\kappa - 1/2}$ and substituting $M^{\kappa - 1/2} D^{-1/2} G^{2 - \kappa} D^{-1/2} M^{\kappa - 1/2} = \Lambda U^* G U = \Lambda \widetilde{G}$ yields $\widetilde{G} \preceq \frac{x_+}{(1 + x_+)^2} M^2$. Taking $\theta = \frac{1}{2\kappa} \in (0, \frac{1}{2})$ identically yields $M^{2 - 2\kappa} \succeq \frac{1 + x_+}{\Lambda\sqrt{x_+}} D^{-1/2} G^{\frac{3}{2} - \kappa} D^{-1/2}$ and $\widetilde{Q} \preceq \frac{\sqrt{x_+}}{1 + x_+} M$, from which the uniform lower bounds $M^2 - (1 + x)\widetilde{G} \succeq \frac{1}{1 + x_+} M^2$ and $M - s\widetilde{Q} \succeq \frac{1}{1 + x_+} M$ follow immediately.
   - *Polar Identities (1.5)–(1.7):* Direct substitution gives $(D^{1/2} A)(D^{1/2} A)^* = D^{1/2 - \kappa} M^{2\kappa - 1} D^{1/2 - \kappa} = \Lambda Z$, and $(D^{-1/2} A) U^* = \Lambda^{1/2} D^{-\kappa} G^{(\kappa - 1)/2} \implies (D^{-1/2} A)\widetilde{G}(D^{-1/2} A)^* = \Lambda D^{-\kappa} G^\kappa D^{-\kappa}$, yielding the first equality in (1.6). For the second equality, using $M^{2\kappa} = M \cdot M^{2\kappa - 1} = (D + D^{-1/2} G D^{-1/2})(\Lambda D^{1/2} G^{\kappa - 1} D^{1/2})$ gives $A M A^* - B A^* - A B^* = \Lambda D^{-\kappa - 1/2}(G^\kappa - D G^{\kappa - 1} D) D^{1/2 - \kappa} = \Lambda D^{-1/2}\widehat{E} D^{1/2}$; because $[M, M^{2\kappa - 1}] = 0 \implies D^{1/2}[M, \Lambda D^{1/2} G^{\kappa - 1} D^{1/2}] D^{1/2} = \Lambda [E, D] = 0$, we have $[\widehat{E}, D] = 0$ and thus $D^{-1/2}\widehat{E} D^{1/2} = \widehat{E}$, proving (1.6). For (1.5), factoring $(D^{3/2} A)^{-1} = M^{1/2 - \kappa} D^{\kappa - 3/2}$ and its adjoint out of $(T_1 - \frac{1+x}{\Lambda} T_2)^{-1}$ gives $(M^{\kappa - 1/2} D^{3/2 - \kappa})(T_1 - \frac{1+x}{\Lambda} T_2)(D^{3/2 - \kappa} M^{\kappa - 1/2}) = M^2 - \frac{1+x}{\Lambda} M^{\kappa - 1/2} D^{-1/2} G^{2-\kappa} D^{-1/2} M^{\kappa - 1/2} = M^2 - (1 + x)\widetilde{G}$. Finally, for (1.7), the exact same factorization on the Dual kernel yields $\Lambda \widetilde{K}_{\mathrm{dual}, s}^{(p)} = \Lambda \sigma_+ I_n - s A \widetilde{Q} A^* + B(M - s\widetilde{Q})^{-1} B^*$; adding $\Lambda \widehat{E} = A M A^* - B A^* - A B^*$ gives $A(M - s\widetilde{Q}) A^* - B A^* - A B^* + B(M - s\widetilde{Q})^{-1} B^* = \bigl(A(M - s\widetilde{Q})^{1/2} - B(M - s\widetilde{Q})^{-1/2}\bigr)\bigl(A(M - s\widetilde{Q})^{1/2} - B(M - s\widetilde{Q})^{-1/2}\bigr)^* \succeq 0$. $\square$

### 1.1 Verbatim Suite 1 Certificates & 62–78 dps Audit (`0.79s`)

**Exact SymPy $\mathbb{Z}_{>0}[u]$ Shifted-Polynomial Certificates (`Suite 1A.2`, $w = z^P$, $z = 1 + u > 1$, $x_A^{1-\kappa} Q(t) = (z - 1)^2 \frac{P(z)}{Q(z)}$):**

| Rational Anchor | $\deg(P)$ | $\deg(Q)$ | $P(1 + u) \in \mathbb{Z}_{>0}[u]$ (`min`, `max`) | $Q(1 + u) \in \mathbb{Z}_{>0}[u]$ (`min`, `max`) |
|---|---:|---:|---|---|
| `p=5/3 (kap=5/4, beta=3/4, t=1/2)` | `9` | `10` | `min=1`, `max=230` | `min=1`, `max=314` |
| `p=7/5 (kap=7/4, beta=3/4, t=1/2)` | `19` | `18` | `min=1`, `max=317671` | `min=1`, `max=62292` |
| `p=7/4 (kap=7/6, beta=2/3, t=1/3)` | `20` | `21` | `min=1`, `max=395175` | `min=1`, `max=399543` |

- **Sharpness (`Suite 1A.3`):** `kap=1.05`, `Lambda=1.05*L0=1.28684 < 2^(2k-1)=2.14355`, `x_+=0.155732`, `Q(1/2) = -0.0075582 < 0`.

**62–78 dps Audit of Universal Polar Identities & Kubo–Ando Domain Gaps (`Suite 1B`, `r = 6`, `m = 2`):**

| Anchor $p$ | `\|U*U - I\|` | `\|E_pol\|` | `\|K_pol\|` | `\|Dual1Sq\|` | `min_eig(G~gap)` |
|---|---:|---:|---:|---:|---:|
| `6/5` | `3.6e-61` | `8.2e-61` | `6.5e-61` | `7.3e-61` | `0.000812` |
| `5/4` | `3.9e-60` | `1.5e-61` | `1.9e-60` | `1.0e-60` | `0.000266` |
| `7/5` | `6.3e-59` | `4.2e-59` | `1.3e-58` | `4.1e-59` | `2.64e-6` |
| `sqrt2` | `2.4e-59` | `6.7e-59` | `3.7e-59` | `6.0e-59` | `1.54e-6` |
| `5/3` | `7.3e-61` | `1.1e-59` | `5.6e-60` | `9.5e-60` | `4.83e-13` |
| `7/4` | `6.3e-67` | `1.0e-65` | `5.4e-66` | `3.9e-66` | `1.95e-17` |

---

## 2. Theorem 2 (Suite 2): Exact Non-Collapse Rational-$\kappa$ Polynomial Algebra, 5-Anchor Free-Algebra Commutators, & Closed-Form Lagrange Polynomial-Weight Parallel Sum

> **Theorem 2 (Exact Rational-$\kappa$ NC Algebra, 5-Anchor Free-Algebra Commutator Bridge, & Closed-Form Lagrange Parallel Sum — PROVED ANALYTICALLY + SYMPY EXACT, Suite 2).**
> 1. **(Square-Root-Free Integer-$\kappa = 3$ [$p = 6/5$] Operator Algebra):** On any Holden block $(D, H) \in \mathcal{H}_{6/5}(\Lambda)$ ($M = D + H$, $M^5 = \Lambda D H D H D$), every fractional power vanishes identically:
>    - *Degree-3 polynomial domain positivity:* $\Lambda D H D \succeq \frac{(1 + x_+)^2}{x_+} M^3$, giving $D H D - \gamma_x M^3 \succeq \frac{1}{1 + x_+} D H D \succ 0$ for all $x \in [0, x_+]$ ($\gamma_x := \frac{1 + x}{\Lambda}$).
>    - *Exact square-root-free polynomial Schur identities:*
>      $$D^{3/2} K_{\mathrm{op}, x}^{(6/5)} D^{3/2} \;=\; \sigma_+ D^3 - x H D H + \gamma_x M^3 + \gamma_x^2 M^3(D H D - \gamma_x M^3)^{-1} M^3, \tag{2.1}$$
>      $$D^{5/2} K_{\mathrm{op}, x}^{(6/5)} D^{5/2} \;=\; \sigma_+ D^5 - \frac{x}{\Lambda} M^5 + \gamma_x D M^3 D + \gamma_x^2 (D M^3)(D H D - \gamma_x M^3)^{-1}(M^3 D). \tag{2.2}$$
> 2. **(Universal 5-Anchor Free-Algebra Commutator Theorem $[E, D] = 0$ Over $\mathbb{Z}$):** In the free non-commutative rings over $\mathbb{Z}$ associated with the five pure-polynomial rational-$p$ RG formulations of Theorem 4:
>    - **$p = 6/5$ ($\kappa = 3$):** $[D + H,\; D H D H D] \equiv [H D H D H - D H D H D,\; D]$ in $\mathbb{Z}\langle D, H\rangle$;
>    - **$p = 5/4$ ($\kappa = 5/2$):** $[D + Q D Q,\; D Q D Q D Q D] \equiv [Q D Q D Q D Q D Q - D Q D Q D Q D,\; D]$ in $\mathbb{Z}\langle D, Q\rangle$;
>    - **$p = 5/3$ ($\kappa = 5/4$):** $(A^4 + C^4) C A^2 - A^2 C(A^4 + C^4) \equiv [C^5 - A^2 C A^2,\; A^2]$ in $\mathbb{Z}\langle A, C\rangle$;
>    - **$p = 7/5$ ($\kappa = 7/4$):** $(A^4 + C^4) C^3 A^2 - A^2 C^3(A^4 + C^4) \equiv [C^7 - A^2 C^3 A^2,\; A^2]$ in $\mathbb{Z}\langle A, C\rangle$;
>    - **$p = 7/4$ ($\kappa = 7/6$):** $(A^{12} + C^6) C A^6 - A^6 C(A^{12} + C^6) \equiv [C^7 - A^6 C A^6,\; A^6]$ in $\mathbb{Z}\langle A, C\rangle$.
>    Consequently, for **every** positive-definite real symmetric root of the pure-polynomial Krawczyk system in Theorem 4 with pairwise distinct $d_0 > d_1 > \dots > d_{r-1} > 0$, the charge-defect matrix $E = G^\kappa - D G^{\kappa - 1} D$ is **automatically strictly diagonal** ($E_{ij} = 0$ for all $i \neq j$).
> 3. **(Closed-Form Lagrange Polynomial-Weight Parallel Sum Identity):** Let $(D_r, H_r)$ be any rank-$r$ block ($r \ge 2$) for which the real symmetric operator $O \in \{X_r, Q_r\}$ has distinct eigenvalues $\lambda_0, \dots, \lambda_{r-1}$ and orthonormal eigenvectors $u_0, \dots, u_{r-1}$ with $u_{j, 0} := \langle e_0, u_j\rangle > 0$ ($w_j := u_{j, 0}^2 > 0$), and let $K_{\lambda_0}, \dots, K_{\lambda_{r-1}} \succ 0$ be real symmetric positive definite operators obeying the $e_0$-balance identity $\sum_{k=0}^{r-1} w_k K_{\lambda_k}^{-1} e_0 = c_{\mathrm{RG}}^{-1} e_0$. Define the unique degree-$\le (r - 1)$ Lagrange interpolating polynomials $f_k(O) := \sum_{j=0}^{r-1} c_{kj}\, u_j u_j^T \in \mathbb{R}[O]$ via the closed-form spectral coefficients
>    $$c_{kj} \;:=\; \frac{w_k c_{\mathrm{RG}}\, \langle u_j,\, K_{\lambda_k}^{-1} e_0\rangle}{\sqrt{w_j}}, \qquad Y_k := f_k(O). \tag{2.3}$$
>    Then unconditionally: (i) $\sum_{k=0}^{r-1} Y_k \equiv I_r$ identically; (ii) $Y_k e_0 = w_k c_{\mathrm{RG}} K_{\lambda_k}^{-1} e_0$ for every $k$; and (iii) the Anderson–Trapp parallel-sum upper-bound operator $S_{\mathrm{poly}} := \sum_{k=0}^{r-1} w_k^{-1} Y_k^T K_{\lambda_k} Y_k$ satisfies $S_{\mathrm{poly}} e_0 \equiv c_{\mathrm{RG}} e_0$ identically!

**Proof.**
1. At $\kappa = 3$, $3 - 2\kappa = -3$ and $2 - \kappa = -1$, so Theorem 1(2)'s Kubo–Ando bound $M^{3 - 2\kappa} \succeq \frac{(1 + x_+)^2}{\Lambda x_+} D^{-1/2} G^{2 - \kappa} D^{-1/2}$ reads $M^{-3} \succeq \frac{(1 + x_+)^2}{\Lambda x_+} (D H D)^{-1}$. Taking inverses (operator monotonicity of $-t^{-1}$) gives $\Lambda D H D \succeq \frac{(1 + x_+)^2}{x_+} M^3$. Likewise $D^{3/2} Z D^{3/2} = D^{-1/2} G^2 D^{-1/2} = H D H$, $D^{5/2} Z D^{5/2} = D H D H D = \Lambda^{-1} M^5$, and $D^{3/2}(T_1 - \gamma_x T_2)^{-1} D^{3/2} = (M^{-3} - \gamma_x (D H D)^{-1})^{-1} = M^3 + \gamma_x M^3(D H D - \gamma_x M^3)^{-1} M^3$ by the exact free-algebra NC Woodbury identity $(R - g P)(1 + g W P) = R$ under $R W = 1 + g P W$ (`Suite 2A`: SymPy exact `0` remainder with $P = M^3, R = D H D, W = (R - g P)^{-1}$), establishing (2.1)–(2.2).
2. All five non-commutative ring identities reduce identically to `0` in `Suite 2A` via exact free-algebra expansion in SymPy. On any positive-definite root of the polynomial system: for $6/5$, $[M, M^5] = 0 \implies [D + H, D H D H D] = 0 \implies [D^{-1/2} E D^{-1/2}, D] = 0 \implies [E, D] = 0$; for $5/4$, $[M, M^4] = 0 \implies [D + Q D Q, D Q D Q D Q D] = 0 \implies [E, D] = 0$; for $5/3$, $0 = c_+ A[B^2, B^3] A = s_+^3 A(B^2 A C A - A C A B^2) A = s_+^3\bigl((A^4 + C^4) C A^2 - A^2 C(A^4 + C^4)\bigr) = s_+^3[C^5 - A^2 C A^2, A^2] = s_+^3[E, D]$ (and identically via $A[B^2, B^5] A = 0$ for $7/5$ and $A^3[B^3, B^4] A^3 = 0$ for $7/4$). Since $D = \operatorname{diag}(1, d_1, \dots, d_{r-1})$ has pairwise distinct diagonal entries, $[E, D] = 0$ forces $E_{ij}(d_j - d_i) = 0 \implies E_{ij} = 0$ for all $i \neq j$.
3. Summing (2.3) over $k$ gives $\sum_{k=0}^{r-1} c_{kj} = \frac{c_{\mathrm{RG}}}{\sqrt{w_j}}\langle u_j, (\sum_k w_k K_{\lambda_k}^{-1}) e_0\rangle = \frac{\langle u_j, e_0\rangle}{\sqrt{w_j}} = 1$ for every $j$, hence $\sum_k Y_k = \sum_j u_j u_j^T = I_r$. Since $e_0 = \sum_j \sqrt{w_j} u_j$, we obtain $Y_k e_0 = \sum_j c_{kj}\sqrt{w_j} u_j = w_k c_{\mathrm{RG}}\sum_j \langle u_j, K_{\lambda_k}^{-1} e_0\rangle u_j = w_k c_{\mathrm{RG}} K_{\lambda_k}^{-1} e_0$. Therefore $S_{\mathrm{poly}} e_0 = \sum_k w_k^{-1} Y_k^T K_{\lambda_k} (w_k c_{\mathrm{RG}} K_{\lambda_k}^{-1} e_0) = c_{\mathrm{RG}}(\sum_k Y_k^T) e_0 = c_{\mathrm{RG}} e_0$. $\square$

### 2.1 Verbatim Suite 2A & 2B Certificates & Parallel-Sum Audit (`0.19s`)

- **Suite 2A (`p = 6/5`, `r = 6`, `54 dps`):** SymPy free-algebra NC Woodbury `== 0`, all 5 rational-$\kappa$ Commutators `[E, D] == 0`; `K32 err = 4.1e-56`, `K52 err = 4.1e-56`, `min_eig(Lam*DHD - ((1+x+)^2/x+)*M^3) = 0.0004327 > 0`.
- **Suite 2B (`32 dps`, `m = 2`, `r = 2, 3, 4`):** Exact Primal/Dual complementarity across all three regimes — Primal $f_k(X)$ achieves **exact zero excess** with strict positive `perp_gap` and automatic all-$\delta$ (`DelOp < 2`) in **Regime III** (`6/5, 5/4`) and **Regime I** (`5/3`), flips sign on $e_0^\perp$ in **Regime II** (`7/5`), where **Dual** $g_k(Q)$ restores exact zero excess (`-1.926e-32` at `r = 4`) with strict positive `perp_gap >= 0.07094` and `DelOp <= 1.0421` (`< 2`)!

| Anchor $p$ | Mode | $r$ | `\|sumY - I\|` | `\|S*e0 - c*e0\|` | `excess = lmax(S)/c - 1` | `perp_gap` | `max_eig(DelOp)` | Status |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `6/5` | `Primal` | `2` | `3.1e-33` | `3.6e-34` | `0.0` | `0.114` | `1.0211` | `EXACT-ZERO-EXCESS` |
| `6/5` | `Primal` | `3` | `1.0e-32` | `2.3e-33` | `-1.079e-32` | `0.1105` | `1.0841` | `EXACT-ZERO-EXCESS` |
| `6/5` | `Primal` | `4` | `1.8e-32` | `2.7e-33` | `-1.387e-32` | `0.1091` | `1.176` | `EXACT-ZERO-EXCESS` |
| `5/4` | `Primal` | `2` | `2.3e-33` | `1.6e-34` | `0.0` | `0.05077` | `1.0165` | `EXACT-ZERO-EXCESS` |
| `5/4` | `Primal` | `3` | `8.5e-33` | `2.1e-33` | `6.163e-33` | `0.04903` | `1.0652` | `EXACT-ZERO-EXCESS` |
| `5/4` | `Primal` | `4` | `9.3e-33` | `1.2e-33` | `4.622e-33` | `0.04836` | `1.1345` | `EXACT-ZERO-EXCESS` |
| `7/5` | `Primal` | `2` | `3.1e-33` | `1.5e-33` | `0.01049` | `-0.01049` | `1.0068` | `REGIME-II-SIGN-FLIP` |
| `7/5` | `Dual` | `2` | `1.5e-33` | `7.7e-34` | `-2.311e-33` | `0.07324` | `1.0052` | `EXACT-ZERO-EXCESS` |
| `7/5` | `Primal` | `3` | `2.2e-33` | `1.3e-33` | `0.01255` | `-0.01255` | `1.0263` | `REGIME-II-SIGN-FLIP` |
| `7/5` | `Dual` | `3` | `4.6e-33` | `1.6e-33` | `-3.081e-33` | `0.0715` | `1.0208` | `EXACT-ZERO-EXCESS` |
| `7/5` | `Primal` | `4` | `1.3e-32` | `1.8e-33` | `0.01388` | `-0.01388` | `1.0527` | `REGIME-II-SIGN-FLIP` |
| `7/5` | `Dual` | `4` | `6.6e-32` | `8.0e-33` | `-1.926e-32` | `0.07094` | `1.0421` | `EXACT-ZERO-EXCESS` |
| `5/3` | `Primal` | `2` | `1.5e-33` | `9.8e-35` | `0.0` | `0.043` | `1.0005` | `EXACT-ZERO-EXCESS` |
| `5/3` | `Primal` | `3` | `6.2e-33` | `1.6e-33` | `3.081e-33` | `0.04251` | `1.0016` | `EXACT-ZERO-EXCESS` |
| `5/3` | `Primal` | `4` | `1.3e-31` | `3.5e-33` | `3.081e-33` | `0.04246` | `1.003` | `EXACT-ZERO-EXCESS` |

---

## 3. Theorem 3 (Suite 3): Universal All-$p$ Zero-Float `mpmath.iv` `ONE-BLOCK-TAU` Infinite-Tree Lower Bounds Across All 18 `(p, m)` Pairs

> **Theorem 3 (Universal All-$1 < p < 2$ `ONE-BLOCK-TAU` Infinite-Tree Certified Lower Bound Without Interval Eigendecomposition — PROVED ANALYTICALLY + CERTIFIED ZERO-FLOAT `mpmath.iv`, Suite 3).**
> Let $p \in (1, 2)$ ($\kappa = \frac{p}{2p - 2}$, $s = \frac{\kappa}{\kappa - 1} = \frac{p}{2 - p}$), $m \ge 2$, $r \ge 2$, $x_+ > 1$ ($\sigma_+ = x_+^\kappa - x_+^{\kappa - 1}$), $D = \operatorname{diag}(1, d_1, \dots, d_{r-1}) \succ 0$ ($1 > d_1 > \dots > d_{r-1} > 0$), $Q, V \in O(r)$, positive diagonals $\lambda_i > 0, \widetilde{\mu}_i > 0$, $S := Q \operatorname{diag}(\lambda_i) Q^T$, $B := V \operatorname{diag}(\widetilde{\mu}_i) V^T$, and $\tau \ge 0$ satisfy:
> 1. $\rho := (m - 1)\sum_{k=1}^{r-1} d_k^{2\kappa} < 1$;
> 2. $B - D^{1/2} S D^{1/2} \succ 0$;
> 3. $R_\tau := (1 + \tau)^2 D S D + \sigma_+ \operatorname{diag}\!\bigl(-\frac{1}{m - 1}, d_1^{2\kappa}, \dots, d_{r-1}^{2\kappa}\bigr) - S^s \succ 0$.
>
> Then unconditionally (dimension-free over all finite real or complex matrices, and valid for both rational and irrational $p \in (1, 2)$):
> $$C_p^{\mathbb{R}}(m) \;=\; C_p^{\mathbb{C}}(m) \;\ge\; (1 + \tau)^{-1}\left(\frac{x_+^\kappa + \frac{m - 1}{1 - \rho}\sum_{i=0}^{r-1} \lambda_i^s}{x_+^{p(\kappa - 1)} + \frac{m - 1}{1 - \rho}\sum_{i=0}^{r-1} \widetilde{\mu}_i^p}\right)^{1/p}. \tag{3.1}$$

**Proof.**
- *Exact Orthogonal Enclosure & Zero Interval Eigendecomposition:* Inside `iv_cert_all_p_one_block_tau`, modified Gram–Schmidt `_iv_gs_orthonorm` applied to point string matrices $\widehat{U}_S, \widehat{V}_A$ with strictly positive certified squared-norm lower bounds proves $\widehat{U}_S, \widehat{V}_A \in GL_r(\mathbb{R})$ and encloses their exact real Gram–Schmidt orthogonalizations $Q, V \in O(r)$ entrywise. Hence $S^s = Q \operatorname{diag}(\lambda_i^s) Q^T$ and $\operatorname{Tr}(S^s) = \sum_i \lambda_i^s$ hold **exact** without any interval eigendecomposition. Certifying $B - D^{1/2} S D^{1/2} \succ 0$ via pure interval Cholesky `_iv_chol_pd` implies $\lambda_i(D^{1/2} S D^{1/2}) < \widetilde{\mu}_i$ for all $i$ by Weyl's monotonicity theorem, hence $\operatorname{Tr}\bigl((D^{1/2} S D^{1/2})^p\bigr) < \sum_i \widetilde{\mu}_i^p$.
- *Infinite $m$-ary Tree & Vigier SOT Limit:* On the infinite $m$-colored rooted block-cut tree $V_\infty$ (root $v_0$ carrying scalar $x_+^{\kappa - 1}$ in color $1$ and scale $s_{v_0} = 1$; each vertex $v$ of scale $s_v$ spawning $m - 1$ child blocks $s_v^{2(\kappa - 1)} S$ in the complementary colors with child vertex scales $s_v d_k$), define $D_{\mathrm{tree}} := \operatorname{diag}(s_v)_{v \in V_\infty}$ and block-diagonal $S_1, \dots, S_m \in \mathbb{B}(\ell^2(V_\infty))_+$. Since $(s_v^{2(\kappa - 1)} S)^s = s_v^{2\kappa} S^s$, $(s_v D)(s_v^{2(\kappa - 1)} S)(s_v D) = s_v^{2\kappa} D S D$, and $(s_v^{2\kappa - 1} D^{1/2} S D^{1/2})^p = s_v^{2\kappa}(D^{1/2} S D^{1/2})^p$ (using $(2\kappa - 1) p = 2\kappa$), hypothesis (1) ($\rho < 1$) implies $S_j \in \mathcal{S}_s(\ell^2(V_\infty))$ with $\sum_{j=1}^m \operatorname{Tr}(S_j^s) = x_+^\kappa + \frac{m - 1}{1 - \rho}\sum_i \lambda_i^s < \infty$. At the root, $(x_+^{\kappa - 1})^s - (1 + \tau)^2 x_+^{\kappa - 1} \le x_+^\kappa - x_+^{\kappa - 1} = \sigma_+$ cancels $(m - 1)(-\frac{\sigma_+}{m - 1})$; at every internal vertex, hypothesis (3) ($R_\tau \succ 0$) cancels $+\sigma_+ s_v^{2\kappa}$ against $(m - 1)(-\frac{\sigma_+}{m - 1} s_v^{2\kappa})$, giving
  $$M := \frac{1}{m}\sum_{j=1}^m S_j^s \;\preceq\; (1 + \tau)^2 D_{\mathrm{tree}} N_{\mathrm{sum}} D_{\mathrm{tree}}, \qquad N_{\mathrm{sum}} := \frac{1}{m}\sum_{j=1}^m S_j.$$
  For $\varepsilon > 0$, $N_\varepsilon := N_{\mathrm{sum}} + \varepsilon I$ obeys $K_\varepsilon := M \# N_\varepsilon^{-1} = N_\varepsilon^{-1/2}(N_\varepsilon^{1/2} M N_\varepsilon^{1/2})^{1/2} N_\varepsilon^{-1/2} \preceq (1 + \tau) D_{\mathrm{tree}}$ by Löwner–Heinz $t^{1/2}$; by Vigier's monotone convergence theorem, $K := \operatorname{SOT-}\lim_{\varepsilon \downarrow 0} K_\varepsilon \in \mathbb{B}(\ell^2)_+$ obeys $0 \preceq K \preceq (1 + \tau) D_{\mathrm{tree}}$ and $K N_{\mathrm{sum}} K = M$.
- *Schatten-$p$ Ratio & Realification:* On $\mathcal{H} := \mathbb{C}^m \otimes \ell^2(V_\infty)$, set $T := \operatorname{diag}(S_1, \dots, S_m)$, $P_k := (f_k f_k^*) \otimes I$ (unitary $m\times m$ DFT projections), and $A_k := T^{s/2} P_k T^{1/2} \in \mathcal{S}_p(\mathcal{H})$. Using $\frac{s + 1}{2} p = \frac{1}{2 - p} p = s$, we get $\sum_k A_k = T^{(s+1)/2} \implies \|\sum_k A_k\|_p^p = \operatorname{Tr}(T^s) = x_+^\kappa + \frac{m - 1}{1 - \rho}\sum_i \lambda_i^s$. Moreover, $A_k^* A_k = T^{1/2} P_k(I_m \otimes M) P_k T^{1/2} = |T^{1/2} P_k(I_m \otimes K) P_k T^{1/2}|^2 \implies |A_k| = T^{1/2} P_k(I_m \otimes K) P_k T^{1/2}$, so $\sum_k |A_k| = \operatorname{diag}(S_j^{1/2} K S_j^{1/2}) \preceq (1 + \tau)\operatorname{diag}(S_j^{1/2} D_{\mathrm{tree}} S_j^{1/2})$. Since $S_j^{1/2} D_{\mathrm{tree}} S_j^{1/2}$ is isospectral to $D_{\mathrm{tree}}^{1/2} S_j D_{\mathrm{tree}}^{1/2}$ on nonzero eigenvalues, Weyl monotonicity and hypothesis (2) yield $\|\sum_k |A_k|\|_p^p \le (1 + \tau)^p\bigl(x_+^{p(\kappa - 1)} + \frac{m - 1}{1 - \rho}\sum_i \widetilde{\mu}_i^p\bigr)$. Approximating $A_k \in \mathcal{S}_p(\mathcal{H})$ in $\mathcal{S}_p$-norm by finite-rank compressions $Q_N A_k Q_N$ gives the lower bound for $C_p^{\mathbb{C}}(m)$, and the 3-line Realification embedding $\iota(X + i Y) = \begin{pmatrix} X & -Y \\ Y & X \end{pmatrix}$ ($\iota(A) \sim_{\mathbb{C}} A \oplus \bar{A}$, $\|\iota(B)\|_p^p = 2\|B\|_p^p$) yields $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m)$, completing (3.1). $\square$

### 3.1 Verbatim Pure Zero-Float `mpmath.iv` Certified Lower Bounds — All 18 `(p, m)` Pairs (`Suite 3`, `0.40s`)

Phase A solved all 18 `(p, m)` pairs ab initio in `62.20s` (`6/5: 10.70s`, `5/4: 8.48s`, `7/5: 7.85s`, `sqrt2: 9.71s`, `5/3: 12.39s`, `7/4: 13.08s`; `max_res_r6 = 1.4e-59`, `2.6e-59`, `3.6e-57`, `1.8e-57`, `1.3e-58`, `1.2e-66`). Every entry below is an outward-rounded certified lower bound (`C_iv.a`) strictly from `iv_cert_all_p_one_block_tau`:

| Anchor $p$ | $m$ | Certified Lower Bound on $C_p^{\mathbb{R}}(m) = C_p^{\mathbb{C}}(m)$ (`r = 6`, `iv.a`) | `rho <=` | `res6` | `weyl_piv >=` | `rtau_piv >=` |
|---|---:|---|---:|---:|---:|---:|
| `6/5` | `2` | `1.00739767323415170709280730191674837085249` | `0.00746668` | `3.5e-60` | `3.4e-51` | `4.3e-50` |
| `6/5` | `3` | `1.01283015543111198958376244367202044975753` | `0.0102634` | `4.1e-60` | `1.4e-51` | `1.4e-50` |
| `6/5` | `4` | `1.01723717251100268935462610654397881193994` | `0.0116916` | `1.4e-59` | `7.0e-52` | `6.4e-51` |
| `5/4` | `2` | `1.01106598211045625409800338745811724794747` | `0.00527351` | `2.6e-59` | `2.7e-51` | `1.6e-50` |
| `5/4` | `3` | `1.01919327196281159568732418786916984440965` | `0.00704205` | `2.2e-59` | `1.0e-51` | `4.8e-51` |
| `5/4` | `4` | `1.02578775538235586090341100251315420359057` | `0.00784805` | `2.4e-59` | `5.1e-52` | `2.0e-51` |
| `7/5` | `2` | `1.02512040350848587556408801554809388415794` | `0.00144106` | `1.9e-58` | `8.8e-52` | `3.6e-52` |
| `7/5` | `3` | `1.04355804515740735943505591896914485958432` | `0.0017032` | `4.5e-58` | `2.7e-52` | `6.9e-53` |
| `7/5` | `4` | `1.05851447374884071992711804401886155012011` | `0.00172923` | `3.6e-57` | `1.1e-52` | `2.0e-53` |
| `sqrt2` | `2` | `1.02664881491989107411461966970850343302794` | `0.0012399` | `6.9e-59` | `7.6e-52` | `2.3e-52` |
| `sqrt2` | `3` | `1.04620389214809999021367028218855612316869` | `0.00144299` | `1.8e-57` | `2.3e-52` | `4.2e-53` |
| `sqrt2` | `4` | `1.06206443090486079455118118561988377359496` | `0.00144779` | `3.8e-58` | `9.2e-53` | `1.2e-53` |
| `5/3` | `2` | `1.05734891386031126080436701258841829654892` | `1.36504e-5` | `1.2e-60` | `3.3e-54` | `4.2e-58` |
| `5/3` | `3` | `1.09893562374699909739066476823121021028344` | `9.16991e-6` | `1.3e-58` | `4.1e-55` | `1.3e-59` |
| `5/3` | `4` | `1.13242193079795097437488276093469223803741` | `6.02098e-6` | `1.2e-58` | `8.3e-56` | `9.4e-61` |
| `7/4` | `2` | `1.06813490389126575628494446596005634211715` | `4.58058e-7` | `1.2e-66` | `4.1e-54` | `3.2e-60` |
| `7/4` | `3` | `1.11721384695921459503038843366433674561474` | `1.91166e-7` | `1.3e-68` | `2.6e-55` | `2.5e-62` |
| `7/4` | `4` | `1.15660290486667807337598004635129514971378` | `8.70721e-8` | `1.1e-67` | `3.0e-56` | `5.9e-64` |

### 3.2 Verbatim Strict Monotone Rank-Ladder Showcase `r = 2..6` (`m = 2`, Pure Zero-Float `mpmath.iv`)

| Anchor $p$ | $r$ | Certified `C_LB` (`iv.a`) | `dLB = C_LB(r) - C_LB(r-1)` | `rho <=` | `res` | `weyl >=` | `rtau >=` |
|---|---:|---|---:|---:|---:|---:|---:|
| `6/5` | `2` | `1.0073960910718443368128788205451556757515` | `baseline` | `0.00692627` | `3.1e-61` | `4.2e-47` | `3.7e-45` |
| `6/5` | `3` | `1.00739760838976932897080725417077300020371` | `1.517e-6` | `0.00739857` | `3.3e-61` | `2.5e-48` | `1.2e-46` |
| `6/5` | `4` | `1.00739766932515918637670934877676315253569` | `6.094e-8` | `0.00745611` | `1.9e-60` | `2.2e-49` | `6.4e-48` |
| `6/5` | `5` | `1.00739767295016143938191136736725023222714` | `3.625e-9` | `0.00746504` | `3.0e-60` | `2.5e-50` | `4.7e-49` |
| `6/5` | `6` | `1.00739767323415170709280730191674837085249` | `2.84e-10` | `0.00746668` | `3.5e-60` | `3.4e-51` | `4.3e-50` |
| `5/3` | `2` | `1.05734891345304697143461469951042228823782` | `baseline` | `1.3629e-5` | `8.1e-68` | `5.5e-48` | `1.2e-47` |
| `5/3` | `3` | `1.05734891385970075316538578213104751848917` | `4.067e-10` | `1.36503e-5` | `5.3e-64` | `5.9e-50` | `5.9e-51` |
| `5/3` | `4` | `1.0573489138603090738539547544481386866428` | `6.083e-13` | `1.36504e-5` | `4.5e-62` | `1.5e-51` | `1.2e-53` |
| `5/3` | `5` | `1.05734891386031124676686873188628712488357` | `2.173e-15` | `1.36504e-5` | `8.8e-62` | `5.9e-53` | `5.3e-56` |
| `5/3` | `6` | `1.05734891386031126080436701258841829654892` | `1.404e-17` | `1.36504e-5` | `1.2e-60` | `3.3e-54` | `4.2e-58` |

---

## 4. Theorem 4 (Suite 4): Pure-Polynomial Rational-$\kappa$ & Exact $2\times 2$ Spectral Interval-Krawczyk Certificates + Strict Separation Across All 18 `(p, m)` Pairs

Every rational-$p$ non-collapse anchor admits a **100% pure multivariate polynomial RG system over $\mathbb{Z}$** (evaluated in Section B using **only** ring operations `+`, `-`, `*` on pure `mpmath.iv` dual numbers `_IvDual` — zero divisions, zero square roots, zero fractional powers!):

| Anchor $p$ ($\kappa$) | Variables $z$ ($n_{\mathrm{var}}$) | Pure Polynomial Equations Over $\mathbb{Z}$ | Certified Positivity & Irreducibility |
|---|---|---|---|
| `6/5` ($\kappa = 3$) | $(x_+, d_1\dots d_{r-1}, H_{\mathrm{triu}})$ ($r + \binom{r+1}{2}$) | $x_+^2 (D + H)^5 - (1+x_+)^5 D H D H D = 0$; $(H D H D H - D H D H D)_{kk}$ charge | $x_+ > 1$, $1 > d_1 > \dots > d_{r-1} > 0$, $H \succ 0$, $x_+ D - H \succ 0$, connected off-diag support of $H$ |
| `5/4` ($\kappa = 5/2$) | $(a_+, d_1\dots d_{r-1}, Q_{\mathrm{triu}})$ ($r + \binom{r+1}{2}$) | $a_+^3 (D + Q D Q)^4 - (1+a_+^2)^4 D Q D Q D Q D = 0$; $(Q D Q D Q D Q D Q - D Q D Q D Q D)_{kk}$ charge | $a_+ > 1$, $1 > d_1 > \dots > d_{r-1} > 0$, $Q \succ 0$, $a_+^2 D - Q D Q \succ 0$, connected support of $Q$ |
| `7/5` ($\kappa = 7/4$) | $(c_+, s_+, a_1\dots a_{r-1}, B_{\mathrm{triu}}, C_{\mathrm{triu}})$ ($r + 1 + r(r+1)$) | $s_+^2 - c_+^4 - 1 = 0$; $c_+^3 B^5 - s_+^5 A C^3 A = 0$; $A B^2 A - A^4 - C^4 = 0$; $(C^7 - A^2 C^3 A^2)_{kk}$ charge | $c_+, s_+ > 1$, $1 > a_1 > \dots > a_{r-1} > 0$, $B \succ 0$, $C \succ 0$, $c_+^4 A^4 - C^4 \succ 0$, connected support of $C$ |
| `5/3` ($\kappa = 5/4$) | $(c_+, s_+, a_1\dots a_{r-1}, B_{\mathrm{triu}}, C_{\mathrm{triu}})$ ($r + 1 + r(r+1)$) | $s_+^2 - c_+^4 - 1 = 0$; $c_+ B^3 - s_+^3 A C A = 0$; $A B^2 A - A^4 - C^4 = 0$; $(C^5 - A^2 C A^2)_{kk}$ charge | $c_+, s_+ > 1$, $1 > a_1 > \dots > a_{r-1} > 0$, $B \succ 0$, $C \succ 0$, $c_+^4 A^4 - C^4 \succ 0$, connected support of $C$ |
| `7/4` ($\kappa = 7/6$) | $(c_+, s_+, a_1\dots a_{r-1}, B_{\mathrm{triu}}, C_{\mathrm{triu}})$ ($r + 1 + r(r+1)$) | $s_+^3 - c_+^6 - 1 = 0$; $c_+ B^4 - s_+^4 A^3 C A^3 = 0$; $A^3 B^3 A^3 - A^{12} - C^6 = 0$; $(C^7 - A^6 C A^6)_{kk}$ charge | $c_+, s_+ > 1$, $1 > a_1 > \dots > a_{r-1} > 0$, $B \succ 0$, $C \succ 0$, $c_+^6 A^{12} - C^6 \succ 0$, connected support of $C$ |
| `sqrt2` (irrational, $r = 2$) | $(x_+, d_1, X_{00}, X_{01}, X_{11})$ (`5`) | Exact closed-form $2\times 2$ spectral power $A^p = \frac{\lambda_1^p - \lambda_2^p}{\Delta} A + \frac{\lambda_1\lambda_2^p - \lambda_2\lambda_1^p}{\Delta} I$ ($\Delta = \sqrt{(a-c)^2 + 4 b^2} > 0$) | $x_+ > 1$, $0 < d_1 < 1$, $X \succ 0$, $x_+ I - X \succ 0$, $|X_{01}| > 0$, simple eigenvalues of $M, G$ |

> **Theorem 4 (Certified Krawczyk Existence, Uniqueness, Irreducibility, & Strict Separation Across All 18 `(p, m)` Pairs — CERTIFIED ZERO-FLOAT `mpmath.iv`, Suite 4).**
> 1. For every $(p, m) \in \{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\} \times \{2, 3, 4\}$ (at $r = 2$) and every $p \in \{6/5, 5/4, 7/5, 5/3\}$ (at $r = 3, m = 2$), the pure zero-float `mpmath.iv` Krawczyk operator $K(B) := x_0 - Y F(x_0) + (I - Y J(B))(B - x_0)$ (with hardened `dx_box = [box[i] - x0[i]]` and `rad = 1e-35`) satisfies $K(B) \subset \operatorname{int}(B)$ and $\|I - Y J(B)\|_\infty \le 3.01\times 10^{-30} < 1$, proving the existence of a **unique** exact root $z^* \in B$.
> 2. By interval Cholesky certification on the entire box $B$, uniqueness of positive matrix roots, connected off-diagonal support (`_iv_check_connected_support`), and $[E, D] = 0$ with $1 > d_1 > \dots > d_{r-1} > 0 \implies E_{ij} = 0$ for $i \neq j$ (from Theorem 2(2)'s Free-Algebra Commutator Theorem for the five rational polynomial anchors $\{6/5, 5/4, 7/5, 5/3, 7/4\}$ and from Theorem 1(2)'s universal Holden commutator $[E, D] = 0$ for irrational `sqrt2`), $z^*$ defines a **unique exact irreducible positive-definite rank-$r$ RG fixed point** with $0 \prec G \prec x_+ D^2$ and exact $C_{\mathrm{RG}, r}^{(p)}(m)$ enclosure of width $\le 5.5\times 10^{-35}$.
> 3. Comparing Theorem 3's certified lower bound `C_LB(r=6).a` strictly inside `iv_cert_strict_separation` against Theorem 4's Krawczyk enclosure `C_RG2_iv` and pure zero-float Bolzano enclosure `C_1x1_iv` (`iv_cert_1x1_bracket`) proves **unconditionally** for all 18 `(p, m)` pairs:
>    $$C_p^{\mathbb{R}}(m) \;=\; C_p^{\mathbb{C}}(m) \;\ge\; C_{\mathrm{LB}}(r = 6) \;>\; C_{\mathrm{RG}, 2}^{(p)}(m) \;>\; C_{1\times 1}^{(p)}(m), \tag{4.1}$$
>    and for $p \in \{6/5, 5/4, 7/5, 5/3\}$ at $m = 2$, the strict 4-level separation $C_p^{\mathbb{R}}(2) = C_p^{\mathbb{C}}(2) \ge C_{\mathrm{LB}}(r = 6) > C_{\mathrm{RG}, 3}^{(p)}(2) > C_{\mathrm{RG}, 2}^{(p)}(2) > C_{1\times 1}^{(p)}(2)$.

### 4.1 Verbatim Pure Zero-Float `mpmath.iv` Krawczyk & Strict Separation Table (`Suite 4`, `0.56s`)

**All 18 `(p, m)` Pairs at `r = 2` (`rad = 1e-35`, `15` `POLY-Z` + `3` `SPEC2x2`):**

| Anchor $p$ | $m$ | System ($n_{\mathrm{var}}$) | Certified $C_{\mathrm{RG}, 2}^{(p)}(m)$ (`iv.a`, 32 digits) | `w <=` | `\|\|I-YJ\|\| <=` | `C6 - C2 >=` | `C2 - C1 >=` |
|---|---:|---|---|---:|---:|---:|---:|
| `6/5` | `2` | `POLY-Z` (`n=5`) | `1.0073960910718443368128788205452` | `1.4e-35` | `1.36e-32` | `1.582e-6` | `7.113e-5` |
| `6/5` | `3` | `POLY-Z` (`n=5`) | `1.0128281312217647507858497574407` | `1.4e-35` | `1.24e-32` | `2.024e-6` | `0.0001172` |
| `6/5` | `4` | `POLY-Z` (`n=5`) | `1.0172350117701292713271040426437` | `1.3e-35` | `1.17e-32` | `2.161e-6` | `0.0001507` |
| `5/4` | `2` | `POLY-Z` (`n=5`) | `1.0110646360802972396495389350237` | `2.8e-35` | `2.2e-32` | `1.346e-6` | `7.71e-5` |
| `5/4` | `3` | `POLY-Z` (`n=5`) | `1.0191916353599430419363665695413` | `2.8e-35` | `2.25e-32` | `1.637e-6` | `0.0001234` |
| `5/4` | `4` | `POLY-Z` (`n=5`) | `1.0257860747200269622829294501757` | `2.7e-35` | `2.32e-32` | `1.681e-6` | `0.0001553` |
| `7/5` | `2` | `POLY-Z` (`n=9`) | `1.0251200387765139524837040107847` | `4.7e-35` | `1.65e-32` | `3.647e-7` | `5.097e-5` |
| `7/5` | `3` | `POLY-Z` (`n=9`) | `1.0435576866995460076415144840725` | `4.8e-35` | `1.51e-32` | `3.585e-7` | `7.211e-5` |
| `7/5` | `4` | `POLY-Z` (`n=9`) | `1.0585141610388226178828831883593` | `4.9e-35` | `1.43e-32` | `3.127e-7` | `8.258e-5` |
| `sqrt2` | `2` | `SPEC2x2` (`n=5`) | `1.0266485127506786469563335807842` | `1.0e-35` | `4.18e-31` | `3.022e-7` | `4.676e-5` |
| `sqrt2` | `3` | `SPEC2x2` (`n=5`) | `1.0462036030085600031633383303547` | `9.7e-36` | `5.04e-31` | `2.891e-7` | `6.512e-5` |
| `sqrt2` | `4` | `SPEC2x2` (`n=5`) | `1.0620641838060351992346502568658` | `9.4e-36` | `5.93e-31` | `2.471e-7` | `7.368e-5` |
| `5/3` | `2` | `POLY-Z` (`n=9`) | `1.0573489134530469714346146995104` | `3.5e-35` | `1.92e-32` | `4.073e-10` | `1.178e-6` |
| `5/3` | `3` | `POLY-Z` (`n=9`) | `1.0989356235935358799007051784555` | `3.7e-35` | `2.24e-32` | `1.535e-10` | `9.347e-7` |
| `5/3` | `4` | `POLY-Z` (`n=9`) | `1.1324219307343330498167257931406` | `3.8e-35` | `2.58e-32` | `6.362e-11` | `6.863e-7` |
| `7/4` | `2` | `POLY-Z` (`n=9`) | `1.0681349038892415198577902840833` | `4.9e-35` | `5.51e-32` | `2.024e-12` | `4.716e-8` |
| `7/4` | `3` | `POLY-Z` (`n=9`) | `1.1172138469588703677179581645646` | `5.2e-35` | `7.57e-32` | `3.442e-13` | `2.311e-8` |
| `7/4` | `4` | `POLY-Z` (`n=9`) | `1.1566029048666012136318937964914` | `5.5e-35` | `9.98e-32` | `7.686e-14` | `1.173e-8` |

**`r = 3` Pure-Polynomial Interval-Krawczyk Showcase (`m = 2`, `rad = 1e-35`):**

| Anchor $p$ | System ($n_{\mathrm{var}}$) | Certified $C_{\mathrm{RG}, 3}^{(p)}(2)$ (`iv.a`, 32 digits) | `w <=` | `\|\|I-YJ\|\| <=` | `C6 - C3 >=` | `C3 - C2 >=` |
|---|---|---|---:|---:|---:|---:|
| `6/5` | `POLY-Z` (`n=9`) | `1.0073976083897693289708072541708` | `1.4e-35` | `1.09e-31` | `6.484e-8` | `1.517e-6` |
| `5/4` | `POLY-Z` (`n=9`) | `1.011065936769398161938367059717` | `2.8e-35` | `1.7e-31` | `4.534e-8` | `1.301e-6` |
| `7/5` | `POLY-Z` (`n=16`) | `1.025120397540814047549743998204` | `4.7e-35` | `2.66e-31` | `5.968e-9` | `3.588e-7` |
| `5/3` | `POLY-Z` (`n=16`) | `1.057348913859700753165385782131` | `3.5e-35` | `3.01e-30` | `6.105e-13` | `4.067e-10` |

---

## 5. Reproducibility & Verification Summary

- Run command: `python3 -B -u -W default /Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v10_rational_kappa_exact_and_iv.py`
- Exit status: `0` (`64.22s`), `0` stderr bytes, `0` warnings, `0` float violations in all `31` audited Section B symbols, `0` AST unused locals, `0` `numpy`/`scipy` references.
- Zero modifications to `/Users/marcio/Downloads/Core Rank`, frozen V1–V9 files, or peer V10 deliverables; zero git or remote pushes.
