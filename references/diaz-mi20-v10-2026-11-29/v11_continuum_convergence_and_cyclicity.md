# Open Problem MI-20 V11 (Batch B): Unconditional All-$p \in [4/3, 2)$ $e_0$-Cyclicity, Companion-Pencil Condition `(B1)` / $\delta \downarrow 0$ Normality, and the $\mathcal{S}_{2\kappa}(\ell^2)$ Continuum Compactness Bridge

- **Deliverable Ownership:** V11 Batch B (`@bridge-auditor`, `#474` Item 3 & `#490`)
- **Companion Verification Script:** [`v11_continuum_convergence_and_cyclicity.py`](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_continuum_convergence_and_cyclicity.py) (`1009` lines, `43825` bytes, `26` top-level / `36` total functions, `12682` AST nodes, `0` unused imports, `0` unused locals, `0` unused parameters, `0` forbidden imports, `0` workspace references, SHA-256 `5e0c040d4f490e56846b97f9e3d1eb1bdf243138a9e0aff1f8957a8bb60b6b1a`)
- **Fresh Execution (`python3 -B -u -W default`):** **EXIT CODE `0`** in `3.13s`, `0` stderr bytes (`0` warnings), `16066` stdout bytes, Suites 0–4 ALL PASS.
- **Erratum `#478` / `#479` Compliance:** Zero reliance on `v10_p43_attainment_and_condB.md` Theorem 2(3) (downgraded to Category II) or Theorem 4(3) (downgraded to Category III). Every Category I theorem below is proved completely self-containedly (citing only `v10_all_p_upper_proof.md` Theorem 1(2) for the algebraic 1-square factorizations, which are also independently re-verified on complex Hermitian blocks in Suite 2).

---

## Executive Summary & Four-Category Epistemic Status Ledger

Fix $p \in (1, 2)$, set $\kappa := \frac{p}{2(p - 1)} \in (1, \infty)$ ($p \in [4/3, 2) \iff \kappa \in (1, 2]$, with Regime I Dual $p \in [3/2, 2) \iff \kappa \in (1, 3/2]$ and Regime II Primal $p \in [4/3, 3/2] \iff \kappa \in [3/2, 2]$), and let $\Lambda > 2^{2\kappa - 1}$ with scalar Holden roots $0 < x_-(\Lambda) < \frac{\kappa - 1}{\kappa} < 1 < x_+(\Lambda) < \infty$ of $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ and $\sigma_+(\Lambda) := x_+^\kappa - x_+^{\kappa - 1} > 0$. An $n \times n$ **complex Hermitian Holden block** $(D, H) \in \mathcal{H}_p(\Lambda)$ consists of $D = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$ and $H = H^* \succ 0$ satisfying
$$
M^{2\kappa - 1} \;=\; \Lambda\, D^{1/2} G^{\kappa - 1} D^{1/2}, \qquad M := D + H, \quad G := D^{1/2} H D^{1/2}, \quad X := D^{-1/2} H D^{-1/2}, \quad Q := D^{-1/2} G^{1/2} D^{-1/2}.
$$
A rank-$r$ **complex Hermitian RG block** $(D_r, H_r)$ further satisfies $d_0 = 1$, $0 < d_k \le 1$, and the Charge equation
$$
E_r \;:=\; G_r^\kappa - D_r G_r^{\kappa - 1} D_r \;=\; \sigma_+ D_r^{2\kappa} - c_r e_0 e_0^*, \qquad c_r > 0 \quad \Bigl(c_r = \frac{m}{m - 1}\sigma_+ \text{ at } m > 1\Bigr).
$$
A block $(D, H)$ is **irreducible** if no nontrivial proper subspace of $\mathbb{C}^n$ is invariant under both $D$ and $H$ (equivalently, under both $D$ and $X$). This report resolves three central analytical targets across the entire interval $p \in [4/3, 2)$:

1. **Unconditional All-$p \in [4/3, 2)$ $e_0$-Cyclicity of *Both* $Q_r$ and $X_r$ (Theorem 1 / Suite 1):** Starting from a 2-line Stieltjes Equality Rigidity Lemma, we first prove unconditionally for **every** $p \in (1, 2)$ ($\kappa \in (1, \infty)$) on **every** irreducible complex Hermitian Holden block of size $n \ge 2$ (using **Holden alone**, with zero Charge assumption) the strict spectral enclosure $0 \prec X \prec x_+ I_n$ and $0 \prec Q \prec \sqrt{x_+} I_n$ (using Löwner–Heinz on $\kappa \in (1, 2]$ and Furuta's inequality on $\kappa \ge 2$). We then derive exact all-$1 < p < 2$ eigenvector weight identities for **both** $Q_r$ and $X_r$, which immediately yield quantitative positive lower bounds on $|u_{k,0}|^2$ and $|v_{k,0}|^2$ proving that **both $Q_r$ and $X_r$ have strictly simple spectra and are unconditionally $e_0$-cyclic** across all $p \in [4/3, 2)$ (and that every eigenvalue in $(0, 1]$ is simple with positive $e_0$-weight across all $p \in (1, 2)$, including Regime III!).
2. **Unconditional Strict Invertibility of $K_{\mathrm{op}, t}^{(p)}(0)$, $e_0$-Eigenvector Identity, Exact Spectral Sum Rule, Companion-Pencil `(B1)` Structure, & Moore–Osgood $\delta \downarrow 0$ Normality (Theorems 2–3 / Suites 2–3):** Combining Theorem 1 with one-line congruences for $J_D(s) \succ 0$ and $J_P(x) \succ 0$ removes the sole remaining cyclicity/invertibility caveat on `v10_all_p_upper_proof.md` Thm 1(3) and `v11_condB_and_strip_normality.md` Thm 1(3) across all $p \in [4/3, 2)$ for **both** Dual (Regime I) and Primal (Regime II). We establish the universal monic degree-$(2r, 2r)$ companion-pencil representation $h_r(z) := 1 - c_r F_r^{(p)}(z; 0) = (1 + c_r \Phi_r(z))^{-1} = \prod_{k=1}^r (z - t_k)^2 / \det(z I_{2r} - T_{\mathrm{pen}})$, exact double zeros with closed-form curvature $h_r''(t_k) > 0$, zero real poles in $(-\infty, t_+]$, exact complex-pole pairing $\langle \eta, \xi \rangle = \frac{b}{2} - i\frac{a - t b + c_0}{2 y}$, an exact resolvent modulus bound upgrading global $\delta > 0$ strip normality to uniform $\delta = 0$ convergence on any set $E \subseteq [0, t_+]$ with uniform `(B2)` control, and an explicit deterministic $2 \times 2$ non-Holden negative witness proving Holden equality is load-bearing for $K_{\mathrm{op}, t_+}(0) \succeq 0$ off $\{3/2, 4/3\}$.
3. **Universal Right-Edge Operator Dominance, $\operatorname{Tr}(D_r^{2\kappa - 1})$ Spectral-Integral Bounds, & the $\mathcal{S}_{2\kappa}(\ell^2)$ Continuum Compactness Bridge (Theorem 4 / Suite 4):** We prove the 3-line universal operator upper bounds $K_{\mathrm{op}, \sqrt{x_+}}^{(D)}(0) \preceq \sqrt{x_+}(x_+^{\kappa - 1/2} I - Y)$ (Regime I) and $K_{\mathrm{op}, x_+}^{(P)}(0) \preceq x_+(x_+^{\kappa - 1} I - Z)$ (Regime II), collapsing to exact rational factorizations at $p \in \{3/2, 4/3\}$ (with $K_{\mathrm{op}, t_+}(0) \succ 0$ on every irreducible RG block by Theorem 2(2)). Summing Theorem 1's weight bounds yields universal all-$p \in [4/3, 2)$ spectral-integral upper bounds on $\operatorname{Tr}(D_r^{2\kappa - 1})$, immediately recovering **unconditional $r$- and $m$-independent trace bounds** $\operatorname{Tr}(D_r^2) \le \frac{x_+}{x_+ - 1}$ ($p = 3/2$) and $\operatorname{Tr}(D_r^3) \le \frac{x_+}{x_+ - 1}$ ($p = 4/3$) and **unconditional strong $\mathcal{S}_{2\kappa}(\ell^2)$ compactness with zero mass escape** at both anchors (with zero reliance on `v10_p43` Thm 2(3)/4(3)), while isolating the exact single remaining non-commutative resolvent bridge on $p \in (4/3, 2) \setminus \{3/2\}$.

### Epistemic Status Ledger

| Category | Exact Claims | Verification Basis |
| :--- | :--- | :--- |
| **Category I — Purely Analytic Proofs** | • **Lemma 1.1 & Theorem 1(1)–(3):** Stieltjes equality rigidity; all-$1 < p < 2$ Holden-only strict spectral enclosure $0 \prec X \prec x_+ I_n$, $0 \prec Q \prec \sqrt{x_+} I_n$ ($n \ge 2$ irreducible, complex Hermitian); exact $Q_r$ & $X_r$ weight identities; $(0, 1]$-simplicity on all $p \in (1, 2)$; **unconditional full $e_0$-cyclicity of both $Q_r$ and $X_r$ on all $p \in [4/3, 2)$** with quantitative weight bounds.<br>• **Theorem 2(1)–(2):** Unconditional $J_D(s) \succ 0$ on $[0, \sqrt{x_+}]$ (Regime I) and $J_P(x) \succ 0$ on $[0, x_+]$ (Regime II); unconditional strict invertibility $K_{\mathrm{op}, t}(0) \succ 0$ on all $[0, t_+]$; unconditional $e_0$-eigenvector zero-gap identity & Exact Spectral Sum Rule for **both** Dual and Primal across all $p \in [4/3, 2)$.<br>• **Theorem 3(1)–(4):** Universal $2r \times 2r$ companion pencils $T_{\mathrm{pen}}^{(D)}, T_{\mathrm{pen}}^{(P)}$, exact degree-$(2r, 2r)$ formula, exact double zeros + $h_r''(t_k) > 0$, strict right-edge $h_r(t_+) > 0$; zero real poles in $(-\infty, t_+]$; exact complex-pole pairing law; exact all-$\delta$ resolvent modulus bound & Moore–Osgood $\delta \downarrow 0$ convergence criterion; explicit deterministic $2 \times 2$ non-Holden obstruction.<br>• **Theorem 4(1)–(3):** Universal right-edge operator bounds $K_{\mathrm{op}, t_+}(0) \preceq \sqrt{x_+}(x_+^{\kappa - 1/2} I - Y)$ / $x_+(x_+^{\kappa - 1} I - Z)$ and exact rational collapses at $p \in \{3/2, 4/3\}$; universal $\operatorname{Tr}(D_r^{2\kappa - 1})$ spectral-integral bounds; unconditional $\operatorname{Tr}(D_r^{2\kappa - 1}) \le \frac{x_+}{x_+ - 1}$ and **unconditional strong $\mathcal{S}_{2\kappa}(\ell^2)$ compactness + continuum Holden/Charge passage with zero mass escape** at $p \in \{3/2, 4/3\}$; conditional strong $\mathcal{S}_{2\kappa}(\ell^2)$ compactness + zero-mass-escape continuum RG passage on all $p \in [4/3, 2)$ under any uniform sub-critical trace bound $\sup_n \operatorname{Tr}(D_n^s) \le C_s$ ($s < 2\kappa$). | Complete self-contained line-by-line proofs in Sections 1–4 below. |
| **Category II — High-Precision / Exact-Tolerance Numerical Verification** | None needed beyond float64 machine-precision cross-checks in Category III (no theorem relies on numerical precision). | — |
| **Category III — Float64 Diagnostics & Explicit Witnesses** | • **Suite 1:** `24` RG blocks (`6` anchors $p \in \{7/4, 5/3, 3/2, 7/5, 4/3, 5/4\} \times r \in \{2, 3, 4, 5\}$, true relative $Q/X$-identity residuals $\le$ `8.5e-15`), `2` reducible saturation witnesses (`charge_err` $\le$ `2.8e-17`), `24` strictly irreducible complex $3 \times 3$ non-RG Holden blocks (`6` per anchor across $p \in \{7/4, 3/2, 4/3, 5/4\}$, including Furuta cubic check on $p \in \{4/3, 5/4\}$).<br>• **Suite 2:** `3` complex $3 \times 3$ congruence checks (rel err $\le$ `2.30e-14`), `24` Dual/Primal RG configurations (`1sq_res` $\le$ `6.1e-12`, `e0_id_res` $\le$ `1.3e-15`, `sumrule_err` $\le$ `3.30e-17`).<br>• **Suite 3:** `20` Dual/Primal companion-pencil configurations (`pen_err` $\le$ `7.3e-15`, `h''_err` $\le$ `1.8e-14`, `pair_err` $\le$ `1.1e-14`, `MO_rat` $\le$ `0.999853`, `sup||R^-1b||^2` $\le$ `0.362704`); `3` explicit deterministic $2 \times 2$ non-Holden negative witnesses (`lmin(K_op(t_+))` $\in \{$`-0.009508`, `-0.027414`, `-0.042358`$\}$).<br>• **Suite 4:** `20` right-edge dominance & trace-bound checks, $m \in \{2, 10, 50\}$ anchor sweep at $r = 4$, stabilization & strictly monotone right-edge coercivity decay table ($\lambda_{\min}(K_{\mathrm{op}, t_+}(0)) \downarrow 0$), and $n = 2 \to 4$ non-Holden bridge growth witness. | Self-contained `v11_continuum_convergence_and_cyclicity.py` (`EXIT 0`, `3.13s`, `0` warnings). |
| **Category IV — Open Frontier (Explicitly NOT Claimed Proved)** | 1. **Uniform Sub-Critical Trace / First-Moment Edge Bound on $p \in (4/3, 2) \setminus \{3/2\}$:** Bridging the unconditionally bounded $e_0$-expectation $\langle e_0, (x_+^{\kappa - 1/2} I - Y_r)^{-1} e_0 \rangle \le \sqrt{x_+}/c_r$ (Regime I) or $\langle e_0, (x_+^{\kappa - 1} I - Z_r)^{-1} e_0 \rangle \le x_+/c_r$ (Regime II) to $\langle e_0, (t_+ I - A_r)^{-1} e_0 \rangle \le C$ (or proving $\sup_r \operatorname{Tr}(D_r^s) \le C_s$ for some $s < 2\kappa$, or $K_{\mathrm{op}, t_+}(0) \preceq C(t_+ I - A_r)$ on Holden/RG blocks) remains open off $\{3/2, 4/3\}$; Suite 4 demonstrates why the non-Holden operator ratio grows with $n$.<br>2. **Uniform `(B2)` Control on $[t_0, t_+]$ & Global Condition `(B1)` Off $\{3/2, 4/3\}$:** Proving $\sup_r \sup_{t \in [0, t_+]} \|R_{r, \perp}(t)^{-1} b_r(t)\|_2^2 \le M < \infty$ (needed to trigger Theorem 3(3)'s Moore–Osgood $\delta \downarrow 0$ convergence across $[t_0, t_+]$ despite $\lambda_{\min}(K_{\mathrm{op}, t_+}(0)) \downarrow 0$) and establishing uniqueness / continuum attainment $c_r^{(p)}(\Lambda) \to c_{\mathrm{cont}}^{(p)}(\Lambda)$ on $p \in (4/3, 2) \setminus \{3/2\}$ remain open.<br>3. **Regime III ($p \in (1, 4/3)$, $\kappa > 2$) Full $e_0$-Cyclicity Above $1$:** Theorem 1(3) proves $(0, 1]$-simplicity for all $p \in (1, 2)$, while for eigenvalues $> 1$ at $\kappa > 2$ Löwner–Heinz no longer gives $G^{\kappa - 1} \preceq x_+^{\kappa - 1} D^{2\kappa - 2}$ directly. | Explicitly separated from Categories I–III; zero overclaiming. |

---

## 1. Theorem 1: All-$1 < p < 2$ Strict Spectral Enclosure & Unconditional $e_0$-Cyclicity of $Q_r$ and $X_r$ on $p \in [4/3, 2)$ (Suite 1)

> **Lemma 1.1 (Stieltjes Equality Rigidity — Category I).**
> Let $0 \prec A \preceq B$ be finite-dimensional positive definite Hermitian matrices and $\theta \in (0, 1)$. If a vector $w \in \mathbb{C}^n$ satisfies $\langle w, (B^\theta - A^\theta) w \rangle = 0$, then $A w = B w$.

*Proof.* By the Stieltjes integral representation of the operator-monotone function $t \mapsto t^\theta$ ($\theta \in (0, 1)$),
$$
B^\theta - A^\theta \;=\; \frac{\sin(\pi\theta)}{\pi} \int_0^\infty s^\theta \Bigl((A + s I_n)^{-1} - (B + s I_n)^{-1}\Bigr)\, ds.
$$
Because $0 \prec A \preceq B$, operator anti-monotonicity of inversion gives $(A + s I_n)^{-1} - (B + s I_n)^{-1} \succeq 0$ for every $s > 0$. Since the integrand $\langle w, ((A + s I_n)^{-1} - (B + s I_n)^{-1}) w \rangle$ is continuous and nonnegative on $(0, \infty)$ with vanishing integral, it vanishes identically for all $s > 0$. Expanding $(T + s I_n)^{-1} = s^{-1} I_n - s^{-2} T + O(s^{-3})$ as $s \to \infty$, multiplying by $s^2$, and letting $s \to \infty$ gives $\langle w, (B - A) w \rangle = 0$. Since $B - A \succeq 0$, $(B - A)^{1/2} w = 0$, hence $A w = B w$. $\blacksquare$

> **Theorem 1 (All-$1 < p < 2$ Strict Spectral Enclosure & Full $e_0$-Cyclicity on $p \in [4/3, 2)$ — Category I, Suite 1).**
> Let $p \in (1, 2)$, $\kappa = \frac{p}{2(p - 1)} \in (1, \infty)$, and $\Lambda > 2^{2\kappa - 1}$ with $x_+ = x_+(\Lambda) > 1$ and $\sigma_+ = x_+^\kappa - x_+^{\kappa - 1} > 0$.
> 1. **All-$1 < p < 2$ Strict Spectral Enclosure (Holden Only, Zero Charge Assumed):** On every irreducible complex Hermitian Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$ of size $n \ge 2$,
>    $$
>    0 \;\prec\; X \;\prec\; x_+(\Lambda)\, I_n \qquad\text{and}\qquad 0 \;\prec\; Q \;\prec\; \sqrt{x_+(\Lambda)}\, I_n. \tag{1.1}
>    $$
>    Irreducibility is sharp: the reducible block $\mathrm{RG}_r \oplus (d_B, x_+ d_B)$ solves both Holden and Charge yet saturates $\lambda_{\max}(X) = x_+$, $\lambda_{\max}(Q) = \sqrt{x_+}$ with zero $e_0$-weight.
> 2. **Exact All-$1 < p < 2$ Eigenvector Weight Identities for *Both* $Q_r$ and $X_r$:** On every complex Hermitian rank-$r$ RG block $(D_r, H_r)$ with $d_0 = 1$ and $c_r > 0$:
>    - For every unit eigenpair $Q_r u = q u$,
>      $$
>      c_r |u_0|^2 \;=\; \sigma_+ \langle u, D_r^{2\kappa - 1} u \rangle \;-\; (q^2 - 1)\langle D_r^{1/2} u,\, G_r^{\kappa - 1}\, D_r^{1/2} u \rangle. \tag{1.2}
>      $$
>    - For every unit eigenpair $X_r v = x v$,
>      $$
>      \Lambda c_r |v_0|^2 \;=\; \Lambda \sigma_+ \langle v, D_r^{2\kappa - 1} v \rangle \;-\; (x^2 - 1)\langle D_r^{1/2} v,\, M_r^{2\kappa - 2}\, D_r^{1/2} v \rangle. \tag{1.3}
>      $$
> 3. **Unconditional Full $e_0$-Cyclicity of *Both* $Q_r$ and $X_r$ on ALL $p \in [4/3, 2)$ (and $(0, 1]$-Simplicity on ALL $p \in (1, 2)$):**
>    - For **every** $p \in (1, 2)$, every eigenvalue of $Q_r$ or $X_r$ in $(0, 1]$ is strictly simple with $c_r |u_0|^2 \ge \sigma_+ \langle u, D_r^{2\kappa - 1} u \rangle > 0$ (resp. $c_r |v_0|^2 \ge \sigma_+ \langle v, D_r^{2\kappa - 1} v \rangle > 0$).
>    - For **every** $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and every irreducible complex Hermitian rank-$r$ RG block ($r \ge 1$), every unit eigenpair $Q_r u = q u$ and every unit eigenpair $X_r v = x v$ satisfies the quantitative positive lower bounds
>      $$
>      c_r |u_0|^2 \;\ge\; x_+^{\kappa - 1}\bigl(x_+ - \max(q^2, 1)\bigr)\langle u, D_r^{2\kappa - 1} u \rangle \;>\; 0, \tag{1.4}
>      $$
>      $$
>      c_r |v_0|^2 \;\ge\; \frac{x_+^2 - \max(x^2, 1)}{x_+^2 - 1}\,\sigma_+\,\langle v, D_r^{2\kappa - 1} v \rangle \;>\; 0. \tag{1.5}
>      $$
>      Consequently, **both $Q_r$ and $X_r$ have strictly simple spectra and are unconditionally $e_0$-cyclic** across the entire interval $p \in [4/3, 2)$.

### Proof of Theorem 1
1. **Strict Spectral Enclosure (1.1):** Let $\lambda := \lambda_{\max}(X) > 0$ with unit eigenvector $X v = \lambda v$, and set $y := D^{-1/2} v \neq 0$, so $H y = \lambda D y$, $M y = (1 + \lambda) D y$, and $0 \prec G = D X D \preceq \lambda D^2$.
   - *Case 1 ($\kappa \in (1, 2]$):* Since $\kappa - 1 \in (0, 1]$, Löwner–Heinz yields $G^{\kappa - 1} \preceq \lambda^{\kappa - 1} D^{2\kappa - 2}$, so Holden's equation gives
     $$
     M^{2\kappa - 1} \;=\; \Lambda D^{1/2} G^{\kappa - 1} D^{1/2} \;\preceq\; \Lambda \lambda^{\kappa - 1} D^{2\kappa - 1}.
     $$
     Applying Löwner–Heinz with $\theta := \frac{1}{2\kappa - 1} \in [\frac{1}{3}, 1)$ yields $M \preceq (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$. Evaluating on $y$ (where $\langle y, D y \rangle = \|v\|^2 = 1$) gives $1 + \lambda \le (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}}$, i.e., $(1 + \lambda)^{2\kappa - 1} \le \Lambda \lambda^{\kappa - 1}$, hence $\lambda \le x_+(\Lambda)$. If $\lambda = x_+$, then $(\Lambda x_+^{\kappa - 1})^{\frac{1}{2\kappa - 1}} = 1 + x_+$ and $\langle y, ((1 + x_+) D - M) y \rangle = 0$. Lemma 1.1 applied to $A = M^{2\kappa - 1} \preceq (1 + x_+)^{2\kappa - 1} D^{2\kappa - 1} = B$ with $\theta = \frac{1}{2\kappa - 1}$ yields $M^{2\kappa - 1} y = (1 + x_+)^{2\kappa - 1} D^{2\kappa - 1} y$. Substituting Holden's equation and $(1 + x_+)^{2\kappa - 1} = \Lambda x_+^{\kappa - 1}$ and canceling $\Lambda D^{1/2}$ gives $G^{\kappa - 1} v = x_+^{\kappa - 1} D^{2\kappa - 2} v$. Applying Lemma 1.1 again to $G \preceq x_+ D^2$ with $\theta = \kappa - 1 \in (0, 1)$ (or directly at $\kappa = 2$) yields $G v = x_+ D^2 v$, i.e., $D X D v = x_+ D^2 v \iff X(D v) = x_+(D v)$.
   - *Case 2 ($\kappa \ge 2$):* Apply Furuta's inequality (T. Furuta, *Proc. AMS* 101 (1987), 85–88: $0 \prec A \preceq B \implies (B^r A^p B^r)^{1/q} \preceq B^{(p + 2r)/q}$ for $r \ge 0$, $p \ge 1$, $q \ge 1$ with $(1 + 2r) q \ge p + 2r$) with $A := G \preceq \lambda D^2 =: B$, $r := \frac{1}{4}$, $p := \kappa - 1 \ge 1$, and $q := \frac{2\kappa - 1}{3} \ge 1$ (checking $(1 + 2r) q = \frac{3}{2} \cdot \frac{2\kappa - 1}{3} = \frac{2\kappa - 1}{2} = (\kappa - 1) + \frac{1}{2} = p + 2r$):
     $$
     \Bigl(\lambda^{1/2} D^{1/2} G^{\kappa - 1} D^{1/2}\Bigr)^{\frac{3}{2\kappa - 1}} \;\preceq\; \lambda^{3/2} D^3.
     $$
     Substituting Holden's equation $D^{1/2} G^{\kappa - 1} D^{1/2} = \Lambda^{-1} M^{2\kappa - 1}$ and clearing the positive scalar factor yields the exact cubic dominance
     $$
     M^3 \;\preceq\; \bigl(\Lambda \lambda^{\kappa - 1}\bigr)^{\frac{3}{2\kappa - 1}} D^3.
     $$
     Löwner–Heinz with $\theta = \frac{1}{3}$ gives $M \preceq (\Lambda \lambda^{\kappa - 1})^{\frac{1}{2\kappa - 1}} D$, so testing on $y$ again forces $\lambda \le x_+(\Lambda)$. If $\lambda = x_+$, then $M^3 \preceq (1 + x_+)^3 D^3$ and $\langle y, ((1 + x_+) D - M) y \rangle = 0$; Lemma 1.1 ($\theta = \frac{1}{3}$) yields $M^3 y = (1 + x_+)^3 D^3 y$. Using $M y = (1 + x_+) D y$ and $M \preceq (1 + x_+) D$,
     $$
     (1 + x_+)^3 \langle y, D^3 y \rangle \;=\; \langle y, M^3 y \rangle \;=\; (1 + x_+)^2 \langle D y, M D y \rangle \;\le\; (1 + x_+)^3 \langle D y, D (D y) \rangle \;=\; (1 + x_+)^3 \langle y, D^3 y \rangle,
     $$
     forcing $\langle D y, ((1 + x_+) D - M) D y \rangle = 0 \implies M(D y) = (1 + x_+) D(D y) \iff X(D v) = x_+(D v)$.
   - *Irreducibility contradiction:* In both cases, $W := \ker(X - x_+ I_n)$ is $D$-invariant. Since $D \succ 0$ is finite-dimensional, $D^{1/2}$ is a polynomial in $D$, so $W$ is also $D^{1/2}$-invariant; hence for every $v \in W$, $H v = D^{1/2} X D^{1/2} v = x_+ D v \in W$, making $W$ invariant under both $D$ and $H$. If $W = \mathbb{C}^n$, then $X = x_+ I_n$ and $H = x_+ D$ are both diagonal, so $\mathbb{C} e_0$ is a proper nontrivial $(D, H)$-invariant subspace when $n \ge 2$, contradicting irreducibility. Thus $W = \{0\}$, proving $0 \prec X \prec x_+ I_n$.
   - *Strict bound for $Q$:* Since $0 \prec G = D X D \prec x_+ D^2$, Löwner–Heinz ($\theta = \frac{1}{2}$) gives $G^{1/2} \preceq \sqrt{x_+} D \iff Q \preceq \sqrt{x_+} I_n$. If $Q u = \sqrt{x_+} u$ ($u \neq 0$), set $w := D^{-1/2} u \neq 0$; then $G^{1/2} w = \sqrt{x_+} D w$, so Lemma 1.1 ($\theta = \frac{1}{2}$) on $G \preceq x_+ D^2$ yields $G w = x_+ D^2 w \iff X(D w) = x_+(D w)$, contradicting $X \prec x_+ I_n$. Thus $0 \prec Q \prec \sqrt{x_+} I_n$.

2. **Exact $Q_r$ and $X_r$ Weight Identities (1.2)–(1.3):**
   - For $Q_r u = q u$ ($\|u\| = 1$), set $w := D_r^{-1/2} u$; then $G_r^{1/2} w = D_r^{1/2} Q_r u = q D_r^{1/2} u = q D_r w$. Evaluating the Charge form $\langle w, (G_r^\kappa - D_r G_r^{\kappa - 1} D_r) w \rangle = \sigma_+ \langle w, D_r^{2\kappa} w \rangle - c_r |w_0|^2$ gives $(q^2 - 1)\langle D_r w, G_r^{\kappa - 1} D_r w \rangle = \sigma_+ \langle u, D_r^{2\kappa - 1} u \rangle - c_r |u_0|^2$ (using $D_r w = D_r^{1/2} u$ and $d_0 = 1 \implies w_0 = u_0$), which is (1.2).
   - For $X_r$, multiply Holden's equation $M_r^{2\kappa - 1} = \Lambda D_r^{1/2} G_r^{\kappa - 1} D_r^{1/2}$ on the left by $M_r = D_r + D_r^{-1/2} G_r D_r^{-1/2}$:
     $$
     M_r^{2\kappa} - D_r M_r^{2\kappa - 1} - M_r^{2\kappa - 1} D_r \;=\; \Lambda D_r^{-1/2}\bigl(G_r^\kappa - D_r G_r^{\kappa - 1} D_r\bigr) D_r^{1/2} \;=\; \Lambda D_r^{-1/2} E_r D_r^{1/2} \;=\; \Lambda\sigma_+ D_r^{2\kappa} - \Lambda c_r e_0 e_0^*,
     $$
     since $E_r = \sigma_+ D_r^{2\kappa} - c_r e_0 e_0^*$ is diagonal and commutes with $D_r$. For $X_r v = x v$ ($\|v\| = 1$), set $y := D_r^{-1/2} v$, so $M_r y = (1 + x) D_r y$. Evaluating the left-hand quadratic form on $y$ yields
     $$
     \langle M_r y, M_r^{2\kappa - 2} M_r y \rangle - 2\operatorname{Re}\langle D_r y, M_r^{2\kappa - 2} M_r y \rangle \;=\; \bigl((1 + x)^2 - 2(1 + x)\bigr)\langle D_r y, M_r^{2\kappa - 2} D_r y \rangle \;=\; (x^2 - 1)\langle D_r^{1/2} v, M_r^{2\kappa - 2} D_r^{1/2} v \rangle,
     $$
     while the right-hand side equals $\Lambda\sigma_+ \langle v, D_r^{2\kappa - 1} v \rangle - \Lambda c_r |v_0|^2$, proving (1.3).

3. **Full $e_0$-Cyclicity (1.4)–(1.5):** If $q \le 1$ (resp. $x \le 1$), then $(q^2 - 1) \le 0$ (resp. $(x^2 - 1) \le 0$) and $G_r^{\kappa - 1}, M_r^{2\kappa - 2} \succ 0$, so (1.2)–(1.3) immediately yield $c_r |u_0|^2 \ge \sigma_+ \langle u, D_r^{2\kappa - 1} u \rangle > 0$ (resp. $c_r |v_0|^2 \ge \sigma_+ \langle v, D_r^{2\kappa - 1} v \rangle > 0$) for **all** $p \in (1, 2)$. Now suppose $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and $r \ge 1$ (for $r = 1$, $x_1 = x_- < 1 < x_+$ and $q_1 = \sqrt{x_-} < 1 < \sqrt{x_+}$, so the bounds hold trivially; for $r \ge 2$, Part (1) gives $0 \prec G_r \prec x_+ D_r^2$ and $q < \sqrt{x_+}$, $x < x_+$).
   - By Löwner–Heinz ($\kappa - 1 \in (0, 1]$), $G_r^{\kappa - 1} \preceq x_+^{\kappa - 1} D_r^{2\kappa - 2}$, so when $q > 1$, $(q^2 - 1)\langle D_r^{1/2} u, G_r^{\kappa - 1} D_r^{1/2} u \rangle \le (q^2 - 1) x_+^{\kappa - 1} \langle u, D_r^{2\kappa - 1} u \rangle$. Subtracting from $\sigma_+ = x_+^{\kappa - 1}(x_+ - 1)$ gives (1.4).
   - Similarly, $M_r^{2\kappa - 1} = \Lambda D_r^{1/2} G_r^{\kappa - 1} D_r^{1/2} \preceq \Lambda x_+^{\kappa - 1} D_r^{2\kappa - 1} = (1 + x_+)^{2\kappa - 1} D_r^{2\kappa - 1}$. Applying Löwner–Heinz with $\theta := \frac{2\kappa - 2}{2\kappa - 1} \in (0, \frac{2}{3}] \subset (0, 1)$ gives $M_r^{2\kappa - 2} \preceq (1 + x_+)^{2\kappa - 2} D_r^{2\kappa - 2}$. Substituting $\Lambda\sigma_+ = (1 + x_+)^{2\kappa - 1}(x_+ - 1) = (x_+^2 - 1)(1 + x_+)^{2\kappa - 2}$ into (1.3) for $x > 1$ yields
     $$
     \Lambda c_r |v_0|^2 \;\ge\; \bigl((x_+^2 - 1) - (x^2 - 1)\bigr)(1 + x_+)^{2\kappa - 2}\langle v, D_r^{2\kappa - 1} v \rangle \;=\; \Lambda\sigma_+ \frac{x_+^2 - x^2}{x_+^2 - 1}\langle v, D_r^{2\kappa - 1} v \rangle,
     $$
     proving (1.5). Finally, if any eigenspace of $Q_r$ (resp. $X_r$) had dimension $\ge 2$, it would contain a unit eigenvector with $0$-th entry equal to $0$, contradicting (1.4) (resp. (1.5)). Simple spectrum with strictly nonzero $e_0$-projections is equivalent to $e_0$-cyclicity of $Q_r$ and $X_r$. $\blacksquare$

### Suite 1 Verification Highlights
Across all `24` rank-$r$ RG blocks ($p \in \{7/4, 5/3, 3/2, 7/5, 4/3, 5/4\}$, $r \in \{2, 3, 4, 5\}$), true relative residuals satisfy `Qid_res` $\le$ `6.7e-15` and `Xid_res` $\le$ `8.5e-15`; representative $r = 5$ quantitative weight ratios and spectral edges are:

| Anchor $p$ | $r$ | `Qid_res` | `Xid_res` | `min Q_rat` ($\ge 1$) | `min X_rat` ($\ge 1$) | `qmax/sq(x+)` | `xmax/x+` | `min mu_k` | `min nu_k` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `7/4` | `5` | `4.4e-16` | `3.1e-15` | `1.773539` | `1.381716` | `0.475327` | `0.599917` | `4.987e-06` | `7.638e-07` |
| `5/3` | `5` | `1.8e-15` | `2.4e-15` | `1.632884` | `1.331230` | `0.621427` | `0.644642` | `3.942e-05` | `1.293e-05` |
| `3/2` | `5` | `3.9e-15` | `1.0e-15` | `1.408819` | `1.240041` | `0.800435` | `0.740213` | `3.060e-04` | `1.858e-04` |
| `7/5` | `5` | `1.5e-15` | `2.2e-15` | `1.307563` | `1.198337` | `0.864704` | `0.795888` | `6.128e-04` | `4.527e-04` |
| `4/3` | `5` | `6.7e-15` | `8.5e-15` | `1.251928` | `1.175318` | `0.897065` | `0.831752` | `8.766e-04` | `7.133e-04` |
| `5/4` | `5` | `6.7e-15` | `3.0e-15` | `1.194662` | `1.150942` | `0.929601` | `0.875236` | `1.273e-03` | `1.135e-03` |

- **Reducible sharpness witnesses (`RG3 (+) (d_B, x_+ d_B)`):** At $p = 5/3$ (`charge_err` `6.0e-19`) and $p = 4/3$ (`charge_err` `2.8e-17`), both saturate `qmax/sq(x+)` `=` `1.000000000000` and `xmax/x+` `=` `1.000000000000` with `|u0|` `=` `0.0e+00`, `|v0|` `=` `0.0e+00`.
- **Complex $3 \times 3$ non-RG Hermitian Holden blocks (`6` irreducible blocks per anchor):** Strict enclosure holds across all `24` blocks, with max `xmax/x+` / `qmax/sq(x+)` equal to `0.479873` / `0.311973` ($p = 7/4$), `0.537168` / `0.632303` ($p = 3/2$), `0.645725` / `0.774006` ($p = 4/3$, Furuta cubic `min_eig` `-2.617e-18`), and `0.715175` / `0.832997` ($p = 5/4$, Furuta cubic `min_eig` `+9.423e-04`).

---

## 2. Theorem 2: Unconditional Inner-Kernel Positivity, Strict Invertibility of $K_{\mathrm{op}, t}^{(p)}(0)$, $e_0$-Eigenvector Identity, and Exact Spectral Sum Rule on All $p \in [4/3, 2)$ (Suite 2)

For a Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$, recall the Dual kernel (Regime I, $\kappa \in (1, 3/2]$) and Primal kernel (Regime II, $\kappa \in [3/2, 2]$) at $\delta \ge 0$:
$$
\widetilde{K}_{\mathrm{dual}, s}^{(p)}(\delta) \;=\; (\sigma_+ + \delta) I_n - s Y + \bigl(\Lambda W_1^{-1} - s P\bigr)^{-1}, \qquad K_{\mathrm{pri}, x}^{(p)}(\delta) \;=\; (\sigma_+ + \delta) I_n - x Z + g(x)\bigl(T_1 - g(x) T_2\bigr)^{-1},
$$
where $g(x) := \frac{1 + x}{\Lambda}$, $Y := D^{1/2 - \kappa} G^{\kappa - 1/2} D^{1/2 - \kappa}$, $P := D^{\kappa - 3/2} G^{3/2 - \kappa} D^{\kappa - 3/2}$, $W_1^{-1} := D^{\kappa - 1} M^{2 - 2\kappa} D^{\kappa - 1}$, $Z := D^{1 - \kappa} G^{\kappa - 1} D^{1 - \kappa}$, $T_1 := D^{\kappa - 3/2} M^{3 - 2\kappa} D^{\kappa - 3/2}$, and $T_2 := D^{\kappa - 2} G^{2 - \kappa} D^{\kappa - 2}$. By `v10_all_p_upper_proof.md` Theorem 1(2) (verified on complex Hermitian blocks in Suite 2), both admit exact $M$-free, $\Lambda$-free linear-pencil 1-square factorizations on any complex Hermitian Holden block:
$$
K_{\mathrm{op}, t}(\delta) \;=\; (\sigma_+ + \delta) I_n - \widehat{E} + D^{-\kappa}(A - t I_n)\, J(t)^{-1}\,(A - t I_n) D^{-\kappa}, \tag{2.1}
$$
where $(A, K_{\mathrm{op}, t}, J(t), t_+)$ denotes $(Q, \widetilde{K}_{\mathrm{dual}, t}^{(p)}, J_D(t), \sqrt{x_+})$ on Regime I and $(X, K_{\mathrm{pri}, t}^{(p)}, J_P(t), x_+)$ on Regime II, with Hermitian linear pencils $J(t) = A_J - t B_J$ ($B_J \succ 0$):
$$
J_D(s) \;=\; D^{-1/2}\bigl(G^{-1/2} D + G^{1/2} D^{-1} - s I_n\bigr) G^{1/2 - \kappa} D^{-1/2}, \qquad J_P(x) \;=\; (I_n + X) G^{-\kappa} (I_n + X) - (1 + x) D^{-1} G^{1 - \kappa} D^{-1}.
$$

> **Theorem 2 (Unconditional Invertibility, $e_0$-Eigenvector Zero-Gap Identity, & Exact Spectral Sum Rule — Category I, Suite 2).**
> Let $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and $\Lambda > 2^{2\kappa - 1}$.
> 1. **Unconditional Inner-Kernel Positivity on ALL $[0, t_+]$:** On every complex Hermitian Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$ satisfying $0 \prec X \prec x_+ I_n$ (in particular every irreducible block of size $n \ge 2$ by Theorem 1(1), and every $r = 1$ RG block since $x_1 = x_- < x_+$):
>    - *Regime I ($p \in [3/2, 2)$, $\kappa \in (1, 3/2]$):* For every $s \in [0, \sqrt{x_+}]$,
>      $$
>      \Lambda W_1^{-1} - s P \;\succeq\; x_+^{1 - \kappa} I_n \;\succ\; 0 \qquad\text{and}\qquad J_D(s) \;=\; F_D^{-*}\, D^{-\kappa}(\Lambda W_1^{-1} - s P) D^{-\kappa}\, F_D^{-1} \;\succ\; 0, \tag{2.2}
>      $$
>      where $F_D := D^{1/2} G^{1/2} D^{-3/2}$ is invertible.
>    - *Regime II ($p \in [4/3, 3/2]$, $\kappa \in [3/2, 2]$):* For every $x \in [0, x_+]$,
>      $$
>      T_1 - g(x) T_2 \;\succeq\; (1 + x_+)^{2 - 2\kappa} I_n \;\succ\; 0 \qquad\text{and}\qquad J_P(x) \;\succ\; 0. \tag{2.3}
>      $$
> 2. **Unconditional Strict Invertibility on $[0, t_+]$, $e_0$-Eigenvector Zero-Gap Identity, & Exact Spectral Sum Rule:** On every irreducible complex Hermitian rank-$r$ RG block $(D_r, H_r)$ ($r \ge 1$) in either Regime I (Dual) or Regime II (Primal), let $A_r u_k = t_k u_k$ ($\|u_k\| = 1$, $k = 1, \dots, r$) be an orthonormal eigenbasis of $A_r$ ($Q_r$ or $X_r$). Then:
>    - $K_{\mathrm{op}, t}(0) = c_r e_0 e_0^* + D_r^{-\kappa}(A_r - t I_r) J(t)^{-1} (A_r - t I_r) D_r^{-\kappa} \succ 0$ for **every** $t \in [0, t_+]$ (including every $t_k \in \operatorname{spec}(A_r)$ and the right edge $t = t_+$), with $F_r(t; 0) := \langle e_0, K_{\mathrm{op}, t}(0)^{-1} e_0 \rangle$ satisfying $0 < c_r F_r(t; 0) < 1$ on $[0, t_+] \setminus \operatorname{spec}(A_r)$ and $c_r F_r(t_k; 0) = 1$ identically at every $t_k \in \operatorname{spec}(A_r)$.
>    - $K_{\mathrm{op}, t_k}(0)^{-1} e_0 = \frac{1}{c_r u_{k, 0}} D_r^\kappa u_k$ for every $k = 1, \dots, r$, yielding the **unconditional $e_0$-eigenvector zero-gap identity**
>      $$
>      c_r \sum_{k = 1}^r |u_{k, 0}|^2\, K_{\mathrm{op}, t_k}(0)^{-1} e_0 \;=\; e_0, \tag{2.4}
>      $$
>      and, writing the block partition $K_{\mathrm{op}, t}(0) = \begin{pmatrix} a_r(t) & b_r(t)^* \\ b_r(t) & R_{r, \perp}(t) \end{pmatrix}$ with $R_{r, \perp}(t) \succ 0$ on $[0, t_+]$, the **unconditional Exact Spectral Sum Rule** for both Dual and Primal:
>      $$
>      \sum_{k = 1}^r |u_{k, 0}|^2\, \bigl\|R_{r, \perp}(t_k)^{-1} b_r(t_k)\bigr\|_2^2 \;=\; \operatorname{Tr}\bigl(D_{r, \perp}^{2\kappa}\bigr). \tag{2.5}
>      $$

*(Remark: Theorem 2 removes the sole remaining $e_0$-cyclicity / invertibility caveat in `v10_all_p_upper_proof.md` Theorem 1(3) and `v11_condB_and_strip_normality.md` Theorem 1(3) unconditionally across all $p \in [4/3, 2)$.)*

### Proof of Theorem 2
1. **Inner-kernel floors and positivity (2.2)–(2.3):** By Theorem 1(1), $0 \prec X \prec x_+ I_n$, hence $M \preceq (1 + x_+) D$ and $G = D X D \preceq x_+ D^2$.
   - *Regime I ($\kappa \in (1, 3/2]$):* Since $2 - 2\kappa \in [-1, 0)$ is operator monotone decreasing and $\frac{3}{2} - \kappa \in [0, \frac{1}{2})$ is operator monotone increasing, $M^{2 - 2\kappa} \succeq (1 + x_+)^{2 - 2\kappa} D^{2 - 2\kappa}$ and $G^{3/2 - \kappa} \preceq x_+^{3/2 - \kappa} D^{3 - 2\kappa}$. Conjugating by $D^{\kappa - 1}$ and $D^{\kappa - 3/2}$ respectively gives $W_1^{-1} \succeq (1 + x_+)^{2 - 2\kappa} I_n$ and $P \preceq x_+^{3/2 - \kappa} I_n$. Using $(1 + x_+)^{2\kappa - 1} = \Lambda x_+^{\kappa - 1}$ and $P \succ 0$, for every $s \in [0, \sqrt{x_+}]$:
     $$
     \Lambda W_1^{-1} - s P \;\succeq\; \Lambda W_1^{-1} - \sqrt{x_+} P \;\succeq\; \Bigl(\Lambda (1 + x_+)^{2 - 2\kappa} - x_+^{2 - \kappa}\Bigr) I_n \;=\; \bigl((1 + x_+) x_+^{1 - \kappa} - x_+^{2 - \kappa}\bigr) I_n \;=\; x_+^{1 - \kappa} I_n \;\succ\; 0.
     $$
     By `v10_all_p_upper_proof.md` Thm 1(2) (Proof L104–106), $J_D(s) = F_D^{-*} \mathcal{D}_D(s) F_D^{-1}$ with $\mathcal{D}_D(s) = D^{-\kappa}(\Lambda W_1^{-1} - s P) D^{-\kappa} \succ 0$ and invertible $F_D = D^{1/2} G^{1/2} D^{-3/2}$, so $J_D(s) \succ 0$ by Hermitian congruence!
   - *Regime II ($\kappa \in [3/2, 2]$):* Here $3 - 2\kappa \in [-1, 0]$ is operator monotone decreasing and $2 - \kappa \in [0, \frac{1}{2}]$ is operator monotone increasing, so $T_1 = D^{\kappa - 3/2} M^{3 - 2\kappa} D^{\kappa - 3/2} \succeq (1 + x_+)^{3 - 2\kappa} I_n$ and $T_2 = D^{\kappa - 2} G^{2 - \kappa} D^{\kappa - 2} \preceq x_+^{2 - \kappa} I_n$. With $g(x) \le g(x_+) = \frac{1 + x_+}{\Lambda} = (1 + x_+)^{2 - 2\kappa} x_+^{\kappa - 1}$ and $T_2 \succ 0$, for every $x \in [0, x_+]$:
     $$
     T_1 - g(x) T_2 \;\succeq\; T_1 - g(x_+) T_2 \;\succeq\; \Bigl((1 + x_+)^{3 - 2\kappa} - (1 + x_+)^{2 - 2\kappa} x_+\Bigr) I_n \;=\; (1 + x_+)^{2 - 2\kappa} I_n \;\succ\; 0.
     $$
     Writing $J_P(x) = A_0 - B$ with $A_0 := (I_n + X) G^{-\kappa}(I_n + X) \succ 0$ and $B := (1 + x) D^{-1} G^{1 - \kappa} D^{-1} \succ 0$, `v10_all_p_upper_proof.md` Thm 1(2) (Proof L86–95) gives the Hermitian congruence $(U^*)^{-1}(B^{-1} - A_0^{-1}) U^{-1} = \mathcal{D}_P(x) = \frac{1}{g(x)} D^{-\kappa}(T_1 - g(x) T_2) D^{-\kappa} \succ 0$ with invertible $U = -D^2 G^{\kappa - 1}(I_n + X)^{-1}$. Hence $B^{-1} \succ A_0^{-1}$, so $J_P(x) = A_0 - B \succ 0$!
2. **Strict invertibility, $e_0$-eigenvector identity, and Sum Rule (2.4)–(2.5):** On an irreducible RG block, $\sigma_+ I_r - \widehat{E}_r = c_r e_0 e_0^*$, so (2.1) becomes $K_{\mathrm{op}, t}(0) = c_r e_0 e_0^* + D_r^{-\kappa}(A_r - t I_r) J(t)^{-1}(A_r - t I_r) D_r^{-\kappa} \succeq 0$ for every $t \in [0, t_+]$. If $K_{\mathrm{op}, t}(0) w = 0$, then $w_0 = e_0^* w = 0$ and $(A_r - t I_r) D_r^{-\kappa} w = 0$. Setting $u := D_r^{-\kappa} w$ gives $A_r u = t u$ with $u_0 = d_0^{-\kappa} w_0 = 0$; by Theorem 1(3), every eigenvector of $A_r$ (whether $Q_r$ or $X_r$) has $u_0 \neq 0$, forcing $u = 0 \implies w = 0$. Hence $K_{\mathrm{op}, t}(0) \succ 0$ on ALL $[0, t_+]$.
   - For $t \notin \operatorname{spec}(A_r)$, $M(t) := D_r^{-\kappa}(A_r - t I_r) J(t)^{-1}(A_r - t I_r) D_r^{-\kappa} \succ 0$, so Sherman–Morrison gives $c_r F_r(t; 0) = \frac{c_r \Phi_r(t)}{1 + c_r \Phi_r(t)} \in (0, 1)$, where $\Phi_r(t) := \langle e_0, M(t)^{-1} e_0 \rangle = \langle e_0, (A_r - t I_r)^{-1} J(t)(A_r - t I_r)^{-1} e_0 \rangle > 0$.
   - At $t = t_k$, $K_{\mathrm{op}, t_k}(0)(D_r^\kappa u_k) = c_r u_{k, 0} e_0$ (since $d_0 = 1$), so invertibility gives $K_{\mathrm{op}, t_k}(0)^{-1} e_0 = \frac{1}{c_r u_{k, 0}} D_r^\kappa u_k$. Taking the $0$-th entry gives $c_r F_r(t_k; 0) = 1$; summing $|u_{k, 0}|^2 c_r K_{\mathrm{op}, t_k}(0)^{-1} e_0 = \overline{u_{k, 0}} D_r^\kappa u_k$ over $k = 1, \dots, r$ yields $D_r^\kappa \sum_k u_k u_k^* e_0 = D_r^\kappa e_0 = e_0$, proving (2.4).
   - Finally, by block-Schur inversion of $K_{\mathrm{op}, t_k}(0) = \begin{pmatrix} a_r & b_r^* \\ b_r & R_{r, \perp} \end{pmatrix}$, the orthogonal component of $K_{\mathrm{op}, t_k}(0)^{-1} e_0$ is $-F_r(t_k; 0) R_{r, \perp}(t_k)^{-1} b_r(t_k) = -\frac{1}{c_r} R_{r, \perp}(t_k)^{-1} b_r(t_k)$, which equals $\frac{1}{c_r u_{k, 0}} D_{r, \perp}^\kappa u_{k, \perp}$. Multiplying by $c_r u_{k, 0}$, taking squared Euclidean norms, and summing over the orthonormal basis $\{u_k\}$ yields $\sum_{k=1}^r |u_{k, 0}|^2 \|R_{r, \perp}(t_k)^{-1} b_r(t_k)\|_2^2 = \sum_{k=1}^r \|D_{r, \perp}^\kappa u_{k, \perp}\|_2^2 = \operatorname{Tr}(D_{r, \perp}^{2\kappa})$, proving (2.5). $\blacksquare$

### Suite 2 Verification Highlights
- **Complex Hermitian congruences:** Verified on complex $3 \times 3$ non-RG Holden blocks to relative error `2.30e-14` ($p = 7/4$ Dual), `1.14e-15` ($p = 3/2$ Dual), and `1.18e-15` ($p = 4/3$ Primal).
- **All `24` Dual + Primal RG configurations (`r = 2..5` across `7/4, 5/3, 3/2` Dual and `3/2, 7/5, 4/3` Primal):** All inner floor gaps are strictly positive (`>=` `+4.60e-02`), `1sq_res` $\le$ `6.1e-12`, `e0_id_res` $\le$ `1.3e-15`, and `sumrule_err` $\le$ `3.30e-17` (at $r = 5$: `7/4` Dual `sumrule_err` `1.91e-21`, `5/3` Dual `3.56e-20`, `3/2` Dual `1.08e-18`, `3/2` Primal `3.79e-19`, `7/5` Primal `1.52e-18`, `4/3` Primal `2.30e-17`).

---

## 3. Theorem 3: Companion Pencils, Exact Double Zeros, Complex-Pole Pairing, Moore–Osgood $\delta \downarrow 0$ Normality, and Holden Obstruction (Suite 3)

On an irreducible complex Hermitian rank-$r$ RG block in Regime I (Dual) or Regime II (Primal), write $J(z) = A_J - z B_J$ ($A_J, B_J$ Hermitian, $B_J \succ 0$) and define the $2r \times 2r$ Hermitian pencil and monic companion matrix:
$$
\mathcal{A}_{\mathrm{pen}} \;:=\; \begin{pmatrix} c_r e_0 e_0^* & A_r \\ A_r & -A_J \end{pmatrix}, \qquad \mathcal{B}_{\mathrm{pen}} \;:=\; \begin{pmatrix} 0 & I_r \\ I_r & -B_J \end{pmatrix}, \qquad T_{\mathrm{pen}} \;:=\; \mathcal{B}_{\mathrm{pen}}^{-1} \mathcal{A}_{\mathrm{pen}} \;=\; \begin{pmatrix} A_r + c_r B_J e_0 e_0^* & B_J A_r - A_J \\ c_r e_0 e_0^* & A_r \end{pmatrix}. \tag{3.1}
$$

> **Theorem 3 (Companion-Pencil Rational Representation, Double Zeros, Pole Geometry, & Moore–Osgood $\delta \downarrow 0$ Normality — Category I, Suite 3).**
> Let $p \in [4/3, 2)$ and $(D_r, H_r)$ be any irreducible complex Hermitian rank-$r$ RG block ($r \ge 1$) in Regime I (Dual) or Regime II (Primal), with simple eigenvalues $0 < t_1 < \dots < t_r < t_+$ and unit eigenvectors $u_1, \dots, u_r$ of $A_r$.
> 1. **Universal Monic Degree-$(2r, 2r)$ Representation & Exact Double Zeros:** For all $z \in \mathbb{C}$ away from $\operatorname{spec}(T_{\mathrm{pen}})$,
>    $$
>    h_r(z) \;:=\; 1 - c_r F_r(z; 0) \;=\; \frac{1}{1 + c_r \Phi_r(z)} \;=\; \frac{\prod_{k = 1}^r (z - t_k)^2}{\det(z I_{2r} - T_{\mathrm{pen}})}, \tag{3.2}
>    $$
>    where $\det(z I_{2r} - T_{\mathrm{pen}}) = \det J(z) \cdot \det(D_r^\kappa K_{\mathrm{op}, z}(0) D_r^\kappa)$. The only zeros of $h_r$ in $\mathbb{C}$ are exact double zeros at $t_1, \dots, t_r$, with closed-form curvature and strict right-edge positivity:
>    $$
>    h_r(t_k) = h_r'(t_k) = 0, \qquad h_r''(t_k) \;=\; \frac{2}{c_r |u_{k, 0}|^2 \langle u_k, J(t_k) u_k \rangle} \;>\; 0 \quad (k = 1, \dots, r), \qquad h_r(t_+) \;>\; 0. \tag{3.3}
>    $$
> 2. **Zero Real Poles in $(-\infty, t_+]$ & Exact Complex-Pole Pairing Law:**
>    - Every real eigenvalue of $T_{\mathrm{pen}}$ lies strictly in $(t_+, \infty)$; $h_r$ has zero real poles in $(-\infty, t_+]$.
>    - If $z = t + i y$ ($y \neq 0$) is a non-real eigenvalue of $T_{\mathrm{pen}}$ with eigenvector $(\eta, \xi)^T \in \mathbb{C}^{2r} \setminus \{0\}$ (so $(z \mathcal{B}_{\mathrm{pen}} - \mathcal{A}_{\mathrm{pen}})(\eta, \xi)^T = 0$), then $\xi \neq 0$ and, setting $a := \langle \xi, A_J \xi \rangle \in \mathbb{R}$, $b := \langle \xi, B_J \xi \rangle > 0$, and $c_0 := c_r |\eta_0|^2 \ge 0$,
>      $$
>      \langle \eta, \xi \rangle \;=\; \frac{b}{2} \;-\; i\,\frac{a - t b + c_0}{2 y}, \qquad\text{so in particular}\quad \operatorname{Re}\langle \eta, \xi \rangle \;=\; \frac{1}{2}\langle \xi, B_J \xi \rangle \;>\; 0. \tag{3.4}
>      $$
> 3. **Exact All-$\delta$ Resolvent Modulus Bound & Moore–Osgood $\delta \downarrow 0$ Normality Criterion:** For every $t \in [0, t_+]$ and every $\delta > 0$,
>    $$
>    0 \;\le\; c_r F_r(t; 0) - c_r F_r(t; \delta) \;\le\; \frac{\delta}{c_r}\Bigl(1 + \bigl\|R_{r, \perp}(t)^{-1} b_r(t)\bigr\|_2^2\Bigr). \tag{3.5}
>    $$
>    Consequently, for any sequence of irreducible rank-$r_n$ RG blocks with $\inf_n c_{r_n} \ge c_* > 0$ and any subset $E \subseteq [0, t_+]$ on which a uniform `(B2)`-type bound $\sup_n \sup_{t \in E} \|R_{r_n, \perp}(t)^{-1} b_{r_n}(t)\|_2^2 \le M_E < \infty$ holds, along any subsequence where the globally strip-normal family $\{c_{r_n} F_{r_n}(\cdot; \delta)\}$ converges uniformly on $E$ for every rational $\delta > 0$, the $\delta = 0$ sequence converges **uniformly on $E$** to $L_0(t) := \lim_{\delta \downarrow 0} L_\delta(t)$ (with $L_0(t) = 1$ at every accumulation point of $\operatorname{spec}(A_{r_n})$ in $E$), without requiring any uniform lower bound $\lambda_{\min}(K_{\mathrm{op}, t}(0)) \ge \gamma > 0$.
> 4. **Load-Bearing Holden-Equality Obstruction:** Off the rational anchors $p \in \{3/2, 4/3\}$, positivity $K_{\mathrm{op}, t_+}(0) \succeq 0$ fails without Holden equality even on $2 \times 2$ real symmetric blocks satisfying $0 \prec X \prec x_+ I_2$: explicitly, with $\Lambda = 3 \cdot 2^{2\kappa - 1}$, $D = \operatorname{diag}(1, 0.45)$, and $X = U(0.4) \operatorname{diag}(0.995\, x_+, 0.005) U(0.4)^T$ ($U(\theta)$ planar rotation), $\lambda_{\min}(K_{\mathrm{op}, t_+}(0))$ equals `-0.009508` ($p = 7/4$, Dual), `-0.027414` ($p = 5/3$, Dual), and `-0.042358` ($p = 7/5$, Primal).

### Proof of Theorem 3
1. **Companion pencil & double zeros (3.2)–(3.3):** Directly $\mathcal{B}_{\mathrm{pen}}^{-1} = \begin{pmatrix} B_J & I_r \\ I_r & 0 \end{pmatrix}$ and $\det(\mathcal{B}_{\mathrm{pen}}) = (-1)^r$, yielding (3.1). For $z \in \mathbb{C}$ with $\det J(z) \neq 0$, the Schur complement of the $(2, 2)$-block $J(z)$ in $z \mathcal{B}_{\mathrm{pen}} - \mathcal{A}_{\mathrm{pen}} = \begin{pmatrix} -c_r e_0 e_0^* & z I_r - A_r \\ z I_r - A_r & J(z) \end{pmatrix}$ gives
   $$
   \det(z I_{2r} - T_{\mathrm{pen}}) \;=\; (-1)^r \det(z \mathcal{B}_{\mathrm{pen}} - \mathcal{A}_{\mathrm{pen}}) \;=\; \det J(z) \cdot \det\Bigl(c_r e_0 e_0^* + (A_r - z I_r) J(z)^{-1} (A_r - z I_r)\Bigr),
   $$
   which equals $\det J(z) \cdot \det(D_r^\kappa K_{\mathrm{op}, z}(0) D_r^\kappa)$ (since $D_r^\kappa e_0 = e_0$). For $z \notin \operatorname{spec}(A_r)$, writing $M(z) := (A_r - z I_r) J(z)^{-1} (A_r - z I_r)$ and applying the Matrix Determinant Lemma yields
   $$
   \det(z I_{2r} - T_{\mathrm{pen}}) \;=\; \det J(z) \cdot \frac{\det(z I_r - A_r)^2}{\det J(z)}\bigl(1 + c_r \Phi_r(z)\bigr) \;=\; \prod_{k = 1}^r (z - t_k)^2 \cdot \bigl(1 + c_r \Phi_r(z)\bigr),
   $$
   while Sherman–Morrison gives $h_r(z) = 1 - c_r F_r(z; 0) = (1 + c_r \Phi_r(z))^{-1}$, proving (3.2) as rational functions on $\mathbb{C}$. At every $t_k \in \operatorname{spec}(A_r)$, Theorem 2(1)–(2) gives $J(t_k) \succ 0$ and $K_{\mathrm{op}, t_k}(0) \succ 0$, so $\det(t_k I_{2r} - T_{\mathrm{pen}}) > 0$ never cancels the double zero $(z - t_k)^2$. Near $z = t_k$, $\Phi_r(z) = |u_{k, 0}|^2 \langle u_k, J(t_k) u_k \rangle (z - t_k)^{-2} + O((z - t_k)^{-1})$, so $h_r(z) = \frac{(z - t_k)^2}{c_r |u_{k, 0}|^2 \langle u_k, J(t_k) u_k \rangle} + O((z - t_k)^3)$, yielding (3.3); at $t_+$, $t_+ \notin \operatorname{spec}(A_r)$ by Theorem 1(1) and $\det(t_+ I_{2r} - T_{\mathrm{pen}}) > 0$, so $h_r(t_+) > 0$.
2. **Real-pole exclusion & complex-pole pairing (3.4):** Since $B_J \succ 0$ and $J(t_+) \succ 0$ (Theorem 2(1)), every real $t \le t_+$ satisfies $J(t) = J(t_+) + (t_+ - t) B_J \succeq J(t_+) \succ 0$. Hence by the same kernel argument as Theorem 2(2), $D_r^\kappa K_{\mathrm{op}, t}(0) D_r^\kappa = c_r e_0 e_0^* + (A_r - t I_r) J(t)^{-1} (A_r - t I_r) \succ 0$ on $(-\infty, t_+]$, so $\det(t I_{2r} - T_{\mathrm{pen}}) > 0$ for all $t \in (-\infty, t_+]$. Now let $z = t + i y$ ($y \neq 0$) satisfy $(z \mathcal{B}_{\mathrm{pen}} - \mathcal{A}_{\mathrm{pen}})(\eta, \xi)^T = 0$, i.e.,
   $$
   (z I_r - A_r)\xi = c_r \eta_0 e_0, \qquad (z I_r - A_r)\eta + (A_J - z B_J)\xi = 0.
   $$
   If $\xi = 0$, the second equation gives $A_r \eta = z \eta$ with non-real $z$, impossible for Hermitian $A_r$; thus $\xi \neq 0$ and $b = \langle \xi, B_J \xi \rangle > 0$. Taking $\langle \eta, \cdot \rangle$ of the first equation gives $z \langle \eta, \xi \rangle - \langle \eta, A_r \xi \rangle = c_0$, while conjugating $\langle \xi, \cdot \rangle$ of the second equation gives $\bar{z}\langle \eta, \xi \rangle - \langle \eta, A_r \xi \rangle + a - \bar{z} b = 0$. Subtracting yields $2 i y \langle \eta, \xi \rangle = (a - t b + c_0) + i y b$; dividing by $2 i y$ proves (3.4).
3. **Resolvent modulus bound & Moore–Osgood upgrade (3.5):** Since $K_0 := K_{\mathrm{op}, t}(0) \succ 0$ commutes with $K_\delta := K_0 + \delta I_r \succ K_0$, the first resolvent identity yields
   $$
   0 \;\preceq\; K_0^{-1} - K_\delta^{-1} \;=\; \delta\, K_0^{-1/2} K_\delta^{-1} K_0^{-1/2} \;\preceq\; \delta\, K_0^{-2}.
   $$
   Evaluating on $e_0$ gives $0 \le F_r(t; 0) - F_r(t; \delta) \le \delta \|K_0^{-1} e_0\|_2^2$. By block-Schur inversion of $K_0$, $K_0^{-1} e_0 = F_r(t; 0)\begin{pmatrix} 1 \\ -R_{r, \perp}(t)^{-1} b_r(t) \end{pmatrix}$, and $0 < c_r F_r(t; 0) \le 1$ on $[0, t_+]$ (Theorem 2(2)), so
   $$
   c_r\bigl(F_r(t; 0) - F_r(t; \delta)\bigr) \;\le\; c_r \delta F_r(t; 0)^2\Bigl(1 + \bigl\|R_{r, \perp}(t)^{-1} b_r(t)\bigr\|_2^2\Bigr) \;\le\; \frac{\delta}{c_r}\Bigl(1 + \bigl\|R_{r, \perp}(t)^{-1} b_r(t)\bigr\|_2^2\Bigr),
   $$
   proving (3.5). Given $\sup_n \sup_{t \in E} \|R_{r_n, \perp}(t)^{-1} b_{r_n}(t)\|_2^2 \le M_E$ and $\inf_n c_{r_n} \ge c_* > 0$, let $\varepsilon > 0$, choose rational $\delta > 0$ with $\frac{\delta}{c_*}(1 + M_E) < \varepsilon/3$, and choose $N$ such that $\sup_{t \in E} |c_{r_n} F_{r_n}(t; \delta) - c_{r_m} F_{r_m}(t; \delta)| < \varepsilon/3$ for all $n, m \ge N$; the triangle inequality yields $\sup_{t \in E} |c_{r_n} F_{r_n}(t; 0) - c_{r_m} F_{r_m}(t; 0)| < \varepsilon$, giving uniform convergence on $E$ to $L_0 = \lim_{\delta \downarrow 0} L_\delta$. If $t_{k_n} \in \operatorname{spec}(A_{r_n}) \cap E$ converges to $t_* \in E$, uniform convergence and continuity (from $L_\delta$ continuous on $E$ and $|L_0 - L_\delta| \le \frac{\delta}{c_*}(1 + M_E)$) give $L_0(t_*) = \lim_{n \to \infty} c_{r_n} F_{r_n}(t_{k_n}; 0) = 1$.
4. **Non-Holden obstruction:** Direct evaluation of the explicit $2 \times 2$ blocks in Suite 3. $\blacksquare$

### Suite 3 Verification Highlights
Across all `20` Dual/Primal configurations ($p \in \{7/4, 5/3, 3/2\}$ Dual and $\{7/5, 4/3\}$ Primal, $r \in \{2, 3, 4, 5\}$), every companion-pencil identity, exact $h_r''(t_k)$ check, complex-pole pairing identity, real-pole exclusion (`minR/t+ > 1`), and Moore–Osgood bound passes to machine precision (`r = 5` summary below):

| Anchor $p$ | Mode | $r$ | `pen_err` | `h(tk)` | `h''_err` | `h(t+)` | `minR/t+` | `minRe/t+` | `pair_err` | `MO_rat` ($\le 1$) | `sup\|\|R^-1b\|\|^2` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `7/4` | `DUAL` | `5` | `2.8e-15` | `2.2e-16` | `8.9e-15` | `5.3218e-10` | `inf` | `+1.9756` | `4.6e-15` | `0.999853` | `0.001169` |
| `5/3` | `DUAL` | `5` | `4.7e-15` | `4.4e-16` | `5.2e-15` | `7.5040e-08` | `25.0529` | `+1.5147` | `5.6e-15` | `0.999838` | `0.007643` |
| `3/2` | `DUAL` | `5` | `5.4e-15` | `4.4e-16` | `1.8e-14` | `1.5306e-05` | `9.1908` | `+1.1827` | `1.0e-14` | `0.999790` | `0.069189` |
| `7/5` | `PRI` | `5` | `7.3e-15` | `6.7e-16` | `1.1e-14` | `1.7322e-04` | `inf` | `-2.1494` | `1.8e-15` | `0.999741` | `0.223725` |
| `4/3` | `PRI` | `5` | `3.3e-15` | `1.2e-15` | `1.8e-14` | `4.5639e-04` | `inf` | `-1.5104` | `3.3e-15` | `0.999691` | `0.362704` |

Notice the geometric dichotomy of complex poles: in Regime I Dual, all $2r$ poles empirically lie in the open half-plane $\operatorname{Re}(z) > t_+$, whereas in Regime II Primal a complex conjugate pair lies in $\operatorname{Re}(z) < 0$ (consistent with (3.4), which constrains only $\operatorname{Re}\langle \eta, \xi \rangle = \frac{b}{2} > 0$, while real poles are strictly excluded from $(-\infty, t_+]$). Meanwhile, `sup||R^-1b||^2` stabilizes smoothly well below $1$ across all five anchors at $m = 2$, even as $\lambda_{\min}(K_{\mathrm{op}, t_+}(0)) \downarrow 0$.

---

## 4. Theorem 4: Right-Edge Operator Dominance, Universal $\operatorname{Tr}(D_r^{2\kappa - 1})$ Bounds, and the $\mathcal{S}_{2\kappa}(\ell^2)$ Continuum Compactness Bridge (Suite 4)

Let $\mu_r := \sum_{k=1}^r |u_{k, 0}|^2 \delta_{q_k}$ and $\nu_r := \sum_{k=1}^r |v_{k, 0}|^2 \delta_{x_k}$ denote the spectral measures of $Q_r$ and $X_r$ at $e_0$ on an irreducible rank-$r$ RG block $(D_r, H_r)$.

> **Theorem 4 (Right-Edge Operator Dominance, Universal Trace Bounds, & $\mathcal{S}_{2\kappa}(\ell^2)$ Continuum Passage — Category I, Suite 4).**
> Let $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and $\Lambda > 2^{2\kappa - 1}$.
> 1. **Universal Right-Edge Operator Dominance & Exact Rational Anchor Collapses:** On every complex Hermitian Holden block $(D, H) \in \mathcal{H}_p(\Lambda)$ satisfying $0 \prec X \prec x_+ I_n$ (in particular every irreducible block of size $n \ge 2$ by Theorem 1(1), and every irreducible rank-$r$ RG block for all $r \ge 1$, where additionally $K_{\mathrm{op}, t_+}(0) \succ 0$ by Theorem 2(2)):
>    - *Regime I ($p \in [3/2, 2)$, $\kappa \in (1, 3/2]$):*
>      $$
>      K_{\mathrm{op}, \sqrt{x_+}}^{(D)}(0) \;\preceq\; \sqrt{x_+}\bigl(x_+^{\kappa - 1/2} I_n - Y\bigr), \tag{4.1}
>      $$
>      with exact closed-form rational collapse at $p = 3/2$ ($\kappa = 3/2$, $Y = X$, strictly positive definite without Charge):
>      $$
>      0 \;\prec\; K_{\mathrm{op}, \sqrt{x_+}}^{(D)}(0) \;=\; x_+^{3/2}(x_+ I_n - X)^2\bigl((1 + x_+) I_n + x_+(x_+ I_n - X)\bigr)^{-1} \;\preceq\; \frac{x_+^{3/2}}{1 + x_+}(x_+ I_n - X)^2. \tag{4.2}
>      $$
>    - *Regime II ($p \in [4/3, 3/2]$, $\kappa \in [3/2, 2]$):*
>      $$
>      K_{\mathrm{op}, x_+}^{(P)}(0) \;\preceq\; x_+\bigl(x_+^{\kappa - 1} I_n - Z\bigr), \tag{4.3}
>      $$
>      with exact closed-form rational collapse at $p = 4/3$ ($\kappa = 2$, $Z = X$, strictly positive definite without Charge):
>      $$
>      0 \;\prec\; K_{\mathrm{op}, x_+}^{(P)}(0) \;=\; \frac{x_+^2}{(1 + x_+)^2}(x_+ I_n - X)^2\bigl(I_n - g_+(I_n + X)\bigr)^{-1} \;\preceq\; \frac{x_+^2}{1 + x_+}(x_+ I_n - X)^2. \tag{4.4}
>      $$
>    - On every irreducible rank-$r$ RG block, inverting (4.1)–(4.4) and applying $F_r(t_+; 0) < c_r^{-1}$ yields unconditionally
>      $$
>      \bigl\langle e_0,\, (x_+^{\kappa - 1/2} I_r - Y_r)^{-1} e_0 \bigr\rangle \;\le\; \frac{\sqrt{x_+}}{c_r} \;\;(\text{Regime I}), \qquad \bigl\langle e_0,\, (x_+^{\kappa - 1} I_r - Z_r)^{-1} e_0 \bigr\rangle \;\le\; \frac{x_+}{c_r} \;\;(\text{Regime II}), \tag{4.5}
>      $$
>      and at both rational anchors $p \in \{3/2, 4/3\}$,
>      $$
>      \int_{[0, x_+)} \frac{d\nu_r(x)}{x_+ - x} \;\le\; \frac{x_+^{\kappa - 1}}{c_r}, \qquad \int_{[0, x_+)} \frac{d\nu_r(x)}{(x_+ - x)^2} \;\le\; \frac{x_+^\kappa}{(1 + x_+) c_r}. \tag{4.6}
>      $$
> 2. **Universal All-$p \in [4/3, 2)$ $\operatorname{Tr}(D_r^{2\kappa - 1})$ Spectral-Integral Upper Bounds & Unconditional Anchor Closure:** On every irreducible complex Hermitian rank-$r$ RG block across all $p \in [4/3, 2)$,
>    $$
>    \operatorname{Tr}(D_r^{2\kappa - 1}) \;\le\; \frac{c_r}{x_+^{\kappa - 1}} \int_{[0, \sqrt{x_+})} \frac{d\mu_r(q)}{x_+ - \max(q^2, 1)} \;\le\; \frac{c_r \sqrt{x_+}}{\sigma_+} \int_{[0, \sqrt{x_+})} \frac{d\mu_r(q)}{\sqrt{x_+} - q}, \tag{4.7}
>    $$
>    $$
>    \operatorname{Tr}(D_r^{2\kappa - 1}) \;\le\; \frac{c_r(x_+^2 - 1)}{\sigma_+} \int_{[0, x_+)} \frac{d\nu_r(x)}{x_+^2 - \max(x^2, 1)} \;\le\; \frac{c_r x_+}{\sigma_+} \int_{[0, x_+)} \frac{d\nu_r(x)}{x_+ - x}. \tag{4.8}
>    $$
>    In particular, at both rational anchors $p = 3/2$ and $p = 4/3$, combining (4.6) and (4.8) cancels $c_r$ identically and yields the **unconditional $r$- and $m$-independent trace bounds**
>    $$
>    \operatorname{Tr}(D_r^2) \;\le\; \frac{x_+(\Lambda_r)}{x_+(\Lambda_r) - 1} \quad (p = 3/2), \qquad \operatorname{Tr}(D_r^3) \;\le\; \frac{x_+(\Lambda_r)}{x_+(\Lambda_r) - 1} \quad (p = 4/3). \tag{4.9}
>    $$
> 3. **Strong $\mathcal{S}_{2\kappa}(\ell^2)$ Compactness, Zero Mass Escape, & Continuum RG Equation Passage:** Let $(D_n, H_n, \Lambda_n)$ be a sequence of irreducible rank-$r_n$ RG blocks (zero-padded onto $\ell^2(\mathbb{N}_0)$ with $1 = d_{n, 0} \ge d_{n, 1} \ge \dots \ge d_{n, r_n - 1} > 0$) at fixed $p \in [4/3, 2)$ and $m > 1$, satisfying:
>    - **(H1)** $\Lambda_n \in [\Lambda_*, \Lambda^*] \subset (2^{2\kappa - 1}, \infty)$;
>    - **(H2)** $\sup_n \operatorname{Tr}(D_n^s) \le C_s < \infty$ for some $s \in (0, 2\kappa)$ (which holds **unconditionally** at $p \in \{3/2, 4/3\}$ with $s = 2\kappa - 1$ and $C_{2\kappa - 1} = \frac{x_+(\Lambda_*)}{x_+(\Lambda_*) - 1}$ by (4.9), and on $p \in (4/3, 2) \setminus \{3/2\}$ is implied by any uniform first-moment edge bound $\sup_n \int \frac{d\mu_n}{\sqrt{x_+} - q} < \infty$ or $\sup_n \int \frac{d\nu_n}{x_+ - x} < \infty$, or by $K_{\mathrm{op}, t_+}(0) \preceq C(t_+ I - A_n)$).
>
>    Then $d_{n, k} \le (C_s - 1)^{1/s} k^{-1/s}$ for all $n$ and $k \ge 1$, and along a subsequence $\Lambda_n \to \Lambda_\infty \in [\Lambda_*, \Lambda^*]$, $c_n \to c_\infty = \frac{m}{m - 1}\sigma_+(\Lambda_\infty)$, $X_n \xrightarrow{\mathrm{WOT}} X_\infty$ ($0 \preceq X_\infty \preceq x_+(\Lambda_\infty) I$), and with $H_\infty := D_\infty^{1/2} X_\infty D_\infty^{1/2}$, $M_\infty := D_\infty + H_\infty$, $G_\infty := D_\infty X_\infty D_\infty$:
>    $$
>    \|D_n - D_\infty\|_{\mathcal{S}_{2\kappa}} \to 0, \qquad \|H_n - H_\infty\|_{\mathcal{S}_{2\kappa}} \to 0, \qquad \|M_n - M_\infty\|_{\mathcal{S}_{2\kappa}} \to 0, \qquad \|G_n - G_\infty\|_{\mathcal{S}_\kappa} \to 0; \tag{4.10}
>    $$
>    both continuum RG equations hold exactly in $\mathcal{B}(\ell^2)$ (and Charge holds in $\mathcal{S}_1(\ell^2)$):
>    $$
>    M_\infty^{2\kappa - 1} \;=\; \Lambda_\infty\, D_\infty^{1/2}\, G_\infty^{\kappa - 1}\, D_\infty^{1/2}, \qquad G_\infty^\kappa - D_\infty G_\infty^{\kappa - 1} D_\infty \;=\; \sigma_+(\Lambda_\infty)\, D_\infty^{2\kappa} - c_\infty\, e_0 e_0^*, \tag{4.11}
>    $$
>    the limit is strictly nontrivial ($d_{\infty, 0} = 1$, $H_\infty \neq 0$, $G_\infty \neq 0$), and **zero mass escapes** across all trace invariants:
>    $$
>    \operatorname{Tr}(D_n^{2\kappa}) \to \operatorname{Tr}(D_\infty^{2\kappa}), \qquad \operatorname{Tr}(M_n^{2\kappa}) \to \operatorname{Tr}(M_\infty^{2\kappa}), \qquad \operatorname{Tr}(G_n^\kappa) \to \operatorname{Tr}(G_\infty^\kappa). \tag{4.12}
>    $$

### Proof of Theorem 4
1. **Right-edge operator dominance (4.1)–(4.6):** By Theorem 2(1), in Regime I $\Lambda W_1^{-1} - \sqrt{x_+} P \succeq x_+^{1 - \kappa} I_n$, so inverting gives $(\Lambda W_1^{-1} - \sqrt{x_+} P)^{-1} \preceq x_+^{\kappa - 1} I_n$ and hence $K_{\mathrm{op}, \sqrt{x_+}}^{(D)}(0) = \sigma_+ I_n - \sqrt{x_+} Y + (\Lambda W_1^{-1} - \sqrt{x_+} P)^{-1} \preceq (\sigma_+ + x_+^{\kappa - 1}) I_n - \sqrt{x_+} Y = \sqrt{x_+}(x_+^{\kappa - 1/2} I_n - Y)$, proving (4.1). Identically, in Regime II $T_1 - g_+ T_2 \succeq (1 + x_+)^{2 - 2\kappa} I_n$ gives $g_+(T_1 - g_+ T_2)^{-1} \preceq g_+(1 + x_+)^{2\kappa - 2} I_n = x_+^{\kappa - 1} I_n$, hence $K_{\mathrm{op}, x_+}^{(P)}(0) \preceq (\sigma_+ + x_+^{\kappa - 1}) I_n - x_+ Z = x_+(x_+^{\kappa - 1} I_n - Z)$, proving (4.3).
   - At $p = 3/2$ ($\kappa = 3/2$), $Y = X$, $P = I_n$, $W_1^{-1} = (I_n + X)^{-1}$, and $\Lambda = (1 + x_+)^2 x_+^{-1/2}$; simplifying $\Lambda - \sqrt{x_+}(1 + x) = x_+^{-1/2}(1 + x_+ + x_+(x_+ - x))$ yields
     $$
     (x_+^{3/2} - x_+^{1/2}) - x_+^{1/2} x + \frac{x_+^{1/2}(1 + x)}{1 + x_+ + x_+(x_+ - x)} \;=\; \frac{x_+^{3/2}(x_+ - x)^2}{1 + x_+ + x_+(x_+ - x)} \;\le\; \frac{x_+^{3/2}}{1 + x_+}(x_+ - x)^2
     $$
     for all $x \in [0, x_+]$, proving (4.2) by functional calculus of $X$.
   - At $p = 4/3$ ($\kappa = 2$), $Z = X$, $T_1 = (I_n + X)^{-1}$, $T_2 = I_n$, and $g_+ = \frac{x_+}{(1 + x_+)^2}$; simplifying $\frac{g_+(1 + x)}{1 - g_+(1 + x)} - x_+ = -\frac{x_+(x_+ - x)}{(1 + x_+)(1 - g_+(1 + x))}$ yields
     $$
     x_+(x_+ - x) - \frac{x_+(x_+ - x)}{(1 + x_+)(1 - g_+(1 + x))} \;=\; \frac{x_+^2(x_+ - x)^2}{(1 + x_+)^2(1 - g_+(1 + x))} \;\le\; \frac{x_+^2}{1 + x_+}(x_+ - x)^2
     $$
     (since $1 - g_+(1 + x) \ge 1 - g_+(1 + x_+) = \frac{1}{1 + x_+}$ on $[0, x_+]$), proving (4.4). Inverting (4.1)–(4.4) on an irreducible RG block (where $K_{\mathrm{op}, t_+}(0) \succ 0$ by Theorem 2(2)) and testing on $e_0$ with $F_r(t_+; 0) < c_r^{-1}$ yields (4.5)–(4.6).
2. **Universal trace bounds (4.7)–(4.9):** Dividing (1.4) by $x_+^{\kappa - 1}(x_+ - \max(q_k^2, 1)) > 0$ and summing over an orthonormal eigenbasis $\{u_k\}$ of $Q_r$ gives the first inequality of (4.7); dividing (1.5) by $\sigma_+ \frac{x_+^2 - \max(x_k^2, 1)}{x_+^2 - 1} > 0$ and summing over $\{v_k\}$ of $X_r$ gives the first inequality of (4.8). For the second inequalities, verify for every $x_+ > 1$:
   - For $q \in [0, \sqrt{x_+})$: if $q \le 1$, $\frac{\sqrt{x_+}}{\sqrt{x_+} - q} \ge 1 \implies \frac{1}{x_+ - 1} \le \frac{\sqrt{x_+}}{(x_+ - 1)(\sqrt{x_+} - q)}$; if $q \in (1, \sqrt{x_+})$, $(x_+ - 1) - \sqrt{x_+}(\sqrt{x_+} + q) = -1 - \sqrt{x_+} q < 0 \implies \frac{1}{x_+ - q^2} < \frac{\sqrt{x_+}}{(x_+ - 1)(\sqrt{x_+} - q)}$. Multiplying by $\frac{c_r}{x_+^{\kappa - 1}}$ and using $x_+^{\kappa - 1}(x_+ - 1) = \sigma_+$ yields (4.7).
   - For $x \in [0, x_+)$: if $x \le 1$, $\frac{x_+}{x_+ - x} \ge 1 \implies \frac{1}{x_+^2 - 1} \le \frac{x_+}{(x_+^2 - 1)(x_+ - x)}$; if $x \in (1, x_+)$, $(x_+^2 - 1) - x_+(x_+ + x) = -1 - x_+ x < 0 \implies \frac{1}{x_+^2 - x^2} < \frac{x_+}{(x_+^2 - 1)(x_+ - x)}$. Multiplying by $\frac{c_r(x_+^2 - 1)}{\sigma_+}$ cancels $(x_+^2 - 1)$ and yields (4.8).
   - At $p \in \{3/2, 4/3\}$, substituting (4.6) into (4.8) yields $\operatorname{Tr}(D_r^{2\kappa - 1}) \le \frac{c_r x_+}{\sigma_+} \cdot \frac{x_+^{\kappa - 1}}{c_r} = \frac{x_+^\kappa}{x_+^\kappa - x_+^{\kappa - 1}} = \frac{x_+}{x_+ - 1}$, proving (4.9).
3. **Strong $\mathcal{S}_{2\kappa}(\ell^2)$ compactness & continuum passage (4.10)–(4.12):**
   - *Uniform tail & $\mathcal{S}_{2\kappa}$ convergence of $D_n$:* By monotonicity $1 = d_{n, 0} \ge d_{n, 1} \ge \dots \ge 0$, for every $k \ge 1$, $k d_{n, k}^s \le \sum_{j = 1}^k d_{n, j}^s \le \operatorname{Tr}(D_n^s) - 1 \le C_s - 1$, so $d_{n, k} \le (C_s - 1)^{1/s} k^{-1/s}$. Since $\frac{2\kappa}{s} > 1$, the dominating sequence $a_k := (C_s - 1)^{2\kappa / s} k^{-2\kappa / s}$ lies in $\ell^1(\mathbb{N}_{\ge 1})$. By (H1), $x_+(\Lambda_n) \le x^* := x_+(\Lambda^*) < \infty$, so $\|X_n\|_{\mathrm{op}} \le x^*$. Passing to a subsequence via Cantor diagonalization and Banach–Alaoglu on the closed operator-norm ball of radius $x^*$ in $\mathcal{B}(\ell^2)$, we obtain $\Lambda_n \to \Lambda_\infty \in [\Lambda_*, \Lambda^*]$, $c_n \to c_\infty = \frac{m}{m - 1}\sigma_+(\Lambda_\infty)$, $d_{n, k} \to d_{\infty, k}$ for every $k \ge 0$ ($d_{\infty, 0} = 1$, $d_{\infty, k} \le (C_s - 1)^{1/s} k^{-1/s}$), and $X_n \xrightarrow{\mathrm{WOT}} X_\infty$ with $0 \preceq X_\infty \preceq x_+(\Lambda_\infty) I$. Dominated convergence with $2^{2\kappa} a_k \in \ell^1$ gives $\|D_n - D_\infty\|_{\mathcal{S}_{2\kappa}}^{2\kappa} = \sum_{k=0}^\infty |d_{n, k} - d_{\infty, k}|^{2\kappa} \to 0$. Since $|\sqrt{a} - \sqrt{b}|^2 \le |a - b|$ for all $a, b \ge 0$, we also have $\|D_n^{1/2} - D_\infty^{1/2}\|_{\mathcal{S}_{4\kappa}}^{4\kappa} \le \|D_n - D_\infty\|_{\mathcal{S}_{2\kappa}}^{2\kappa} \to 0$.
   - *Strong Schatten convergence of $H_n, M_n, G_n$:* Decompose
     $$
     H_n - H_\infty \;=\; (D_n^{1/2} - D_\infty^{1/2}) X_n D_n^{1/2} + D_\infty^{1/2} X_n (D_n^{1/2} - D_\infty^{1/2}) + D_\infty^{1/2}(X_n - X_\infty) D_\infty^{1/2}.
     $$
     By Schatten Hölder ($\|A B C\|_{\mathcal{S}_{2\kappa}} \le \|A\|_{\mathcal{S}_{4\kappa}} \|B\|_{\mathrm{op}} \|C\|_{\mathcal{S}_{4\kappa}}$), the first two terms converge to $0$ in $\mathcal{S}_{2\kappa}$. For the third term, let $P_N$ project onto $\operatorname{span}\{e_0, \dots, e_{N-1}\}$ and $Q_N := I - P_N$; then
     $$
     \bigl\|D_\infty^{1/2}(X_n - X_\infty) D_\infty^{1/2}\bigr\|_{\mathcal{S}_{2\kappa}} \;\le\; \bigl\|P_N D_\infty^{1/2}(X_n - X_\infty) D_\infty^{1/2} P_N\bigr\|_{\mathcal{S}_{2\kappa}} + 4 x^* \|Q_N D_\infty^{1/2}\|_{\mathcal{S}_{4\kappa}} \|D_\infty^{1/2}\|_{\mathcal{S}_{4\kappa}}.
     $$
     Because $D_\infty^{1/2} \in \mathcal{S}_{4\kappa}$, the second term can be made $< \varepsilon/2$ by choosing $N$ large, after which the $N \times N$ finite-rank first term converges entrywise (hence in $\mathcal{S}_{2\kappa}$) to $0$ as $n \to \infty$ by WOT convergence $X_n \xrightarrow{\mathrm{WOT}} X_\infty$. Thus $\|H_n - H_\infty\|_{\mathcal{S}_{2\kappa}} \to 0$, and hence $\|M_n - M_\infty\|_{\mathcal{S}_{2\kappa}} \to 0$. The identical 3-term argument with $G_n = D_n X_n D_n$ and $D_n \to D_\infty$ in $\mathcal{S}_{2\kappa}$ yields $\|G_n - G_\infty\|_{\mathcal{S}_\kappa} \to 0$, proving (4.10).
   - *Continuum RG equations & zero mass escape (4.11)–(4.12):* From (4.10), $D_n, H_n, M_n, G_n$ converge in operator norm to $D_\infty, H_\infty, M_\infty, G_\infty$, all bounded in spectrum by $[0, R]$ with $R := (1 + x^*)^2$. Because $\kappa > 1$, the continuous functions $t \mapsto t^{2\kappa - 1}, t^{\kappa - 1}, t^\kappa, t^{2\kappa}$ vanish at $0$ and are uniformly approximable on $[0, R]$ by polynomials without constant term; hence $M_n^{2\kappa - 1} \to M_\infty^{2\kappa - 1}$, $G_n^{\kappa - 1} \to G_\infty^{\kappa - 1}$, $G_n^\kappa \to G_\infty^\kappa$, and $D_n^{2\kappa} \to D_\infty^{2\kappa}$ in operator norm. Passing both Holden and Charge equations to the operator-norm limit yields (4.11) immediately. By three-factor Schatten Hölder ($\frac{1}{2\kappa} + \frac{\kappa - 1}{\kappa} + \frac{1}{2\kappa} = 1$, using $D_\infty \in \mathcal{S}_{2\kappa}$ and $G_\infty^{\kappa - 1} \in \mathcal{S}_{\kappa / (\kappa - 1)}$), $D_\infty G_\infty^{\kappa - 1} D_\infty \in \mathcal{S}_1$, and every other term of the continuum Charge equation lies in $\mathcal{S}_1$, so Charge holds in $\mathcal{S}_1(\ell^2)$. Continuity of the Schatten norms in (4.10) directly gives $\operatorname{Tr}(D_n^{2\kappa}) = \|D_n\|_{\mathcal{S}_{2\kappa}}^{2\kappa} \to \operatorname{Tr}(D_\infty^{2\kappa})$, $\operatorname{Tr}(M_n^{2\kappa}) = \|M_n\|_{\mathcal{S}_{2\kappa}}^{2\kappa} \to \operatorname{Tr}(M_\infty^{2\kappa})$, and $\operatorname{Tr}(G_n^\kappa) = \|G_n\|_{\mathcal{S}_\kappa}^\kappa \to \operatorname{Tr}(G_\infty^\kappa)$, proving (4.12). Finally, $d_{\infty, 0} = 1$, and $H_\infty = 0$ would imply $G_\infty = 0$, reducing the $(0, 0)$ entry of continuum Charge to $0 = \sigma_+(\Lambda_\infty) - c_\infty = -\frac{\sigma_+(\Lambda_\infty)}{m - 1} < 0$, contradiction; hence $H_\infty \neq 0$ and $G_\infty \neq 0$. $\blacksquare$

### Suite 4 Verification Highlights
1. **Right-edge dominance & trace bounds (`r = 5` summary at $m = 2$, all `20` blocks verified):**

| Anchor $p$ | Mode | $r$ | `dom_min_eig` ($\ge 0$) | `res_bound_rat` ($\le 1$) | `Tr(D^(2k-1))` | `Q_tr_ub` | `X_tr_ub` | `anchor_ub` ($\frac{x_+}{x_+ - 1}$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `7/4` | `DUAL` | `5` | `+4.6843e-01` | `0.496179` | `1.000239` | `2.072477` | `2.003095` | `--` |
| `5/3` | `DUAL` | `5` | `+4.0377e-01` | `0.462166` | `1.001216` | `2.194490` | `2.018838` | `--` |
| `3/2` | `DUAL` | `5` | `+2.9691e-01` | `0.380177` | `1.005826` | `2.653257` | `2.139637` | `5.628003` |
| `7/5` | `PRI` | `5` | `+2.0575e-01` | `0.375767` | `1.009634` | `3.143595` | `2.318580` | `--` |
| `4/3` | `PRI` | `5` | `+1.9892e-01` | `0.313057` | `1.012301` | `3.638897` | `2.522957` | `8.059096` |

- **$m$-independence sweep (`r = 4`, $m \in \{2, 10, 50\}$):** At $p = 3/2$: `1.00582` $\le$ `5.62800` ($m = 2$), `1.00086` $\le$ `1.98440` ($m = 10$), `1.00009` $\le$ `1.40452` ($m = 50$); at $p = 4/3$: `1.01229` $\le$ `8.05910` ($m = 2$), `1.00275` $\le$ `2.59836` ($m = 10$), `1.00049` $\le$ `1.70622` ($m = 50$).

2. **Stabilization, bounded `K(t+)/(t+I - A)`, and honest right-edge coercivity decay (`r = 2..5`):**

| Anchor $p$ | `Tr(D)` ($r = 5$) | `Tr(D^k)` ($r = 5$) | `Tr(D_perp^2k)` ($r = 5$) | `rho_r` ($r = 5$) | `K(t+)/(t+I-A)` ($r = 2 \to 5$) | `lam_min K(t+)` ($r = 2 \to 5$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `7/4` | `1.00194822` | `1.00068166` | `4.580578e-07` | `4.5806e-07` | `0.634528` $\to$ `0.653132` | `6.350057e-01` $\to$ `2.953262e-01` |
| `5/3` | `1.01187023` | `1.00377239` | `1.365040e-05` | `1.3650e-05` | `0.608706` $\to$ `0.625872` | `5.164421e-01` $\to$ `1.684017e-01` |
| `3/2` | `1.09067981` | `1.02214359` | `4.291998e-04` | `4.2920e-04` | `0.582880` $\to$ `0.583339` | `3.036186e-01` $\to$ `5.147295e-02` |
| `7/5` | `1.21290450` | `1.04207654` | `1.441054e-03` | `1.4411e-03` | `0.428034` $\to$ `0.450692` | `2.417674e-01` $\to$ `3.093021e-02` |
| `4/3` | `1.35486578` | `1.05934247` | `2.715454e-03` | `2.7155e-03` | `0.399355` $\to$ `0.412477` | `1.911372e-01` $\to$ `2.036859e-02` |

3. **Non-Holden bridge obstruction:** On $D = \operatorname{diag}(1, 10^{-2}, \dots, 10^{-2(n-1)})$ and $X = I_n - 10^{-4}(10^{-3} I_n + \mathbf{1}\mathbf{1}^T)$ ($0 \prec X \prec I_n$, non-Holden), $\lambda_{\max}\bigl((I_n - Q)^{-1/2}(I_n - D^{-\theta} G^\theta D^{-\theta})(I_n - Q)^{-1/2}\bigr)$ grows with dimension $n$: at $\theta = 0.75$ from `1.7792` ($n = 2$) to `2.0393` ($n = 4$), and at $\theta = 1.00$ from `3.3375` ($n = 2$) to `6.1160` ($n = 4$). Thus upgrading (4.5) into a uniform $r$-independent bound on (4.7)–(4.8) for $p \in (4/3, 2) \setminus \{3/2\}$ genuinely requires Holden / RG structure.
