# Open Problem MI-20 (Version 8 — Mission 4): Multi-Square & Polynomial Schur-Complement Operator Certificates, 9 Zero-Float 50-Digit `mpmath.iv` World Records at $p \in \{7/4, 5/4, 6/5\}$, 8-Anchor Global Envelope, and SBEC Stress Test

**Author:** `rational-p-certifier` (deliverable for Version 8 Mission 4, `#203` Item 4 / `#206` Item 3 / `#235`)  
**Verification Script:** `scratch/v8_multi_p_breakthrough.py` (`2,645` lines, `113,926` bytes, SHA-256 `699b058566512eccb1ec115eaac807399cbabf6bb9a82c8d8fe15c47d343319a`)  
**Execution Status:** `python3 -B -u -W default scratch/v8_multi_p_breakthrough.py` — **EXIT CODE 0 in `824.0s`**, **0 warnings**, **0 AST unused locals**, **38/38 Section-B functions (`13,981` AST nodes) 100% zero-float pure `mpmath.iv` (`mp.dps = 55`, `iv.dps = 50`)**.  
**Write-Boundary Hygiene:** Strictly confined to `scratch/v8_multi_p_breakthrough.{py,md}`. Zero modifications to `/Users/marcio/Downloads/Core Rank` or any frozen V1–V7 artifact (e.g., `joint_ncsos_gns_attack.py` unchanged at SHA-256 `e07fcf62ef6605e5bb36ef027ef5bbded3584ece56b5f97ef9cbddd35b11ae37`; `rigorous_iv_global_interpolation_v7.py` unchanged at `e198da88c70d0e3b4dc2d4ea34abb4a74151c0f143600e96c1ae662b2337f019`).

---

## Epistemic Status Ledger

| Category | Claims & Deliverables | Verification Basis |
| :--- | :--- | :--- |
| **PROVED (Analytic Theorems, All $n \ge 1, \mathbb{C}^n$)** | **Theorems 1–4** (§§1–4): (1) Universal Parameter-Free Kubo–Ando, Opposite-Direction Hansen, & Dual-Hansen Polynomial Operator Weights for $p \in \{7/4, 5/4, 6/5\}$; (2) Exact Zero-Inverse Pure-Polynomial $2\times 2$ Block Schur Complements for Primal & Dual Rational Kernels (including $Q$-elimination at $p=5/4$) & Channel-2 Integer-$\kappa = 3$ Quadratic Identity; (3) Exact Single-Operator Collapse Obstruction (`T1 - (I+X)^{3-2\kappa}` vanishing iff $\kappa \in \{3/2, 2\}$); (4) Exact Convexity $\frac{d\sigma_+}{d\Lambda} = (x_+/(1+x_+))^{2\kappa-2}$ & Zero-Discrepancy Tangent-Line Affine Certificate Upgrade. | Complete line-by-line operator proofs over $\mathbb{C}^n$ ($n \ge 1$) in §§1–4 below; independently checked on complex $U(r)$ RG solutions to `2.63e-16`–`1.26e-13` (Suite 2). |
| **PROVED (Zero-Float 50-Digit `mpmath.iv`, All $n \ge 1, \mathbb{C}^n$, 0 Gaps)** | **Suites 1A, 1B, 1C** (§5): (a) First-ever direct Kubo–Ando lower bounds at $p = 7/4$ ($m \in \{2, 3, 4\}$, `tau <= 1.1e-18`); (b) **9 all-dimensions, all-$\Lambda \in [\Lambda_{\mathrm{cert}}, \Lambda_{\mathrm{interp,ub}}(p, m)]$ zero-gap upper-bound world records** across $p \in \{7/4, 5/4, 6/5\} \times m \in \{2, 3, 4\}$ (crushing V7 by `>= 3437.93x–7172.77x` at $p = 7/4$, `>= 1.45x` over V7's joint record at $p = 6/5, m = 2$, and tightening all 6 remaining $(p, m)$ pairs); (c) 8-anchor strict log-convexity & global `[5/3, 2]` envelope audit. | Module 0 AST zero-float purity audit (`38/38` functions, `13,981` AST nodes, `0` float/complex literals, `0` `float()` calls, `0` numpy/scipy/math/sympy); strictly outward-rounded `mpmath.iv` Cholesky PD (`min_chol >= 4.46e-04`), exact residual absorption, zero-gap contiguity through $\Lambda_{\mathrm{interp,ub}}(p, m)$. |
| **EMPIRICAL / DIAGNOSTIC (Untrusted Float64 Oracles & Manifold Audits)** | **Suite 2B** (1-atom Primal/Dual/2-channel hybrid RG excesses across $p \in \{6/5, 5/4, 4/3, 3/2, 7/4\}$) & **Suite 3** (Target 2 SBEC Stress Test across ALL 6 exponents $p \in \{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\} \times n \in \{2, 3, 4, 5, 6\}$: exact $\delta$-continuation, Envelope First Law to `1.00e-05`, `44` non-convex manifold optimizations with `0` violations, `eq <= 1.32e-13`). | Double-precision `numpy`/`scipy` diagnostics clearly segregated in Section A; never invoked inside any Section-B certification branch. |
| **OPEN / NEGATIVE RESULTS (Explicitly Characterized)** | (i) Exact dimension-free analytic closure $C_p(m) = C_p^{\mathrm{RG}}(m)$ for general $1 < p < 2$ ($p \notin \{4/3, 3/2\}$) remains open; (ii) 1-atom Primal/Dual/2-channel hybrid kernels have positive RG excess (`+8.045e-11` to `+4.364e-02`); (iii) Confluent 5-generator 2-matrix joint `R2_AFF` at $p = 5/4, m = 2$ under `unit_gens = (0,)` alone hits a degree bottleneck at `b0 <= 73` (needing `b0 >= 110` to saturate both `g1` and `E1+E2`); (iv) SBEC remains an unproved conjecture supported by 0/44 violations. | Documented quantitatively in §§3, 6, 7, 8 without overclaim. |

---

## 1. Theorem 1: Universal Parameter-Free Kubo–Ando, Opposite-Direction Hansen, & Dual-Hansen Polynomial Operator Weights (All $n \ge 1, \mathbb{C}^n$)

Let $(D, H_1, \dots, H_m)$ be any finite-dimensional Holden Theorem 3.1 critical point on $\mathbb{C}^n$ ($n \ge 1$) at parameter $\Lambda \in [\Lambda_0, \Lambda_1]$ ($\Lambda_0 > 2^{2\kappa - 1}$, $\kappa = \frac{p}{2(p-1)} > 1$), normalized so $0 \prec D \preceq I_n$ with a unit eigenvector $v \in \ker(I_n - D)$, $H_j \succ 0$, $G_j := D^{1/2} H_j D^{1/2} \succ 0$, $M_j := D + H_j$, satisfying
$$
M_j^{2\kappa - 1} = \Lambda\, D^{1/2} G_j^{\kappa - 1} D^{1/2}, \qquad \sum_{j=1}^m E_j = 0, \qquad E_j := G_j^\kappa - D G_j^{\kappa - 1} D, \qquad [E_j, D] = 0.
$$
By Holden's spectral bound, $0 \prec H_j \preceq x_+(\Lambda) D$ for every $j$. Fix any scalar cap $X_{\mathrm{cap}} \ge x_+(\Lambda_1) \ge x_+(\Lambda)$ and define the rescaled Hermitian contractions
$$
\widetilde{H}_j := \frac{H_j}{X_{\mathrm{cap}}}, \qquad \widetilde{M}_j := \frac{M_j}{1 + X_{\mathrm{cap}}} = \frac{D + X_{\mathrm{cap}} \widetilde{H}_j}{1 + X_{\mathrm{cap}}}, \qquad \widetilde{G}_j := \frac{G_j}{X_{\mathrm{cap}}} = D^{1/2} \widetilde{H}_j D^{1/2},
$$
together with $\widetilde{Q}_j := D^{-1/2} \widetilde{G}_j^{1/2} D^{-1/2}$ (for $p = 5/4$), and $(A, \widetilde{B}_j, \widetilde{C}_j) := (D^{1/2},\, \widetilde{M}_j^{1/3},\, \widetilde{G}_j^{1/6})$ (for $p = 7/4$). Note that $0 \prec \widetilde{H}_j \preceq D \preceq I_n$ implies
$$
\widetilde{H}_j \preceq \widetilde{M}_j \preceq D \preceq (1 + X_{\mathrm{cap}}) \widetilde{M}_j. \tag{1.1}
$$
Recall the Kubo–Ando $\theta$-weighted operator geometric mean $P \#_\theta Q := P^{1/2}(P^{-1/2} Q P^{-1/2})^\theta P^{1/2}$, which is jointly operator monotone in $(P, Q) \succ 0$ for every $\theta \in [0, 1]$.

**Theorem 1 (Parameter-Free Kubo–Ando & Opposite-Direction / Dual Hansen Weights).** *For every $n \ge 1$, every Holden Theorem 3.1 solution on $\mathbb{C}^n$ with $\Lambda \in [\Lambda_0, \Lambda_1]$, and every cap $X_{\mathrm{cap}} \ge x_+(\Lambda_1)$:*

1. **($p = 7/4$, $\kappa = 7/6$, Degree-4 Affine Lift):** The operator identity $\widetilde{B}_j^4 = \frac{\Lambda X_{\mathrm{cap}}^{1/6}}{(1+X_{\mathrm{cap}})^{4/3}} A \widetilde{C}_j A$ is affine in $\Lambda$, and the **parameter-free degree-5 weight**
   $$
   A \widetilde{B}_j^2 A - \widetilde{C}_j^5 \succeq 0 \tag{1.2}
   $$
   holds unconditionally (with all $X_{\mathrm{cap}}$ and $1 + X_{\mathrm{cap}}$ factors cancelling identically). Moreover, since $0 \prec D \preceq I_n$, $D^{7/3} \preceq D^2 = A^4$, so for any nonnegative Stage-1 bounds $L, U \ge 0$ satisfying $-L D^{7/3} \preceq E_j \preceq U D^{7/3}$, the pure polynomial weights $U A^4 - E_j \succeq 0$ and $L A^4 + E_j \succeq 0$ hold unconditionally in $(A, \widetilde{B}_j, \widetilde{C}_j)$ (asserted explicitly in `build_p74_abc_polys_iv`).

2. **($p = 6/5$, $\kappa = 3$):** Defining $c_H^{(6/5)} := \frac{\Lambda_0^{1/2} X_{\mathrm{cap}}}{(1 + X_{\mathrm{cap}})^3}$, the exact operator chain
   $$
   c_H^{(6/5)}\, D \widetilde{H}_j D \;\preceq\; \widetilde{M}_j^3 \;\preceq\; D \widetilde{H}_j D \;\preceq\; D^3 \quad\text{and}\quad \widetilde{M}_j^2 \;\preceq\; D^2 \tag{1.3}
   $$
   holds unconditionally, where $D \widetilde{H}_j D - \widetilde{M}_j^3 \succeq 0$ is strictly sharper than Furuta's $D^3 - \widetilde{M}_j^3 \succeq 0$.

3. **($p = 5/4$, $\kappa = 5/2$):** Defining $c_H^{(5/4)} := \frac{\Lambda_0^{1/3} X_{\mathrm{cap}}^{1/2}}{(1 + X_{\mathrm{cap}})^2}$ and $c_{\mathrm{DH}}^{(5/4)} := \frac{\Lambda_1 X_{\mathrm{cap}}}{\sqrt{x_+(\Lambda_0)}(1 + X_{\mathrm{cap}})^3}$, the exact operator inequalities
   $$
   c_H^{(5/4)}\, D \widetilde{Q}_j D \;\preceq\; \widetilde{M}_j^2 \;\preceq\; D \widetilde{Q}_j D \;\preceq\; D^2 \quad\text{and}\quad \widetilde{M}_j^3 \;\preceq\; c_{\mathrm{DH}}^{(5/4)}\, D \widetilde{H}_j D \tag{1.4}
   $$
   hold unconditionally.

*Proof.*
**(1)** For any $\theta \in [1/2, 1]$, writing $D^{-1/2} \widetilde{G}_j^\theta D^{-1/2} = D^{-1} \#_\theta \widetilde{H}_j$ and applying $D^{-1} \preceq \widetilde{H}_j^{-1}$ (from $\widetilde{H}_j \preceq D$) together with joint operator monotonicity of $\#_\theta$ and Löwner–Heinz for $2\theta - 1 \in (0, 1]$ on $\widetilde{H}_j \preceq \widetilde{M}_j$ from (1.1), we obtain
$$
D^{-1/2} \widetilde{G}_j^\theta D^{-1/2} = D^{-1} \#_\theta \widetilde{H}_j \preceq \widetilde{H}_j^{-1} \#_\theta \widetilde{H}_j = \widetilde{H}_j^{2\theta - 1} \preceq \widetilde{M}_j^{2\theta - 1}.
$$
Evaluating at $\theta = 5/6$ ($2\theta - 1 = 2/3$) and conjugating by $A = D^{1/2}$ yields $\widetilde{C}_j^5 = \widetilde{G}_j^{5/6} \preceq D^{1/2} \widetilde{M}_j^{2/3} D^{1/2} = A \widetilde{B}_j^2 A$, proving (1.2). Since $0 \prec D \preceq I_n \implies D^{7/3} \preceq D^2 = A^4$ and $L, U \ge 0$, $-L D^{7/3} \preceq E_j \preceq U D^{7/3}$ immediately gives $-L A^4 \preceq -L D^{7/3} \preceq E_j \preceq U D^{7/3} \preceq U A^4$, i.e., $U A^4 - E_j \succeq 0$ and $L A^4 + E_j \succeq 0$.

**(2)** At $\kappa = 3$, Holden's equation $M_j^5 = \Lambda D^{1/2} G_j^2 D^{1/2}$ rescales to $D^{-1/2} \widetilde{M}_j^5 D^{-1/2} = c_5 \widetilde{G}_j^2$ with $c_5 := \frac{\Lambda X_{\mathrm{cap}}^2}{(1 + X_{\mathrm{cap}})^5}$. Since $t \mapsto t^2 / (1+t)^5$ is strictly decreasing on $(2/3, \infty)$ and $X_{\mathrm{cap}} \ge x_+(\Lambda) > 1$, we have $c_5 \le \frac{\Lambda x_+(\Lambda)^2}{(1+x_+(\Lambda))^5} = 1$. Taking the operator-monotone square root $(\cdot)^{1/2}$ and conjugating by $D^{1/2}$ gives the exact identity
$$
D \#_{1/2} \widetilde{M}_j^5 = c_5^{1/2} D^{1/2} \widetilde{G}_j D^{1/2} = c_5^{1/2} D \widetilde{H}_j D.
$$
Applying $\widetilde{M}_j \preceq D \preceq (1 + X_{\mathrm{cap}}) \widetilde{M}_j$ from (1.1) inside $\#_{1/2}$ gives:
- Lower side: $\widetilde{M}_j^3 = \widetilde{M}_j \#_{1/2} \widetilde{M}_j^5 \preceq D \#_{1/2} \widetilde{M}_j^5 = c_5^{1/2} D \widetilde{H}_j D \preceq D \widetilde{H}_j D \preceq D^3$ (using $c_5 \le 1$ and $\widetilde{H}_j \preceq D$). Applying Löwner–Heinz $(\cdot)^{2/3}$ to $\widetilde{M}_j^3 \preceq D^3$ immediately gives $\widetilde{M}_j^2 \preceq D^2$.
- Upper side: $c_5^{1/2} D \widetilde{H}_j D = D \#_{1/2} \widetilde{M}_j^5 \preceq ((1 + X_{\mathrm{cap}})\widetilde{M}_j) \#_{1/2} \widetilde{M}_j^5 = (1 + X_{\mathrm{cap}})^{1/2} \widetilde{M}_j^3$, whence $\widetilde{M}_j^3 \succeq \frac{c_5^{1/2}}{(1+X_{\mathrm{cap}})^{1/2}} D \widetilde{H}_j D = \frac{\Lambda^{1/2} X_{\mathrm{cap}}}{(1+X_{\mathrm{cap}})^3} D \widetilde{H}_j D \succeq c_H^{(6/5)} D \widetilde{H}_j D$, proving (1.3).

**(3)** At $\kappa = 5/2$, $M_j^4 = \Lambda D^{1/2} G_j^{3/2} D^{1/2}$ rescales to $D^{-1/2} \widetilde{M}_j^4 D^{-1/2} = c_4 \widetilde{G}_j^{3/2}$ with $c_4 := \frac{\Lambda X_{\mathrm{cap}}^{3/2}}{(1+X_{\mathrm{cap}})^4} \le \frac{\Lambda x_+(\Lambda)^{3/2}}{(1+x_+(\Lambda))^4} = 1$ (since $t^{3/2}/(1+t)^4$ decreases for $t > 3/5$). Taking $(\cdot)^{1/3}$ and conjugating by $D^{1/2}$ gives $D \#_{1/3} \widetilde{M}_j^4 = c_4^{1/3} D^{1/2} \widetilde{G}_j^{1/2} D^{1/2} = c_4^{1/3} D \widetilde{Q}_j D$. Substituting $\widetilde{M}_j \preceq D \preceq (1 + X_{\mathrm{cap}}) \widetilde{M}_j$ into $\#_{1/3}$ yields:
- $\widetilde{M}_j^2 = \widetilde{M}_j \#_{1/3} \widetilde{M}_j^4 \preceq c_4^{1/3} D \widetilde{Q}_j D \preceq D \widetilde{Q}_j D \preceq D^2$ (since $\widetilde{G}_j \preceq D^2 \implies \widetilde{G}_j^{1/2} \preceq D \implies D \widetilde{Q}_j D = D^{1/2} \widetilde{G}_j^{1/2} D^{1/2} \preceq D^2$), and
- $c_4^{1/3} D \widetilde{Q}_j D \preceq (1 + X_{\mathrm{cap}})^{2/3} \widetilde{M}_j^2 \implies \widetilde{M}_j^2 \succeq \frac{\Lambda^{1/3} X_{\mathrm{cap}}^{1/2}}{(1+X_{\mathrm{cap}})^2} D \widetilde{Q}_j D \succeq c_H^{(5/4)} D \widetilde{Q}_j D$.

Finally, for Dual Hansen: from $M_j \preceq (1 + x_+(\Lambda)) D$ and $D \#_{2/3} M_j^4 = \Lambda^{2/3} D^{1/2} G_j D^{1/2} = \Lambda^{2/3} D H_j D$, operator monotonicity of $\#_{2/3}$ yields
$$
M_j^3 = M_j \#_{2/3} M_j^4 \preceq \big((1 + x_+(\Lambda)) D\big) \#_{2/3} M_j^4 = (1 + x_+(\Lambda))^{1/3} \Lambda^{2/3} D H_j D.
$$
Using $\Lambda = (1 + x_+(\Lambda))^4 / x_+(\Lambda)^{3/2}$ gives $(1 + x_+(\Lambda))^{1/3} \Lambda^{2/3} = \frac{\Lambda \sqrt{x_+(\Lambda)}}{1 + x_+(\Lambda)} < \frac{\Lambda}{\sqrt{x_+(\Lambda)}} \le \frac{\Lambda_1}{\sqrt{x_+(\Lambda_0)}}$. Dividing by $(1 + X_{\mathrm{cap}})^3$ and writing $H_j = X_{\mathrm{cap}} \widetilde{H}_j$ yields $\widetilde{M}_j^3 \preceq c_{\mathrm{DH}}^{(5/4)} D \widetilde{H}_j D$, completing (1.4). $\square$

---

## 2. Theorem 2: Exact Zero-Inverse Pure-Polynomial $2\times 2$ Block Schur Complements & Channel-2 Integer-$\kappa = 3$ Quadratic Identity

**Lemma 2.1 (Resolvent Split).** *For any Hermitian $0 \prec A \prec B$ on $\mathbb{C}^n$, $(A^{-1} - B^{-1})^{-1} = A + A(B - A)^{-1} A$.*  
*Proof.* $(A^{-1} - B^{-1})(A + A(B-A)^{-1}A) = I - B^{-1}A + B^{-1}(B-A)(B-A)^{-1}A = I$. $\square$

Recall the Primal ($K_{\mathrm{pri}, x_0}^{(p)} := \sigma_+ I - x_0 Z + g_x(T_1 - g_x T_2)^{-1}$, $g_x = (1+x_0)/\Lambda$) and Dual ($\widetilde{K}_{\mathrm{dual}, s_0}^{(p)} := \sigma_+ I - s_0 Y + (\Lambda W_1^{-1} - s_0 P)^{-1}$) 1-atom rational kernels, where $Z = D^{1-\kappa} G^{\kappa-1} D^{1-\kappa}$, $Y = D^{1/2-\kappa} G^{\kappa-1/2} D^{1/2-\kappa}$, $T_1 = D^{\kappa-3/2} M^{3-2\kappa} D^{\kappa-3/2}$, $T_2 = D^{\kappa-2} G^{2-\kappa} D^{\kappa-2}$, $W_1^{-1} = D^{\kappa-1} M^{2-2\kappa} D^{\kappa-1}$, and $P = D^{\kappa-3/2} G^{3/2-\kappa} D^{\kappa-3/2}$.

**Theorem 2 (Zero-Inverse Polynomial $2\times 2$ Block Schur Complements & Channel-2 Identity).** *On any Holden Theorem 3.1 solution $(D, H)$ on $\mathbb{C}^n$ ($n \ge 1$) where the kernel denominators are strictly positive definite, every Primal and Dual rational kernel inequality $K \preceq c I_n$ at $p \in \{6/5, 5/4, 7/4\}$ lifts identically to a zero-inverse pure-polynomial $2\times 2$ block LMI:*

1. **$p = 6/5$ ($\kappa = 3$), Primal ($A = M^3$, $B = g_x^{-1} D H D$):**
   $$
   D^{3/2}(c I - K_{\mathrm{pri}, x_0}^{(6/5)}) D^{3/2} = (c - \sigma_+) D^3 + x_0 H D H - g_x\!\left(M^3 + M^3(g_x^{-1} D H D - M^3)^{-1} M^3\right).
   $$
2. **$p = 6/5$ ($\kappa = 3$), Dual ($A = M^4$, $B = (\Lambda/s_0) D H D Q D$):**
   $$
   D^2(c I - \widetilde{K}_{\mathrm{dual}, s_0}^{(6/5)}) D^2 = (c - \sigma_+) D^4 + s_0 H D Q D H - \frac{1}{\Lambda}\!\left(M^4 + M^4\!\left(\frac{\Lambda}{s_0} D H D Q D - M^4\right)^{-1}\! M^4\right).
   $$
3. **$p = 5/4$ ($\kappa = 5/2$), Primal ($A = M^2$, $B = g_x^{-1} D Q D$):**
   $$
   D(c I - K_{\mathrm{pri}, x_0}^{(5/4)}) D = (c - \sigma_+) D^2 + x_0 Q D Q D Q - g_x\!\left(M^2 + M^2(g_x^{-1} D Q D - M^2)^{-1} M^2\right).
   $$
4. **$p = 5/4$ ($\kappa = 5/2$), Dual (Pure Degree-3 Polynomial in $(D, H)$ ONLY — Eliminates $Q = G^{1/2}$ Completely!):**
   $$
   D^{3/2}(c I - \widetilde{K}_{\mathrm{dual}, s_0}^{(5/4)}) D^{3/2} = (c - \sigma_+) D^3 + s_0 H D H - \frac{1}{\Lambda}\!\left(M^3 + M^3\!\left(\frac{\Lambda}{s_0} D H D - M^3\right)^{-1}\! M^3\right).
   $$
5. **$p = 7/4$ ($\kappa = 7/6$), Primal ($A = D^{1/2}$, $B = M^{1/3}$, $C = G^{1/6}$):**
   $$
   D^{1/6}(c I - K_{\mathrm{pri}, x_0}^{(7/4)}) D^{1/6} = (c - \sigma_+) D^{1/3} + x_0 C - g_x\, D\,(A B^2 A - g_x C^5)^{-1} D.
   $$
6. **Channel-2 Integer-$\kappa = 3$ Quadratic Identity ($p = 6/5$):** On any solution of $M^5 = \Lambda D^{1/2} G^2 D^{1/2}$ with $[E, D] = 0$, setting $Z_2 := D^{-3} M^2 D$, $W_M^{(2)} := D^{-1} M^2 D^{-1}$, $C_1 := D^{-2} M D$, and $\widehat{E} := D^{-3} E D^{-3}$ yields the exact degree-2 $M^2$-weighted quadratic identity (alongside Channel-1's $M^4$-weighted identity):
   $$
   \Lambda \widehat{E} = Z_2 W_M^{(2)} Z_2^* - Z_2 W_M^{(2)} C_1^* - C_1 W_M^{(2)} Z_2^*.
   $$

*Proof.*
For (1)–(4), substitute $G = D^{1/2} H D^{1/2}$ and $Q = D^{-1/2} G^{1/2} D^{-1/2}$ (so $D H D = D^{1/2} G D^{1/2}$, $D Q D = D^{1/2} G^{1/2} D^{1/2}$, $D H D Q D = D^{1/2} G^{3/2} D^{1/2}$, $H D H = D^{-1/2} G^2 D^{-1/2}$, $H D Q D H = D^{-1/2} G^{5/2} D^{-1/2}$, $Q D Q D Q = D^{-1/2} G^{3/2} D^{-1/2}$), conjugate by the stated power of $D$, and apply Lemma 2.1 to the inner inverse $(A^{-1} - B^{-1})^{-1}$. Notice that in (4), every half-integer power of $G$ cancels identically: $Y = D^{-2} G^2 D^{-2} = D^{-3/2}(H D H)D^{-3/2}$ and $P = D G^{-1} D = D^{3/2}(D H D)^{-1}D^{3/2}$, eliminating $Q$ completely. For (5), $T_1 = D^{-5/6}(A B^2 A)D^{-5/6}$ and $T_2 = D^{-5/6} C^5 D^{-5/6}$, so conjugating by $D^{1/6}$ directly eliminates all negative powers. For (6), expanding $Z_2 W_M^{(2)} Z_2^* - Z_2 W_M^{(2)} C_1^* - C_1 W_M^{(2)} Z_2^* = D^{-3}(M^6 - M^5 D - D M^5)D^{-3} = D^{-3}(H M^5 - M^5 D)D^{-3}$ and substituting $M^5 = \Lambda D^{1/2} G^2 D^{1/2}$ gives $\Lambda D^{-3} D^{-1/2}(G^3 - D G^2 D) D^{1/2} D^{-3} = \Lambda D^{-3} E D^{-3} = \Lambda \widehat{E}$ because $[E, D] = 0 \implies D^{-1/2} E D^{1/2} = E$. $\square$

---

## 3. Theorem 3: Single-Operator Collapse Obstruction

**Theorem 3 (Single-Operator Collapse Characterization for $\kappa > 1$).** *Fix $1 < p < 2$, so $\kappa = \frac{p}{2(p-1)} > 1$ (equivalently $s := 3 - 2\kappa < 1$). On the Holden operator family $(D, H)$ with $X := D^{-1/2} H D^{-1/2} \succ 0$ ($B := I + X$), the Primal kernel operator $T_1 = D^{\kappa - 3/2}(D + H)^{3 - 2\kappa} D^{\kappa - 3/2} = D^{-s/2}(D^{1/2} B D^{1/2})^s D^{-s/2}$ collapses identically to the single-operator scalar function $(I + X)^{3 - 2\kappa} = B^s$ for all non-commuting pairs $(D, H) \succ 0$ if and only if $\kappa \in \{3/2, 2\}$ (i.e., $p \in \{3/2, 4/3\}$).*

*Proof.* ($\Leftarrow$) When $\kappa = 3/2$ ($s = 0$), $T_1 = I = B^0$. When $\kappa = 2$ ($s = -1$), $T_1 = D^{1/2}(D^{1/2} B D^{1/2})^{-1} D^{1/2} = B^{-1}$. ($\Rightarrow$) Fix $B = \mathrm{diag}(1 + h, 1)$ ($h > 0$) and differentiate $F_s(D) := D^{-s/2}(D^{1/2} B D^{1/2})^s D^{-s/2}$ at $D = I_2$ in the off-diagonal direction $V = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$. Since $\left.\frac{d}{d\varepsilon}(D^{1/2} B D^{1/2})\right|_{\varepsilon=0} = \frac{1}{2}(VB + BV)$ has $(1,2)$ entry $\frac{2+h}{2}$, the Daleckii–Krein divided-difference formula yields the $(1,2)$ entry of $DF_s(I_2)[V]$:
$$
\big(DF_s(I_2)[V]\big)_{1,2} = \frac{2+h}{2}\,\frac{(1+h)^s - 1}{h} - \frac{s}{2}\big((1+h)^s + 1\big) = -\frac{s(s - 1)(s + 1)}{12}\,h^2 + O(h^3).
$$
For $F_s(D) \equiv B^s$ identically for all $D \succ 0$ and $B \succ 0$, this derivative must vanish for all $h > 0$, forcing $s(s-1)(s+1) = 0$, i.e. $s \in \{-1, 0, 1\}$. Since $\kappa > 1 \iff s = 3 - 2\kappa < 1$ (excluding $\kappa = 1$, $s = 1$), this holds if and only if $s \in \{-1, 0\}$, i.e. $\kappa \in \{3/2, 2\}$ (quantified explicitly as strongly indefinite eigenvalues on RG blocks in Suite 2B below). $\square$

---

## 4. Theorem 4: Exact Convexity of $\sigma_+(\Lambda)$ & Zero-Discrepancy Tangent-Line Affine Certificate Upgrade

**Theorem 4 (Exact Derivative Cancellation, Strict Convexity of $\sigma_+(\Lambda)$, and Tangent-Line Endpoint Bounds).** *For every $1 < p < 2$ ($\kappa = \frac{p}{2(p-1)} > 1$) and every $\Lambda > 2^{2\kappa - 1}$, let $x_+(\Lambda) > 1$ be the unique root $> 1$ of $(1 + x)^{2\kappa - 1} = \Lambda x^{\kappa - 1}$ and $\sigma_+(\Lambda) := x_+(\Lambda)^{\kappa - 1}(x_+(\Lambda) - 1)$. Then:*
$$
\frac{d\sigma_+}{d\Lambda} = \left(\frac{x_+(\Lambda)}{1 + x_+(\Lambda)}\right)^{2\kappa - 2} > 0, \qquad \frac{d^2\sigma_+}{d\Lambda^2} > 0. \tag{4.1}
$$
*Consequently, on any closed interval $[\Lambda_0, \Lambda_1]$ with $\Lambda_0 > 2^{2\kappa - 1}$, defining $T_1(\Lambda_0, \Lambda_1) := \sigma_+(\Lambda_0) + \left(\frac{x_+(\Lambda_0)}{1+x_+(\Lambda_0)}\right)^{2\kappa-2}(\Lambda_1 - \Lambda_0)$, every $\Lambda(t) = (1-t)\Lambda_0 + t\Lambda_1$ ($t \in [0, 1]$) satisfies $\sigma_+(\Lambda(t)) \ge (1-t)\sigma_+(\Lambda_0) + t\,T_1(\Lambda_0, \Lambda_1)$. Therefore any shared-multiplier affine NC-SOS certificate achieving $\Psi_0 < \sigma_+(\Lambda_0)/\mathrm{div}_m$ at $\Lambda_0$ and $\Psi_1 < T_1(\Lambda_0, \Lambda_1)/\mathrm{div}_m$ at $\Lambda_1$ rigorously proves $\Phi(\Lambda) < \sigma_+(\Lambda)/\mathrm{div}_m$ for EVERY real $\Lambda \in [\Lambda_0, \Lambda_1]$ with ZERO curvature discrepancy.*

*Proof.* Differentiating $\sigma_+ = x_+^\kappa - x_+^{\kappa - 1}$ gives $\frac{d\sigma_+}{d\Lambda} = x_+^{\kappa - 2}(\kappa x_+ - (\kappa - 1))\frac{dx_+}{d\Lambda}$, while differentiating $\Lambda = (1+x_+)^{2\kappa - 1} x_+^{1 - \kappa}$ gives $\frac{d\Lambda}{dx_+} = (1+x_+)^{2\kappa - 2} x_+^{-\kappa}(\kappa x_+ - (\kappa - 1)) > 0$ (since $x_+ > 1 > \frac{\kappa-1}{\kappa}$). The common factor $\kappa x_+ - (\kappa - 1) > 0$ cancels identically, yielding $\frac{d\sigma_+}{d\Lambda} = \left(\frac{x_+}{1+x_+}\right)^{2\kappa - 2}$. Since $x_+'(\Lambda) > 0$, $x \mapsto \frac{x}{1+x}$ is strictly increasing on $(0, \infty)$, and $2\kappa - 2 > 0$, $\sigma_+''(\Lambda) > 0$ everywhere on $(2^{2\kappa - 1}, \infty)$. By convexity, the tangent line at $\Lambda_0$ lies everywhere below $\sigma_+(\Lambda)$ on $[\Lambda_0, \Lambda_1]$. For an affine shared-multiplier certificate (identical $\lambda_g$ at $\Lambda_0$ and $\Lambda_1$), the convex combination $(1-t)\cdot(\text{cert at }\Lambda_0) + t\cdot(\text{cert at }\Lambda_1)$ is an exact valid NC-SOS certificate at $\Lambda(t)$ with upper bound $(1-t)\Psi_0 + t\Psi_1 < \big((1-t)\sigma_+(\Lambda_0) + t\,T_1(\Lambda_0, \Lambda_1)\big)/\mathrm{div}_m \le \sigma_+(\Lambda(t))/\mathrm{div}_m$. $\square$

---

## 5. Suite 1 (Section B — 100% Zero-Float 50-Digit `mpmath.iv`, All $n \ge 1, \mathbb{C}^n$, 0 Gaps)

All results in this section are produced exclusively by Section B of `scratch/v8_multi_p_breakthrough.py`, verified by **Module 0**: `38/38` Section-B functions (`13,981` AST nodes) passed with `0` float/complex literals, `0` `float()` calls, and `0` `numpy`/`scipy`/`math`/`sympy` references.

### Table 1A: First-Ever Direct Zero-Float `mpmath.iv` Kubo–Ando Lower Bounds at $p = 7/4$ ($a = 7, b = 1$)

| $m$ | Matrix Dimension | RG Tree Depth $(r, L)$ | Cholesky Cert $\tau$ | Certified Lower Bound $C_{7/4}(m) > \cdot$ | Runtime |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | `10x10` | `r=2, L=4` | `tau<=1.1e-18` | **`1.068134903889`** | `0.26s` |
| `3` | `45x45` | `r=2, L=3` | `tau<=1.1e-18` | **`1.117213846958`** | `0.65s` |
| `4` | `52x52` | `r=2, L=2` | `tau<=1.1e-18` | **`1.156602904866`** | `0.48s` |

### Table 1B: 9 All-Dimensions ($n \ge 1, \mathbb{C}^n$), All-$\Lambda \in [\Lambda_{\mathrm{cert}}, \Lambda_{\mathrm{interp,ub}}(p, m)]$ Zero-Gap World Records

*(Lower bounds at $p = 7/4$ from Table 1A above; lower bounds at $p \in \{5/4, 6/5\}$ from frozen V6/V7 pure `mpmath.iv` certifications. Every upper bound covers ALL $\Lambda \in [\Lambda_{\mathrm{cert}}, \Lambda_{\mathrm{interp,ub}}(p, m)]$ with zero gaps using Theorem 1 weights, Theorem 4 tangent targets, and pure `mpmath.iv` Stage-1 tails. Box counts: `J` = 2-matrix joint `p65_J2_AFF`, `S` = single-matrix NC-SOS, `T` = Stage-1 tail.)*

| $p$ | $m$ | $\Lambda_{\mathrm{cert}}$ | Certified Zero-Float Bracket $C_{\mathrm{lb}} < C_p(m) \le C_{\mathrm{ub}}$ | Boxes | New Gap $\le$ | Prior V7 Gap $\le$ | Gain $\ge$ | `min_chol >` | `min_marg >` | Time |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`7/4`** | `2` | `2.938785` | `1.068134903889 < C <= 1.068135154168` | `0J+2S+3T` | **`2.51e-07`** | `8.63e-04` | **`3437.93x`** | `1.90e-02` | `2.04e-07` | `36.9s` |
| **`7/4`** | `3` | `3.26356` | `1.117213846958 < C <= 1.117214087090` | `0J+2S+3T` | **`2.41e-07`** | `1.24e-03` | **`5136.37x`** | `5.56e-02` | `3.41e-07` | `28.1s` |
| **`7/4`** | `4` | `3.538372` | `1.156602904866 < C <= 1.156603108556` | `0J+2S+4T` | **`2.04e-07`** | `1.47e-03` | **`7172.77x`** | `9.04e-02` | `2.32e-07` | `27.7s` |
| **`5/4`** | `2` | `16.90615` | `1.011065979791 < C <= 1.011078666671` | `0J+4S+7T` | **`1.27e-05`** | `1.57e-05` | **`1.23x`** | `4.86e-04` | `2.35e-06` | `55.6s` |
| **`5/4`** | `3` | `17.59795` | `1.019193263924 < C <= 1.019221131613` | `0J+4S+9T` | **`2.79e-05`** | `2.97e-05` | **`1.06x`** | `4.46e-04` | `1.01e-05` | `58.6s` |
| **`5/4`** | `4` | `18.17575` | `1.025787707117 < C <= 1.025827817189` | `0J+4S+8T` | **`4.02e-05`** | `4.41e-05` | **`1.09x`** | `4.51e-04` | `8.58e-06` | `55.1s` |
| **`6/5`** | `2` | `33.4482` | `1.007397668918 < C <= 1.007404288963` | `2J+3S+8T` | **`6.63e-06`** | `9.64e-06` | **`1.45x`** | `1.36e-03` | `7.97e-06` | `242.9s` |
| **`6/5`** | `3` | `34.5502` | `1.012830139513 < C <= 1.012861580393` | `0J+4S+10T` | **`3.15e-05`** | `3.78e-05` | **`1.19x`** | `5.89e-04` | `9.47e-07` | `101.2s` |
| **`6/5`** | `4` | `35.4659` | `1.017237089278 < C <= 1.017287015225` | `0J+4S+10T` | **`5.00e-05`** | `5.43e-05` | **`1.08x`** | `5.83e-04` | `1.56e-06` | `100.0s` |

*Exact highlight on `p65_J2_AFF` ($p = 6/5, m = 2$, exact $E_1 + E_2 = 0$ + Theorem-1 KA & Opposite-Direction Hansen weights, `unit_gens = (0,)` only):*
- `[33.4482, 33.449]`: `margin > 7.97e-06`, `min_chol > 1.51e-02`, `max_res <= 1.9e-10` (`83.6s`) **PASS**.
- `[33.449, 33.45]`: `margin > 1.01e-04`, `min_chol > 1.49e-02`, `max_res <= 4.9e-12` (`63.9s`) **PASS**.
This beats V7's own 2-matrix joint world record (`Lam_cert = 33.4488`, `gap <= 9.64e-06`) by `>= 1.45x` (and beats V6's Stage-1 record `1.82e-05` by `> 2.74x`).

### Table 1C: Pure `mpmath.iv` 8-Anchor Global Complex-Interpolation Audit (`{1, 6/5, 5/4, 4/3, 3/2, 5/3, 7/4, 2}`)

*(Combining our 9 new V8 zero-float anchors at $p \in \{6/5, 5/4, 7/4\}$ with exact frozen V7 anchors at $p \in \{4/3, 3/2, 5/3\}$ from `rigorous_iv_global_interpolation_v7.py`; `@loopy-hunter`'s `rigorous_iv_global_interpolation_v8.py` combines these with Mission 2's upgraded V8 $p = 5/3$ anchors.)*

| $m$ | Strict Log-Convexity Margins Across All 6 Interior Anchors (`1/p`) | $p = 7/4$ Gap (`V7_interp -> V8_direct`) | $p = 15/8$ Global Envelope UB Drop |
| :---: | :--- | :---: | :---: |
| `2` | `7/4>+8.62e-04, 5/3>+1.17e-03, 3/2>+3.40e-03, 4/3>+2.14e-03, 5/4>+6.98e-04, 6/5>+1.81e-03` | `8.63e-04 -> 2.51e-07` (`>=3437.9x`) | `1.084729291 -> 1.084320699` (`drop>=4.08e-04`) |
| `3` | `7/4>+1.23e-03, 5/3>+1.76e-03, 3/2>+5.48e-03, 4/3>+3.59e-03, 5/4>+1.19e-03, 6/5>+3.13e-03` | `1.24e-03 -> 2.41e-07` (`>=5136.3x`) | `1.145012915 -> 1.144421466` (`drop>=5.91e-04`) |
| `4` | `7/4>+1.46e-03, 5/3>+2.12e-03, 3/2>+6.96e-03, 4/3>+4.71e-03, 5/4>+1.59e-03, 6/5>+4.19e-03` | `1.47e-03 -> 2.04e-07` (`>=7172.7x`) | `1.193163358 -> 1.192459675` (`drop>=7.03e-04`) |

---

## 6. Suite 2 (Section A — Complex $U(r)$ Verification, Kernel Hunt, & Obstruction Audit)

### Table 2A: Complex $U(r)$ Verification of Theorem 1 Weights & Theorem 2 Zero-Inverse $2\times 2$ Schur Complements

| Exponent & Group | Theorem 1 Min Weight Eigenvalues | Theorem 2 Polynomial Schur-Complement Errors | Status |
| :---: | :--- | :--- | :---: |
| `p=6/5 U(3)` | `KA(D Ht D - Mt^3) >= +8.220e-04` (vs Furuta `+5.589e-03`), `Hansen >= +1.131e-03` | `Schur_pri_err = 1.53e-15`, `Schur_dual_err = 1.75e-15` | **PASS** |
| `p=5/4 U(3)` | `KA(D Qt D - Mt^2) >= +2.857e-03`, `Hansen >= +2.867e-03`, `DualH >= +1.839e-03` | `Schur_pri_err = 3.39e-16`, `Schur_dual(pure D,H)_err = 2.63e-16` | **PASS** |
| `p=7/4 U(2)` | `KA(A Bt^2 A - Ct^5) >= +1.703e-05` | `Schur_pri_err = 1.26e-13` | **PASS** |

- **Integer-$\kappa = 3$ Two-Channel Quadratic Identities ($p = 6/5$):** `Ch1(M^4) err = 3.37e-14`, `Ch2(M^2) err = 3.22e-14` (**PASS**).

### Table 2B: Single-Operator Collapse Obstruction & 1-Atom / 2-Channel Hybrid RG Excesses

| Exponent ($r$) | $\mathrm{eig}(T_1 - (I + X)^{3 - 2\kappa})$ | 1-Atom Primal RG Excess | 1-Atom Dual RG Excess | 2-Channel Hybrid RG Excess |
| :---: | :---: | :---: | :---: | :---: |
| `p=6/5 (r=3)` | `[-1.39e-02, +4.79e-02]` | `+1.546e-03` | `+3.353e-04` | `+4.887e-04` |
| `p=5/4 (r=3)` | `[-9.11e-03, +2.91e-02]` | `+3.323e-03` | `+2.845e-04` | `+4.391e-04` |
| `p=4/3 (r=3)` | `[-4.86e-16, +1.39e-16]` (exact collapse) | `+2.401e-02` | `+1.908e-04` | `+3.451e-04` |
| `p=3/2 (r=3)` | `[-2.93e-16, +4.46e-16]` (exact collapse) | `+5.082e-03` | `+8.489e-03` | `+6.780e-03` |
| `p=7/4 (r=2)` | `[-6.36e-03, +6.22e-03]` | `+8.045e-11` | `+4.364e-02` | `+2.032e-10` |

*Honest Negative Finding on 5-Generator Interval Joint `p54_R2_AFF`:* While V7's single-point `R2_5` (`unit_gens = (0, 1, 3)`) eliminated the Stage-1 $U$-floor at $p = 5/4, m = 2$, on a genuine closed interval $[\Lambda_0, \Lambda_1]$ only `unit_gens = (0,)` is sound (`H1 v = x_+(Lam) v < X_cap v`). Under `unit_gens = (0,)` alone, degree-4 closed bases up to `b0 = 73` (`n_var = 1943`) admit only `3` `E1+E2` and `3` `g1` constraints, leaving a `-2.55e-04` margin deficit at `Lam0 = 16.9057`. Full interval `R2_AFF` saturation requires `b0 >= 110` (`n_var >= 3800`), whereas our Theorem-1-upgraded single-matrix `p54_deg8C` (`b0 = 55`) certifies `16.90615` (`m=2`), `17.59795` (`m=3`), and `18.17575` (`m=4`) in `~55–63s` each, beating V7 across all three `m = 2, 3, 4`.

---

## 7. Suite 3 (Target 2 — Float64 Manifold Audit): High-Precision SBEC Stress Test Across 6 Exponents $\times$ $n \in \{2, 3, 4, 5, 6\}$

### Table 3A: Exact $\delta$-Continuation Curves & Envelope First Law $\frac{d}{d\delta}\!\left(\frac{T(\delta)}{\sigma_+ + \delta}\right) = -\frac{\mathcal{F}(D, H)}{(\sigma_+ + \delta)^2}$

| Exponent ($r$) | $\mathcal{F}_0 = \sigma_+(1 - \sum_{k\ge 1} d_k^{2\kappa})$ | Envelope Slope Rel. Err | Strictly Decreasing $\Phi_{\mathrm{RG}}(\delta / \sigma_+)$ Curve |
| :---: | :---: | :---: | :--- |
| `6/5 (r=3)` | `+0.097557 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990172 -> 0.05:1.952737` |
| `5/4 (r=3)` | `+0.121618 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990151 -> 0.05:1.952633 -> 0.2:1.834248` |
| `7/5 (r=3)` | `+0.192525 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990113 -> 0.05:1.952450 -> 0.2:1.833580` |
| `sqrt2 (r=3)` | `+0.199112 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990111 -> 0.05:1.952440 -> 0.2:1.833545` |
| `5/3 (r=3)` | `+0.308973 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990099 -> 0.05:1.952382 -> 0.2:1.833336` |
| `7/4 (r=2)` | `+0.340454 > 0` | `1.00e-05` | `0:2.000000 -> 0.01:1.990099 -> 0.05:1.952381 -> 0.2:1.833333 -> 0.5:1.666667 -> 2:1.333334` |

### Table 3B: Aggressive Non-Convex Manifold Optimization (`m = 2` Target `2.0`, `m = 3` Target `1.5`; `n = 2..6`, Real & Complex Hermitian, $\delta = 0$ & $\delta > 0$, Multi-Negative-Eigenvalue)

| Exponent (`r2`) | Converged (`d>0`, `cpx`, `mneg`) | $m=2$ $\max \Phi(\delta=0)$ | $m=2$ $\max \Phi(\delta>0)$ (`d/sp<=`) | $m=3$ $\max \Phi$ | Max Eq Err | Max $|\text{Barg}|$ | Violations |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `6/5 (r2=6)` | `8 (1, 2, 7)` | `1.999732188` | `1.988217941 (0.000)` | `1.499724049` | `1.32e-13` | `4.62e-32` | **`0`** |
| `5/4 (r2=6)` | `9 (3, 1, 7)` | `1.999854072` | `1.991482698 (0.001)` | `1.499117471` | `5.89e-14` | `2.01e-48` | **`0`** |
| `7/5 (r2=6)` | `5 (1, 1, 3)` | `1.999982557` | `1.993194400 (0.004)` | `1.499994528` | `4.24e-15` | `2.12e-60` | **`0`** |
| `sqrt2 (r2=6)` | `8 (0, 1, 6)` | `1.999986239` | `0.000000000 (0.000)` | `1.499995776` | `9.54e-15` | `4.47e-61` | **`0`** |
| `5/3 (r2=6)` | `7 (2, 0, 3)` | `1.999975162` | `1.999956576 (0.000)` | `1.499999998` | `2.69e-15` | `0.00e+00` | **`0`** |
| `7/4 (r2=2)` | `7 (3, 0, 0)` | `2.000000000` | `1.999962959 (0.010)` | `1.500000000` | `4.20e-15` | `0.00e+00` | **`0`** |

**Summary:** `44` exact manifold optimizations across ALL 6 exponents $\times$ $n \in \{2, 3, 4, 5, 6\}$ (`m = 2, 3`): **`0 VIOLATIONS`**, `eq <= 1.32e-13`, and every complex Hermitian critical point collapses to zero Bargmann invariant (`|Barg| <= 4.62e-32`).

---

## 8. Narrowed Open Frontier

1. **Multi-Atom / Continuous Spectral Kernel Closure at $p \in \{6/5, 5/4, 7/4\}$:** Theorem 2 eliminates all matrix inverses from both Primal and Dual rational kernels (including pure degree-3 $(D, H)$ elimination of $Q$ at $p = 5/4$), and Theorem 1 gives parameter-free Kubo–Ando & Hansen weights, shrinking the certified dimension-free gaps to `2.04e-07–2.51e-07` at $p = 7/4$, `6.63e-06` at $p = 6/5, m = 2$, and `1.27e-05` at $p = 5/4, m = 2$. Pushing $p = 7/4$ from `2e-07` to exact equality (`0`) via a 2-atom Schur-complement `M2a` certificate (analogous to Mission 2 at $p = 5/3$) and pushing $p = 6/5, 5/4$ below `1e-06` via Theorem 2's degree-3 $(D, H)$ Dual block LMI remain the crispest next operator-algebraic steps.
2. **Analytic Proof of SBEC:** Suite 3 confirms zero counterexamples across `44` high-precision optimizations (`6` exponents, `n = 2..6`, real/complex Hermitian, $\delta = 0$ and $\delta > 0$, multi-negative-eigenvalue blocks) and validates the Envelope First Law to `1.00e-05`. Proving global $\Phi(D, H) \le \frac{m}{m-1}$ on the Holden manifold for all $n \ge 2$ remains open.
