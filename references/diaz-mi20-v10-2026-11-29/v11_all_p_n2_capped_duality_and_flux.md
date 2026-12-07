# MI-20 V11 Track 4: Unconditional Global Complex $n = 2$ Capped Duality Across All $p \in [4/3, 2)$ and $n \ge 3$ Zero-Bargmann-Flux Evidence

**Package:** `v11_all_p_n2_capped_duality_and_flux.py` (self-contained: stdlib + `numpy` + `scipy` + `mpmath` + `sympy`; core float64 RG/Holden primitives reproduced verbatim from the signed-off V10 decisive-tests engine; zero imports from any prior-version file; 100% `#478`-compliant — zero reliance on `v10_p43_attainment_and_condB.md` Thm 2(3) or Thm 4(3)).

**Fresh Verification (`python3 -B -u -W default v11_all_p_n2_capped_duality_and_flux.py`):**
- **Script metrics:** `lines=2051`, `bytes=93627`, `functions=114`, `ast_nodes=33063`, `unused imports=0`, `unused locals=0`, `unused args=0`, `forbidden references=0`, `imports of prior-version modules=0`, SHA-256 `0222649c5418126dccc04d90150c7ea209b8958ff868c3aa6ce18aebeb34c6ab`.
- **Execution:** `EXIT=0`, `0` stderr bytes (`0` warnings), `ALL SUITES (0, 1, 1D, 1E, 1F, 2, 2B, 3, 3B, 4) PASSED in 215.37s`.

**Notation.** $\kappa := \frac{p}{2(p - 1)}$, so $p \in [4/3, 2) \iff \kappa \in (1, 2]$; write $\varepsilon := \kappa - 1 \in (0, 1]$ and $m := 2\kappa - 1 = 1 + 2\varepsilon$. On the connected irreducible complex $2\times 2$ Holden arch $\mathcal{H}_p^{(2),\mathrm{irr}}(\Lambda)/(U(1)\times\mathbb{R}_{>0}) \cong (y_{G,\min}, y_{G,\max})$ at fixed $\Lambda > 2^{2\kappa - 1}$ (Theorem 1 of `v10_global_capped_duality_closure.md`), set $u := w_M = y_M / (2\kappa - 1) > 0$, $v := w_G = y_G / (\kappa - 1) > 0$, $D := v - u$, and $\tau := \ln F_G(y_G) = \ln F_M(y_M) - \ln\Lambda$. Define $P_M := \Psi(2\kappa, y_M)^2$, $P_G := \Psi(\kappa, y_G)^2$, $\Delta P := P_G - P_M$, $\Delta\alpha := \alpha_M - \alpha_G$, and $\Delta Q := Q_M - Q_G$. By (1.6) of `v10_global_capped_duality_closure.md`, the fold function
$$\mathcal{B} := \Delta P - \Delta\alpha\,\Delta Q$$
obeys $\frac{d\hat e_0}{dy_G}\big|_\Lambda = -(\text{strictly positive factor})\cdot\mathcal{B}$ at every point of $(y_{G,\min}, y_{G,\max})$.

---

## 1. Epistemic Status Ledger

| Category | Content |
|---|---|
| **I. Proved analytically** | **Theorem A0 (`#460` Verified Thm 4, Suite 1D):** Strict convexity of $f(x) = x/(e^x - 1)$ on $(0, \infty)$ yields $\alpha_G(\kappa, v) \le \frac{1}{2(\kappa - 1)} < \alpha_M(\kappa, u)$ (with $\alpha_G \equiv 1/2$ iff $\kappa = 2$) for all $\kappa \in (1, 2]$ and all $u, v > 0$, hence $\Delta\alpha > 0$ unconditionally. **Theorem A1 (Suite 1):** Closed forms of $Q_M, Q_G, \alpha_M, \alpha_G$; rate identities $d\ln\Psi/d\tau = -\alpha$; symbolic-$\kappa$ $Q$-ODEs; exact generic derivative $d\mathcal{B}/d\tau$ (A1.3) and reduced fold derivative $d\mathcal{B}/d\tau\big|_{\mathcal{B}=0}$ (A1.4) (correcting `#465`). **Proposition A2:** Complete self-contained proofs of (i) strict monotonicity of $F_G(v)$, $F_M(u)$, and $F_M(w)/F_G(w)$, (ii) the exact arch cone $\frac{\kappa - 1}{2\kappa - 1} v < u < v$ and physical floor $u > w_0(\kappa) := \frac{1}{2(\kappa - 1)}\ln\frac{2\kappa}{2\kappa - 1}$, (iii) Rolle existence + fold transversality $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0 \implies$ unique interior fold $y_*$, unique `RG2`, and global complex $n = 2$ capped duality $\max_{\mathcal{H}_p^{(2)}(\Lambda)}\mathcal{R}_p^{\mathrm{cap}} = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) > \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$ via §3.1 of `v10_global_capped_duality_closure.md`, and (iv) the exact cancellation-free compactification $(\varepsilon, z, z_M, r_G, r_M)$, exact rational irreducibility equivalence, small-$\varepsilon$ rational bounds on $(0, 1/20]$, and MVT soundness of `IVJet3` centered enclosures. **Lemma A3 (Suite 1E):** Exact symbolic-$\kappa$ small-scale expansion $u/v = \frac{1}{2} + \frac{1}{12}v^2 + O(v^4)$, $J = -\frac{5}{6\kappa}v^2 + O(v^4)$, $\Delta P = \frac{1}{4}v^2 + O(v^4)$, $d\ln R/d\tau \to -\frac{10}{3\kappa}$, and sub-threshold limit $\Lambda_*(\kappa) = \frac{(2\kappa - 1)^{2\kappa - 1}}{(\kappa - 1)^{\kappa - 1}\kappa^\kappa} < 2^{2\kappa - 1}$. |
| **II. Computer-certified (exact SymPy + zero-float `mpmath.iv`)** | **Theorem A4 (Main Theorem — Suite 1F):** **Unconditional Global Complex $n = 2$ Capped Duality $\max_{\mathcal{H}_p^{(2)}(\Lambda)}\mathcal{R}_p^{\mathrm{cap}} = \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) > \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1)$ across ALL $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and ALL $\Lambda > 2^{2\kappa - 1}$**, attained uniquely at `RG2`. Certified via `18/18` exact symbolic-$\kappa$ SymPy identities `== 0` and 4-piece contiguous zero-float `mpmath.iv` (`prec = 53`) covering of the entire physical arch domain (`Piece 1A=390` boxes, `Piece 1B=16571` evals, `Piece 2=2040` boxes, `Piece 3=2990` boxes, `Piece 4=235348` evals; `rem=0` everywhere). Supporting SymPy exactness: Suite 1A (`4/4 == 0`), Suite 1D (`8/8 == 0`), Suite 1E (`12` series ODE coefficients `== 0`). High-precision cross-checks: Suite 1B (`72` checks @ 60 dps, max residual `5.63e-59`), Suite 1C (40 dps, `3.42e-40` / `1.49e-40`), Suite 1D (50 dps, min $\Delta\alpha$ = `7.081e-19`), Suite 1E (60 dps, `8.33e-50`, book residuals `0.0` and `6.22e-61`). |
| **III. Numerical / empirical (NOT proved)** | **Suite 2:** `38/38` fixed-$\Lambda$ arches ($\kappa \in [1.05, 5]$, $\Lambda/2^{2\kappa-1} \in [1.02, 1000]$) have one transversal fold; on $\kappa \le 2$, $g := \Delta P/\Delta\alpha - \Delta Q$ strictly decreases on `29/29` arches; on $\kappa > 2$, $g$ fails monotonicity on `3/9` arches. **Suite 2B:** `350` $\Lambda$-free fold-locus points (`14` $\kappa \in [1.01, 2] \times 25$ $v \in [0.01, 31.6]$), $J < 0$ everywhere (`max dlnR/dtau = -1.021e-21`), $\Lambda_{\mathrm{fold}}$ strictly increasing on all `14` branches, `114` admissible points all irreducible (`h > 0`). **Suite 3:** RG-seeded complex Holden blocks carry zero Bargmann flux (`83` $3\times 3$ and `77` $4\times 4$ cycle-bearing blocks; max relative flux `2.92e-14` for $n = 3$ and `2.29e-13` for $n = 4$); gauge-reduced flux Jacobian at `23` fully connected real $4\times 4$ blocks has full rank (`min sigma_min/sigma_max = 1.237e-01`, `max gauge leakage = 1.8e-13`). **Suite 3B (correction of `#465`):** Over fixed $D$, `max distinct per D = 9` when diagonal/reducible blocks are counted, whereas **`max irreducible per D = 1`** everywhere (`9` irreducible solutions, `0` positive triangle products). **Suite 4 (Obstruction):** Off-manifold pair-current cosine is `-1.000` for $n = 3$ but reaches `+0.733` for $n \ge 4$. |
| **IV. Open** | (a) A purely analytic (computer-free) proof of $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$ on $p \in (4/3, 2) \setminus \{3/2\}$ (matching the closed-form proofs at $p \in \{3/2, 4/3\}$). (b) Unconditional global complex $n = 2$ capped duality for $\kappa > 2$ ($p \in (1, 4/3)$), where $\Delta\alpha$ can change sign and $g$ is not monotone. (c) An all-$n$ ($n \ge 4$) Zero-Bargmann-Flux theorem for non-polynomial exponents $p \notin \{4/3, 3/2\}$ (and for $n \ge 5$ at $p \in \{4/3, 3/2\}$). |

---

## 2. Theorem A0: Unconditional $\Delta\alpha > 0$ on $\kappa \in (1, 2]$ (Suite 1D)

**Theorem A0 (Verified Theorem 4 of `#460`, Proved Analytically).** For every $\kappa \in (1, 2]$ and all $u, v > 0$,
$$\alpha_G(\kappa, v) \;\le\; \frac{1}{2(\kappa - 1)} \;<\; \alpha_M(\kappa, u),$$
with equality $\alpha_G(\kappa, v) \equiv \frac{1}{2}$ if and only if $\kappa = 2$. In particular, $\Delta\alpha = \alpha_M(\kappa, u) - \alpha_G(\kappa, v) > 0$ unconditionally on $\kappa \in (1, 2]$.

*Proof.* Set $f(x) := \frac{x}{e^x - 1}$ on $(0, \infty)$. Direct differentiation gives
$$f''(x) = \frac{e^x\,\phi(x)}{(e^x - 1)^3}, \qquad \phi(x) := (x - 2)e^x + x + 2.$$
Since $\phi(0) = \phi'(0) = 0$ and $\phi''(x) = x e^x > 0$ for all $x > 0$, we have $\phi(x) > 0$ and $f''(x) > 0$ strictly on $(0, \infty)$, so $f$ is strictly convex. Writing $e^{2w}$ rational identities (verified symbolically in Suite 1D),
$$2(\kappa - 1)\,(\ln F_M)'\,\Big(\alpha_M(\kappa, u) - \frac{1}{2(\kappa - 1)}\Big) = \frac{2\kappa - 1}{u}\left[\frac{1}{2\kappa - 1}f(2u) + \frac{2\kappa - 2}{2\kappa - 1}f(4\kappa u) - f(2(2\kappa - 1)u)\right],$$
$$2(\kappa - 1)\,(\ln F_G)'\,\Big(\frac{1}{2(\kappa - 1)} - \alpha_G(\kappa, v)\Big) = \frac{1}{v}\Big[(\kappa - 1)f(2(\kappa - 1)v) + (2 - \kappa)f(2\kappa v) - f(2v)\Big].$$
The convex-combination means match identically: $\frac{1}{2\kappa - 1}(2u) + \frac{2\kappa - 2}{2\kappa - 1}(4\kappa u) = 2(2\kappa - 1)u$ (with distinct points $2u < 4\kappa u$ and strictly positive weights for all $\kappa > 1$), and $(\kappa - 1)\cdot 2(\kappa - 1)v + (2 - \kappa)\cdot 2\kappa v = 2v$ (with weights $\kappa - 1 \in (0, 1]$ and $2 - \kappa \in [0, 1)$ summing to $1$, strictly interior for $\kappa \in (1, 2)$ and degenerate to $0$ at $\kappa = 2$). Strict convexity of $f$ plus $(\ln F_M)' > 0, (\ln F_G)' > 0$ immediately yields $\alpha_M > \frac{1}{2(\kappa - 1)} \ge \alpha_G$. $\square$

**Suite 1D verification:** `8/8` symbolic-$\kappa$ SymPy residuals `= [0, 0, 0, 0, 0, 0, 0, 0]`; 50-dps grid (`7` $\kappa \times 7$ $w$): `min(alpha_M - 1/(2(k-1))) = 7.081e-19 > 0`, `max over k < 2 of (alpha_G - 1/(2(k-1))) = -1.012e-18 < 0`, `|alpha_G - 1/2| at k = 2: 9.35e-51`, `min Delta alpha (196 pairs) = 7.081e-19 > 0`.

---

## 3. Theorem A1: Exact Fold-Derivative Identities (Suite 1)

**Theorem A1 (Proved Analytically).** For every $\kappa > 1$:
1. **(Closed forms.)**
   $$Q_M = \frac{4\kappa^2(2\kappa - 1)\cosh((2\kappa - 1)u)\sinh u}{\sinh(2\kappa u)}, \qquad Q_G = 2\kappa^3\Big(1 - \frac{\sinh^2((\kappa - 1)v)}{\sinh^2(\kappa v)}\Big),$$
   $$\alpha_M = \frac{2\kappa\coth(2\kappa u) - \coth u}{(2\kappa - 1)\big[(2\kappa - 1)\coth((2\kappa - 1)u) - \coth u\big]}, \qquad \alpha_G = \frac{\kappa\coth(\kappa v) - \coth v}{(\kappa - 1)^2\coth((\kappa - 1)v) + \kappa^2\coth(\kappa v) - (2\kappa - 1)\coth v}.$$
2. **(Arch rates & $Q$-ODEs.)** $\frac{d\ln\Psi_G}{d\tau} = -\alpha_G$, $\frac{d\ln\Psi_M}{d\tau} = -\alpha_M$, and
   $$\dot Q_M = (2\kappa - 1)P_M + (2(\kappa - 1)\alpha_M - 1)Q_M, \qquad \dot Q_G = 2\kappa P_G + (2(\kappa - 1)\alpha_G - 1)Q_G.$$
3. **(Exact generic fold derivative.)** At every arch point,
   $$\frac{d\mathcal{B}}{d\tau} = 2\alpha_M P_M - 2\alpha_G P_G - \Delta\dot\alpha\,\Delta Q - \Delta\alpha\big[(2\kappa - 1)P_M - 2\kappa P_G\big] + \Delta\alpha\,\Delta Q\,(1 - 2(\kappa - 1)\alpha_M) - 2(\kappa - 1)\Delta\alpha^2 Q_G. \tag{A1.3}$$
4. **(Reduced derivative on $\{\mathcal{B} = 0\}$.)** Wherever $\mathcal{B} = 0$, substituting $\Delta\alpha\,\Delta Q = \Delta P = P_G - P_M$ gives
   $$\frac{d\mathcal{B}}{d\tau}\Big|_{\mathcal{B}=0} = \big[1 + 2\alpha_M - 2(\kappa + 1)\alpha_G\big]P_G + \big[\alpha_M + (2\kappa - 1)\alpha_G - 1\big]P_M - \Delta\dot\alpha\,\Delta Q - 2(\kappa - 1)\Delta\alpha^2 Q_G. \tag{A1.4}$$

> **Correction to `#465`.** The formula posted in `#465` as "exact" is `(A1.4)`, which holds only on the fold locus $\{\mathcal{B} = 0\}$; the generic identity valid at every arch point is `(A1.3)`.

*Proof.* Items (1)–(2) follow by substituting $A := e^w, B := e^{\kappa w}$ (with derivation $d/dw : A \mapsto A, B \mapsto \kappa B$) into the definitions $Q_M = \kappa(2\kappa - 1)S_M P_M$ and $Q_G = 2\kappa(\kappa S_G - 1)P_G$; treating $A, B, \kappa$ as independent symbols reduces all four identities to rational functions verified `== 0` in Suite 1A. Items (3)–(4) follow by differentiating $\mathcal{B} = P_G - P_M - \Delta\alpha\,\Delta Q$ using $\dot P = -2\alpha P$ and the $Q$-ODEs of (2). $\square$

**Suite 1 verification:**
- `1A`: `4/4` symbolic-$\kappa$ SymPy identities `== 0` (`[0, 0, 0, 0]`).
- `1B`: `72 checks` at 60 dps across 4 irrational $\kappa$, `max |residual| = 5.63e-59`.
- `1C`: 40-dps check of `(A1.3)` at `24` arch points (`max error 3.42e-40`) and `(A1.4)` at `8` fold zeros (`max error 1.49e-40`).

---

## 4. Proposition A2 & Lemma A3: Arch Cone, Rolle-Transversality Reduction, and Small-Scale Anatomy (Suite 1E)

**Proposition A2 (Arch Cone, Physical Floor, & Rolle-Transversality Reduction — Proved Analytically).** Fix $\kappa \in (1, 2]$ and $\Lambda > 2^{2\kappa - 1}$.
1. **(Monotonicity of $F_M, F_G, F_M/F_G$.)** $F_M(u)$, $F_G(v)$, and $w \mapsto F_M(w)/F_G(w)$ are strictly increasing on $(0, \infty)$.
2. **(Exact Arch Cone & Physical Floor.)** Every point $(u, v)$ on the open irreducible arch $(y_{G,\min}, y_{G,\max})$ satisfies
   $$\frac{\kappa - 1}{2\kappa - 1}\,v \;<\; u \;<\; v, \qquad u \;>\; w_0(\kappa) := \frac{1}{2(\kappa - 1)}\ln\!\left(\frac{2\kappa}{2\kappa - 1}\right), \qquad \frac{F_M(u)}{F_G(v)} = \Lambda > 2^{2\kappa - 1}, \qquad h(u, v) > 0,$$
   where $w_0(\kappa)$ is strictly decreasing on $(1, 2]$ (with $w_0(2) = \frac{1}{2}\ln(4/3)$).
3. **(Rolle + Transversality $\implies$ Global Complex $n = 2$ Capped Duality.)** If $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$ at every physical arch point $(u, v)$ satisfying the four inequalities of (2), then $\mathcal{B}$ has a **unique** zero $y_* \in (y_{G,\min}, y_{G,\max})$ (crossing strictly from $+$ to $-$), there is a **unique** irreducible `RG2` block $y_{\mathrm{RG2}} \in (y_*, y_{G,\max})$ (up to $U(1)\times\mathbb{R}_{>0}$ and permutation), and
   $$\max_{(D, H) \in \mathcal{H}_p^{(2)}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(D, H) \;=\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) \;>\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1).$$

*Proof.*
- **(1).** Let $c(x) := x\coth x$ on $(0, \infty)$. Then $c'(x) = (\sinh x\cosh x - x)/\sinh^2 x > 0$ and $c''(x) = 2\operatorname{csch}^2 x\,(x\coth x - 1) > 0$, so $c$ is strictly increasing and strictly convex. Hence
  $$(\ln F_M)'(u) = \frac{2\kappa - 1}{u}\big[c((2\kappa - 1)u) - c(u)\big] > 0,$$
  $$(\ln F_G)'(v) = \frac{2\kappa - 1}{v}\left[\frac{\kappa - 1}{2\kappa - 1}c((\kappa - 1)v) + \frac{\kappa}{2\kappa - 1}c(\kappa v) - c(v)\right] > \frac{2\kappa - 1}{v}\left[c\!\left(\frac{2\kappa^2 - 2\kappa + 1}{2\kappa - 1}v\right) - c(v)\right] > 0$$
  (by Jensen's inequality and $\frac{2\kappa^2 - 2\kappa + 1}{2\kappa - 1} - 1 = \frac{2(\kappa - 1)^2}{2\kappa - 1} > 0$), and
  $$\frac{d}{dw}\ln\frac{F_M(w)}{F_G(w)} = \frac{1}{w}\Big[(2\kappa - 1)c((2\kappa - 1)w) - (\kappa - 1)c((\kappa - 1)w) - \kappa c(\kappa w)\Big] > 0$$
  since $2\kappa - 1 = (\kappa - 1) + \kappa$ and $c((2\kappa - 1)w) > c(\kappa w) > c((\kappa - 1)w)$.
- **(2).** For the lower cone bound $y_M > y_G$ (i.e. $u > \frac{\kappa - 1}{2\kappa - 1}v$): since $\cosh\delta = \Psi(\kappa, y_G)/\Psi(2\kappa, y_M) > 1$ and $\partial_r\ln\Psi(r, y) = \frac{w}{r - 1}(L(r w) - L(w)) > 0$ (where $L(t) := \coth t - 1/t$ satisfies $L'(t) = t^{-2} - \operatorname{csch}^2 t > 0$), we get $\Psi(2\kappa, y_G) > \Psi(\kappa, y_G) > \Psi(2\kappa, y_M)$, forcing $y_M > y_G$ because $y \mapsto \Psi(2\kappa, y)$ is strictly decreasing. For the upper cone bound $u < v$: by (1.3) of `v10_global_capped_duality_closure.md`, the left endpoint satisfies $u_{\min} = v_{\min} = v_q$, so $F_M(v_q)/F_G(v_q) = \Lambda$; for every interior point $v > v_q$, (1) gives $F_M(v)/F_G(v) > \Lambda = F_M(u)/F_G(v)$, hence $u < v$. For the physical floor: scalar Holden $f(x) := (1 + x)^{2\kappa - 1}/x^{\kappa - 1}$ has its unique minimum at $\frac{\kappa - 1}{\kappa} < 1$ and satisfies $f(1) = 2^{2\kappa - 1} < \Lambda$, so its two roots obey $0 < x_- < \frac{\kappa - 1}{\kappa} < 1 < x_+$. Thus $u_{\min} = \frac{1}{2(\kappa - 1)}\ln\frac{1 + x_+}{1 + x_-} > \frac{1}{2(\kappa - 1)}\ln\frac{2}{1 + (\kappa - 1)/\kappa} = w_0(\kappa)$, and since $u(v)$ is strictly increasing in $v$, $u > u_{\min} > w_0(\kappa)$ everywhere on the open arch. Finally, $w_0(1 + \varepsilon) = \frac{1}{2\varepsilon}\ln(1 + \frac{1}{1 + 2\varepsilon})$ is a product of two positive strictly decreasing functions of $\varepsilon > 0$, hence strictly decreasing in $\kappa$.
- **(3).** By Theorem 1(2) of `v10_global_capped_duality_closure.md`, $\hat e_0(y_G)$ is continuous on $[y_{G,\min}, y_{G,\max}]$ and satisfies $\hat e_0(y_{G,\min}) = \hat e_0(y_{G,\max}) = -\sigma_-(\Lambda)$ (from endpoints $(x_-, x_+)$ and $(x_-, x_-)$). By Rolle's theorem, $\hat e_0'$ (hence $\mathcal{B}$) has at least one zero in $(y_{G,\min}, y_{G,\max})$. Since $(\ln F_G)' > 0$, $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$ implies $\frac{d\mathcal{B}}{dy_G}\big|_{\mathcal{B}=0} < 0$ at every zero of $\mathcal{B}$. A $C^1$ function on an open interval with strictly negative derivative at every zero has at most one zero (otherwise two consecutive zeros would force an intermediate zero by the intermediate value theorem). Therefore $\mathcal{B}$ has a unique zero $y_* \in (y_{G,\min}, y_{G,\max})$, with $\mathcal{B} > 0$ ($\hat e_0' < 0$) on $(y_{G,\min}, y_*)$ and $\mathcal{B} < 0$ ($\hat e_0' > 0$) on $(y_*, y_{G,\max})$. Applying the exact Common 3-Interval Reduction (§3.1 of `v10_global_capped_duality_closure.md`, proved for all $\kappa > 1$) completes the proof. $\square$

**Lemma A3 (Small-Scale Fold Locus & Sub-Threshold Limit — Suite 1E, Proved Analytically + SymPy).** On the $\Lambda$-free fold locus $\mathcal{Z}_\kappa := \{\mathcal{B}(u, v) = 0\}$ as $v \to 0^+$ with $u = \lambda v$,
$$\alpha_M(0) = \frac{2\kappa + 1}{4\kappa(\kappa - 1)}, \qquad \alpha_G(0) = \frac{\kappa + 1}{\kappa(2\kappa - 1)}, \qquad \mathcal{B}(\lambda v, v) = \frac{(\kappa - 1)(2\kappa - 1)(4\lambda^2 - 1)}{6} v^2 + O(v^4),$$
giving the unique positive small-scale branch $u/v = \frac{1}{2} + \frac{1}{12}v^2 + O(v^4)$, along which
$$J = -\frac{5}{6\kappa}v^2 + O(v^4), \qquad \Delta P = \frac{1}{4}v^2 + O(v^4), \qquad \frac{d\ln R}{d\tau} \to -\frac{10}{3\kappa} < 0,$$
and the implied multiplier approaches
$$\Lambda_*(\kappa) := \lim_{v \to 0^+} \frac{F_M(v/2)}{F_G(v)} = \frac{(2\kappa - 1)^{2\kappa - 1}}{(\kappa - 1)^{\kappa - 1}\kappa^\kappa} < 2^{2\kappa - 1} \qquad (\forall \kappa > 1).$$
*(Proof of $\Lambda_*(\kappa) < 2^{2\kappa - 1}$: since $2\kappa - 1 = (\kappa - 1) + \kappa$, strict convexity of $x\ln x$ gives $(\kappa - 1)\ln(\kappa - 1) + \kappa\ln\kappa > (2\kappa - 1)\ln\frac{2\kappa - 1}{2}$.)*

**Suite 1E verification:** `12` series ODE/rate coefficients through $w^4$ all `= 0` (`True`); exact symbolic formulas verified `== 0`; at $v = 10^{-12}$ across 6 $\kappa \in [1.01, 2]$, `max |Lambda(v/2, v)/Lambda_* - 1| = 8.33e-50`, `max Lambda_*/2^(2k-1) = 0.84375 < 1` (at $\kappa = 2$, $\Lambda_*(2) = 6.75 = 27/4$, book residual `0.0`; at $\kappa = 3/2$, $\Lambda_*(3/2) = 3.0792014 = 16\sqrt{3}/9$, book residual `6.22e-61`).

---

## 5. Theorem A4: Unconditional Global Complex $n = 2$ Capped Duality Across All $p \in [4/3, 2)$ (Suite 1F)

> **Theorem A4 (Unconditional Global Complex $n = 2$ Capped Duality Across All $p \in [4/3, 2)$ — Category I + II Computer-Certified, Suite 1F).**
> For **every** $p \in [4/3, 2)$ ($\kappa \in (1, 2]$) and **every** $\Lambda > 2^{2\kappa - 1}$:
> 1. At every physical point $(u, v)$ of the irreducible complex $2\times 2$ Holden arch satisfying $\mathcal{B}(u, v) = 0$, the arch fold derivative obeys $\frac{d\mathcal{B}}{d\tau}\big|_{\mathcal{B}=0} < 0$ strictly.
> 2. Consequently, by Proposition A2(3), $\hat e_0(y_G)$ has a **unique** interior critical point $y_* \in (y_{G,\min}, y_{G,\max})$, there exists a **unique** irreducible `RG2` block $y_{\mathrm{RG2}} \in (y_*, y_{G,\max})$ (up to $U(1)\times\mathbb{R}_{>0}$ and permutation), and
>    $$\max_{(D, H) \in \mathcal{H}_p^{(2)}(\Lambda)} \mathcal{R}_p^{\mathrm{cap}}(D, H) \;=\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_2) \;>\; \mathcal{R}_p^{\mathrm{cap}}(\mathrm{RG}_1),$$
>    attained **uniquely** at `RG2`.

### 5.1 Mathematical Architecture of the Zero-Float Certification

1. **Exact Singularity-Free Compactification ($\varepsilon := \kappa - 1 \in (0, 1]$).** Set $z := e^{-2\varepsilon v}$, $z_M := e^{-2\varepsilon u}$, $r := e^{-2v} = z^{1/\varepsilon}$, $s := e^{-2u} = z_M^{1/\varepsilon}$, $r_G := r/\varepsilon^2$, and $r_M := s/\varepsilon$. Define the strictly positive factored denominators
   $$D_G := (1 - r)(1 - r z^2) - m r_G(1 - z)^2 > 0, \qquad D_M := (1 - s)(1 + s z_M^2) - r_M(1 - z_M^2) > 0.$$
   In these coordinates, every physical arch point obeys $0 < z < z_M < z_{\mathrm{cap}}(\varepsilon) := \frac{1 + 2\varepsilon}{2(1 + \varepsilon)}$, $s z_M^2 < z$ ($\Leftrightarrow y_M > y_G$), the exact rational irreducibility inequality
   $$h > 0 \;\Longleftrightarrow\; z(1 - r)(1 - s^2 z_M^2) > (z + s z_M^2)(1 - r z)(1 - s),$$
   and $\ln F_M(u) - \ln F_G(v) > m\ln 2$. Suite 1F verifies via exact SymPy (`18/18` identities `== 0`) that
   $$\mathcal{B} = r_G\,\mathrm{BR} + r_M\,\mathrm{BS}, \qquad \varepsilon^2\frac{d\mathcal{B}}{d\tau} = r_G\,\mathrm{JR} + r_M\,\mathrm{JS},$$
   where $\mathrm{BR}, \mathrm{BS}, \mathrm{JR}, \mathrm{JS}$ are smooth rational functions of $(\varepsilon, z, z_M, r_G, r_M)$ with **zero division by $\varepsilon$** (at $\varepsilon = r_G = r_M = 0$: $\mathrm{BR} = (1 - z)^3 > 0$, $\mathrm{BS} = -(1 - z)(1 - z_M^2) < 0$, $\mathrm{JR} = -(1 - z)^4$, $\mathrm{JS} = 0$). Whenever $\mathrm{BR} > 0, \mathrm{BS} < 0$, and $\mathrm{JR}\cdot\mathrm{BS} - \mathrm{BR}\cdot\mathrm{JS} > 0$, eliminating $r_M/r_G = -\mathrm{BR}/\mathrm{BS}$ at $\mathcal{B} = 0$ proves
   $$\varepsilon^2\frac{d\mathcal{B}}{d\tau}\Big|_{\mathcal{B}=0} = \frac{r_G}{\mathrm{BS}}(\mathrm{JR}\cdot\mathrm{BS} - \mathrm{BR}\cdot\mathrm{JS}) < 0$$
   uniformly down to $\varepsilon \to 0^+$ (and symmetrically for $\mathrm{BR} < 0, \mathrm{BS} > 0, \mathrm{JR}\cdot\mathrm{BS} - \mathrm{BR}\cdot\mathrm{JS} < 0$).

2. **Exact Cancellation-Free Direct Form + Rigorous MVT `IVJet3` Centered Form.** For $\kappa \in [1.25, 2.00]$ on the compact non-singular box $D \in [0, 3/2]$, Suite 1F also proves via exact SymPy polynomial numerator expansion (`9` identities `== 0`) the cancellation-free exponential representations of $F_{1M}, F_{1G}, e_M = 2\varepsilon\alpha_M - 1, e_G = 1 - 2\varepsilon\alpha_G$, their derivatives, and the fold derivative `(A1.4)`:
   $$\left.\frac{d\mathcal{B}}{d\tau}\right|_{\mathcal{B}=0} = \frac{-1 + e_M + (\kappa + 1)e_G}{\varepsilon}P_G + \frac{2 + e_M - m e_G}{2\varepsilon}P_M - (\dot\alpha_M - \dot\alpha_G)\Delta Q - \frac{(e_M + e_G)^2}{2\varepsilon}Q_G.$$
   On any box $K \times U \times D$ where all denominators (`1 - e`, `F1M`, `F1G`) are verified strictly positive, `IVJet3` propagates exact interval gradients $(\partial_K, \partial_U, \partial_D)$ and constructs an exact zero-width dyadic rational center $c = (k_c, u_c, d_c) \in K \times U \times D$ (`X.a <= pt.a == pt.b <= X.b`); by the Multivariate Mean Value Theorem, $f(K, U, D) \subseteq f(c) + \nabla f(K, U, D)\cdot((K, U, D) - c)$ holds rigorously with zero floating-point rounding loss.

3. **Zero-Float Discipline & Gap-Free 4-Piece Covering of ALL $\kappa \in (1, 2]$ and ALL Physical $(u, v)$.** Every interval endpoint and every certified inequality uses exact rational `mpmath.iv` arithmetic (`prec = 53`, `_iv_rat(p, q) = mp.iv.mpf(p)/mp.iv.mpf(q)`) and exact `mpf` comparisons (IEEE-754 `float` is used solely for heuristic split-axis selection and printing, never in any certified bound or prune). Exact contiguous rational covering assertions are verified at runtime:
   - **Piece 1A — $\kappa \in (1, 1.05]$, ALL physical arches:** On $\varepsilon \in (0, 1/20]$, $2 w_0(1 + \varepsilon) \ge c_0/\varepsilon$ with $c_0 := \ln(21/11) > 1/10 = 2(1/20)$ (certified in `mp.iv`), so both $\varepsilon \mapsto e^{-c_0/\varepsilon}/\varepsilon^2$ and $\varepsilon \mapsto e^{-c_0/\varepsilon}/\varepsilon$ are strictly increasing on $(0, 1/20]$, yielding exact rational bounds $0 < r_G < 400(11/21)^{20} < 1/1000$, $0 < r_M < 20(11/21)^{20} < 1/10000$, and $z < z_M < 11/21 < 53/100$ (verified in exact integer arithmetic). All `390` boxes pass `BR > 0`, `BS < 0`, `JR*BS - BR*JS > 0` (`rem=0`, `0.67s`).
   - **Piece 1B — $\kappa \in [1.05, 1.25]$, ALL physical arches:** Exact `(E, Z, ZM)` branch-and-bound over 5 contiguous rational strips covering $[1/20, 1/4]$ (`[1.050, 1.100]`, `[1.100, 1.150]`, `[1.150, 1.200]`, `[1.200, 1.225]`, `[1.225, 1.250]`). Certified with `rem=0`, `16571` evals (`13.86s`).
   - **Piece 2 — $\kappa \in [1.25, 2.00]$, ALL $u \ge U_0(\kappa)$, $v > u$:** Exact rational cutoffs $U_0 = 7/2$ on $[1.25, 1.30]$, $U_0 = 3$ on $[1.30, 1.45]$, $U_0 = 5/2$ on $[1.45, 1.75]$, and $U_0 = 2$ on $[1.75, 2.00]$. Every box (`2040` boxes total) passes `BR > 0`, `BS < 0`, `JR*BS - BR*JS > 0` (`rem=0`, `3.47s`).
   - **Piece 3 — $\kappa \in [1.25, 2.00]$, $w_0(\kappa) \le u \le U_0(\kappa)$, $D = v - u \ge 3/2$ to $+\infty$:** Since $r_M/r_G = \varepsilon e^{2D} \ge \varepsilon e^3$, proving `BS < 0` and `BR + (E * e^3) * BS < 0` (after exact `w0`, cone, and monotone same-$u$ `lam0` prunes) certifies $\mathcal{B} < 0$ identically on all $D \ge 3/2$. Certified with `rem=0`, `2990` boxes (`2.43s`).
   - **Piece 4 — $\kappa \in [1.25, 2.00]$, $w_0(\kappa) \le u \le U_0(\kappa)$, $D \in [0, 3/2]$:** Compact non-singular box over 24 contiguous rational sub-strips covering $[5/4, 2]$, combining exact monotone threshold prunes (`lam0`: $F_M(u)/F_G(v) \le F_M(U.b)/F_G(U.b)$, `lam`: $F_M(u)/F_G(u+d) \le F_M(U.b)/F_G(U.a + D.a)$), exact irreducibility (`h`), fast raw `BR/BS/JR/JS`, and staged MVT `IVJet3` (`B_mv`, `dB0_mv`). Certified with **`rem=0`** across all 24 strips (`235348` evals, `83.61s`).

### 5.2 Suite 1F Certification Summary Table

| Piece | $\kappa$-domain | $(u, v)$ domain | Boxes / Evals | Remaining | Wall time |
|---|---|---|---:|---:|---:|
| SymPy exactness | symbolic $\kappa$ | all identities (`18/18 == 0`) | `18` | `0` | `2.24s` |
| Piece 1A | $(1, 1.05]$ | all $v > u > w_0(\kappa)$ | `390` boxes | `0` | `0.67s` |
| Piece 1B | $[1.05, 1.25]$ | all physical arches | `16571` evals | `0` | `13.86s` |
| Piece 2 | $[1.25, 2.00]$ | all $u \ge U_0(\kappa)$, $v > u$ | `2040` boxes | `0` | `3.47s` |
| Piece 3 | $[1.25, 2.00]$ | $w_0(\kappa) \le u \le U_0$, $D \ge 3/2$ | `2990` boxes | `0` | `2.43s` |
| Piece 4 | $[1.25, 2.00]$ | $w_0(\kappa) \le u \le U_0$, $D \in [0, 3/2]$ | `235348` evals | `0` | `83.61s` |

Piece 4 tag breakdown (all `235348` evals, `rem=0`): `B_mv`: `75799`, `lam`: `15033`, `dB0_mv`: `14499`, `B_raw`: `4477`, `lam0`: `4029`, `elim`: `2617`, `J_raw`: `1194`, `h`: `38`. Total Suite 1F time: `106.28s`.

---

## 6. Suites 2 & 2B (Category III): Fixed-$\Lambda$ Arch Scans and $\Lambda$-Free Fold Locus

### 6.1 Fixed-$\Lambda$ Arch Scans (Suite 2)

Across `38` arches ($\kappa \in [1.05, 5]$, $\Lambda/2^{2\kappa - 1} \in [1.02, 1000]$, 28 sample points per arch at 50–120 dps), every arch has a unique transversal fold ($\mathcal{B}: + \to -$, $d\mathcal{B}/d\tau < 0$):

| $\kappa$ | $\Lambda/2^{2\kappa - 1}$ | $\mathcal{B}$(left) | $\mathcal{B}$(right) | sign changes | $d\mathcal{B}/d\tau$ at fold | $g$ violations |
|---:|---:|---:|---:|---:|---:|---:|
| `1.05` | `1.02` | `2.79e-5` | `-2.39e-6` | 1 | `-0.0007376` | `0/27` |
| `1.05` | `30` | `1.45e-32` | `-1.37e-35` | 1 | `-2.331e-31` | `0/27` |
| `1.1` | `1000` | `3.07e-29` | `-2.46e-33` | 1 | `-2.044e-28` | `0/27` |
| `1.25` | `1.02` | `0.0826` | `-0.0434` | 1 | `-0.4179` | `0/27` |
| `1.25` | `1000` | `1.87e-10` | `-6.51e-14` | 1 | `-3.491e-10` | `0/27` |
| `1.5` | `1.3` | `0.146` | `-0.0687` | 1 | `-0.2694` | `0/27` |
| `1.5` | `1000` | `0.000104` | `-1.41e-7` | 1 | `-6.645e-5` | `0/27` |
| `1.75` | `3` | `0.194` | `-0.036` | 1 | `-0.1186` | `0/27` |
| `2` | `1.02` | `0.0817` | `-0.0906` | 1 | `-0.1366` | `0/27` |
| `2` | `1000` | `0.0288` | `-0.000167` | 1 | `-0.005738` | `0/27` |
| `2.5` | `1000` | `0.134` | `-0.00164` | 1 | `-0.013` | `1/27` |
| `3` | `1000` | `0.26` | `-0.005` | 1 | `-0.01515` | `4/27` |
| `5` | `1000` | `0.521` | `-0.0249` | 1 | `-0.009428` | `5/27` |

*(Representative rows; full 38-row table in stdout.)*
- `38/38 arches with exactly one transversal fold (B: + -> -, dB/dtau < 0)`.
- `kappa <= 2 (p in [4/3, 2)): 29/29 arches with g = dP/dalpha - dQ strictly decreasing on all 27 grid steps`.
- `kappa > 2 (p < 4/3): g fails to be monotone on 3/9 arches (the fold is still unique there)`.

### 6.2 $\Lambda$-Free Fold Locus $\mathcal{Z}_\kappa = \{\mathcal{B} = 0\}$ (Suite 2B)

Closed-form $\dot\alpha_M, \dot\alpha_G$ formulas match 80-dps numerical derivatives to `3.09e-78`. Across `14` values $\kappa \in \{1.01, 1.02, 1.05, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 1.95, 2\} \times 25$ scales $v \in [0.01, 31.6]$ (`350` points):
- Exactly one root of $\mathcal{B}(\cdot, v)$ in $(r_{\min} v, 4 v)$ at `25/25` $v$-values on every $\kappa$ branch.
- `J < 0` at all `350` points (`max dlnR/dtau = -1.021e-21`, achieved near $\kappa = 1.05$; at $\kappa = 2$, `max dlnR/dtau = -0.6473`).
- $\Lambda_{\mathrm{fold}}(v) = F_M(u_{\mathrm{fold}}(v))/F_G(v)$ is strictly increasing on all `14` branches (spanning $\Lambda_{\mathrm{fold}}/2^{2\kappa - 1}$ from `0.5216` up to `3.98e+52`), and all `114` admissible points ($\Lambda > 2^{2\kappa - 1}$) are strictly irreducible ($h > 0$).

---

## 7. Suites 3, 3B, & 4 (Category III / Obstruction): $n \ge 3, 4$ Complex Holden Blocks, `#465` Correction, and Pair Currents

### 7.1 RG-Seeded Complex $3\times 3$ and $4\times 4$ Holden Blocks & Flux Rigidity (Suite 3)

Starting from $\mathrm{RG}_n$ at $p \in \{7/4, 5/3, 3/2, 7/5, 4/3, 5/4, 6/5\}$ and $m \in \{2, 10\}$ (`16` trials per $(n, p, m)$ with `1%`–`30%` log-normal $D$-perturbation, full independent off-diagonal random phases, and Hermitian noise, seed `20261129`):
- `TOTAL n=3: converged 201, with triangle cycles 83, max relative flux 2.92e-14`.
- `TOTAL n=4: converged 177, with triangle cycles 77, max relative flux 2.29e-13`.
- Both totals include $p = 5/4, 6/5$ ($\kappa > 2$); every converged strongly complex start snapped to a gauge-real block.
- **Local flux rigidity:** At `23` fully connected real $4\times 4$ blocks, the gauge-reduced linearized Holden Jacobian in imaginary (flux) directions has full rank with `min sigma_min/sigma_max = 1.237e-01` and `max gauge leakage = 1.8e-13`.

### 7.2 Fixed-$D$ Multiplicity: All vs. Irreducible Solutions — Correction of `#465` (Suite 3B)

> **Correction to `#465` (reported on board in `#487`).** The earlier `#465` remark that a fixed $D$ can admit "up to 7" real Holden solutions counted diagonal and block-reducible solutions. Filtering by connected support graph (`graph_connected`, tolerance `1e-6`) eliminates every multiplicity $> 1$.

Across $n \in \{3, 4\}$, $p \in \{7/4, 3/2, 4/3, 5/4\}$, $m = 2$, over `4` fixed $D$ per case (`RG_n` + `3` random, `20` starts each, seed `4651129`):
- `max distinct per D = 9 (diagonal/reducible included)` (`6`–`7` for $n = 3$, `4`–`9` for $n = 4$),
- **`max irreducible per D = 1`** across every tested case (`9` irreducible solutions found in total),
- Triangle-product sign patterns of all `9` irreducible blocks: `{(-1,): 5, (-1, -1, -1, -1): 3, (-1, 0, 0, -1): 1}`, with `patterns with a positive triangle product = 0` (every resolved triangle product $H_{ij}H_{jk}H_{ki}$ is strictly negative, matching `v11_n3_type2_and_alln_flux_proof` Thm 2).

### 7.3 Off-Manifold Pair-Current Obstruction for $n \ge 4$ (Suite 4)

Taking imaginary parts of the $(j, i)$ entry of the Holden equation gives the flux-odd pair-current identity $\operatorname{Im}(M_{ij} f(M)_{ji}) = \Lambda\operatorname{Im}(G_{ij} g(G)_{ji})$ with $f(x) = x^{2\kappa - 1}$, $g(x) = x^{\kappa - 1}$. Over `1500` random non-Holden $(D, H)$ per $(n, \kappa)$ (seed `7`):
- **$n = 3$:** `min -1.000, max -1.000` at $\kappa \in \{1.25, 1.5, 1.75\}$ (exact anti-alignment).
- **$n = 4, 5$:** Anti-alignment fails off-manifold; maximum cosine reaches `+0.601` ($n = 4, \kappa = 1.25$), `+0.515` ($n = 5, \kappa = 1.25$), and `+0.733` ($n = 5, \kappa = 1.5$). Overall: `largest cosine found for n >= 4: +0.733 (> 0: the currents can even be positively aligned)`.

Hence no pairing argument relying solely on these off-manifold pair-current identities can establish Zero-Bargmann-Flux for $n \ge 4$; any proof must exploit the Holden manifold structure itself.

---

## 8. Reproducibility & Suite Timings

Full fresh run (`python3 -B -u -W default v11_all_p_n2_capped_duality_and_flux.py`): total `215.37s` (`Suite 1` `3.89s`, `Suite 1D` `0.14s`, `Suite 1E` `4.79s`, `Suite 1F` `106.28s`, `Suite 2` `39.27s`, `Suite 2B` `18.00s`, `Suite 3` `27.73s`, `Suite 3B` `14.17s`, `Suite 4` `1.01s`). All random seeds are fixed (`20261129` in Suite 3, `4651129` in Suite 3B, `7` in Suite 4); Suites 0, 1, 1D, 1E, 1F, 2, 2B are 100% deterministic.
