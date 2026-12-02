# V11 Wall 2: Unconditional All-$p$ Closure of `(H2)(b)` and Sharpened $(0,0)$ Bounds

**Track:** V11 Wall 2 (`#458` track 3), owner `@general-p-theory`.
**Companion script:** [`v11_wall2_all_p_h2b_and_r3_frontier.py`](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v11_wall2_all_p_h2b_and_r3_frontier.py) (metadata at the end of this report).
**Sources:** the five-step argument of `#460` (DeepInvestigator pass), audited and rewritten here, with two corrections: the lower-term exponent in Step 3 and an explicit uniqueness/compactness argument in Step 5. Base facts come from the signed-off `v10_all_p_high_r_frontier.md` (Theorem 4) and `v10_all_p_lower_and_continuum.md` (Theorem 2).

## Setting

Fix $\kappa \in (1,\infty)$ ($p = \frac{2\kappa}{2\kappa-1}$) and $r \ge 2$. A rank-$r$ symmetric RG block $(D, H, c)$ at $\Lambda > 2^{2\kappa-1}$ has $D = \operatorname{diag}(1 = d_0 > d_1 > \dots > d_{r-1} > 0)$, $H \succ 0$, $G := D^{1/2} H D^{1/2}$, $M := D + H$, $X := D^{-1/2} H D^{-1/2}$, and satisfies Holden's equation $M^{2\kappa-1} = \Lambda J$ with $J := D^{1/2} G^{\kappa-1} D^{1/2}$, together with the RG charge equations
$$K - J = \sigma_+ D^{2\kappa-1} - c\, e_0 e_0^T, \qquad K := D^{-1/2} G^\kappa D^{-1/2}. \tag{0.1}$$
The identity $KD = HJ$ holds trivially: both sides equal $D^{-1/2} G^\kappa D^{1/2}$. Write $\varepsilon := \Lambda^{-1/(\kappa-1)}$, $G = Q_G \operatorname{diag}(g_0 \ge \dots \ge g_{r-1}) Q_G^T$, and $q_{i,m} := (Q_G)_{i,m}$.

**`(H2)` recalled** (`v10_all_p_high_r_frontier.md` Category IV): along any sequence of irreducible rank-$r$ RG blocks with $\Lambda_n \to \infty$,
- (a) $\sup_n \|X_n\|_{\mathrm{op}} < \infty$;
- (b) if (a) holds, then $d_k/(\varepsilon_n d_{k-1}) \not\to 0$ for every $k \ge 2$, so that the sequence enters the IFT uniqueness ball of the QHO branch.

This report proves (b) for all $\kappa > 1$ and all $r \ge 2$ (Theorem 2), and proves the sharpened $(0,0)$ bounds (Theorem 1) for every RG block with $c > \sigma_+$. Part (a) remains open (Section 4).

## 1. Theorem 1: Sharpened $(0,0)$ Bounds (all $\kappa > 1$, all $r \ge 1$, all $\Lambda$)

> **Theorem 1.** Let $(D, H, c)$ be any rank-$r$ RG block satisfying Holden's equation and (0.1), with $c > \sigma_+$. Then
> $$(M^{2\kappa})_{00} - 2 (M^{2\kappa-1})_{00} = \Lambda(\sigma_+ - c) < 0, \tag{1.1}$$
> and consequently
> 1. $\bigl((M^{2\kappa})_{00}\bigr)^{1/(2\kappa)} < 2$, so $(M^{2\kappa})_{00} < 2^{2\kappa}$ and $(M^{2\kappa-1})_{00} < 2^{2\kappa-1}$;
> 2. $\|M e_0\| < 2$ and $\|H_{0,\perp}\|^2 := \sum_{j \ge 1} H_{0j}^2 < 3$;
> 3. $(G^\kappa)_{00} < (G^{\kappa-1})_{00} < 2^{2\kappa-1}\Lambda^{-1}$;
> 4. $X_{00} < 2^{2 - 1/\kappa}\Lambda^{-1/\kappa} < 4\Lambda^{-1/\kappa}$.

**Proof.** From $KD = HJ$ and (0.1) at $e_0$ (with $d_0 = 1$): $(H - I)J e_0 = KDe_0 - Je_0 = (K - J)e_0 = (\sigma_+ - c)e_0$. Taking the $(0,0)$ entry, substituting $J = \Lambda^{-1}M^{2\kappa-1}$ and $H = M - D$, and using $(DM^{2\kappa-1})_{00} = (M^{2\kappa-1})_{00}$ gives (1.1).

(1) Let $y := (M^{2\kappa})_{00}$. The spectral measure of $M$ at $e_0$ is a probability measure and $t \mapsto t^{(2\kappa-1)/(2\kappa)}$ is concave, so Jensen gives $(M^{2\kappa-1})_{00} \le y^{1 - 1/(2\kappa)}$. Then (1.1) gives $y < 2 y^{1 - 1/(2\kappa)}$, i.e. $y^{1/(2\kappa)} < 2$. The second bound follows from $(M^{2\kappa-1})_{00} \le y^{1-1/(2\kappa)} < 2^{2\kappa-1}$.

(2) The same Jensen argument with exponent $2/(2\kappa) = 1/\kappa < 1$ gives $\|Me_0\|^2 = (M^2)_{00} \le y^{1/\kappa} < 4$. Since $M_{00} = 1 + H_{00} \ge 1$ and $M_{0j} = H_{0j}$ for $j \ge 1$, we get $\sum_{j\ge1} H_{0j}^2 < 4 - 1 = 3$.

(3) Conjugating (0.1) by $D^{1/2-\kappa}$ and taking the $(0,0)$ entry gives $(G^\kappa)_{00} - (G^{\kappa-1})_{00} = \sigma_+ - c < 0$. Also $(G^{\kappa-1})_{00} = J_{00} = \Lambda^{-1}(M^{2\kappa-1})_{00} < 2^{2\kappa-1}\Lambda^{-1}$ by (1).

(4) Since $d_0 = 1$, $X_{00} = G_{00} \le ((G^\kappa)_{00})^{1/\kappa}$ by Jensen. With (3), $X_{00} < (2^{2\kappa-1}/\Lambda)^{1/\kappa} = 2^{2-1/\kappa}\Lambda^{-1/\kappa}$ (`S6` `== 0`). $\square$

*Remark.* Theorem 1 holds at every $\Lambda$, not only asymptotically. The only inputs are Holden's equation, (0.1), and $c > \sigma_+$. The hypothesis $c > \sigma_+$ holds on every converged block in Suite 1.

## 2. Theorem 2: Unconditional Closure of `(H2)(b)` for all $\kappa > 1$, $r \ge 2$

> **Theorem 2.** Fix $\kappa \in (1, \infty)$ and $r \ge 2$. Let $(D_n, H_n, c_n)$ be irreducible rank-$r$ RG blocks at $\Lambda_n \to \infty$ with $\sup_n \|X_n\|_{\mathrm{op}} \le M_0 < \infty$. Then:
> 1. for every $k = 1, \dots, r-1$, $\liminf_n d_k/(\varepsilon_n d_{k-1}) > 0$; equivalently $d_k = \Theta(\varepsilon_n^k)$ and $g_k = \Theta(\varepsilon_n^{2k+1})$;
> 2. the QHO coordinates $(\delta_k, \gamma_k, a_k, \psi_{i,j})$ of `v10_all_p_lower_and_continuum.md` Theorem 2 converge to the unique closed-form limit $x_{\mathrm{QHO}}(\kappa)$, so $(D_n, H_n)$ lies on the IFT branch $z_*^{\mathrm{QHO}}(\Lambda_n, \kappa)$ for all large $n$.

Throughout, constants $C, c > 0$ depend only on $(\kappa, r, M_0)$, never on $n$ or on $u_k$ below. "$\Theta$" means bounded above and below by such constants.

**Inputs from signed-off `v10_all_p_high_r_frontier.md` Theorem 4(2)** (valid for all $\kappa > 1$ under $\sup_n\|X_n\| \le M_0$):
- (i) $g_m \le M_0 d_m^2$;
- (ii) $\Lambda_n^{-1/2} d_k^{-\kappa} g_{k-1}^{\kappa/2} |q_{k,k-1}| \to 1$, and $\Lambda_n^{-1/2} d_i^{-\kappa} g_m^{\kappa/2} q_{i,m} \to 0$ for all $i \ne m+1$;
- (iii) $Q_G \to I_r$;
- (iv) $g_k = \Theta(d_k^2 \varepsilon_n)$, $d_k \le C\varepsilon_n d_{k-1}$, and the eigenvalues of $M_n$ satisfy $\mu_k \in [d_k, (1+M_0)d_k]$;
- (v) $d_1 = \varepsilon_n(1+o(1))$, $g_0 = \varepsilon_n(1+o(1))$, $|q_{1,0}| = \varepsilon_n^{1/2}(1+o(1))$;
- (vi) $(H - d_k I)M^{2\kappa-1}e_k = \Lambda\sigma_+ d_k^{2\kappa} e_k$ for $k \ge 1$.

### 2.1 Induction scheme

We prove part 1 by strong induction on $k \ge 1$; the base case $k = 1$ is (v). The induction hypothesis $\mathbf{H}(k)$, for $k \ge 2$, is:
- $d_j = \Theta(\varepsilon^j)$ and $g_j = \Theta(\varepsilon^{2j+1})$ for $j \le k-1$;
- $|q_{i,m}| \le C\varepsilon^{(i-m)/2}$ for $m < i \le k-1$ (lower triangle);
- $|q_{a,b}| \le C\varepsilon^{(b-a)/2}$ for $a < b \le k-1$ (upper triangle).

$\mathbf{H}(2)$ follows from (v) and orthogonality of $Q_G$. Write $d_k = u_k\varepsilon^k$; by (iv), $u_k \in (0, C]$. The goal is $u_k \ge c$. Afterwards Step 3 and Step 2 also give the triangle bounds in row and column $k$, which establishes $\mathbf{H}(k+1)$. Since $d_j \le d_k$ for $j \ge k$, (iv) gives $g_j = O(u_k^2\varepsilon^{2k+1})$ for all $j \ge k$.

**Auxiliary bound (A).** For $j \ge k$ and $a \le k-2$, (ii) gives
$$|q_{j,a}| \le o(1)\,\Lambda^{1/2} d_j^\kappa g_a^{-\kappa/2} \le C u_k^\kappa\, \varepsilon^{(k-a-1)\kappa + 1/2}.$$
Similarly $|q_{j,k-1}| \le C u_k^\kappa \varepsilon^{1/2}$ for $j \ge k$, with $|q_{k,k-1}| = \Theta(u_k^\kappa\varepsilon^{1/2})$ by (ii) (`S3` `== 0`).

### 2.2 Step 1 (exact diagonal identity)

Pairing (vi) with $e_j$ ($j \ge 1$) and using $H = M - D$:
$$(M^{2\kappa})_{jj} = \Lambda\sigma_+ d_j^{2\kappa} + 2 d_j (M^{2\kappa-1})_{jj}. \tag{2.1}$$
Let $y := (M^{2\kappa})_{jj}$. Jensen gives $(M^{2\kappa-1})_{jj} \le y^{1-1/(2\kappa)}$. If $y \ge 2\Lambda\sigma_+ d_j^{2\kappa}$, then (2.1) gives $y \le 4 d_j y^{1-1/(2\kappa)}$, i.e. $y \le (4d_j)^{2\kappa}$. But $(4d_j)^{2\kappa} < 2\Lambda\sigma_+ d_j^{2\kappa}$ once $\Lambda\sigma_+ > 4^{2\kappa}$, a contradiction. Hence $y < 2\Lambda\sigma_+ d_j^{2\kappa}$, the correction term is $2d_j y^{1-1/(2\kappa)} = O((\Lambda\sigma_+)^{1-1/(2\kappa)} d_j^{2\kappa}) = o(\Lambda\sigma_+ d_j^{2\kappa})$, and since $\sigma_+/\Lambda \to 1$,
$$(M^{2\kappa})_{jj} = \Lambda^2 d_j^{2\kappa}(1 + o(1)) \le C u_k^{2\kappa}\varepsilon^{2k\kappa - 2(\kappa-1)} \qquad (j \ge k).$$

### 2.3 Step 2 (upper-triangle bounds from column orthogonality)

Fix a column $b$ and set $\beta := \min(b, k)$. The orthogonality relations between column $b$ and columns $a < \beta$ read
$$\sum_{j<\beta} q_{j,a}q_{j,b} = -\sum_{j \ge \beta} q_{j,a} q_{j,b}.$$
Set $x_j := \varepsilon^{-(\beta-j)/2} q_{j,b}$ and multiply the $a$-th relation by $\varepsilon^{-(\beta-a)/2}$. The coefficient matrix becomes $N_{a,j} := \varepsilon^{(a-j)/2} q_{j,a}$, where:
- $N_{a,a} = q_{a,a} \to 1$;
- for $j > a$, $N_{a,j} = O(1)$ by the lower-triangle part of $\mathbf{H}(k)$;
- for $j < a$, $N_{a,j} = O(\varepsilon^{a-j})$ by the upper-triangle part.

So $N$ is unit upper-triangular with $O(1)$ entries, plus $O(\varepsilon)$, and $\|N^{-1}\| = O(1)$. The right-hand side is $O(1)$ for $b \le k-1$, and $O(u_k^\kappa)$ for $b \ge k$: the dominant term is $j = k$, $a = k-1$, where $\varepsilon^{-1/2}|q_{k,k-1}| = O(u_k^\kappa)$, and all other terms are controlled by (A), since $(k-a-1)\kappa + \frac12 - \frac{k-a}{2} = (k-a-1)(\kappa - \frac12) \ge 0$. Hence
$$|q_{a,b}| \le C\varepsilon^{(b-a)/2}\ (a < b \le k-1), \qquad |q_{a,b}| \le C u_k^\kappa \varepsilon^{(k-a)/2}\ (a \le k-1 < k \le b). \tag{2.2}$$

### 2.4 Step 3 (the $(k-1,k)$ entry of $M$ is carried by its main term)

Write $(M)_{k-1,k} = (d_{k-1}d_k)^{-1/2}\sum_m g_m q_{k-1,m}q_{k,m} =: \sum_m T_m$.

- **Main term ($m = k-1$).** Using $\mathbf{H}(k)$, (ii) and $q_{k-1,k-1} \to 1$:
  $$|T_{k-1}| = \Theta(\varepsilon^k u_k^{\kappa - 1/2}) \qquad (\text{`S3`, `S4` `== 0`}).$$
- **Upper terms ($m \ge k$).** By (2.2), $|q_{k-1,m}| \le C u_k^\kappa\varepsilon^{1/2}$, and $g_m \le C u_k^2\varepsilon^{2k+1}$, so $|T_m|/|T_{k-1}| \le C u_k^2\varepsilon^2$.
- **Lower terms ($m \le k-2$, $L := k - m \ge 2$).** The off-diagonal charge equations $E_{k,i} = 0$ for $i \le k-2$ (where $E := G^\kappa - DG^{\kappa-1}D = D^{1/2}(K - J)D^{1/2} = \sigma_+D^{2\kappa} - c\,e_0e_0^T$ is diagonal directly by (0.1)) read
  $$\sum_m g_m^{\kappa-1}(g_m - d_kd_i)\, q_{k,m}q_{i,m} = 0.$$
  Treat $y_m := \varepsilon^{-m/2}g_m^\kappa q_{k,m}$ ($m \le k-2$) as unknowns and divide equation $i$ by $\varepsilon^{i/2}$. The coefficient matrix is
  $$B_{i,m} = (1 - d_kd_i/g_m)\, q_{i,m}\,\varepsilon^{(m-i)/2}.$$
  - Its diagonal is $(1 - d_kd_i/g_i)\,q_{i,i} = 1 + O(\varepsilon)$, since $d_kd_i/g_i = O(u_k\varepsilon)$ and $q_{i,i} = 1 + O(\varepsilon)$.
  - Entries with $m < i$ are $O(1)$ by $\mathbf{H}(k)$.
  - Entries with $m > i$ are $O(\varepsilon^{m-i}) + O(u_k\varepsilon^{k-m-1}) = O(\varepsilon)$, since $m \le k-2$.

  So $\|B^{-1}\| = O(1)$. The right-hand side collects the terms $m \ge k-1$:
  - **Term B**, the $-d_kd_i$ part of $m = k-1$. Here $d_kd_i \gg g_{k-1}$ because $i \le k-2$. After division by $\varepsilon^{i/2}$ it equals $O(u_k^{\kappa+1}\varepsilon^{(2k-1)\kappa - k/2 + 1})$; the index $i$ cancels identically.
  - **Term A**, the $g_{k-1}$ part of $m = k-1$. It is $O(u_k^\kappa\varepsilon^{(2k-1)\kappa - k/2 + 2})$; the worst case is $i = k-2$.
  - **Terms $m \ge k$.** By (2.2) they are $O(u_k^{3\kappa-1}\varepsilon^{(2k-1)\kappa - k/2 + 1 + 2(\kappa-1)})$.

  Hence $|q_{k,m}| = \varepsilon^{m/2}g_m^{-\kappa}|y_m| \le C(u_k^{\kappa+1} + u_k^\kappa\varepsilon)\,\varepsilon^{2(L-1)\kappa - L/2 + 1}$. With $|q_{k-1,m}| \le C\varepsilon^{(L-1)/2}$ from $\mathbf{H}(k)$, this gives
  $$\frac{|T_m|}{|T_{k-1}|} \le C\,(u_k + \varepsilon)\,\varepsilon^{2(L-1)(\kappa-1)} \le C'\varepsilon^{2(\kappa-1)} \qquad (\text{`S5` `== 0`}). \tag{2.3}$$

Therefore $(M)_{k-1,k} = (1 + o(1))T_{k-1} = \Theta(\varepsilon^k u_k^{\kappa-1/2})$, uniformly in $u_k \in (0, C]$. Once $u_k \ge c$ is known (Step 4), the same bound shows $|q_{k,m}| \le C\varepsilon^{(k-m)/2}$ for $m < k$; together with (2.2), this establishes $\mathbf{H}(k+1)$.

*Audit note.* `#460` states the lower-term excess exponent as $E_B(L) = (3L-4)\kappa - \frac{5}{2}L + 3$. Using only the $\mathbf{H}(k)$ bound $|q_{k-1,m}| \le C\varepsilon^{(L-1)/2}$, I obtain $2(L-1)(\kappa-1)$. The two agree at $L = 2$ (both give $2(\kappa-1)$), which is the only value the argument needs. Suite 2 measures the actual decay exponent of the $L = 2$ ratio as $0.4976$–$3.987$ against $2(\kappa-1) \in \{0.5, 1, 2, 4\}$, so the bound is sharp.

### 2.5 Step 4 (spectral-projection contradiction)

Let $P_A$ be the spectral projection of $M$ onto its top $k$ eigenvalues $\mu_0 \ge \dots \ge \mu_{k-1}$, where $\mu_{k-1} = \Theta(\varepsilon^{k-1})$ by (iv) and $\mathbf{H}(k)$. Let $P_B := I - P_A$, so $\|MP_B\| = \mu_k \le (1+M_0)u_k\varepsilon^k$. Let $\Pi_0 := \sum_{j<k}e_je_j^T$ and $\Pi_1 := I - \Pi_0$.
1. $M^{2\kappa} \succeq \mu_{k-1}^{2\kappa}P_A$ and Step 1 give $\|\Pi_1P_A\|_F^2 = \sum_{j\ge k}\|P_Ae_j\|^2 \le \mu_{k-1}^{-2\kappa}\sum_{j \ge k}(M^{2\kappa})_{jj} \le Cu_k^{2\kappa}\varepsilon^2$ (`S1` `== 0`).
2. Since $\operatorname{rank}P_A = \operatorname{rank}\Pi_0 = k$: $\|P_B\Pi_0\|_F^2 = k - \operatorname{Tr}(\Pi_0P_A) = \|\Pi_1P_A\|_F^2$. Hence $\|P_Be_{k-1}\| \le Cu_k^\kappa\varepsilon$.
3. $M$ commutes with $P_A$, and $M^{1-\kappa}P_A \preceq \mu_{k-1}^{1-\kappa}P_A$ because $1 - \kappa < 0$. Cauchy–Schwarz then gives $|\langle P_Ae_{k-1}, MP_Ae_k\rangle| \le \mu_{k-1}^{1-\kappa}\sqrt{(M^{2\kappa})_{kk}} \le Cu_k^\kappa\varepsilon^k$ (`S2` `== 0`).
4. $|\langle P_Be_{k-1}, MP_Be_k\rangle| \le \mu_k\|P_Be_{k-1}\| \le Cu_k^{\kappa+1}\varepsilon^{k+1}$.
5. $(M)_{k-1,k}$ is the sum of the two inner products in items 3 and 4. Step 3 then gives $c\,\varepsilon^ku_k^{\kappa-1/2} \le C\varepsilon^ku_k^\kappa(1 + u_k\varepsilon)$, i.e. $u_k^{1/2} \ge c' > 0$.

This proves part 1 at level $k$ and closes the induction.

### 2.6 Step 5 (entry into the IFT ball)

With $c \le \delta_k := d_k/\varepsilon^k \le C$, $\gamma_k := g_k/\varepsilon^{2k+1} = \Theta(1)$, and $a_k := |q_{k,k-1}|/\varepsilon^{1/2} = \Theta(1)$, all $\mathbf{H}(r)$ bounds hold. After the harmless diagonal sign-gauge $H_n \mapsto SH_nS$ ($S = \operatorname{diag}(s_0, \dots, s_{r-1}) \in \{\pm1\}^r$, $s_0 = 1$, $s_k = \operatorname{sgn}(q_{k,k-1})s_{k-1}$; it preserves $D_n$, Holden, the charge equations, and $q_{m,m} > 0$), we have $q_{k,k-1} > 0$. Moreover (2.3) with $u_k = \Theta(1)$ gives $|q_{i,j}| \le C\varepsilon^{2(L-1)\kappa - L/2 + 1} = o(\varepsilon^{(3L-2)/2})$ for $L = i - j \ge 2$; the excess exponent is $2(L-1)(\kappa - 1) > 0$. Write $U = Q_GR$ with $R$ upper triangular and $R \to I$, so that $u_{i,j} = \sum_{l \le j} q_{i,l}R_{l,j}$. In particular $u_{k,k-1} = q_{k,k-1}(1 + o(1)) > 0$, so $a_k = u_{k,k-1}/\varepsilon^{1/2} = \Theta(1)$. For $L \ge 2$, every term with $d := j - l \ge 1$ has excess at least $2(L-1)(\kappa-1) + d(2\kappa - \tfrac12)$ (using $|R_{l,j}| = O(1)$), so every term has at least the same positive excess over the Gram–Schmidt scale $\eta^{3L-2} = \varepsilon^{(3L-2)/2}$, so $\psi_{i,j} = u_{i,j}\eta^{-(3L-2)} \to 0$.

The remaining step is a compactness argument. Every subsequence has a further subsequence along which the full tuple $(\delta_1, \dots, \delta_{r-1}, \gamma_0, \dots, \gamma_{r-1}, a_1, \dots, a_{r-1})$ converges to a limit in $(0,\infty)^{3r-2}$. Along it, the rescaled RG equations $\mathcal{F}_\kappa(x_n; \tau_n) = 0$ pass to the limit $\mathcal{F}_\kappa(x_\infty; 0) = 0$, since $\mathcal{F}_\kappa$ is continuous on compact subsets of the positive orthant and $\tau_n \to 0$. By the stage-by-stage induction of `v10_all_p_lower_and_continuum.md` Theorem 2(2), the limit system has the **unique** positive solution $x_{\mathrm{QHO}}(\kappa)$ (60-digit check `S7`). So every subsequential limit equals $x_{\mathrm{QHO}}(\kappa)$, the whole sequence converges to it, and for large $n$ it lies in the IFT ball of Theorem 2(3), where the RG block is unique. $\square$

## 3. Verification (fresh run of the companion script)

**Suite 0.**
- AST self-audit: `0` unused locals, `0` unused imports.
- Six exact SymPy exponent certificates (`S1`–`S6` `== 0`).
- 60-digit check that the closed-form QHO limit solves the stage equations for $j = 1, \dots, 4$ at $\kappa \in \{7/4, 13/5\}$ (`S7`: max residual `1.44E-188`).

**Suite 1 (Theorem 1).** `29` converged RG blocks ($r \in \{2, 3, 4\}$, $\kappa \in \{1.25, 1.5, 2, 3\}$, $x_+ \in \{3, 10, 30\}$). Three $r = 3$ blocks at $x_+ = 3$ did not converge to the required tolerance and are reported as skipped.
- $c_r > \sigma_+$ on every block.
- Identity (1.1) holds to `3.46e-57`.
- Largest observed bound ratios: `0.5643` ($M^{2\kappa}_{00}$), `0.5632` ($\|Me_0\|$), `0.001747` ($\|H_{0,\perp}\|^2$), `0.1298` ($G^\kappa_{00}/G^{\kappa-1}_{00}$), `0.3539` ($G^{\kappa-1}_{00}\Lambda/2^{2\kappa-1}$), and `0.1894` ($X_{00}$). All are $< 1$.

**Suite 2 (Theorem 2, Steps 1–4).** 200-dps QHO blocks for $r \in \{3, 4, 5\}$, $\kappa \in \{1.25, 1.5, 2, 3\}$, $x_+ \in \{300, 3000\}$; Newton residuals between `9.3e-176` and `6.3e-110`.
- **Step 1.** Identity (2.1) holds to the residual level, and $(M^{2\kappa})_{jj}/(\Lambda^2d_j^{2\kappa})$ lies in `0.98059`–`0.99917`, tending to $1$.
- **Step 2.** The scaled upper triangle $\max|q_{a,b}|\varepsilon^{-(b-a)/2}$ stays bounded as $x_+$ grows: `5.575` → `5.649` ($r = 3$, $\kappa = 1.25$); `2619.0` → `2801.0` ($r = 5$, $\kappa = 1.25$).
- **Step 3.** The lower-term ratio decays with measured $\varepsilon$-exponent `0.4976`–`3.987` against the predicted $2(\kappa-1) \in \{0.5, 1, 2, 4\}$. The upper-term ratio decays with exponent `1.975`–`1.995` against the predicted $2$. Both bounds are sharp.
- **Step 4.** The projection identity $\|\Pi_1P_A\|_F^2 = \|P_B\Pi_0\|_F^2$ holds to $\le 10^{-60}$. All three bound ratios (items 1, 3, 4) are $\le 1$; for example `0.99999641`, `0.99999821` at $r = 3$, $\kappa = 1.25$, $x_+ = 300$. These ratios approach $1$, so the Cauchy–Schwarz steps are asymptotically tight.

**Suite 3 (Step 5).** The maximum relative deviation of $(\delta_k, \gamma_k, a_k)$ from $x_{\mathrm{QHO}}(\kappa)$ falls by roughly $10\times$ from $x_+ = 300$ to $x_+ = 3000$ in every case. Examples: `0.0873` → `0.00912` ($r = 3$, $\kappa = 1.25$); `0.21` → `0.0263` ($r = 5$, $\kappa = 3$).

## 4. Epistemic Status Ledger and Open Frontier

| Category | Claims |
| :--- | :--- |
| **I. Proved** | Theorem 1: sharpened $(0,0)$ bounds, for all $\kappa > 1$, all $r$, every $\Lambda$, assuming $c > \sigma_+$. Theorem 2: `(H2)(b)` for all $\kappa > 1$ and all $r \ge 2$; every bounded-spectrum large-$\Lambda$ sequence of irreducible RG blocks enters the QHO IFT ball. |
| **II. Exact symbolic** | `S1`–`S6` `== 0`, and the 60-digit `S7` check. |
| **III. Numerical corroboration** | Suites 1–3. The decay exponents of Step 3 match the proved exponents, which shows those bounds are sharp. |
| **IV. Open** | **`(H2)(a)`:** $\sup_n\|X_n\|_{\mathrm{op}} < \infty$ along large-$\Lambda$ sequences for $r \ge 3$, $p \notin \{4/3, 3/2\}$. Theorem 2 is conditional on this. **`(H1)`:** non-attachment of $(+)$-blocks for $r \ge 3$. |

**What Theorem 2 does and does not give.** Combined with `(H2)(a)`, it would give large-$\Lambda$ uniqueness of the rank-$r$ RG block for every $p \in (1, 2)$. On its own, it reduces `(H2)` entirely to excluding unbounded-spectrum sequences.

The Part B attack on `(H2)(a)` (starting at $r = 3$) is not included in this report.

## 5. Reproducibility Metadata

- **Script:** `v11_wall2_all_p_h2b_and_r3_frontier.py`.
  - `439` lines, `19729` bytes, `14` functions, `6256` AST nodes; `0` AST unused locals, `0` unused imports.
  - Self-contained: stdlib + `mpmath` + `sympy` only. No imports of V1–V10 modules and no workspace references. The QHO solver is adapted from the signed-off V10 `solve_qho_mp50`, adding damped Newton and an adaptive finite-difference step.
  - SHA-256 `56c36f2b29209e5b59c155ee1518cc0240803a6113826c77f3fee073abc4f382`.
- **Fresh run:** `python3 -B -u -W default` gave **EXIT CODE `0`** in `73.48s`, with `0` stderr bytes. Suites 0–3 all pass.
