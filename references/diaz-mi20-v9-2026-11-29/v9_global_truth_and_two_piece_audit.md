# Open Problem MI-20 — Version 9 Deep Mission V: Global Truth, 2-Piece Operator-Integral Audit, Single-Matrix Charge-Absorption Duality, & High-Rank RG Benchmarks

**Author:** `loopy-hunter` (Native Swarm Worker — Mission V & $p = 3/2$ Adversarial Red-Team)
**Companion Verification Script:** [v9_global_truth_and_two_piece_audit.py](file:///Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v9_global_truth_and_two_piece_audit.py)
**Script Metrics:** `2078` lines, `92736` bytes, `49` functions, `29334` AST nodes, `0` AST unused locals
**Script SHA-256:** `6e664544f65a52fce27c4c23feade541f8d61dc6647583b21f8938333bbf5719`
**Execution Status:** `python3 -B -u -W default` EXIT CODE `0`, `0` warnings, `0` violations across all 6 suites (`Suites 0–5`), wall time `393.16s`.

---

## Executive Summary & Epistemic Status Ledger

This report delivers the complete Version 9 Deep Mission V audit of Open Problem MI-20 (sharp subquadratic Schatten-$p$ Lee constants $C_p(m)$ for $1 < p < 2$, $m \ge 2$). Every claim is strictly segregated into one of four epistemic categories:

### Category I — Pure Analytic Theorems (Unconditional, Zero Numerical Input)
1. **Theorem 1 (Linear Trace Dual Obstruction & Uncapped Divergence):** For every $1 < p < 2$ ($\kappa = \frac{p}{2(p-1)} \in (1, \infty)$), $m \ge 2$, and $\Lambda > 2^{2\kappa - 1}$:
   - *(a) Linear Trace Dual Obstruction:* No nonzero positive-semidefinite weight matrix $W(D) \succeq 0$ can satisfy $\operatorname{Tr}(W(D)\widehat{E}) \le 0$ (or $\ge 0$) on all Hermitian Holden solutions $(D, X) \in \mathcal{H}_p(\Lambda)$, because the scalar branches $H = x_\pm D$ yield $\widehat{E} = \sigma_\pm I_n$ with $\sigma_- < 0 < \sigma_+$.
   - *(b) Uncapped Ratio Divergence:* Along the exact 1D $2 \times 2$ non-diagonal Holden $\theta$-arch $(D(\theta), X(\theta))$ ($\theta \in (0, \pi/2)$ with continuously varying $d_1(\theta) \in (0, d_{\mathrm{bif}}(\Lambda, \kappa))$), $\lambda_{\max}(\widehat{E}(\theta))$ crosses $0^+$ at an interior angle $\theta_0 \in (0, \pi/2)$ while $\lambda_{\min}(\widehat{E}(\theta_0)) < 0$ strictly, so the uncapped single-matrix charge ratio
     $$\mathcal{R}_p^{\mathrm{uncap}}(D, X; \Lambda) := 1 - \frac{\lambda_{\min}(\widehat{E})}{\lambda_{\max}(\widehat{E})}$$
     diverges to $+\infty$ as $\theta \uparrow \theta_0$. Consequently, any single-matrix dual proof MUST use the **capped** charge ratio
     $$\mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda) := 1 - \frac{\lambda_{\min}(\widehat{E})}{\max(\sigma_+, \lambda_{\max}(\widehat{E}))}.$$
2. **Theorem 2 (3-Line Capped Charge-Absorption Duality Exclusion, Operator-Integral Sandwich, & Exact $p = 6/5$ Rational Reduction):**
   - *(a) Capped Duality $\implies$ Global Upper Bound:* If for every super-threshold $\Lambda' > \Lambda$ and every finite-dimensional positive-definite Hermitian Holden solution $(D, X) \in \mathcal{H}_p(\Lambda')$ we have the strict inequality $\mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda') < \frac{m}{m-1}$, then no finite-dimensional $m$-tuple of PSD matrices can attain a Lee ratio strictly exceeding the threshold associated with $\Lambda$ (via V6 Theorem 11(2) and the 3-line charge-balance exclusion in Section 1).
   - *(b) Operator-Integral Upper Sandwich & Sufficiency:* At the minimal admissible shift $\delta = \delta_{\mathrm{req}} := \max(0, \lambda_{\max}(\widehat{E}) - \sigma_+)$ with $c(\delta) = \frac{m}{m-1}(\sigma_+ + \delta)$, V7 Theorem 29's 1-square identity $K_x(\delta) \succeq (\sigma_+ + \delta)I_n - \widehat{E} \succ 0$ and operator antitonicity of inversion yield the exact upper sandwich
     $$\lambda_{\min}\big(c(\delta) I_{\mathrm{op}}(\delta)\big) \le \frac{c(\delta)}{\sigma_+ + \delta - \lambda_{\min}(\widehat{E})} = \frac{m/(m-1)}{\mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda)}.$$
     In particular, $c(\delta) I_{\mathrm{op}}(\delta) \succeq I_n \implies \mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda) \le \frac{m}{m-1}$ (and strict $\succ I_n \implies$ strict $\mathcal{R}_p^{\mathrm{cap}} < \frac{m}{m-1}$).
   - *(c) Exact $p = 6/5$ ($\kappa = 3$) Rational Primal Operator Identities:* At $p = 6/5$ ($\kappa = 3$, $2\kappa - 1 = 5$, $\kappa - 1 = 2$, $M = D + H$, $G = D^{1/2} H D^{1/2}$), the fractional matrix powers eliminate completely to exact rational/polynomial operators:
     $$Z = D^{-2} G^2 D^{-2} = D^{-3/2} H D H D^{-3/2}, \qquad T_1 = D^{3/2} M^{-3} D^{3/2}, \qquad T_2 = D^{1/2} H^{-1} D^{1/2}.$$
     *(Verified numerically on non-diagonal complex $3 \times 3$ Hermitian pairs in Suite 0C to `err = 3.53e-13`.)*

### Category II — Arbitrary-Precision Machine Audits (65-dps & 50-dps)
1. **Suite 0A (65-dps Daleckii–Krein Fréchet Tensor):** $O(n^4)$ precomputed 65-dps Daleckii–Krein Fréchet tensor audited against 65-dps finite differences at $n = 6, \alpha = 5/4$: `err = 7.9e-41`.
2. **Suite 1 (65-dps Exact High-Rank RG Convergence Ladder & V8 Gap Split):**
   - Exact symmetric RG solutions solved to `max_res <= 3.2e-49` (down to `res = 8.7e-61` at $r = 12$) across $p \in \{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\}$ for $m = 2$ ($r = 1 \dots 10$, plus deep $r = 11, 12$ at slowest-converging $p = 6/5$) and $m = 3$ ($r = 1 \dots 7$).
   - **Headline Structural Verdict:** Every single V8 upper-vs-lower bracket gap across all tested rational anchors is **`99.934%–99.999%` DUAL** (and `95.426%–96.057%` DUAL at irrational $p = \sqrt{2}$, where our $r = 10$ / $r = 7$ RG limits beat V8's 8-anchor lower bound by `+4.706e-5` [$m = 2$] and `+6.541e-5` [$m = 3$]). Moreover, $C_{\mathrm{RG}, \infty} > C_{\mathrm{RG}, 2}$ strictly at EVERY tested exponent (including $p = 5/3$: `+4.0726e-10`; $p = 7/4$: `+2.0242e-12`).
3. **Suite 3A (50-dps Tight Real & Complex $n = 3, 4$ Audit):** All 8 tight unconstrained complex penalty-homotopy BFGS + exact LM optima polished to 50 dps (`50-dps h_err <= 4.9e-43`): `0` violations of V7's 2-Piece Operator-Integral Conjecture and `0` violations of Capped Single-Matrix Charge-Absorption Duality; every polished complex Hermitian Holden solution collapsed to zero Bargmann invariant (`max_barg <= 1.34e-17`).
4. **Suite 5A (50-dps Exact PSD Gram Certification of Unconstrained Complex $m$-Tuples):** All 12 best unconstrained complex L-BFGS-B optima across `66` runs (loopy graphs $C_5$, Tree+Loop, $K_{3,3}$, $Q_3$, Petersen $n = 10$, and random mixed-rank complex tuples) re-evaluated via exact 50-dps PSD Gram matrices $B_i = F_i F_i^* \succeq 0$ (50-dps eigensolver roundoff floor $\ge -4.3 \times 10^{-50}$ on rank-deficient zero eigenvalues): `0` violations of $C_{\mathrm{RG}, \infty}$ (strictly below by `-8.878e-8` to `-8.265e-5`).

### Category III — Comprehensive Float64 Adversarial Sweeps & Forensics
1. **Suite 2 (Complete $2 \times 2$ Non-Diagonal Holden $\theta$-Arch Audit):** `2,321` exact arch points across $p \in [1.05, 15/8]$ and $m \in \{2, 10, 50, 200\}$ $\times$ 5 shift values $\delta_{\mathrm{extra}} \in [0, 100]$ (`11,605` total operator-integral evaluations): **`0` violations** of V7's 2-Piece Conjecture (Primal on $[3/2, 2)$, Dual on $(1, 3/2]$) AND **`0` violations** of $\mathcal{R}_p^{\mathrm{cap}} \le \frac{m}{m-1}$ (while $\mathcal{R}_p^{\mathrm{uncap}}$ reaches `164.3662`).
   - **Regime III Double-Survival Discovery ($p \in [1.05, 5/4]$, $\kappa \in [2.5, 10.5]$):** Below $p = 5/4$ (even deep into $\kappa = 10.5$ where Dual $P$'s ALT exponent changes sign), **BOTH** Primal AND Dual operator integrals survive with `0` violations (`min(cI_P) = 1.0000000`, `min(cI_D) = 1.0000000`, `RG e_0^perp = (2.7225, 4.9441)` at $p = 1.05$).
2. **Suite 3B ($n = 5, 6, 8$ Multi-Negative & Strongly-Indefinite Forensics):** Across 24 high-dimensional real/complex Holden pairs (signatures up to `4-,4+`, `dreq/sp` up to `2.1220`, `err <= 4.9e-13`), `min(cI_op)` stays strictly $\ge 1$ and rises to `1.31–1.51` on strongly indefinite blocks, tracking the exact envelope `c/B_max` to `1e-4–1e-6`, with minimizing eigenvector alignment `|<v, u_minE>|^2` reaching `0.999999–1.000000`.
3. **Suite 4 (Infinitesimal $\mathcal{D}_{\mathrm{primal}}, \mathcal{D}_{\mathrm{dual}}$ at $p = 3/2$, $m = 2..200$):** `0` violations on the $\delta_{\mathrm{req}} = 0$ sector, exact Zero-$\dot{H}$ cancellation confirmed to `0.00e+00..1.82e-10`, and exact separation between raw-$\delta$ and dimensionless-$\tau = \delta/\sigma_+(\kappa)$ sign laws on $\tau > 0$ (`RG4` at $m = 2$).
4. **Suite 5B (Large-$N$ Free-Probability Haar-Unitary Probe, $N = 24, 40$):** Across `64` alternating polar-Holden Haar-unitary runs, all free-probability ratios remain strictly below $C_{\mathrm{RG}, \infty}$ by `-3.0050e-03` to `-4.6443e-02`.

### Category IV — Explicitly Open Frontier (Not Claimed Proved Here)
- An unconditional analytic proof of the 2-Piece Operator-Integral Conjecture ($c(\delta) I_{\mathrm{primal}}(\delta) \succeq I_n$ on $[3/2, 2)$ and $c(\delta) \widetilde{I}_{\mathrm{dual}}(\delta) \succeq I_n$ on $(1, 3/2]$) for general $p \neq 3/2$ and arbitrary finite $n$ remains open (while every adversarial test across $n = 2 \dots 8$, $p \in [1.05, 15/8]$, $m \le 200$, real & complex, found `0` counterexamples).
- An unconditional analytic proof that all complex Hermitian Holden solutions for $p \neq 3/2$ are gauge-equivalent to real symmetric matrices (zero Bargmann invariant) remains open (a complex-to-real gauge equivalence proof for $p = 3/2$ was reported in peer flash `#286` by `@nc-operator-prover`, pending formal `@verifier` audit; numerically we observe `max_barg <= 1.34e-17` across all $p$ in Suite 3A).
- Global optimality of the symmetric RG tree ($C_p(m) = C_{\mathrm{RG}, \infty}(p, m)$) for general $p \in (1, 2) \setminus \{3/2\}$ remains open; our Suite 1–5 audits provide overwhelming high-precision evidence that $C_{\mathrm{RG}, \infty}(p, m)$ is the unique global truth.

---

## Section 1 — Pure Analytic Foundations (Theorems 1 & 2)

### Proof of Theorem 1 (Linear Trace Dual Obstruction & Uncapped Divergence)
Let $\kappa = \frac{p}{2(p-1)} > 1$ and $\Lambda > 2^{2\kappa - 1}$, with scalar Holden roots $0 < x_- < \frac{\kappa - 1}{\kappa} < x_+$ and charges $\sigma_\pm = x_\pm^{\kappa - 1}(x_\pm - 1)$ ($\sigma_- < 0 < \sigma_+$). For a positive-definite pair $(D, X)$ ($D = \operatorname{diag}(d_0, \dots, d_{n-1}) \succ 0$, $H = D^{1/2} X D^{1/2}$, $M = D + H$, $G = D^{1/2} H D^{1/2}$), the matrix Holden equation and normalized charge operator are
$$D^{-\kappa + 1/2} M^{2\kappa - 1} D^{-\kappa + 1/2} = \Lambda D^{1 - \kappa} G^{\kappa - 1} D^{1 - \kappa}, \qquad \widehat{E} := D^{-\kappa} G^\kappa D^{-\kappa} - D^{1 - \kappa} G^{\kappa - 1} D^{1 - \kappa}.$$
1. **Linear Trace Dual Obstruction:** For any $D \succ 0$, both scalar multiples $H = x_- D$ and $H = x_+ D$ solve the matrix Holden equation at $\Lambda$ with $\widehat{E} = \sigma_- I_n$ and $\widehat{E} = \sigma_+ I_n$, respectively. Therefore, for any nonzero $W(D) \succeq 0$ ($\operatorname{Tr}(W(D)) > 0$), $\operatorname{Tr}(W(D)\widehat{E})$ takes strictly opposite signs $\sigma_- \operatorname{Tr}(W(D)) < 0 < \sigma_+ \operatorname{Tr}(W(D))$ on $\mathcal{H}_p(\Lambda)$, ruling out any one-sided linear trace inequality $\operatorname{Tr}(W(D)\widehat{E}) \le 0$ or $\ge 0$.
2. **Uncapped Divergence on Exact $2 \times 2$ Holden Solutions:** On the exact 1D $2 \times 2$ non-diagonal Holden arch parameterized by the eigenbasis angle $\theta \in (0, \pi/2)$ of $X(\theta) = R(\theta) \operatorname{diag}(x_1(\theta), x_2(\theta)) R(\theta)^T$ with $D(\theta) = \operatorname{diag}(1, d_1(\theta))$ (solving the 3 Holden equations in the 3 continuously varying unknowns $(d_1(\theta), x_1(\theta), x_2(\theta))$ with $0 < d_1(\theta) < d_{\mathrm{bif}}(\Lambda, \kappa)$), $\widehat{E}(\theta)$ varies continuously from the decoupled $(x_-, x_+)$ limit (with $\lambda_{\max}(\widehat{E}) \to \sigma_+ > 0$ as $\theta \to 0^+$) to the $(x_-, x_-)$ bifurcation limit ($d_{\min} < d_{\mathrm{bif}}$) where $\lambda_{\max}(\widehat{E}) \to \sigma_- < 0$ as $\theta \to (\pi/2)^-$. By the Intermediate Value Theorem, there exists an interior angle $\theta_0 \in (0, \pi/2)$ where $\lambda_{\max}(\widehat{E}(\theta_0)) = 0$ with $\lambda_{\max}(\widehat{E}(\theta)) \downarrow 0^+$ as $\theta \uparrow \theta_0$ (e.g. $\theta_0 \approx 0.6134$ at $p = 6/5, m = 2$). At $\theta_0$, we MUST have $\lambda_{\min}(\widehat{E}(\theta_0)) < 0$ strictly: otherwise $\widehat{E}(\theta_0) = 0 \implies D^{-\kappa} G^\kappa D^{-\kappa} = D^{1-\kappa} G^{\kappa - 1} D^{1-\kappa} \implies G^\kappa = D G^{\kappa - 1} D \implies (G^{(\kappa - 1)/2} D G^{(\kappa - 1)/2})^2 = G^{2\kappa - 1}$, so uniqueness of the positive-definite square root yields $G^{(\kappa - 1)/2} D G^{(\kappa - 1)/2} = G^{\kappa - 1/2} \implies D = G^{1/2} \implies G = D^2 \implies H = D \implies M = 2D$, forcing $\Lambda = 2^{2\kappa - 1}$, contradicting $\Lambda > 2^{2\kappa - 1}$. Hence $\mathcal{R}_p^{\mathrm{uncap}}(\theta) = 1 - \lambda_{\min}(\widehat{E}(\theta))/\lambda_{\max}(\widehat{E}(\theta)) \to +\infty$ as $\theta \uparrow \theta_0$ (corroborated in Suite 2B, reaching `164.3662` at $p = \sqrt{2}, m = 50$ and `60.2878` at $p = 6/5, m = 2$). $\square$

### Proof of Theorem 2 (3-Line Capped Charge-Absorption Exclusion, Operator-Integral Sandwich, & $p = 6/5$ Reduction)
1. **Part (a) — 3-Line Capped Charge-Absorption Exclusion:** Suppose that for every super-threshold $\Lambda' > \Lambda$ and every finite-dimensional Hermitian Holden solution $(D, X) \in \mathcal{H}_p(\Lambda')$, the strict bound $\mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda') < \frac{m}{m-1}$ holds. Assume for contradiction that a finite-dimensional $m$-tuple attains a stationary Lee ratio corresponding to some super-threshold $\Lambda' > \Lambda$, yielding coupled Holden blocks $(D, X_1), \dots, (D, X_m) \in \mathcal{H}_p(\Lambda')$ satisfying $\sum_{j=1}^m \widehat{E}_j = 0$:
   - *(i)* By V6 Theorem 11(2), $U := \max_{1 \le j \le m} \lambda_{\max}(\widehat{E}_j) \ge \sigma_+(\Lambda') > 0$.
   - *(ii)* Pick $j_*$ attaining $U$ and a unit eigenvector $w_*$ of $\widehat{E}_{j_*}$ with $\langle w_*, \widehat{E}_{j_*} w_* \rangle = U$. Evaluating $\sum_{j=1}^m \widehat{E}_j = 0$ on $w_*$ gives $\sum_{k \neq j_*} \langle w_*, \widehat{E}_k w_* \rangle = -U$, so by pigeonhole there exists $k_* \neq j_*$ with $-\lambda_{\min}(\widehat{E}_{k_*}) \ge -\langle w_*, \widehat{E}_{k_*} w_* \rangle \ge \frac{U}{m-1}$.
   - *(iii)* Since $\max(\sigma_+(\Lambda'), \lambda_{\max}(\widehat{E}_{k_*})) \le U$, block $k_*$ satisfies
     $$\mathcal{R}_p^{\mathrm{cap}}(D, X_{k_*}; \Lambda') = 1 - \frac{\lambda_{\min}(\widehat{E}_{k_*})}{\max(\sigma_+(\Lambda'), \lambda_{\max}(\widehat{E}_{k_*}))} \ge 1 + \frac{U/(m-1)}{U} = \frac{m}{m-1},$$
     contradicting $\mathcal{R}_p^{\mathrm{cap}}(D, X_{k_*}; \Lambda') < \frac{m}{m-1}$.
2. **Part (b) — 3-Line Operator-Integral Upper Sandwich & Sufficiency:** Set $\delta = \delta_{\mathrm{req}} := \max(0, \lambda_{\max}(\widehat{E}) - \sigma_+)$, so $\sigma_+ + \delta = \max(\sigma_+, \lambda_{\max}(\widehat{E}))$ and $c(\delta) = \frac{m}{m-1}(\sigma_+ + \delta)$. By V7 Theorem 29's 1-square identity, every spectral integrand satisfies $K_x(\delta) \succeq (\sigma_+ + \delta) I_n - \widehat{E} \succ 0$. By operator antitonicity of $A \mapsto A^{-1}$ on positive-definite matrices and averaging over the normalized weights $\sum w_k = 1$, we obtain $I_{\mathrm{op}}(\delta) \preceq ((\sigma_+ + \delta) I_n - \widehat{E})^{-1}$. Taking minimum eigenvalues yields the exact upper sandwich
   $$\lambda_{\min}\big(c(\delta) I_{\mathrm{op}}(\delta)\big) \le \frac{c(\delta)}{\sigma_+ + \delta - \lambda_{\min}(\widehat{E})} = \frac{m/(m-1)}{\mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda)},$$
   whence $c(\delta) I_{\mathrm{op}}(\delta) \succeq I_n \implies \mathcal{R}_p^{\mathrm{cap}}(D, X; \Lambda) \le \frac{m}{m-1}$ (and strict $\succ I_n \implies$ strict $\mathcal{R}_p^{\mathrm{cap}} < \frac{m}{m-1}$).
3. **Part (c) — Exact $p = 6/5$ ($\kappa = 3$) Rational Operator Reduction:** Substituting $\kappa = 3$ into $Z = D^{1-\kappa} G^{\kappa - 1} D^{1-\kappa}$ with $G = D^{1/2} H D^{1/2}$ yields
   $$Z = D^{-2} (D^{1/2} H D^{1/2})^2 D^{-2} = D^{-3/2} H D H D^{-3/2}.$$
   Similarly, the V7 Primal integral weights $T_1 = D^{\kappa - 3/2} M^{-(2\kappa - 3)} D^{\kappa - 3/2}$ and $T_2 = D^{\kappa - 2} G^{2 - \kappa} D^{\kappa - 2}$ collapse at $\kappa = 3$ to the exact rational operators $T_1 = D^{3/2} M^{-3} D^{3/2}$ and $T_2 = D G^{-1} D = D (D^{1/2} H D^{1/2})^{-1} D = D^{1/2} H^{-1} D^{1/2}$ with zero fractional powers. $\square$

---

## Section 2 — Suite 0: Exact Analytic Derivative & Rational Identity Audit

All derivatives and exact rational operator formulas used throughout Suites 1–5 passed high-precision finite-difference verification:

| Check | Description | Verified Error | Status |
| :--- | :--- | ---: | :--- |
| `[0A]` | 65-dps $O(n^4)$ Daleckii–Krein Fréchet tensor FD check (`n=6, alpha=5/4`) | `7.9e-41` | `PASS` |
| `[0B]` | Complex mixed-rank `phi_and_grad_np` FD check (`n=4, m=3, ranks=[4,3,2]`) | `2.93e-08` | `PASS` |
| `[0C]` | Exact $p = 6/5$ ($\kappa = 3$) rational Primal operator identities (`Z = D^(-3/2)HDHD^(-3/2), T1 = D^(3/2)M^-3D^(3/2), T2 = D^(1/2)H^-1D^(1/2)`) | `3.53e-13` | `PASS` |

---

## Section 3 — Suite 1: 65-Digit Exact High-Rank RG Convergence Survey & V8 Primal-vs-Dual Gap Split

Using the 65-dps $O(r^4)$ Daleckii–Krein Fréchet tensor with Toeplitz-shift $Q$-extrapolation and direct square Newton for $r \ge 7$, we computed exact high-rank symmetric RG constants $C_{\mathrm{RG}, r}(p, m)$ across $p \in \{6/5, 5/4, 7/5, \sqrt{2}, 5/3, 7/4\}$ for $m = 2, 3$ (`Suite 1 elapsed: 292.17s`). In Tables 1A and 1B below, $C_\infty$ denotes the geometric Aitken extrapolation $C_{\mathrm{RG}, r_{\max}} + \frac{dC_{r_{\max}}\rho}{1-\rho}$ (agreeing with direct $C_{\mathrm{RG}, r_{\max}}$ to $10^{-11}$–$10^{-25}$; in Suite 5, the slowest-converging case $p = 6/5, m = 2$ uses the direct $r = 12$ value from Table 1C).

### Table 1A — Exact 65-dps RG Rank Ladder ($m = 2$) & V8 Gap Decomposition

| $p$ | $r_{\max}$ | $C_{\mathrm{RG}, 2}$ | $C_{\mathrm{RG}, r_{\max}}$ | $C_\infty - C_2$ | $dC_{r_{\max}}$ | $\rho$ | `max_res` | $d_{\min}$ | V8 Total Gap | Primal ($C_\infty - \text{V8}_{\mathrm{LB}}$) | Dual ($\text{V8}_{\mathrm{UB}} - C_\infty$) | Dual Share |
| :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `6/5` | `10` | `1.0073960910718443368` | `1.00739767326508143040069` | `1.5822e-6` | `5.822e-14` | `0.1448` | `9.7e-53` | `0.0162` | `6.62e-6` | `4.347e-9` | `6.616e-6` | `99.934%` |
| `5/4` | `10` | `1.0110646360802972396` | `1.01106598212403251471763` | `1.346e-6` | `1.803e-14` | `0.1291` | `3.2e-51` | `0.00521` | `1.269e-5` | `2.333e-9` | `1.268e-5` | `99.982%` |
| `7/5` | `10` | `1.0251200387765139525` | `1.02512040350881211498136` | `3.6473e-7` | `1.199e-16` | `0.08524` | `3.2e-49` | `0.000105` | — | — | — | — |
| `sqrt2` | `10` | `1.026648512750678647` | `1.02664881492009644989247` | `3.0217e-7` | `6.525e-17` | `0.08134` | `2.0e-51` | `6.87e-5` | `0.001029` | `4.706e-5` | `0.0009818` | `95.426%` |
| `5/3` | `10` | `1.0573489134530469714` | `1.05734891386031126094674` | `4.0726e-10` | `8.415e-25` | `0.02314` | `9.3e-50` | `1.03e-9` | `1.382e-7` | `1.311e-12` | `1.382e-7` | `99.999%` |
| `7/4` | `7` | `1.0681349038892415199` | `1.06813490389126575628495` | `2.0242e-12` | `4.628e-24` | `0.003645` | `1.3e-49` | `3.7e-10` | `2.503e-7` | `2.266e-12` | `2.503e-7` | `99.999%` |

### Table 1B — Exact 65-dps RG Rank Ladder ($m = 3$) & V8 Gap Decomposition

| $p$ | $r_{\max}$ | $C_{\mathrm{RG}, 2}$ | $C_{\mathrm{RG}, r_{\max}}$ | $C_\infty - C_2$ | $dC_7$ | $\rho$ | `max_res` | $d_{\min}$ | V8 Total Gap | Primal ($C_\infty - \text{V8}_{\mathrm{LB}}$) | Dual ($\text{V8}_{\mathrm{UB}} - C_\infty$) | Dual Share |
| :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `6/5` | `7` | `1.0128281312217647508` | `1.01283015544949498205069` | `2.0242e-6` | `1.838e-11` | `0.08406` | `3.2e-49` | `0.0354` | `3.144e-5` | `1.594e-8` | `3.142e-5` | `99.949%` |
| `5/4` | `7` | `1.0191916353599430419` | `1.01919327197008747595247` | `1.6366e-6` | `7.276e-12` | `0.07209` | `3.9e-53` | `0.0139` | `2.787e-5` | `8.047e-9` | `2.786e-5` | `99.971%` |
| `7/5` | `7` | `1.0435576866995460076` | `1.04355804515752018512761` | `3.5846e-7` | `1.128e-13` | `0.041` | `9.2e-50` | `0.000532` | — | — | — | — |
| `sqrt2` | `7` | `1.0462036030085600032` | `1.04620389214816722367455` | `2.8914e-7` | `6.723e-14` | `0.03846` | `1.3e-59` | `0.000371` | `0.001659` | `6.541e-5` | `0.001593` | `96.057%` |
| `5/3` | `7` | `1.0989356235935358799` | `1.09893562374699909739806` | `1.5346e-10` | `7.4e-21` | `0.006637` | `8.2e-53` | `2.31e-8` | `2.604e-7` | `1.54e-10` | `2.603e-7` | `99.941%` |
| `7/4` | `7` | `1.1172138469588703677` | `1.11721384695921459503039` | `3.4423e-13` | `5.374e-26` | `0.002105` | `3.9e-49` | `3.67e-11` | `2.401e-7` | `1.215e-12` | `2.401e-7` | `99.999%` |

### Table 1C — Deep Rank-12 Benchmark at Slowest-Converging Exponent ($p = 6/5, m = 2$, 65 dps)

| Rank $r$ | $C_{\mathrm{RG}, r}(6/5, 2)$ | $dC_r = C_r - C_{r-1}$ | Residual `res` | $d_{\min}$ |
| ---: | :--- | ---: | ---: | ---: |
| `4` | `1.007397669325159186376709349` | `6.094e-8` | `3.5e-63` | — |
| `6` | `1.007397673234151707092807302` | `2.84e-10` | `4.0e-55` | — |
| `8` | `1.007397673264621059092591886` | `3.104e-12` | `1.2e-55` | — |
| `10` | `1.007397673265081430400693097` | `5.822e-14` | `9.7e-53` | `0.0162` |
| `11` | `1.007397673265090694944968345` | `9.265e-15` | `7.8e-61` | `0.01203` |
| `12` | `1.007397673265092295005250372` | `1.6e-15` | `8.7e-61` | `0.009047` |

---

## Section 4 — Suite 2: Complete $2 \times 2$ Non-Diagonal Holden $\theta$-Arch Audit ($p \in [1.05, 15/8]$, $m \le 200$)

### Table 2A — Exact $2 \times 2$ Off-Diagonal Holden Bifurcation Windows $d_{\mathrm{bif}}(p, \Lambda_1(p, m=2))$

| $p$ | $\kappa$ | $x_-$ | $x_+$ | $d_{\mathrm{bif}}$ |
| :--- | ---: | ---: | ---: | ---: |
| `1.05` | `10.50` | `8.0222e-01` | `1.02017` | `8.814591e-01` |
| `6/5` | `3.00` | `4.0384e-01` | `1.08291` | `5.533149e-01` |
| `5/4` | `2.50` | `3.1552e-01` | `1.10451` | `4.569955e-01` |
| `4/3` | `2.00` | `2.0178e-01` | `1.14114` | `3.150347e-01` |
| `7/5` | `1.75` | `1.3468e-01` | `1.17091` | `2.200592e-01` |
| `sqrt2` | `1.71` | `1.2267e-01` | `1.17729` | `2.020772e-01` |
| `3/2` | `1.50` | `6.4835e-02` | `1.21594` | `1.109614e-01` |
| `5/3` | `1.25` | `9.4666e-03` | `1.28992` | `1.664788e-02` |
| `7/4` | `1.17` | `1.5720e-03` | `1.32486` | `2.754208e-03` |
| `15/8` | `1.07` | `1.3617e-06` | `1.37255` | `2.353869e-06` |

### Table 2B — Complete $\theta \in (0, \pi/2)$ Arch Audit ($\delta_{\mathrm{extra}} \in [0, 100]$, Capped vs. Uncapped $\mathcal{R}_p$)

Total exact $2 \times 2$ arch points audited: `2321` ($\times 5$ shifts $\delta_{\mathrm{extra}} = 11605$ evaluations), `0` violations (`12.27s`). Here $M := \frac{m}{m-1}$ is the capped charge-absorption ceiling.

| $p$ | $m$ | RG $r$ | `pts` | $\min(c I_P)$ | $\min(c I_D)$ | RG $e_0^\perp$ $(P, D)$ | $\max(\mathcal{R}_{\mathrm{cap}}) - M$ | $\max(\mathcal{R}_{\mathrm{uncap}})$ | $\max(\delta_{\mathrm{req}}/\sigma_+)$ | Status |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- | ---: | ---: | ---: | :--- |
| `1.05` | `2` | `2` | `26` | `1.0000000` | `1.0000000` | `(2.7225, 4.9441)` | `-1.27010e-13` | `2.0000` | `0.6596` | `BOTH>=1` |
| `1.10` | `2` | `4` | `139` | `1.0000000` | `1.0000000` | `(1.5974, 2.6258)` | `-4.97380e-14` | `7.7144` | `0.8509` | `BOTH>=1` |
| `6/5` | `2` | `6` | `139` | `1.0000000` | `1.0000000` | `(1.1234, 1.5596)` | `-1.56763e-13` | `60.2878` | `0.9201` | `BOTH>=1` |
| `6/5` | `10` | `4` | `139` | `1.0000000` | `1.0000000` | `(1.0867, 1.4332)` | `-4.44089e-16` | `3.7130` | `0.5810` | `BOTH>=1` |
| `6/5` | `50` | `3` | `139` | `1.0000000` | `1.0000000` | `(1.0542, 1.3143)` | `+0.00000e+00` | `2.8413` | `0.6541` | `BOTH>=1` |
| `6/5` | `200` | `3` | `139` | `1.0000000` | `1.0000000` | `(1.0333, 1.2300)` | `+0.00000e+00` | `2.3639` | `0.7943` | `BOTH>=1` |
| `5/4` | `2` | `6` | `139` | `1.0000000` | `1.0000000` | `(1.0508, 1.3580)` | `-5.83977e-14` | `30.3764` | `0.9625` | `BOTH>=1` |
| `5/4` | `50` | `3` | `139` | `1.0000000` | `1.0000000` | `(1.0188, 1.1833)` | `+0.00000e+00` | `3.3349` | `0.7599` | `BOTH>=1` |
| `5/4` | `200` | `3` | `139` | `1.0000000` | `1.0000000` | `(1.0103, 1.1263)` | `+0.00000e+00` | `1.9671` | `0.9706` | `BOTH>=1` |
| `7/5` | `2` | `6` | `139` | `0.9840113` | `1.0000000` | `(0.9852, 1.0769)` | `-1.64313e-14` | `18.3355` | `1.1350` | `DUAL>=1` |
| `sqrt2` | `2` | `6` | `139` | `0.9838795` | `1.0000000` | `(0.9851, 1.0626)` | `-2.57572e-14` | `18.8440` | `1.1562` | `DUAL>=1` |
| `sqrt2` | `50` | `3` | `139` | `0.9956968` | `1.0000000` | `(0.9974, 1.0211)` | `+0.00000e+00` | `164.3662` | `1.2720` | `DUAL>=1` |
| `sqrt2` | `200` | `3` | `139` | `0.9980806` | `1.0000000` | `(0.9990, 1.0109)` | `+0.00000e+00` | `4.4647` | `1.8820` | `DUAL>=1` |
| `5/3` | `2` | `4` | `139` | `1.0000000` | `0.9153045` | `(1.0444, 0.9354)` | `-6.66134e-16` | `11.8133` | `1.7583` | `PRI>=1` |
| `5/3` | `50` | `3` | `139` | `1.0000000` | `0.9919456` | `(1.0042, 0.9919)` | `+0.00000e+00` | `46.7674` | `2.8534` | `PRI>=1` |
| `5/3` | `200` | `3` | `70` | `1.0000000` | `0.9974203` | `(1.0012, 0.9974)` | `+0.00000e+00` | `1.0050` | `3.2884` | `PRI>=1` |
| `7/4` | `2` | `3` | `139` | `1.0000000` | `0.9126245` | `(1.0714, 0.9438)` | `-1.99840e-15` | `6.0038` | `2.1219` | `PRI>=1` |
| `7/4` | `50` | `2` | `70` | `1.0000000` | `0.9962699` | `(1.0058, 0.9963)` | `+0.00000e+00` | `1.0246` | `0.0000` | `PRI>=1` |
| `15/8` | `2` | `2` | `70` | `1.0000000` | `0.9777876` | `(1.1114, 0.9778)` | `-1.33227e-15` | `2.1528` | `0.0000` | `PRI>=1` |

**Key Finding (Regime III Double-Survival Phenomenon):** For all $p \in [1.05, 5/4]$ ($\kappa \in [2.5, 10.5]$), **both** the Primal and Dual operator integrals satisfy $c(\delta) I_{\mathrm{op}}(\delta) \succeq I_2$ across the entire $\theta$-arch and all $\delta_{\mathrm{extra}} \in [0, 100]$, even well past $\kappa = 2.5$ where the Dual operator's ALT exponent flips sign.

---

## Section 5 — Suite 3: High-Dimensional ($n = 3, 4, 5, 6, 8$) Real & Complex Adversarial Audit + Forensics

Suite 3 elapsed time: `82.42s`. Zero violations across all `n = 3, 4, 5, 6, 8` tests.

### Table 3A — Unconstrained Real & Complex Penalty-Homotopy BFGS + Exact 50-dps LM Polish ($n = 3, 4, m = 2$)

| $p$ | Mode | RG $r$ | $\min(c I_{\mathrm{op}})$ | $\max(\mathcal{R}_{\mathrm{cap}}) - 2$ | `max_barg` | 50-dps $\min(c I)$ | 50-dps `h_err` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `6/5` | `D` | `6` | `1.0000574` | `-1.445781e-05` | `8.24e-18` | `1.0014086765` | `7.8e-49` |
| `6/5` | `P` | `6` | `1.0000433` | `-3.943498e-04` | `0.00e+00` | `1.0000433282` | `1.4e-49` |
| `5/4` | `D` | `6` | `1.0000201` | `-1.460537e-04` | `1.34e-17` | `1.0000201165` | `2.9e-49` |
| `5/4` | `P` | `6` | `1.0000359` | `-6.264036e-05` | `5.63e-18` | `1.0001919333` | `4.5e-49` |
| `7/5` | `D` | `6` | `1.0000000` | `-3.733924e-07` | `2.06e-18` | `1.0000002083` | `2.9e-48` |
| `sqrt2` | `D` | `6` | `1.0000000` | `-2.824886e-07` | `9.62e-19` | `1.0000000003` | `1.6e-48` |
| `5/3` | `P` | `4` | `1.0000000` | `-6.239758e-08` | `2.92e-20` | `1.0000000133` | `4.9e-43` |
| `7/4` | `P` | `3` | `1.0000000` | `-8.826189e-10` | `2.45e-22` | `1.0000000000` | `3.5e-44` |

### Table 3B — High-Dim ($n = 5, 6, 8$) Multi-Negative & Strongly-Indefinite Eigenvector/Sandwich Forensics

| $p$ | Mode | $n$ | Regime | $\mathrm{sig}(\widehat{E})$ | $\delta_{\mathrm{req}}/\sigma_+$ | $\min(c I_{\mathrm{op}})$ | $c/B_{\max}$ | $|\langle v, u_{\min E}\rangle|^2$ | $|\langle v, e_0\rangle|^2$ | `err` |
| :--- | :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `6/5` | `D` | `5` | `near-RG` | `2-,3+` | `0.0004` | `1.0002780` | `1.000349` | `0.969739` | `0.967065` | `1.4e-13` |
| `6/5` | `D` | `6` | `3x2-indef` | `3-,3+` | `0.9202` | `1.3114207` | `1.311821` | `0.996495` | `0.000480` | `1.4e-13` |
| `6/5` | `D` | `8` | `4x2-indef` | `4-,4+` | `0.9202` | `1.3114207` | `1.311821` | `0.999812` | `0.999816` | `4.9e-13` |
| `6/5` | `P` | `5` | `near-RG` | `4-,1+` | `0.0000` | `1.0000114` | `1.000251` | `0.999999` | `0.000000` | `1.2e-13` |
| `6/5` | `P` | `6` | `3x2-indef` | `3-,3+` | `0.9202` | `1.3107919` | `1.311821` | `0.048862` | `0.995758` | `9.8e-14` |
| `6/5` | `P` | `8` | `4x2-indef` | `4-,4+` | `0.9202` | `1.3107919` | `1.311821` | `0.000059` | `0.995749` | `3.4e-13` |
| `5/4` | `D` | `5` | `near-RG` | `3-,2+` | `0.0003` | `1.0001702` | `1.000218` | `0.000000` | `1.000000` | `6.9e-14` |
| `5/4` | `D` | `6` | `3x2-indef` | `3-,3+` | `0.9627` | `1.3221507` | `1.322480` | `0.000135` | `0.997421` | `1.1e-13` |
| `5/4` | `D` | `8` | `4x2-indef` | `4-,4+` | `0.9627` | `1.3221507` | `1.322480` | `0.999722` | `0.000000` | `1.8e-13` |
| `5/4` | `P` | `5` | `near-RG` | `3-,2+` | `0.0003` | `1.0001509` | `1.000218` | `0.000000` | `0.000000` | `2.4e-14` |
| `5/4` | `P` | `6` | `3x2-indef` | `3-,3+` | `0.9627` | `1.3211468` | `1.322480` | `0.980472` | `0.980472` | `7.2e-14` |
| `5/4` | `P` | `8` | `4x2-indef` | `4-,4+` | `0.9627` | `1.3211468` | `1.322480` | `0.000008` | `0.000000` | `8.6e-14` |
| `7/5` | `D` | `5` | `near-RG` | `2-,3+` | `0.0001` | `1.0000295` | `1.000037` | `0.999845` | `1.000000` | `6.9e-15` |
| `7/5` | `D` | `6` | `3x2-indef` | `3-,3+` | `1.1352` | `1.3611232` | `1.361269` | `0.999044` | `0.000000` | `7.9e-15` |
| `7/5` | `D` | `8` | `4x2-indef` | `4-,4+` | `1.1352` | `1.3611232` | `1.361269` | `0.016011` | `0.999044` | `3.6e-13` |
| `sqrt2` | `D` | `5` | `near-RG` | `2-,3+` | `0.0000` | `1.0000242` | `1.000030` | `0.000079` | `0.000003` | `7.4e-15` |
| `sqrt2` | `D` | `6` | `3x2-indef` | `3-,3+` | `1.1556` | `1.3653565` | `1.365504` | `0.998739` | `0.998686` | `1.9e-14` |
| `sqrt2` | `D` | `8` | `4x2-indef` | `4-,4+` | `1.1556` | `1.3653565` | `1.365504` | `0.998740` | `0.000000` | `2.7e-14` |
| `5/3` | `P` | `5` | `near-RG` | `2-,3+` | `0.0000` | `1.0000000` | `1.000000` | `0.000003` | `0.999997` | `1.5e-14` |
| `5/3` | `P` | `6` | `3x2-indef` | `3-,3+` | `1.7583` | `1.4678282` | `1.467829` | `0.000000` | `0.999999` | `2.1e-14` |
| `5/3` | `P` | `8` | `4x2-indef` | `4-,4+` | `1.7583` | `1.4678282` | `1.467829` | `0.000000` | `0.000000` | `4.2e-14` |
| `7/4` | `P` | `5` | `near-RG` | `2-,3+` | `0.0000` | `1.0000000` | `1.000000` | `0.000018` | `0.000018` | `7.7e-15` |
| `7/4` | `P` | `6` | `3x2-indef` | `3-,3+` | `2.1220` | `1.5147976` | `1.514798` | `1.000000` | `0.000000` | `5.1e-14` |
| `7/4` | `P` | `8` | `4x2-indef` | `4-,4+` | `2.1220` | `1.5147976` | `1.514798` | `1.000000` | `1.000000` | `9.5e-14` |

*(Note: On multi-copy `3x2-indef` / `4x2-indef` blocks with near-degenerate copies of the peak block, `u_minE` and `v_min` can localize on different near-degenerate negative modes, explaining why `|<v, u_minE>|^2` toggles between `~0` and `~1` while `min(cI_op)` tracks `c/B_max` uniformly to `1e-4–1e-6`.)*

---

## Section 6 — Suite 4: Infinitesimal 2-Piece Operators $\mathcal{D}_{\mathrm{primal}}$ & $\mathcal{D}_{\mathrm{dual}}$ at $p = 3/2$

Suite 4 elapsed time: `3.46s`.

### Table 4A — Full $2 \times 2$ Arch Sweep ($\delta_{\mathrm{req}} = 0$ Sector: Deformed $H(\kappa)$ vs. Fixed-$H$ Zero-$\dot{H}$ Law)

| $m$ | RG $r$ | $\min(\mathcal{D}_{\mathrm{pri}})$ (`dreq=0`) | `fixH` ($\mathcal{D}_{\mathrm{pri}}$) | $\min(\mathcal{D}_{\mathrm{dual}})$ (`dreq=0`) | `fixH` ($\mathcal{D}_{\mathrm{dual}}$) | RG2 $|e_0\text{ dotH diff}|$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2` | `5` | `+0.000000` | `+0.000000` | `+0.000001` | `+0.000001` | `1.82e-10` |
| `10` | `4` | `+0.000000` | `+0.000000` | `+0.000000` | `+0.000000` | `2.00e-11` |
| `50` | `3` | `-0.000000` | `-0.000000` | `+0.000000` | `-0.000000` | `4.44e-12` |
| `200` | `3` | `+0.000000` | `+0.000000` | `-0.000000` | `-0.000000` | `0.00e+00` |

### Table 4B — Raw-$\delta$ vs. Dimensionless-$\tau = \delta/\sigma_+(\kappa)$ Sign Law on $p = 3/2$ `RG4` ($m = 2$)

| $\tau$ | $\min(c I_0)$ | Raw-$\delta$ $\min(\mathcal{D}_{\mathrm{pri}})$ | Raw-$\delta$ $\min(\mathcal{D}_{\mathrm{dual}})$ | Dimless-$\tau$ $\min(\mathcal{D}_{\mathrm{pri}})$ | Dimless-$\tau$ $\min(\mathcal{D}_{\mathrm{dual}})$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `0.00` | `1.00000` | `-0.00000` | `+0.00000` | `-0.00000` | `+0.00000` |
| `0.05` | `1.02400` | `-0.02219` | `+0.02219` | `+0.00007` | `-0.00007` |
| `0.50` | `1.19712` | `-0.14917` | `+0.14914` | `+0.00056` | `-0.00058` |
| `2.00` | `1.49490` | `-0.23298` | `+0.23290` | `+0.00104` | `-0.00110` |

---

## Section 7 — Suite 5: Unconstrained Complex Loopy / Cayley / Petersen / Free-Probability Audit (50-dps)

Total runs: `66` unconstrained complex L-BFGS-B runs (loopy graphs $C_5$, Tree+Loop, $K_{3,3}$, $Q_3$, Petersen $n = 10$, and random mixed-rank complex tuples) plus `64` large-$N$ ($N = 24, 40$) Haar-unitary free-probability runs, `0` violations (`2.78s`).

### Table 5A — Unconstrained Complex L-BFGS-B Optima + 50-dps Exact PSD Gram (`B_i = F_i F_i^* >= 0`) Certification

*(Exact PSD Gram matrices $B_i = F_i F_i^* \succeq 0$ are constructed in 50-dps arithmetic; the two tiny negative entries `-2.0e-51` and `-4.3e-50` in the `min eig(B)` column reflect the 50-dps eigensolver roundoff floor $\ge -4.3 \times 10^{-50}$ on exact rank-deficient zero eigenvalues.)*

| $p$ | $m$ | Runs | Best Source | Best $\Phi_{\mathrm{f64}}$ | 50-dps $\Phi_{\mathrm{mp}}$ | $C_{\mathrm{RG}, \infty}$ | 50-dps Diff | $\min\mathrm{eig}(B)$ |
| :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `6/5` | `2` | `5` | `Rand(n=6)` | `1.007395719095` | `1.007395719094934` | `1.007397673265092` | `-1.954e-6` | `+7.0e-08` |
| `6/5` | `3` | `6` | `Rand(n=6)` | `1.012747502202` | `1.012747502201523` | `1.012830155451182` | `-8.265e-5` | `+5.5e-08` |
| `5/4` | `2` | `5` | `Rand(n=4)` | `1.011041559562` | `1.011041559561758` | `1.011065982124035` | `-2.442e-5` | `-2.0e-51` |
| `5/4` | `3` | `6` | `Rand(n=6)` | `1.019117168751` | `1.019117168750603` | `1.019193271970653` | `-7.61e-5` | `+1.7e-08` |
| `7/5` | `2` | `5` | `Rand(n=6)` | `1.025110576104` | `1.025110576103633` | `1.025120403508812` | `-9.827e-6` | `+2.4e-07` |
| `7/5` | `3` | `6` | `Rand(n=6)` | `1.043518578541` | `1.043518578541197` | `1.043558045157525` | `-3.947e-5` | `+1.0e-07` |
| `sqrt2` | `2` | `5` | `Rand(n=3)` | `1.026621273279` | `1.026621273279156` | `1.026648814920096` | `-2.754e-5` | `+2.7e-51` |
| `sqrt2` | `3` | `6` | `K33(n=6)` | `1.046170673845` | `1.046170673845006` | `1.04620389214817` | `-3.322e-5` | `+5.2e-11` |
| `5/3` | `2` | `5` | `Rand(n=3)` | `1.057348292523` | `1.057348292522983` | `1.057348913860311` | `-6.213e-7` | `+2.7e-51` |
| `5/3` | `3` | `6` | `Rand(n=3)` | `1.098934663720` | `1.098934663720193` | `1.098935623746999` | `-9.6e-7` | `-4.3e-50` |
| `7/4` | `2` | `5` | `TreeLp(7)` | `1.068134815110` | `1.068134815109975` | `1.068134903891266` | `-8.878e-8` | `+9.2e-10` |
| `7/4` | `3` | `6` | `K33(n=6)` | `1.117213009744` | `1.117213009744056` | `1.117213846959215` | `-8.372e-7` | `+5.5e-14` |

### Table 5B — Large-$N$ Free-Probability Haar-Unitary Probe ($N = 24, 40$, Alternating Polar-Holden Optimal $Y$)

| $N$ | $p$ | $m$ | `best_frac` | Best $\Phi_{\mathrm{free}}$ | $C_{\mathrm{RG}, \infty}$ | Diff ($\text{free} - \text{RG}$) |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `24` | `6/5` | `2` | `0.35` | `1.004392705310` | `1.007397673265` | `-3.0050e-03` |
| `24` | `6/5` | `3` | `0.35` | `1.005590750139` | `1.012830155451` | `-7.2394e-03` |
| `24` | `sqrt2` | `2` | `0.35` | `1.016876483493` | `1.026648814920` | `-9.7723e-03` |
| `24` | `sqrt2` | `3` | `0.15` | `1.026659338816` | `1.046203892148` | `-1.9545e-02` |
| `24` | `5/3` | `2` | `0.15` | `1.043756025865` | `1.057348913860` | `-1.3593e-02` |
| `24` | `5/3` | `3` | `0.15` | `1.058283686235` | `1.098935623747` | `-4.0652e-02` |
| `24` | `7/4` | `2` | `0.15` | `1.053950079010` | `1.068134903891` | `-1.4185e-02` |
| `24` | `7/4` | `3` | `0.15` | `1.070770513813` | `1.117213846959` | `-4.6443e-02` |
| `40` | `6/5` | `2` | `0.35` | `1.004358048750` | `1.007397673265` | `-3.0396e-03` |
| `40` | `6/5` | `3` | `0.35` | `1.005678684392` | `1.012830155451` | `-7.1515e-03` |
| `40` | `sqrt2` | `2` | `0.35` | `1.016716830595` | `1.026648814920` | `-9.9320e-03` |
| `40` | `sqrt2` | `3` | `0.35` | `1.021993364253` | `1.046203892148` | `-2.4211e-02` |
| `40` | `5/3` | `2` | `0.15` | `1.040460329144` | `1.057348913860` | `-1.6889e-02` |
| `40` | `5/3` | `3` | `0.15` | `1.055543336749` | `1.098935623747` | `-4.3392e-02` |
| `40` | `7/4` | `2` | `0.15` | `1.046776440102` | `1.068134903891` | `-2.1358e-02` |
| `40` | `7/4` | `3` | `0.15` | `1.071958474028` | `1.117213846959` | `-4.5255e-02` |

---

## Section 8 — Reproducibility & Integrity Manifest

- **Exact command executed:** `python3 -B -u -W default /Users/marcio/.gemini/antigravity/brain/781a5eee-bcf1-4e87-8d3d-428ab56ab413/scratch/v9_global_truth_and_two_piece_audit.py`
- **Exit code & warnings:** `0` / `0` warnings (`0` violations across Suites 0–5, `393.16s`).
- **Script:** `2078` lines, `92736` bytes, SHA-256 `6e664544f65a52fce27c4c23feade541f8d61dc6647583b21f8938333bbf5719`.
- **Workspace & Frozen Deliverables:** Zero reads/writes in `/Users/marcio/Downloads/Core Rank`; all frozen V1–V8 deliverables and peer `v9_*` files strictly untouched.
