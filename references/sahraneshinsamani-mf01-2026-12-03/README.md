# MF-01 Partial Resolution Package — 3 December 2026

**Author:** Nima Sahraneshinsamani  
**Pinned Source Release:** [`snima/mf01-optimal-sign-budget@7f867727`](https://github.com/snima/mf01-optimal-sign-budget/tree/7f8677278b89efdc00fe5e722c9def30897f2572)

**Manuscript:** [`mf01-sign-approximation.pdf`](https://github.com/snima/mf01-optimal-sign-budget/blob/7f8677278b89efdc00fe5e722c9def30897f2572/mf01-sign-approximation.pdf) ([`mf01-sign-approximation.tex`](https://github.com/snima/mf01-optimal-sign-budget/blob/7f8677278b89efdc00fe5e722c9def30897f2572/mf01-sign-approximation.tex))

**Canonical Problem Entry:** [MF-01 — Optimal sign approximation with a multiplication budget](../../matrix-functions-and-stability/MF-01/README.md)

## Scope

This contribution records structural partial results on **MF-01**; problem status remains **Partially resolved**. Matching asymptotic upper and lower bounds for unrestricted increasing multiplication budget $m$ remain open (in particular, closing $\mathcal{C}_5 < 168$ algebraically and proving an unconditional $m\to\infty$ lower bound separating $\gamma_{\mathrm{conv}} < 2$).

What is proved in [`mf01-sign-approximation.pdf`](https://github.com/snima/mf01-optimal-sign-budget/blob/7f8677278b89efdc00fe5e722c9def30897f2572/mf01-sign-approximation.pdf) and certified without floating-point optimization or grid sampling in [`verify_all.py`](verify_all.py):

1. **Exact small budgets & Degree Spectrum Gap (Theorem 2.1, Lemma 3.1):** Re-verifies $E_3(\delta) = \mathcal{E}_{\mathrm{deg}}(7, \delta)$ via Rubensson–Jarlebring–Lorentzon Theorem 1 and Chen–Chow $e_2(\delta)$ equioscillation, and proves $\mathcal{D}_m \cap \{3\cdot 2^{m-2}+1, \dots, 2^m - 1\} = \varnothing$ for all $m \ge 3$.
2. **Exact 4-multiplication contact capacity $\mathcal{C}_4 = 60$ (Theorem 3.2):** Symbolically proves equivalence between the real normal form $(F_1=0, F_2=0, h=d_4^2>0, c_{16}\neq 0)$ and an exact real $4$-multiplication circuit (invariant to $\operatorname{sign}(c_{16})$); excludes $(6,11)$, $(8,8)$, and $(7,9)$ in exact rational/interval arithmetic (including $h=0$); certifies attainment by the $(6,10)$ block $p_{t_-}$ ($t_- \approx -0.0812421752$, $h_- \approx 0.74493154 \in (0,1)$, $c_{16} < 0$) and proves $p_{t_-}'(x) > 0$ on $(-1,1)$ via endpoint positivity (zero overshoot).
3. **Explicit two-phase upper bound for all $\delta \in (0,1)$ (Theorem 4.1):** Pairs the exact Chen–Chow inequality $\phi(a) > 2a/(1+a^2)$ with a $120$-digit `mpmath.iv` polynomial-quotient triangle inequality on $F(x) = -p_{t_-}(-p_{t_-}(x)) \in \mathcal{P}_8(\mathbb{R})$ over all $|u| \le 0.1$ ($K_{\mathrm{rig}} \le 5.332\times 10^{20}$, $\theta_0 \le 0.22455 < 1$, endpoint error $\le 3.2383\times 10^{-42}$), proving $E_m(\delta) \le K_{\mathrm{rig}}^{-1/59} \theta_0^{\,60^{\lfloor (m-m_1(\delta))/8 \rfloor}}$ for all $m \ge m_1(\delta)$ and asymptotic base $\gamma_{\mathrm{conv}} \ge 60^{1/8} \approx 1.66828$.
4. **Recursive Peeling & Cross-Quotient Tower and $\mathcal{C}_5 \le 238$ (Theorem 5.1, Corollary 5.2):** Extracts parameter-free equations for general $m \ge 4$ (Jacobian rank $5/5$ over $\mathbb{F}_{10^9+7}$ at $m=5$) and excludes all $12$ sorted pairs with $a+b \le 33$ and $ab \ge 240$ over both $\mathbb{C}$ and $\mathbb{R}$, including zero-gap $\mathbb{Q}$-sound elimination of $(15,16)$. Since $239$ is prime, $a+b\le33$ also excludes $ab=239$, giving $\mathcal C_5\le238$.
5. **Memory Barrier Theorems (Theorem 6.1):** For independently varying initial histories near each fixed state, the one-step error cannot satisfy a uniform order above $2^{m-1}$ at both signs, in the maximum norm of the history errors. The one-multiplication assertion is the zero-Jacobian obstruction.

Reduced $X_5$ numerical tests on $(13,14)$ and $(12,14)$ showing collapse toward $P(1)=P(-1)$ and numerical $m=4$ Phase-1 gap amplification results are exploratory observations, not certified theorems.

## Reproduction & File Integrity

From the repository root (requires Python 3, `sympy`, and `mpmath`):

```bash
python3 -B references/sahraneshinsamani-mf01-2026-12-03/verify_all.py
```

| File | Pinned SHA-256 |
| --- | --- |
| `verify_all.py` | `a2f0f8b2aae3ac2a2e27ba151acac7337d0e81f1d36e616a263340f0bda41333` |
| `mf01-sign-approximation.pdf` (upstream release repo) | `0fae4ca9053418f42a1b41422e4e23fcc61e639d68cad3e651ef1f65579dbc4f` |
| `mf01-sign-approximation.tex` (upstream release repo) | `ff99e791703b355cff1f978e0872964061d39a4286bb3dfa94ce774337286808` |

## Verification & Disclosure

- Running `python3 -B references/sahraneshinsamani-mf01-2026-12-03/verify_all.py` passes all 5 zero-float verification checks (`ALL 5 ZERO-FLOAT VERIFICATION CHECKS PASSED!`).
- **Disclosure:** This is an author submission prepared with AI-assisted drafting/auditing and exact symbolic, rational-interval, and arbitrary-precision interval computational verification; no external human peer review or Lean 4 formalization was performed.
