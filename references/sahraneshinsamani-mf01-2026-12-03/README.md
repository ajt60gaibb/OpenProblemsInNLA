# MF-01 Partial Resolution Package — 3 December 2026

**Author:** Nima Sahraneshinsamani  
**Pinned Source Release:** [`snima/mf01-optimal-sign-budget@aab84c53`](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202)

**Manuscript:** [`mf01-sign-approximation.pdf`](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf) ([`mf01-sign-approximation.tex`](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.tex))

**Canonical Problem Entry:** [MF-01 — Optimal sign approximation with a multiplication budget](../../matrix-functions-and-stability/MF-01/README.md)

## Scope

This contribution records structural partial results on **MF-01**; problem status remains **Partially resolved**. Matching asymptotic upper and lower bounds for unrestricted increasing multiplication budget $m$ remain open (in particular, closing $\mathcal{C}_5 < 168$ algebraically and proving an unconditional $m\to\infty$ lower bound separating $\gamma_{\mathrm{conv}} < 2$).

What is proved in [`mf01-sign-approximation.pdf`](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf) and certified without floating-point optimization or grid sampling in [`verify_all.py`](verify_all.py):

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
| `mf01-sign-approximation.pdf` (upstream release repo) | `f657ddbbf0c076c9bc1d5cda207e6d5d97c2e58b3e6cc9325009fb7f270069cf` |
| `mf01-sign-approximation.tex` (upstream release repo) | `f4e95041bec1ccc2f5b4cdf1815a8b4b8a2bd7257b09ba649e8e3a92fa393792` |

## Verification & Disclosure

- Running `python3 -B references/sahraneshinsamani-mf01-2026-12-03/verify_all.py` passes all 5 zero-float verification checks (`ALL 5 ZERO-FLOAT VERIFICATION CHECKS PASSED!`).
- **Disclosure:** This is an author submission prepared with AI-assisted drafting/auditing and exact symbolic, rational-interval, and arbitrary-precision interval computational verification; no external human peer review or Lean 4 formalization was performed.

## Independent integration check — 7 December 2026

The pinned verifier passed all five checks. A second replay checked two
details directly while retaining the published verifier as supplied.

- For Check 4, the two polynomials in the second resultant
  $`R_2=\operatorname{Res}_u(p_{14},p_{13})`$ have $`u`$-degree 9 and
  maximum weights $`2i+j`$ of 18 and 19 for $`u^it^j`$. Substituting
  $`t=1/s,\ u=v/s^2`$ and multiplying each polynomial by $`s^{18}`$
  and $`s^{19}`$, respectively, yields polynomials in $`v,s`$. Their
  resultant is $`s^{18\cdot9+19\cdot9-2\cdot9^2}R_2(1/s)`$, so
  $`\deg_t R_2\le171`$. Repeating the interpolation through degree 171
  reproduced the claimed modular GCDs at both primes.
- For Check 5, replacing the weighted bivariate test with
  `ii + jj <= 2` verified the total-degree obstruction directly for the
  bivariate example. The uniform one-step result at arbitrary memory
  length follows from the diagonal-polynomial proof in Theorem 6.1.
