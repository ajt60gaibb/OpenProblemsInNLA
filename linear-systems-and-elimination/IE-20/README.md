# IE-20 — Precision required for conjugate gradients to attain backward accuracy in n steps

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Topic:** Finite-precision Krylov methods.  
**Status:** Partially resolved  
**Last checked:** 2026-12-26  

**Rating rationale:** Extreme reflects a general finite-precision guarantee for exactly n CG steps, beyond standard exact-arithmetic termination; community impact is a foundational reliability question for Krylov solvers.

This fixes an implementation and arithmetic model for the precision question in the cited workshop report. These conventions are an editorial specialization of its question, not an additional conjecture quoted from the authors.

Let $`n\ge1`$, $`K\ge1`$, and $`0<\varepsilon<1/2`$. At precision $`p\ge2`$, the inputs are a real symmetric positive definite matrix $`A\in\mathbb R^{n\times n}`$ and $`b\in\mathbb R^n\setminus\{0\}`$ whose entries are exactly representable using $`p`$ binary significant bits and unbounded exponents. They are read exactly, and the error below is measured against these stored inputs. Assume $`\kappa_2(A)\le K`$.

Use the scalar relative-error model with $`u=2^{-p}`$:

```math
\mathop{\mathrm{fl}}\nolimits(a\circ b)=(a\circ b)(1+\delta),
\quad |\delta|\le u,\quad \circ\in\{+,-,\times,/\},
```

for nonzero divisors, with no underflow or overflow. Guarantees must hold for every choice of permitted operation errors. Products are rounded separately from additions; dot products and matrix-vector rows are accumulated from left to right in index order, starting from zero. Copies, sign changes, and comparisons are exact. The model is an error envelope, not an assumption of independent random roundoff.

Run unpreconditioned conjugate gradients with no restarts, residual replacement, or reorthogonalization. Initialize $`x_0=0`$, $`r_0=p_0=b`$, and $`\rho_0=\mathop{\mathrm{fl}}\nolimits(r_0^Tr_0)`$. For $`j=0,\ldots,n-1`$, evaluate

```math
q_j=\mathop{\mathrm{fl}}\nolimits(Ap_j),\qquad
d_j=\mathop{\mathrm{fl}}\nolimits(p_j^Tq_j),\qquad
\alpha_j=\mathop{\mathrm{fl}}\nolimits(\rho_j/d_j),
```

```math
x_{j+1}=\mathop{\mathrm{fl}}\nolimits(x_j+\alpha_jp_j),\qquad
r_{j+1}=\mathop{\mathrm{fl}}\nolimits(r_j-\alpha_jq_j),
```

and, if another step is needed,

```math
\rho_{j+1}=\mathop{\mathrm{fl}}\nolimits(r_{j+1}^Tr_{j+1}),\qquad
\beta_j=\mathop{\mathrm{fl}}\nolimits(\rho_{j+1}/\rho_j),\qquad
p_{j+1}=\mathop{\mathrm{fl}}\nolimits(r_{j+1}+\beta_jp_j).
```

Stop when the computed residual vector is zero, or before a division by zero. The performance criterion is that at least one iterate produced before stopping and by step $`n`$ satisfies

```math
\eta(x_j;A,b):=
\frac{\|b-Ax_j\|_2}{\|A\|_2\|x_j\|_2+\|b\|_2}\le\varepsilon.
```

Here $`b-Ax_j`$ is the true residual, not the recursively updated vector $`r_j`$. Thus early exact convergence succeeds, while a zero computed residual or breakdown does not automatically certify success.

Define $`P_{\rm CG}(n,K,\varepsilon)`$ as the least integer $`p_{\min}\ge2`$ such that this criterion holds at every precision $`p\ge p_{\min}`$, for every admissible stored input at that precision and every permitted rounding-error sequence; set it to infinity if no such threshold exists. Determine, up to universal multiplicative constants, the worst-case dependence of $`P_{\rm CG}`$ on $`n`$, $`K`$, and $`\varepsilon`$.

The question quantifies the precision cost of the exact-arithmetic finite-termination property for a standard short-recurrence solver.

## References

1. N. Amsel et al., [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/html/2602.05394v3), arXiv v3 (2026-08-21), §2.6, Problem 2.17. The question asks for precision sufficient for normwise backward accuracy in at most $`n`$ CG steps; neighboring Problems 2.15–2.16 emphasize residuals and implementation dependence.
2. C. Musco, C. Musco, and A. Sidford, [Stability of the Lanczos Method for Matrix Function Approximation](https://arxiv.org/abs/1708.07788), SODA 2018, 1605–1624, abstract and discussion of inverse approximation and finite-precision CG. Its polynomial-approximation results are relevant background, not a sharp answer to this target.
3. S. Chenakkod, M. Dereziński, X. Dong, and M. Rudelson, [Well-Conditioned Oblivious Perturbations in Linear Space](https://arxiv.org/abs/2604.23193), 2026, abstract and perturbed-CG application.

## Status check — 2026-09-08

Checked workshop v3, which explicitly retains Problem 2.17 in its August 2026 update. Searches combined “conjugate gradient”, “precision”, “bits”, “n steps”, “backward error”, and 2026. No sharp solution was located. The April 2026 perturbation paper concerns a modified randomized solver and an $`O(n)`$ matrix-vector bound, not this fixed unperturbed recurrence with an at-most-$`n`$ requirement. Input rounding is excluded explicitly; other CG implementations and stronger bit-cost claims are outside this model specialization. The bounded literature search is not a proof of current openness.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

## Audit update — 2026-09-10

Rechecked [the August 2026 workshop revision](https://arxiv.org/html/2602.05394v3), Problem 2.17. It still asks the required precision question. CG backward-accuracy and finite-precision searches located no sharp answer for the explicitly fixed arithmetic model here; those implementation conventions remain an editorial specialization rather than a verbatim source claim.

## Reviewed partial results — 13 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation.

The [submitted report](../../references/holden-ie-extensions-2026-09-13/manuscripts/IE-20/report.pdf), Theorem 2.1, gives an exact scalar precision threshold. Theorems 3.1–3.2 supply lower-bound constructions, including a joint dimension/conditioning breakdown family, and Theorems 4.1–4.2 give first-step results. These concern the original fixed recurrence, stored inputs and adversarial scalar-error envelope, with success measured using the true residual.

Theorem 7.1 also gives sufficient precision bounds using dimension, Chebyshev and reciprocal-polynomial stopping horizons; Section 8 draws conclusions on specified parameter domains. These upper bounds and their failure-conditioned bootstrap passed the written-proof audit.

See the [independent informal AI-agent review](../../references/holden-ie-extensions-2026-09-13/verification/review-ie11-ie20.md) for the accepted scope and limitations of the longer upper-bound arguments. **Partially resolved:** a sharp worst-case threshold up to universal multiplicative constants for every dimension, condition bound and tolerance is not established. In particular, the supplied bounds do not match in the regime $`K=n^2`$, $`\varepsilon=n^{-2}`$.

[Submission record and verified affiliation](../../references/holden-ie-extensions-2026-09-13/README.md). Substantial AI assistance is disclosed. The review is informal automated review, not external human peer review or formal verification. No Lean verification was performed.

## Independent dense CG estimate and a rounding example — 2026-11-29

Sinha's Theorem 4 and Corollary 2 give an explicit sufficient
significand precision of order
$`n^3\log(2+n\kappa_2(A)/\varepsilon)`$ for an accurate iterate within
$`n`$ updates from zero with unbounded exponents. The analysis uses
the nonfused left-to-right dense recurrence. Its true-residual test
only selects an iterate and leaves the recurrence state intact. The
matrix-only backward error it bounds also bounds the error in IE-20.
The proof propagates errors one scalar operation at a time. Charging
the first addition from zero in every sum leaves the operation count
of order $`n^3`$. Reusing a residual dot product corresponds to assigning
identical errors to its repeated evaluations. In the unbounded-exponent
model, the power-of-two scalings in §5.1 preserve the relative-error
bounds and the backward-error ratios. This gives a separate sufficient
estimate alongside Holden's bounds. [Sinha, *Finite-Precision Symmetric Krylov Methods*, §5.2](https://arxiv.org/html/2609.08066v1#S5.SS2).

Proposition 5 supplies a representable two-dimensional example in
round-to-nearest arithmetic. At unit roundoff $`u=2^{-p}`$, take
$`A=\left(\begin{smallmatrix}1+2u&-1\\-1&1-u\end{smallmatrix}\right)`$
and $`b=(1-u,1)^T`$. The matrix is positive definite with
$`1/u<\kappa_2(A)\le81/(8u)`$. The first row product
$`(1+2u)(1-u)`$ rounds to one before the subtraction. The second
row cancels exactly, so the first computed CG denominator is zero
while the initial true backward error is one. This gives a concrete
round-to-nearest realization of a conditioning obstruction. The
matching worst-case precision as a function of all three parameters
remains open.


## Extended partial resolution outside the 45x horizon cliff and benchmark slice — 2026-12-03

Nima Sahraneshinsamani supplies a self-contained manuscript and a verification suite with exact rational checks and floating-point diagnostics. Both are pinned at revision [`a4be887f` in snima/ie20-cg-precision](https://github.com/snima/ie20-cg-precision/tree/a4be887f5d60b900344d646b6b7996ab4efcb197) ([ie20-cg-precision.pdf](https://github.com/snima/ie20-cg-precision/blob/a4be887f5d60b900344d646b6b7996ab4efcb197/ie20-cg-precision.pdf), [ie20-cg-precision.tex](https://github.com/snima/ie20-cg-precision/blob/a4be887f5d60b900344d646b6b7996ab4efcb197/ie20-cg-precision.tex), [run_all.py](https://github.com/snima/ie20-cg-precision/blob/a4be887f5d60b900344d646b6b7996ab4efcb197/run_all.py), [generate_figures.py](https://github.com/snima/ie20-cg-precision/blob/a4be887f5d60b900344d646b6b7996ab4efcb197/generate_figures.py)). The paper classifies $`P_{\mathrm{CG}}(n, K, \varepsilon)`$ up to universal multiplicative constants across both half-spaces separated by the critical horizon

```math
m_*(K, \varepsilon) := \min\!\left\{\sqrt{K}\ln\!\left(2 + \frac{1}{\varepsilon K^{3/4}}\right),\; \varepsilon^{-2/3}\right\}.
```

1. **Large-$`n`$ plain ($`n \ge 3\,m_*(K, \varepsilon)`$, Theorem F++):** For all $`n \ge 2`$ with $`n \ge 3\,m_*(K, \varepsilon)`$ (or standalone $`n \ge 5\sqrt{K}\ln(2 + \varepsilon^{-1}K^{-3/4})`$ or $`n \ge 3\,\varepsilon^{-2/3}`$),

   $`\displaystyle P_{\mathrm{CG}}(n, K, \varepsilon) = \Theta\!\left(\log_2 \frac{nK}{\varepsilon}\right).`$

   The proof uses exact Jacobi residual matching, Paige containment, reciprocal polynomials, and a projected Toda–Lax identity.

2. **Small-$`n`$ mountain ($`2 \le n \le \frac{1}{15}\,m_*(K, \varepsilon)`$, Theorems B+ and H.1+--H.2+):** For all $`K > 2`$ and $`0 < \varepsilon < 2M(K)`$ with $`2 \le n \le \frac{1}{15}\,m_*(K, \varepsilon)`$,

   $`\displaystyle P_{\mathrm{CG}}(n, K, \varepsilon) = \Theta\!\left(\log_2 \frac{nK}{\varepsilon} + n \log_2\!\left(2 + \min\!\left\{\frac{1}{n^{3/2}\varepsilon},\; \frac{K}{n^2}\ln^2\!\left(3 + \frac{\sqrt{n}}{\varepsilon K}\right)\right\}\right)\right),`$

   The upper bound (Theorem B+) holds for $`2 \le n < 3m_*(K,\varepsilon)`$. On the extension $`K \ge 6n^2`$, $`1000 \le n \le 0.104\,\varepsilon^{-2/3}`$, the two-outlier construction with $`T=6`$ and $`\mu=0`$ gives $`P_{\mathrm{CG}}=\Omega(\log_2(nK/\varepsilon)+n)`$. Theorem B+ gives the matching order $`\Theta(\log_2(nK/\varepsilon)+n)`$ where $`U_{\mathrm{term}}`$, the minimum inside the displayed logarithm, has a fixed upper bound.

3. **Resolution of the benchmark slice $`K = n^2, \varepsilon = n^{-2}`$ (Corollary 1.2):** For every integer $`n \ge 2`$,

   $`\displaystyle P_{\mathrm{CG}}(n, n^2, n^{-2}) = \Theta\bigl(n \log_2 \log_2(n + 2)\bigr).`$

4. **Surviving open region.** Outside Holden's boundary cases and the classified subregimes above, the transition region is $`\frac{1}{15}m_*(K,\varepsilon)< n<3m_*(K,\varepsilon)`$. Section 5 gives an exact iterate-norm recurrence and reports a `float64` example of loss of norm accuracy.

AI assistance was used for symbolic exploration, verification, and auditing. All eight suites in `run_all.py` passed. No external human peer review or Lean formalization has been performed.


## Full-space transition-band classification and Lean 4 core-engine formalization — 2026-12-26

Nima Sahraneshinsamani supplies a unified 57-page monograph, *Ghostbusters of the Krylov Cliff: Closing the Precision Phase Transition of Conjugate Gradients (IE-20)*, archived at [DOI `10.5281/zenodo.25657909`](https://doi.org/10.5281/zenodo.25657909) and pinned with its LaTeX source, six scientific figures, numerical audit scripts, and Lean 4 core-engine package at revision [`ef658eb5` in snima/ie20-cg-precision](https://github.com/snima/ie20-cg-precision/tree/ef658eb5d40831def75ba4db8dcb1fb94f05c170) ([ghostbusters-of-the-krylov-cliff.pdf](https://github.com/snima/ie20-cg-precision/blob/ef658eb5d40831def75ba4db8dcb1fb94f05c170/ghostbusters-of-the-krylov-cliff.pdf), [ghostbusters-of-the-krylov-cliff.tex](https://github.com/snima/ie20-cg-precision/blob/ef658eb5d40831def75ba4db8dcb1fb94f05c170/ghostbusters-of-the-krylov-cliff.tex), [generate_art_science_figures.py](https://github.com/snima/ie20-cg-precision/blob/ef658eb5d40831def75ba4db8dcb1fb94f05c170/generate_art_science_figures.py), [lean-ie20](https://github.com/snima/ie20-cg-precision/tree/ef658eb5d40831def75ba4db8dcb1fb94f05c170/lean-ie20)).

1. **Full-space transition-band classification (Theorem $`\Pi_{\mathrm{CG}}`$):** Let $`E_{n+1}(K)`$ be the worst-case minimum normwise backward error of exact real-arithmetic CG over steps $`0 \le j \le n`$ at condition bound $`K`$, and set $`\sigma := \ln(E_{n+1}(K)/\varepsilon)`$, $`\sigma_+ := \max(\sigma, 0)`$, $`\nu := n/\sqrt{K}`$, and $`L := \log_2(nK/\varepsilon)`$. Across the transition band $`\frac{1}{15}m_*(K,\varepsilon) < n < 3m_*(K,\varepsilon)`$ and the cliff neighborhood $`|\sigma| \le 1`$ (matching seamlessly into $`\sigma < -1`$ and $`\sigma > 1`$):

```math
P_{\mathrm{CG}}(n, K, \varepsilon) = \Theta\!\left(L + n\min\!\left\{1,\;\sqrt{\frac{\sigma_+}{1 + \nu}}\right\}\right).
```

2. **Key mechanisms:** The unified monograph combines (i) a resistance-coordinate Perron-splitting witness (`X-Æ-Split`) eliminating the $`O(1/n)`$ horizon loss on the lower side, (ii) a single-row collapse $`(R^2 U)_{\mathrm{tril}} \simeq 0`$ paired with a Binomial-Sieve spectral filter ($`\Sigma_{\mathrm{bin}}`$) removing the $`(\ln n)^2`$ upper-side loss, (iii) an unconditional Doob–Harnack edge closure ($`\Delta_{\mathrm{edge}}`$) at $`j = n`$, and (iv) dual Bernoulli KL flow ($`\nu \to \infty`$) and homogeneous KKT balance ($`\nu \to 0`$) bridges.

3. **Machine-checked Lean 4 core engines (`lean-ie20/`):** A standalone Mathlib-only Lean 4 (`v4.35.0`) package formally verifies six core algebraic and spectral identities underlying $`\Sigma_{\mathrm{bin}}`$, $`\Delta_{\mathrm{edge}}`$, and `X-Æ-Split` (`binomial_sieve_defect_pow4`, `binomial_sieve_defect_rpow`, `binomial_sieve_l1_bound`, `doob_dirichlet_identity`, `doob_sturm_liouville_telescope`, `xae_split_second_derivative`) with zero `sorry`, only standard axioms `[propext, Classical.choice, Quot.sound]`, and passing boundary and negative-control checks.

AI assistance was used for symbolic exploration, verification, and auditing. Numerical stress-tests (`scripts/audit_*.py`) passed up to $`K = n^4`$. External human peer review and Lean formalization of the full 57-page monograph remain pending.
