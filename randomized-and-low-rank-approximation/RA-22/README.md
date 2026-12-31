# RA-22 — Is randomized SVD optimal given both sampled matrices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2026-12-30

**Rating rationale:** The second pass reveals exact correlations with the first pass. Quantifying the information still hidden in the orthogonal complement would determine the value of postprocessing in randomized low-rank approximation.

## Problem statement

Fix $`1\le q<\ell-1`$ and $`\ell< r\le\min(m,n)`$. For real rank-$`r`$ matrices $`A`$ of size $`m\times n`$, must every decoder returning $`\widehat A`$ from just an oblivious full-rank $`n\times\ell`$ sketch $`\Omega`$, $`A\Omega`$ and $`A^\top A\Omega`$ satisfy

```math
\sup_A\mathbb E\|A-\widehat A\|_F^2/\|A-A_q\|_F^2\ge\frac{r-\ell}{r-q}(1+\frac{q}{\ell-q-1}),
```

where $`A_q`$ is a best rank-$`q`$ approximation?

## Relevance

A positive answer would rule out any improvement from changing how the two passes over the matrix are combined.

**Possible first step.** Look for a least-favorable distribution over the singular vectors while keeping the singular values fixed. The decoder may use both sampled matrices.

## References and status check

Epperly & Webber (2026), Conjecture 7.1(b) and Theorems 3.2–3.3. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

The standard randomized SVD with an orthonormal random sketch attains this factor. The lower bound sought here allows arbitrary reconstruction. [RA-14](../../randomized-and-low-rank-approximation/RA-14/README.md) uses a spectral residual and a different query model.

The initial literature check on 30 December 2026 found no complete resolution of the stated target. A new AI-derived argument is given below.


## Proposed resolution — affirmative (30 December 2026)

**Evidence:** AI-derived proof of the decoder lower bound, using the projection-specific Theorem 3.3 in Epperly and Webber's preprint. No priority or human peer-review claim is made. The original question and its permanent ID are unchanged.

Fix the law of the oblivious sketch and an arbitrary rank-$`r`$ matrix $`C`$. Independently sample a Haar orthogonal matrix $`U`$ of order $`m`$ and let $`A=UC`$. Given $`\Omega`$, let $`P=P_{C\Omega}`$ be the orthogonal projector onto the range of $`C\Omega`$ and $`R=2P-I`$. The pair $`U,UR`$ has the same conditional marginal distribution. The two matrices $`UC,URC`$ give identical observations, since

```math
URC\Omega=UC\Omega,\qquad (URC)^\top(URC)=C^\top C=(UC)^\top(UC).
```

Consequently a decoder produces the same matrix $`B`$ on both inputs (fix any independent decoder seed as well). The two inputs have midpoint $`UPC`$ and opposite deviations $`\pm U(I-P)C`$. The parallelogram identity gives

```math
\frac{\|UC-B\|_F^2+\|URC-B\|_F^2}{2}
=\|UPC-B\|_F^2+\|(I-P)C\|_F^2
\ge \|(I-P)C\|_F^2.
```

Average over $`U,\Omega`$ using right invariance of Haar measure and Tonelli's theorem (all losses are nonnegative). The rank and best rank-$`q`$ approximation error of $`UC`$ are the same as those of $`C`$. Thus, for every $`C`$,

```math
\sup_{\mathop{\mathrm{rank}}\nolimits(A)=r}
\frac{\mathbb E\|A-\widehat A\|_F^2}{\|A-A_q\|_F^2}
\ge
\frac{\mathbb E\|(I-P_{C\Omega})C\|_F^2}{\|C-C_q\|_F^2}.
```

Taking the supremum over $`C`$ and applying [Epperly–Webber, Theorem 3.3](https://arxiv.org/html/2605.19096v2#S3) gives exactly the conjectured lower bound

```math
\frac{r-\ell}{r-q}\left(1+\frac{q}{\ell-q-1}\right).
```

The matching upper bound is their Theorem 3.2 for a full-rank rotation-invariant sketch: writing $`Y=A\Omega`$ and $`Z=A^\top A\Omega`$, the projection estimator is available from the given data as $`Y(Y^\top Y)^\dagger Z^\top`$. The reflection argument also applies over the complex field using the conjugate transpose, unitary Haar measure, and the complex constant in Theorem 3.3.

**Lean evidence and scope:** [Reflection certificate](../../references/ra22-reflection-2026-12-30/README.md). Lean 4.33.1 checks the new real-matrix reduction through the normalized minimax comparison, with only the standard axioms. The published sharp lower bound (Theorem 3.3), existence and selection of the orthogonal projector and normalized Haar law, and positivity of the rank-tail denominator are used separately in the written argument; these are not formalized end-to-end here. The catalog status is **Solution claimed**, not **Lean verified**, pending independent review of the complete target.
