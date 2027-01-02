# MI-45 — A strict growth bound for maximal real Schur norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The estimate asks for a gain over the preceding order even when no orthogonal sign matrix exists. It would distinguish adjacent extremal norms in a basic matrix multiplier problem.

## Problem statement

Is

```math
\max_{S\in\{\pm1\}^{n\times n}}\max_{\|X\|_2=1}\|S\circ X\|_2>\sqrt{n-1}
```

for every $`n\ge2`$, using real $`X`$ and spectral norm?

## Relevance

The universal upper bound $`\sqrt n`$ would then imply strict growth in the matrix order and exclude repeated rows or columns from optimizers.

## References and status check

Holbrook, Johnston and Schoch (2022), §8, second question. [*Real Schur norms and Hadamard matrices*](https://arxiv.org/abs/2206.02863).

**Editorial formulation.** Nondecreasing behavior is proved. Their finite computations give the conjectured strict inequality at small orders.

At every real Hadamard order, choosing $`S=H`$ and $`X=H/\sqrt n`$ gives $`\|S\circ X\|_2=\sqrt n`$. The issue includes orders without such a design.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The increase between consecutive Schur maxima

Let $`r_n`$ denote the displayed maximum. A weaker strict growth conclusion holds with explicit increments,

```math
\frac{(4-\pi)^2}{8\pi}\frac{r_n}{n}< r_{n+1}-r_n
\le\frac{r_{n+1}}{n+1}.
```

Indeed $`r_n=x^\top |Q|y`$ for nonnegative unit vectors and an orthogonal $`Q`$, with entrywise absolute values. Signs can be chosen separately and every contraction is a convex combination of orthogonal matrices by the SVD. Unit row and column lengths give $`\|x\|_1,\|y\|_1\ge r_n`$. For $`w`$ uniform on the unit sphere, $`\rho=\pi/4`$, $`\sigma=\sqrt{1-\rho^2}`$, use the orthogonal extension

```math
\begin{pmatrix}
Q-(1-\rho)Qww^\top&\sigma Qw\\
\sigma w^\top&-\rho
\end{pmatrix}.
```

Set $`\kappa=\mathbb E|w_1|\ge\sqrt{2/(\pi n)}`$ by Gaussian polar decomposition. Test on $`(x,t),(y,t)`$ and average, using Jensen's inequality on the leading block. Then $`(1+t^2)r_{n+1}\ge(1-(1-\rho)/n)r_n+2t\sigma\kappa r_n+t^2\rho`$. Choosing $`t=\sigma\kappa`$ gives the lower bound since $`2\sigma^2/\pi-(1-\rho)=(4-\pi)^2/(8\pi)<\rho`$ and $`r_n\le n`$. Conversely, deleting each row and column pair from an order-$`n+1`$ optimizer leaves contractions. Summing the shortened tests and applying Cauchy–Schwarz gives $`n^2r_{n+1}\le n(n+1)r_n`$. Strict increase alone leaves the comparison with $`\sqrt{n-1}`$ open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-45 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
