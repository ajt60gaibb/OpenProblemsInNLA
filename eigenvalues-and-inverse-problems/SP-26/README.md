# SP-26 — Bit complexity of forward diagonalization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Computing the inverse basis accurately can amplify errors across several close eigenvalues. The proposed bit cost would bring fast matrix arithmetic to forward eigenvector computation on exact data.

## Problem statement

Can one return $`D,V`$ approximating an exact normalized eigendecomposition of a diagonalizable $`n\times n`$ integer matrix with $`b`$-bit entries, with relative spectral-norm errors at most $`\varepsilon`$ in $`D,V,V^{-1}`$, using $`\widetilde O(n^{\omega+1}b+n^\omega\log(1/\varepsilon))`$ bit operations? Normalize the columns of the exact eigenvector matrix to unit Euclidean norm, and compare all three outputs to the same exact eigendecomposition.

## Relevance

This asks how much extra it costs to recover eigenvectors of the original matrix.

## References and status check

Srivastava (2023), Q1, equation (1) and Theorem 2.1. [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** A backward error bound allows the input to change. Resolving the tiny gaps of the exact input is the additional requirement here. See [arXiv 2109.13956](https://arxiv.org/abs/2109.13956).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Deterministic forward diagonalization by precision sharing

The proposed precision allocation uses multiplicities $`d_\lambda`$, characteristic polynomial $`c`$ and its squarefree part $`m`$. Seek small integer starting columns $`\Omega`$ whose first $`d_\lambda`$ columns project to a basis in every eigenspace under the spectral projector $`P_\lambda`$. A sufficient certificate is that the Krylov chains of lengths $`r_j=\#\{\lambda:d_\lambda\ge j\}`$ from successive starters form a basis modulo one prime. The nonzero determinant lifts to characteristic zero. The first $`j`$ chains then attain the upper bound $`\sum_\lambda\min(j,d_\lambda)`$ on their combined Krylov dimension, forcing maximal rank in each projected block. The notes construct candidate starters by splitting a Keller–Gehrig companion form over a prime preserving squarefreeness of $`m`$.

Write $`Y_\lambda=m'(\lambda)P_\lambda\Omega_{:,1:d_\lambda}`$. For each algebraic conjugacy class, choose $`n-d_\lambda`$ columns of $`A-\lambda I`$ spanning $`\ker P_\lambda`$ and append the starters to obtain $`H_\lambda`$. The same indices work on all conjugates. The last $`d_\lambda`$ rows of $`H_\lambda^{-1}`$ left-invert the projected starters. With $`B=O(n(b+\log n))`$ large enough for the coefficient and minor bounds and polynomially bounded starter entries, the notes budget

```math
u_\lambda=\log_2^+(1/|m'(\lambda)|),\quad
v_\lambda=\log_2^+(1/|\det H_\lambda|),\qquad
\sum_\lambda d_\lambda(u_\lambda+v_\lambda)=O(nB).
```

Indeed $`\mathrm{Res}(c,m')`$ and each product of the chosen determinants over a conjugacy class are nonzero integers. Upper bounds $`2^{O(B)}`$ on their individual factors thus also control the total negative logarithms. This permits high precision for a few exceptional roots.

For multiplicities in $`(r/2,r]`$ let $`q`$ be the product of the corresponding distinct linear factors and $`p=m/q`$. Evaluating the matrix polynomial

```math
F(z)=\left.\frac{q(x)-q(z)}{x-z}\right|_{x=A}p(A)\Omega_{:,1:r}
```

at $`\lambda`$ recovers $`Y_\lambda`$ in its first $`d_\lambda`$ columns. The dyadic groups satisfy $`\sum r\deg q\le2n`$. This suggests batching powers and doubling precision only for unfinished blocks. For normalized blocks $`V_\lambda`$, the associated inverse rows are $`V_\lambda^\dagger P_\lambda`$. Thus controlling $`\sum_\lambda\|\widetilde V_\lambda-V_\lambda\|\|V_\lambda^\dagger P_\lambda\|`$ by $`\varepsilon/4`$ suffices for inverse accuracy by a Neumann series. For the polynomial root step the note uses Pan’s approximate factorization as presented in [Mehlhorn, Sagraloff and Wang, Theorem 2](https://arxiv.org/abs/1301.4870v2). The proposed bit complexity still depends on the modular construction, certified root evaluation, stopping tests and batched arithmetic costs, which require a full audit.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-26 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
