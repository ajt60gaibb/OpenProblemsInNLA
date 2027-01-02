# IE-42 — How much worse can complete pivoting be on an orthogonal input?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Orthogonality restricts attainable Schur complements, and the comparison couples two different elimination paths. Sharp examples would clarify how representative orthogonal growth tests are.

## Problem statement

For $`\mathcal C\subseteq GL_n(\mathbb R)`$ put

```math
c_n(\mathcal C)=\sup_{A\in\mathcal C}[\rho_{\mathrm{complete}}(A)-\rho_{\mathrm{partial}}(A)].
```

Each $`\rho`$ divides the largest absolute intermediate entry including the input by $`\|A\|_{\max}`$ in exact elimination, with ties broken by the first eligible pivot in column-major order. Does $`c_n(O(n))\ge c\,c_n(GL_n(\mathbb R))`$ hold for an absolute $`c>0`$ and all sufficiently large $`n`$?

## Relevance

The comparison isolates the cost of changing pivot strategies on the same system from the effects of ill-conditioning.

## References and status check

Peca-Medlin (2024), §4.2.1, Table 3 and Fig. 4. [*Growth factors of orthogonal matrices and local behavior of Gaussian elimination with partial and complete pivoting*](https://arxiv.org/abs/2308.16146).

**Editorial formulation.** Numerical searches support comparable orders. The reverse difference has exponential growth and is better understood. [IE-05](../../linear-systems-and-elimination/IE-05/README.md) asks about partial pivoting alone. This formulation fixes a deterministic tie convention.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Separating complete and partial pivoting on orthogonal inputs

The note proposes matching **leading logarithmic coefficients** for orthogonal and unrestricted inputs. Conditional on the growth construction in [IE-34](../IE-34/README.md) and its well-conditioned refinement, the predicted formula for either class is

```math
\log c_N(\mathcal C)=\frac{(\log N)^2}{8\log 2}+O(\log N\log\log N).
```

The idea is to retain the complete-pivoting path of a growing matrix $`T`$ of order $`n`$ with singular values in $`[1/4,1/2]`$, and force partial pivoting to start elsewhere. With $`a=1/\log n`$, $`n\log^4 n\le D\le n^2`$, choose a Haar orthogonal $`R`$ of order $`n`$ and an independent $`n`$-row Haar frame $`J`$ in dimension $`D-n`$. Complete the following orthonormal rows to an orthogonal matrix, then apply an independent Haar rotation to the bottom $`D`$ rows.

```math
\left[aR,\ T,\ (I-TT^T-a^2I)^{1/2}J\right].
```

At a target step with $`r`$ rows left and maximum residual entry $`p`$, the rows of $`[-T_{21}T_{11}^{-1},I]`$ have norms at most $`4\sqrt r\,p`$ by multiplication with $`T`$. The analogous column estimate and Haar concentration are used to keep all auxiliary entries below $`p`$. For partial pivoting, a column combination $`v`$ from elimination on $`R`$ has a top entry of magnitude at least $`a\|v\|/\sqrt n`$, while the bottom maximum is of order $`\|v\|\sqrt{\log n/D}`$. This separates the first $`n`$ partial pivots from the target columns. The proposed polynomial bound on partial growth uses Gaussian QR and [Huang and Tikhomirov, Proposition 6.13](https://arxiv.org/abs/2206.01726v3). Even if the logarithmic asymptotics hold, their error permits an unbounded ratio of the two suprema, so the constant-factor question remains.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-42 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
