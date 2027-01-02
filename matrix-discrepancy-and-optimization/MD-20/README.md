# MD-20 — Can a worst-case sign mask always be nonsingular?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Outside Hadamard orders, the extremal multiplier norm need not correspond to a determinant maximizer. A nonsingular extremizer would connect spectral amplification with the rank structure of the worst masks.

## Problem statement

For $`n\times n`$ real sign matrices $`S`$ define $`r_n=\max_S\max_{\|X\|_2=1}\|S\circ X\|_2`$ with real $`X`$ and spectral norm. For every $`n`$ does some invertible $`S`$ attain $`r_n`$?

## Relevance

This seeks algebraic structure in the masks that cause maximum spectral-norm growth under entrywise sign changes.

## References and status check

Holbrook, Johnston and Schoch (2022), §8, first question. [*Real Schur norms and Hadamard matrices*](https://arxiv.org/abs/2206.02863).

**Editorial formulation.** Maximizing determinant is insufficient already in order seven. Hadamard orders have nonsingular maximizers.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Invertibility tests for extremal real Schur multipliers

For nonnegative unit vectors $`x,y`$, diagonal matrices $`D_x,D_y`$, signs $`S`$ and orthogonal $`Q`$, nuclear-norm duality gives

```math
r_n=\max_{x,y,S}\|D_xSD_y\|_*=\max_{x,y,Q}x^T|Q|y.
```

Indeed vector signs can be absorbed into $`S`$, and optimizing a linear functional over the spectral ball admits an orthogonal maximizer. The Frobenius norm of $`D_xSD_y`$ equals one, so every extremizing $`S`$ has rank at least $`r_n^2`$. It suffices to prove $`r_n>\sqrt{n-1}`$.

For an optimizing $`Q`$, duplicate row $`i`$ and column $`j`$ with factors $`1/\sqrt2`$ and split the corresponding vector coordinates likewise. Replace their intersection by

```math
\frac12\begin{pmatrix}Q_{ij}+1&Q_{ij}-1\\Q_{ij}-1&Q_{ij}+1\end{pmatrix}.
```

In sum and difference coordinates this is $`Q\oplus1`$. The gain is $`x_i y_j(1-|Q_{ij}|)`$. Averaging yields $`r_{n+1}-r_n\ge(\|x\|_1\|y\|_1-r_n)/n^2\ge(r_n^2-r_n)/n^2`$ because every row and column has unit norm. Since $`r_2=\sqrt2`$, strict growth extends invertibility to orders immediately following a Hadamard order.

If a conference matrix $`C`$ exists, use $`Q=C/\sqrt{n-1}`$ and uniform unit vectors to attain $`\sqrt{n-1}`$. Rotating two rows by a small angle $`\theta>0`$ gains $`2(\sin\theta+\cos\theta-1)/\sqrt{n-1}`$ in the sum of absolute entries on the two columns containing their zeros. The other columns lose only $`2(n-2)(1-\cos\theta)/\sqrt{n-1}`$. The net gain is positive for sufficiently small $`\theta`$. Thus every extremizer is invertible at conference orders as well. The general question of [Holbrook, Johnston and Schoch, §8](https://arxiv.org/abs/2206.02863) remains.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-20 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
