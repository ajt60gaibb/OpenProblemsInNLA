# RA-72 — Is the square-root loss intrinsic to normalizing a kernel?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Kernel approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A good approximation to the kernel can still perturb the diagonal scaling through correlated row errors. Improved control would reduce the regularization penalty for normalized kernel products.

## Problem statement

For real $`n\times d`$ matrices $`Q,K,V`$, put $`A=\exp(QK^\top/\sqrt d)`$ entrywise, $`D=\mathop{\mathrm{diag}}\nolimits(A\mathbf1)`$ and

```math
\beta=[1-(\varepsilon\|A\|_2+\lambda\sqrt n)\|D^{-1}\|_2]^{-1}>0.
```

Under the rank hypothesis and quantum row access model of Thm. 3.1, can a data structure with the same preprocessing and row query times return rows of $`R`$ satisfying

```math
\|R-D^{-1}AV\|_F\le C\beta\|D^{-1}\|_2(\varepsilon\|A\|_F+\lambda)\|V\|_F
```

with probability $`0.9`$?

## Relevance

A tighter error estimate would let a solver exploit a smaller effective kernel dimension at the same accuracy.

## References and status check

Song, Xue, J. Zhang & L. Zhang (2026), Thm. 3.1 and p. 13, question 2. [*Sublinear Time Quantum Algorithm for Attention Approximation*](https://arxiv.org/abs/2602.00874).

The Nyström analysis gives $`\lambda\sqrt n`$ inside the last sum by applying the error operator to the all-ones vector. Preprocessing takes roughly $`\sqrt n`$ operations for fixed effective dimension, input width and accuracy.

The formal specification is Theorem 9.2. It assumes that the Nyström factor $`U_2`$ in Algorithm 2 has full column rank. Write $`s=\mathrm{tr}(E(E+\lambda I)^{-1})`$ for the effective dimension of the exponential kernel $`E`$ on the stacked query and key rows. The time budgets are $`\widetilde O(\varepsilon^{-1}\sqrt n(s^3+s^2d+d)+s^\omega+\varepsilon^{-2}sd)`$ for preprocessing and $`\widetilde O(s^2+sd)`$ per output row, with matrix multiplication exponent $`\omega`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed data structure uses the trace of the Nyström residual to locate at most $`O(s/\varepsilon^2)`$ rows needing a denominator correction. It estimates those corrections by quantum mean estimation and uses one independent weighted sample for the numerator. Under the stated coherent access and full-column-rank assumptions, the argument gives $`C=1`$ at the original time bounds, retaining $`\lambda\sqrt n`$ in the definition of $`\beta`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
