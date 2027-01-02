# RA-46 — Do computed group leverage bounds dominate the optimum?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Leverage scores  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** Control of the aggregate determinant can conceal a large error on one group. A groupwise comparison would calibrate the leverage bounds used to sample structured families of rows.

## Problem statement

Partition the nonzero rows of full-column-rank $`A`$ into groups of size at most $`r`$. Start with uniform weights within groups. For $`T`$ steps, upper-bound each leverage score of $`\mathop{\mathrm{diag}}\nolimits(\sqrt w)A`$ by $`u_j^{(t)}`$, then renormalize $`u^{(t)}`$ within groups to update $`w`$. Must $`r^{1/T}T^{-1}\sum_{t,j\in S_i}u_j^{(t)}`$ dominate $`\max_{j\in S_i}a_j^\top M_*^{-1}a_j`$ for each group, where $`M_*=A^\top\mathop{\mathrm{diag}}\nolimits(w_*)A`$ maximizes determinant over weights summing to one per group?

## Relevance

A positive answer would give a componentwise interpretation to the scores used for block sampling.

## References and status check

Jambulapati, Liu & Sidford (2022), Algorithm 2 and question before Thm. 4. [*Chaining, Group Leverage Score Overestimates, and Fast Spectral Hypergraph Sparsification*](https://arxiv.org/abs/2209.10539).

**Editorial formulation.** The theorem certifies bounds for the averaged reweighting. The comparison to optimal group weights is a stronger statement. Take all weights nonnegative and all group sums used for normalization positive.

An editorial counterexample awaits independent review. Use the rows $`e_1^\top,e_1^\top,e_2^\top`$ in dimension two with groups $`\{1\}`$ and $`\{2,3\}`$. Weights $`(1,x,1-x)`$ give a normal matrix with diagonal $`(1+x,1-x)`$. Its determinant $`1-x^2`$ is maximal at $`x=0`$, so the optimal first group score is one. For $`0< x<1`$ the exact leverage scores are $`(1/(1+x),x/(1+x),1)`$ and are valid upper bounds. Renormalizing within the second group gives $`x_{t+1}=x_t/(1+2x_t)`$, hence $`x_t=1/(2t)`$ from the uniform start. At $`T=3`$ the reported first score is $`2^{1/3}(2/3+4/5+6/7)/3=2^{1/3}244/315<1`$. This concerns the comparison with the optimum. Theorem 4 bounds scores for the averaged weights.

## Failure with strictly positive optimal weights

The catalogue example extends to one matrix that works for every $`T\ge3`$ with strictly positive optimal weights. Replace the second row by $`\sqrt b\,e_1^\top`$ for $`b=101/100`$. The determinant $`(1+bx)(1-x)`$ is maximal at $`x_*=(b-1)/(2b)=1/202`$. The optimal first-group score is $`2/(1+b)`$. Exact weighted leverages give the update $`x_{t+1}=bx_t/(1+2bx_t)`$, so from $`x_1=1/2`$,

```math
x_t^{-1}=2\sum_{j=0}^{t-1}b^{-j},\qquad
R_t=\frac{1+b}{2(1+bx_t)}<1.
```

Here $`R_t`$ is the first-group score divided by its optimal value. Since $`x_t\ge1/(2t)`$, one has $`R_t\le(201/200)\,2t/(2t+1)`$. At $`T=3`$ the mean is at most $`(201/200)(244/315)<39/50`$ and $`2(39/50)^3<1`$. At $`T\ge4`$ the first four deficits alone satisfy

```math
\sum_{t=1}^4(1-R_t)\ge
4-\frac{201}{200}\left(\frac23+\frac45+\frac67+\frac89\right)>\frac34>\log2.
```

Thus $`2^{1/T}T^{-1}\sum_tR_t<1`$ throughout. This failure of groupwise comparison with the determinant optimum leaves [Jambulapati, Liu and Sidford's Theorem 4](https://arxiv.org/abs/2209.10539) for averaged weights intact.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-46 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
