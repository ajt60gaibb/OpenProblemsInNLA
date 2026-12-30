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
