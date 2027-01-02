# FR-18 — Is the maximal projection constant attained at finite order?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Projections  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Compactness at each order leaves open whether an increasing sequence of orders is essential. Finite attainment would connect projection bounds in normed spaces to explicit extremal matrix constructions.

## Problem statement

Fix $`m`$ and $`\mathbb F=\mathbb R`$ or $`\mathbb C`$. For $`N\ge m`$ let $`a_N`$ maximize $`\sum_{ij}t_it_j|P_{ij}|`$ over rank-$`m`$ orthogonal projectors $`P`$ on $`\mathbb F^N`$ and nonnegative real unit vectors $`t`$. Must $`(a_N)`$ eventually be constant?

## Relevance

Finite attainment would replace an unbounded search over frame sizes by an extremal finite projector.

## References and status check

Kobos (2025), Eq. (2.7) and following paragraph. [*Spaces with the maximal projection constant revisited*](https://arxiv.org/abs/2505.24526).

Kobos discusses the corrigendum to a claimed proof for real spaces. Attainment is known in dimensions with maximal equiangular tight frames.

The open case includes dimensions without a known maximal equiangular tight frame.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Finite attainment of projection constants

For the real case the note proposes the explicit stabilization bound $`2^{m-1}(1+\binom{m+1}{2})`$. Write $`P_{ij}=v_i^Tv_j`$ with $`\sum_i v_iv_i^T=I_m`$. After independent sign changes, partition the vectors into at most $`2^{m-1}`$ orthants. Within each class $`G`$, multiply both $`v_i`$ and $`t_i`$ by $`\sqrt{w_i}`$, with $`w_i\ge0`$ constrained by

```math
\sum_{i\in G} w_i(v_iv_i^T,t_i^2)=\sum_{i\in G}(v_iv_i^T,t_i^2).
```

The within-class objective becomes $`\|\sum_{i\in G}w_it_iv_i\|^2`$ because all internal inner products are nonnegative. The other varying terms are linear. After discarding zero pairs the feasible polytope is bounded by the trace and scalar constraints. A convex function attains its maximum at some vertex, using at most $`1+\binom{m+1}{2}`$ positive weights. Compressing each class in turn never decreases the objective. Zero padding then gives stabilization.

For the complex case the note invokes the frame existence theorem of Radchenko and Wheeler recorded in [FR-07](../FR-07/README.md). Write $`v_i=\sqrt{q_i}u_i`$ with $`\|u_i\|=1`$, $`s_i=t_i\sqrt{q_i}`$, $`S=\sum_i s_i`$ and $`c_{ij}=|u_i^*u_j|`$. Cauchy–Schwarz, the frame identity with $`2s_is_j\le t_i^2 q_j+t_j^2 q_i`$, and the trace-square bound on $`\sum_i s_i u_i^{\otimes2}(u_i^{\otimes2})^*`$ in the symmetric square give, respectively,

```math
S^2\le m,\quad \sum_{ij}s_is_jc_{ij}^2\le1,\quad
\sum_{ij}s_is_jc_{ij}^4\ge\frac{2S^2}{m(m+1)}.
```

For $`m\ge2`$ set $`a=1/\sqrt{m+1}`$. Expanding $`(1-c)(c-a)^2(c+1+2a)\ge0`$ and summing with weights $`s_is_j`$ bounds the objective by $`(1+(m-1)\sqrt{m+1})/m`$. The $`m^2`$-vector frame attains this with $`q_i=t_i=1/m`$. Equality forces $`S^2=m`$ and positive-weight overlaps in $`\{1,a\}`$. Each distinct line then has total weight $`Q=\sum q_i`$ on that line satisfying $`Q+(m-Q)a^2=1`$, hence $`Q=1/m`$. This requires all $`m^2`$ lines. The proposed first stabilizing order is therefore $`m^2`$, including the immediate case $`m=1`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-18 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
