# SP-33 — Orthogonal support after bordering a hypercube

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Orthogonality forces simultaneous compatibility between the cube blocks and all bordering vectors. A sharp threshold would characterize the minimum augmentation needed for this family of two-eigenvalue realizations.

## Problem statement

Given the $`t`$-cube graph $`Q_t`$, determine the smallest positive $`s`$ for which a real symmetric orthogonal matrix has off-diagonal support exactly $`K_s\vee Q_t`$. The join adds every cross edge between the clique and the cube.

## Relevance

It measures how many densely coupled auxiliary variables are needed to allow just two eigenvalues.

## References and status check

Abiad et al. (2023), §4.2 after Theorem 4.5. [*Bordering of Symmetric Matrices and an Application to the Minimum Number of Distinct Eigenvalues for the Join of Graphs*](https://arxiv.org/abs/2303.07949).

**Editorial formulation.** The source gives an obstruction for small cliques and existence for sufficiently large ones. Results guaranteeing realizations for all component structures are a different requirement.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The smallest clique border of a hypercube

The proposed bounds on the minimum border size are

```math
\left\lceil\frac{2^t}{t+1+\mathbf{1}_{2\mid t}}\right\rceil
\le s(t)\le 2^{t-\lfloor\log_2(t+1)\rfloor}\qquad(t\ge1).
```

They agree for $`t=2^a-1`$. To eliminate the border, vary symmetric matrices $`C`$ with cube support and $`G=I-C^2\succeq0`$ having positive diagonal. Write $`p=\mathrm{rank}(G)`$. For a fixed $`C`$ the minimum is $`p`$, with one extra coordinate needed if $`p\ge2`$ and $`C`$ acts as a scalar on the range of $`G`$. Indeed the cross block $`X`$ and clique block $`Y`$ satisfy $`XX^\top=G`$ and $`CX=-XY`$. With $`p`$ columns in the scalar case this forces $`Y`$ to be scalar. Conversely diagonalize $`C`$ on that range as $`CU=U\Lambda`$ with orthonormal columns. Take $`X=U(I-\Lambda^2)^{1/2}`$ and $`Y=-\Lambda`$, appending a zero column and a unit diagonal block in the exceptional case. A generic orthogonal change of border basis makes every required entry nonzero since $`X`$ has no zero row and $`Y`$ is nonscalar whenever the border has size above one.

For the lower bound scale $`G`$ by diagonal congruence to a correlation matrix $`H`$. Its entries vanish at distances greater than two. Average the entrywise square of $`H`$ over cube symmetries. Its values $`1,a,b`$ at distances $`0,1,2`$ obey $`1+au+b(u^2-t)/2\ge0`$ for $`u=t-2j`$ by testing the weight-$`j`$ characters. For odd $`t`$ take $`u=-1`$, and for even $`t`$ take $`u=0,-2`$. These bound the row sum $`1+ta+\binom t2 b`$ by $`t+1`$ or $`t+2`$, respectively. That sum equals $`\mathrm{tr}(H^2)/2^t\ge 2^t/p`$.

For the upper bound let $`F_i`$ flip bit $`i`$ of $`v`$ with sign $`(-1)^{v_1+\cdots+v_{i-1}}`$. These symmetric involutions anticommute, so $`P=(I-\sum_i F_i/\sqrt t)/2`$ is a projection. For a dominating set $`D`$ let $`B`$ be diagonal with entries in $`(0,1)`$ on $`D`$ and zero elsewhere. Set $`R=(I-B)^{1/2}`$ and $`C=I-2RPR`$. Then $`G=4RPBPR`$ has positive diagonal and rank at most $`|D|`$. The interior eigenvalues of $`C`$ are $`-1+2\theta`$ for positive eigenvalues $`\theta`$ of $`PBP`$, by comparing $`RPR`$ and $`PR^2P`$. Varying one weight changes $`PBP`$ by rank one on a fixed range, avoiding the scalar exception. For $`a=\lfloor\log_2(t+1)\rfloor`$, choose $`D`$ as the kernel over $`\mathbb F_2`$ of a matrix with all nonzero $`a`$-bit columns and the remaining columns zero. Every syndrome can be corrected with at most one flip, and $`|D|=2^{t-a}`$. This leaves a gap between the explicit bounds for general $`t`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-33 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
