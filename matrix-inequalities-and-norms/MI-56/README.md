# MI-56 — Where do binary Schur norms first accumulate?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A lower bound must exclude infinite sequences of distinct small norms arising from unrelated masks. It would locate the threshold where discrete norm classifications break down.

## Problem statement

Let $`S`$ be the set of induced operator norms on $`B(\ell^2)`$ of all bounded entrywise multipliers with countable binary masks. Is the infimum of the accumulation points of $`S`$ equal to $`4/\pi`$?

## Relevance

This locates the boundary of the discrete low-norm regime for coordinate projections on matrices.

## References and status check

Levene (2026), Question 6.3. [arXiv 2611.08419](https://arxiv.org/abs/2611.08419).

The value $`4/\pi`$ is a known accumulation point. The question asks if a smaller one is possible.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The first accumulation point of binary Schur norms

The note proposes a proof of the lower cutoff in [Levene, Question 6.3](https://arxiv.org/abs/2611.08419). Write $`\mu(B)`$ for the multiplier norm. It suffices to bound the possible norms of finite restrictions, since finitely supported tests recover the full norm. Collapse repeated rows and columns without changing $`\mu`$. Indeed, in a bilinear test compress the input between the normalized restrictions of the two test vectors to their classes and use the vectors of class lengths. Conversely choose representatives. Trace duality gives $`\mu(B)\ge\|\mathrm{diag}(u)B\mathrm{diag}(v)\|_*`$ for real unit vectors, where the star denotes the nuclear norm.

First, a reduced mask with $`\mu\le4/\pi`$ has bounded bipartite degree. Set $`L=2R(9,9)`$ with the two-color Ramsey number. From $`2^L`$ rows with a common one, repeatedly choose a column distinguishing the remaining rows, record one row from the smaller class and keep the larger class. Over $`L`$ steps at least half the recorded diagonal bits agree. Later rows have the opposite bit in each earlier chosen column. Coloring each pair by the remaining upper-triangular bit yields nine indices with homogeneous color.

The resulting mask is $`I`$, $`J-I`$, or triangular with or without the diagonal. All force $`\mu>4/\pi`$. For $`I`$ adjoin the common column and take uniform row weights and column weights $`(1/\sqrt2,\mathbf1/\sqrt{18})`$, giving nuclear norm at least $`(2-1/9)/\sqrt2`$. For $`J-I`$ uniform weights give $`2-2/9`$. The triangular case contains the order-eight triangular all-ones matrix $`T`$ including its diagonal. Its inverse is a first difference, giving singular values $`[2\sin((2j-1)\pi/34)]^{-1}`$ for $`1\le j\le8`$. Thus $`\|T\|_*/8\ge17\sum_{j=1}^8(2j-1)^{-1}/(8\pi)>4/\pi`$. Transpose to bound both degrees.

For even $`r`$, the cyclic mask $`C_r=I+S`$ with $`S`$ a cyclic shift has $`\mu(C_r)=\|C_r\|_*/r=(2/r)\cot(\pi/(2r))`$, increasing to $`4/\pi`$. The upper bound follows by expanding in characters, each acting by diagonal unitary conjugation. For $`\eta<4/\pi`$ choose $`r`$ with $`\mu(C_r)-1/r>\eta`$. A shortest path with at least $`2r`$ vertices contains an induced path whose mask differs from $`C_r`$ by just one edge, so the uniform trace test excludes it below $`\eta`$. Bounded degree and diameter leave finitely many component types. The norm of a disjoint union is the supremum of the component norms, proving finiteness below each such cutoff.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-56 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
