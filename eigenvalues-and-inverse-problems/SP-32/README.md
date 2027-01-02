# SP-32 — Distinct eigenvalues on complementary sparsity patterns

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The two complementary support patterns must be controlled together even though the edge weights can be chosen independently. A universal estimate would constrain spectral compression by sparsity.

## Problem statement

Write $`q(G)`$ for the minimum number of distinct eigenvalues of real symmetric matrices with unrestricted diagonal and off-diagonal support exactly $`G`$. Is $`q(G)+q(\overline G)\le n+2`$ for every $`n`$-vertex graph except $`P_4,P_5,\overline{P_5}`$ and the bull graph $`T_{2,2}`$ (the path $`P_5`$ with the extra edge $`\{2,4\}`$)?

## Relevance

The number of distinct eigenvalues controls exact Krylov termination. SP-10 concerns rank, a different spectral invariant.

## References and status check

Levene, Oblak & Šmigoc (2018), Conjecture 1.2. [*A Nordhaus-Gaddum conjecture for the minimum number of distinct eigenvalues of a graph*](https://arxiv.org/abs/1807.06436).

**Editorial formulation.** Known for trees and further families. The two-eigenvalue theorem in [arXiv 2611.09111](https://arxiv.org/abs/2611.09111) covers sparse complements. It does not give the general sum bound. [SP-10](../../eigenvalues-and-inverse-problems/SP-10/README.md) minimizes rank. Here the objective counts distinct eigenvalues.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The bull graph and the fourth exception

The fourth exception in [Levene, Oblak and Šmigoc, p. 16 before Lemma 4.3 and Corollary 4.6](https://arxiv.org/abs/1807.06436) is the bull $`T_{2,2}`$. An earlier catalogue description substituted the six-vertex double star. The distinction affects the inequality. The bull with edges $`12,23,34,45,24`$ is self-complementary via the permutation with images $`4,1,3,5,2`$. The unique shortest path from $`1`$ to $`5`$ gives

```math
(I)_{15}=A_{15}=(A^2)_{15}=0,\qquad (A^3)_{15}=A_{12}A_{24}A_{45}\ne 0.
```

The minimal polynomial therefore has degree at least four. The Gram matrix of $`e_1,e_1+e_2,e_2,e_2+e_3,e_3`$ has the required support and rank three, giving at most four distinct eigenvalues. Thus the sum is $`8>5+2`$. The bull is thus a counterexample to the earlier catalogue wording that excluded the double star in its place. The source conjecture excludes the bull and survives this test.

For the double star with centers $`u,v`$ and respective leaf pairs $`a_1,a_2`$ and $`b_1,b_2`$, take normalized sums and differences $`a_\pm=(e_{a_1}\pm e_{a_2})/\sqrt2`$ and similarly $`b_\pm`$. Swap $`e_u`$ with $`b_+`$ and $`e_v`$ with $`a_+`$, and use $`\frac15\left(\begin{smallmatrix}3&4\\4&-3\end{smallmatrix}\right)`$ on $`a_-,b_-`$. This symmetric involution realizes the complement, so even the trivial bound of six for the double star suffices.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-32 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
