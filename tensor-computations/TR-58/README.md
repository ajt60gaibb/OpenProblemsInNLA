# TR-58 — A sharp spectral certificate for multiplication subrank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The witness must separate two convex sets using only marginal spectra. Sharp separation would turn a tensor restriction bound into a test involving ordinary matrices.

## Problem statement

Let $`r=\lceil3n^2/4\rceil+1`$ for $`n\ge2`$. Is there a point of $`\Delta(U_r)`$ outside $`\Delta(M_n)`$ for every $`n`$? Here $`U_r`$ is the order-three unit diagonal padded to side $`n^2`$, $`M_n`$ encodes matrix multiplication, and $`\Delta`$ records the closed set of normalized unfolding Gram spectra after invertible complex mode maps.

## Relevance

Such a witness would certify the optimal upper bound for diagonal extraction by spectral data alone.

## References and status check

Van den Berg et al. (2025), §1, discussion preceding “Characterizing moment polytope inclusion”. [*The moment polytope of matrix multiplication is not maximal*](https://arxiv.org/abs/2503.22633).

Theorem 1.4 covers $`r>n^2-n+1`$. Their sharper proof for subrank uses extra structure. The missing target is a spectral obstruction at the first forbidden rank.

The cited strict inequality holds for the proposed $`r`$ when $`n=2,3`$. At $`n=4`$ the two thresholds coincide and the strict inequality fails.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Uniform spectra in the matrix multiplication polytope

Let $`u_a`$ be uniform on the first $`a`$ coordinates and zero elsewhere. For $`n\ge4`$ the note proposes a common region of the two polytopes,

```math
1\le a\le b\le c\le r,\quad c< a+b
\quad\Longrightarrow\quad
(u_a,u_b,u_c)\in\Delta(U_r)\cap\Delta(M_n).
```

This would exclude the candidate in [van den Berg et al., Remark 4.3](https://arxiv.org/abs/2503.22633) from separating the polytopes. It would also exclude $`(p,u_r,u_r)`$ for every decreasing probability vector supported on the first $`r`$ coordinates, by convexity and $`p=\sum_{k=1}^r k(p_k-p_{k+1})u_k`$ with $`p_{r+1}=0`$. A separating point elsewhere remains possible.

The central construction uses restrictions whose norm stays bounded away from zero under determinant-one mode maps. Taking a norm minimizer in the closure and differentiating along traceless Hermitian directions then gives scalar mode Gram matrices. For blocks indexed by a finite abelian group with support $`k=i+j`$, let the block dimensions be $`A_i,B_j,C_k`$. A sufficient condition in the note is a nonnegative array $`w`$ with

```math
\sum_j w_{ij}=A_i/a,\qquad \sum_i w_{ij}=B_j/b,\qquad
\sum_{i+j=k}w_{ij}=C_k/c
```

and a positive determinant-one norm infimum on each component of positive weight. For block diagonal maps, taking the weighted geometric mean of the component bounds cancels the scalar factors. For general maps, minimize the squared transformed norm plus $`\epsilon\sum_l\mathrm{tr}(g_l^*g_l)`$ on the positive determinant-one Gram matrices. Strict convexity along positive definite geodesics gives a unique minimizer. Character symmetries with labels $`i,j,-k`$ force it to be block diagonal. Letting $`\epsilon`$ decrease to zero gives the reduction. The full proposed range also relies on the note’s cyclic block constructions and its separate small-side cases.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-58 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
