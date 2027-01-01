# FR-11 — The minimum number of quadratic measurements for generalized phase retrieval

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging
**Importance:** interesting to the community
**Status:** Partially resolved  
**Last checked:** 2026-09-11

**Rating rationale:** Exact thresholds across all dimensions require algebraic and topological analysis beyond known families; they guide quadratic matrix-measurement design.

<!-- colbrook-frames -->
## Reviewed submission - 2026-09-11

Matthew J. Colbrook, Department of Applied Mathematics and Theoretical Physics, University of Cambridge.

The construction theorem and its proof give twelve explicit integral symmetric $`7\times7`$ matrices, with maximum absolute entry 144, that recover every real signal including zero up to sign. Thus $`m_{\mathbb R}(7)\le12`$ in the unrestricted self-adjoint model. No matching lower bound or all-dimension/all-field formula is established. The manuscript also proves quantitative separation and exact-arithmetic decoding; floating-point decoder tests are finite diagnostics, with a separately documented scaling correction.

See the [manuscript](../../references/colbrook-frames-2026-09-11/manuscripts/twelve_measurements.pdf), [independent agent review](../../references/colbrook-frames-2026-09-11/verification/reviews/FR-11-review.md), and [reproducible submission record](../../references/colbrook-frames-2026-09-11/README.md). Independent agent review is not external human peer review or formal proof-assistant certification. Original problem, ratings and historical audits are retained below.
<!-- /colbrook-frames -->

## Problem statement

Fix a field $`\mathbb F\in\{\mathbb R,\mathbb C\}`$ and an integer $`d\ge2`$.
For self-adjoint matrices $`A_1,\ldots,A_m\in\mathbb F^{d\times d}`$ define

```math
\Phi_A(x)=(x^*A_1x,\ldots,x^*A_mx)\in\mathbb R^m.
```

Call the family phase retrievable if, for every $`x,y\in\mathbb F^d`$,

```math
\Phi_A(x)=\Phi_A(y)
\quad\Longrightarrow\quad
x=cy\text{ for some }c\in\mathbb F\text{ with }|c|=1.
```

Let $`m_{\mathbb F}(d)`$ be the smallest $`m`$ for which such a family exists.
Determine $`m_{\mathbb F}(d)`$ exactly for all $`d\ge2`$ and both fields.
The matrices may be indefinite and have any rank. Recovery must hold for every signal, including zero. In the real case the ambiguity is only sign. The source's real and complex versions are grouped as one problem here.

## Relevance and ratings

This is the sharp measurement-design problem for recovering a rank-one Gram matrix from linear matrix measurements. Allowing arbitrary self-adjoint measurement matrices distinguishes it from the rank-one random-frame question FR-05. Exact thresholds in all dimensions involve substantial algebraic and topological obstructions.

## References

- Z. Xu, *Signal recovery on algebraic varieties using linear samples*, Acta Math. Sinica (English Series) 42 (2026), 740–754 ([journal](https://doi.org/10.1007/s10114-026-5299-y)); [arXiv:2506.17572v2](https://arxiv.org/pdf/2506.17572v2), §4, Problems 4.1 and 4.3; Theorems 4.3 and 4.8 give exact values in some dimensions.
- Y. Wang and Z. Xu, *Generalized phase retrieval: Measurement number, matrix recovery and beyond*, Appl. Comput. Harmon. Anal. 47 (2019), 423–446 ([primary manuscript](https://arxiv.org/abs/1605.08034); [journal](https://doi.org/10.1016/j.acha.2017.09.003)).

## Status check — 2026-09-10

Xu explicitly retains both full threshold questions. Bounds and exact dimensional families do not determine either entire function. Searches for generalized phase retrieval, minimum measurement number, and 2025–2026 found no complete solution. Xu's August 2026 [almost-everywhere result](https://arxiv.org/abs/2608.15003) concerns generic-signal recovery with rank-one measurements, not the all-signals requirement here. This distinction was checked in the new paper's stated theorem.

**Independent audit:** Independently rechecked Xu Problems 4.1 and 4.3 and the definitions preceding them. Theorems 4.3 and 4.8 settle dimensional families inside the displayed target, so the appropriate label is Partially resolved. Later generalized-phase-retrieval searches found no all-dimension threshold formula.

## A threshold for real quadratic measurements

Extending Matthew Colbrook’s rotating-roots construction above, the note proposes $`m_{\mathbb R}(d)\le2d-2`$ whenever $`d\ne2^j+1`$ for all $`j\ge1`$. For the excluded dimensions see [Xu, Theorem 4.3(2)](https://arxiv.org/abs/2506.17572v2). A symmetric real bilinear map $`B`$ nonvanishing on every pair of nonzero arguments suffices, since $`B(x,x)-B(y,y)=B(x+y,x-y)`$. In even dimension, multiplication of complex polynomials of degree below $`d/2`$ gives the required $`2d-2`$ real coordinates.

For $`d=2n+1`$, choose a power of two $`m< n<2m`$ and put $`\ell=n-m`$. Identify signals with complex polynomials of degree at most $`n`$ real at $`1`$. Use $`4n-1`$ real coordinates of the product $`fg`$ modulo the plane $`z^{2\ell-1}q(z)(az^{2m}+\bar a)`$, where $`a\in\mathbb C`$, $`q=(z+b)/(1+b)`$ and $`0< b<1`$. The final coordinate uses coefficients of $`f,g`$ and is

```math
\mathrm{Re}\big(c(f_\ell g_n+g_\ell f_n)\big)
+\frac{\delta}{b}\mathrm{Im}\big(f_{\ell-1}\overline{g_\ell}+g_{\ell-1}\overline{f_\ell}\big).
```

If $`fg`$ lies in this plane and is nonzero, factor $`f=z^i qU`$, $`g=z^j V`$ up to interchange. Then $`i+j=2\ell-1`$ and $`UV=az^{2m}+\bar a`$. Each of $`U,V`$ equals its own conjugate reversal, by the unit-circle roots, reality at $`1`$ and simplicity of the roots. For $`k=\deg U`$, $`l=\deg V`$, put $`A=U_{k-m}V_l/|a|`$ and $`B'=V_{l-m}U_k/|a|`$, taking missing coefficients as zero. Their nonzero values belong to a finite set of elementary symmetric sums of $`m`$ roots among the $`2m`$th roots of unity, times $`\pm i`$. Such sums for subsets of size $`m\le h<2m`$ never vanish. Otherwise the cyclotomic polynomial $`z^m+1`$ would divide the corresponding integer polynomial, forcing $`\binom hm`$ even upon evaluation at one.

After scaling by $`(1+b)/|a|`$, the first term is $`\mathrm{Re}(c(A+B'))+O(b|c|2^{2m})`$. For unequal degrees exactly one summand is nonzero, so generic $`c`$ separates these finitely many possibilities and the second term has magnitude at most $`\delta`$. For $`k=l=m`$ the principal expression including the second term is $`2\mathrm{Re}(c)\mathrm{Re}(A)+\delta\mathrm{Im}(A)`$. Choose $`\mathrm{Re}(c)\ne0`$, then a sufficiently small positive $`\delta`$ avoiding finitely many exceptional values, and finally $`b`$ small. This construction addresses sufficiency at one threshold. It does not determine the minimum below that threshold or the complex case.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-11 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
