# MI-09 — Sharp Schatten triangle constants for the arithmetic symmetric modulus

**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-01

**Rating rationale:** The unresolved Schatten parameters require sharp nonnormal extremizers; their direct impact is the quantitative theory of symmetric moduli.

## Partial result — 2026-09-11

**Partial result by Matthew J. Colbrook**, Department of Applied Mathematics and Theoretical Physics, University of Cambridge. **Independent proof review: PASS for the stated partial result.**

For every $`m\ge2`$, the exact dimension-two operator-norm constant is $`c_\infty^{\rm sym}(m,2)=\sqrt{6\sqrt3-9}`$. This is also the sharp single constant valid simultaneously for every unitarily invariant norm on $`M_2`$.

**Scope of the September result.** It determined the common dimension-two constant valid for all unitarily invariant norms. The December result below determines the sharp constant for each individual norm.

**Primary manuscript:** [complete proof PDF](solution.pdf), [standalone TeX](solution.tex), Theorem 1.1 and its proof; [authorship and scope](solution.md). The [independent review](../../references/colbrook-matrix-2026-09-11/verification/reviews/MI-09-review.md) checks the full original argument and records its hash. The draft was AI-assisted; this is independent agent verification, not external human peer review or formal certification. [Submission record](../../references/colbrook-matrix-2026-09-11/README.md).

## Further partial result — 2026-12-01

**Partial result by Danilo Hernandez (`@unbowedgod`)**, with AI assistance (Claude Opus 5.5). The catalog independently reviewed the written proof and replayed all 26 exact-arithmetic checks. The author reports compilation with Lean 4.36.0 and Mathlib and an audit of 177 declarations using only `propext`, `Classical.choice`, and `Quot.sound`. The catalog audit did not replay the Lean build. [Audit and reproduction](../../reviews/2026-12-01-hernandez-submissions.md).

1. **Full dimension-two resolution for every finite Schatten exponent:** For every real $`1\le p< \infty`$ and every integer $`m\ge2`$,

```math
c_p^{\rm sym}(m,2)=\max_{0\le r\le1}\frac{(1+r^p)^{\frac12-\frac1p}\,\bigl((1+r-r^p)^p+r^p\bigr)^{1/p}}{(1+2r-r^p)^{1/2}},
```

attained by two real rank-one matrices and independent of $`m`$. In particular, for the Frobenius norm ($`p=2`$), $`c_2^{\rm sym}(m,2)^2`$ is the unique positive root of $`x^3+16x^2-8x-10`$ ($`c_2^{\rm sym}(m,2)\approx1.0178984906`$). The written proof of Theorem 2 gives the sharp constant for every individual unitarily invariant norm on $`M_2(\mathbb C)`$. At $`p=\infty`$ its attaining family specializes to Colbrook's pair up to common scaling and order.
2. **Improved higher-dimensional lower bound ($`n\ge3`$):** For every $`n\ge3`$, $`m\ge2`$, and $`1\le p< \infty`$,

```math
c_p^{\rm sym}(m,n)\ge\Bigl(2^{(p-3)/2}+2^{-(p+1)/2}\Bigr)^{1/p}
=\Bigl(\frac{3}{2\sqrt2}\Bigr)^{1/p}\Bigl(\frac{2^{p/2}+2^{1-p/2}}{3}\Bigr)^{1/p},
```

An exponent-dependent rescaling of Zhang's rank-one construction improves his displayed lower bound by a factor of $`(3/(2\sqrt2))^{1/p}`$ for every finite $`p`$. For example, $`c_2^{\rm sym}(m,n)\ge\sqrt{3/(2\sqrt2)}\approx1.02988`$.

**Still open:** Determining the exact constant $`c_p^{\rm sym}(m,n)`$ for $`n\ge3`$ and $`1< p< \infty`$ remains open.

**Artifacts.** [Written proof and scope](../../references/hernandez-mi09-2026-12-01/SOLUTION.md) · [Submitted Lean source](../../references/hernandez-mi09-2026-12-01/Proof.lean) · [Exact-arithmetic check script](../../references/hernandez-mi09-2026-12-01/verify_mi09.py).

## Problem statement

For $`X\in\mathbb C^{n\times n}`$ set $`S(X)=((X^*X)^{1/2}+(XX^*)^{1/2})/2`$. Let $`\|X\|_p=(\sum_i\sigma_i(X)^p)^{1/p}`$ for $`1\le p<\infty`$, with $`\|X\|_\infty=\sigma_1(X)`$. Determine, for all integers $`m,n\ge2`$ and all $`p\in[1,\infty]`$, the exact value

```math
c_p^{\rm sym}(m,n)=\sup_{(A_1,\ldots,A_m)\ne(0,\ldots,0)}
\frac{\|S(A_1+\cdots+A_m)\|_p}{\|S(A_1)+\cdots+S(A_m)\|_p},
\qquad A_j\in\mathbb C^{n\times n}.
```

The denominator is positive on the stated domain. A resolution should identify the value for the unsolved parameters while retaining known endpoint values.

## Why it matters

This asks how much the symmetric positive representative of a matrix sum can exceed the sum of the individual representatives in Schatten norm. Sharp constants quantify the loss in this way of bounding nonnormal matrix sums.

## References

1. T. Zhang, *Operator symmetric moduli and sharp triangle inequalities*, arXiv:2603.01046v1 (1 March 2026), Problem 1.17 and §8. [Primary text](https://arxiv.org/html/2603.01046).
2. J.-C. Bourin and E.-Y. Lee, *Some hybrid matrix triangle inequalities*, arXiv:2606.29188v1 (28 June 2026), introduction and Theorem 1.3, for the dimension-independent majorization bound. [Primary text](https://arxiv.org/html/2606.29188).

## Status check — 2026-09-10

The source proves $`c_1^{\rm sym}=1`$ and $`c_\infty^{\rm sym}=\sqrt2`$ when $`n\ge3`$, and gives bounds for the other cases. Its latest version remains v1. Searches included `arithmetic symmetric modulus optimal Schatten constants`, `Zhang Problem 1.17 symmetric modulus`, and both paper titles with `2026 sharp`. No general determination was found. Problem 1.11's two-dimensional restriction is subsumed here and is not counted as an additional entry. Unlike the unitary-orbit conjecture, this problem asks for exact norm extrema, not a positive-semidefinite domination.

**Audit update (2026-09-10):** Rechecked Zhang Problem 1.17, including its endpoint values, and the June hybrid estimates. Searches for exact arithmetic-symmetric Schatten constants found no all-parameter answer; the displayed target includes the proved endpoints. This is a bounded literature check, not a proof that no solution exists.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
