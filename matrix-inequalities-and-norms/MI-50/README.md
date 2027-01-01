# MI-50 — A Ky Fan refinement for a deformed commutator

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Commutators  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The two leading singular directions must absorb contributions from the entire trailing subspace. This sharpens the spectral information needed in estimates for deformed commutators.

## Problem statement

For $`q<-1`$ put $`c(q)=(1+q+\sqrt{2(1+q^2)})/2`$. For all complex square $`A,B`$ of common order at least two, is

```math
\mathrm{Re}\,\mathrm{tr}[(BA-AB)^*(BA-qAB)]\le c(q)(s_1(A)^2+s_2(A)^2)\|B\|_F^2
```

where $`s_1,s_2`$ are the two largest singular values?

## Relevance

This asks if only two singular directions control the maximal mixed quadratic form, even when the deformation reverses the sign of the second product.

## References and status check

Nicolas (2026), Open questions 2, Eq. (10.19). [Hexagon 2612.00073v1](https://hexagonmath.org/pdf/2612.00073v1).

Suzuki’s Theorem A gives the Frobenius bound for all $`q<-1`$, covering rank at most two. The stronger one-sided bound is known for structured classes. [arXiv 2612.35172](https://arxiv.org/abs/2612.35172)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A restriction on any deformed commutator counterexample

Beyond the rank-two case in [Suzuki, Theorem A and §11](https://arxiv.org/abs/2612.35172), the proposed inequality holds for nonzero inputs if either

```math
\frac{s_2(A)^2}{s_1(A)^2}\ge\frac{\sqrt2-1}{2}
\qquad\text{or}\qquad
\frac{\|B\|_F^2}{\|B\|_{\rm op}^2}\ge\frac{1+\sqrt2}{2}.
```

Scale $`s_1(A)=1`$ and set $`b=s_2(A)`$, $`T=-q`$, $`c=c(q)`$, $`d=c/(c+T)`$, $`t=(T-1)/(2(c+T))`$, $`a=t/(1-d)`$, $`\tau=t^2/(1-d)`$. The identity $`(c-1)(c+T)=(T-1)^2/4`$ gives $`d=(1-t)^2/2`$, $`0< t<\sqrt2-1`$ and $`\tau<(\sqrt2-1)/2`$. Completing the square writes the proposed upper bound minus its left side, divided by $`c+T`$, as

```math
(1-d)\|AB-aBA\|_F^2+d\left[(1+b^2)\|B\|_F^2-(1+\tau)\|BA\|_F^2\right].
```

For $`b^2\ge\tau`$ use $`\|BA\|_F\le\|B\|_F`$. Otherwise, if $`u`$ is a leading left singular vector of $`A`$, then $`\|BA\|_F^2\le b^2\|B\|_F^2+(1-b^2)\|Bu\|^2`$. Under the second condition $`(1+\tau)\|Bu\|^2\le\|B\|_F^2`$, leaving at least $`(1-\tau)b^2\|B\|_F^2`$ in brackets. A violation would require both ratios to lie below their thresholds.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-50 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
