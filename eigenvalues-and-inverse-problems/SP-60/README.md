# SP-60 — Which variable bands give exactly normal finite sections?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Exact normality requires cancellation in the interior and at each truncated boundary. Symbol-level tests would identify structured families amenable to unitary eigensolvers.

## Problem statement

Fix a bandwidth $`b`$ and complex analytic coefficient functions $`a_k`$ near $`[0,1]`$ for $`|k|\le b`$, taking all other $`a_k`$ zero. Give necessary and sufficient conditions directly on the functions, independent of $`n`$, for $`[a_{j-i}((i+j)/(2n))]_{i,j=0}^{n-1}`$ to be normal for every sufficiently large $`n`$.

## Relevance

A structural criterion would identify when eigenvalue perturbations can be controlled without estimating an eigenbasis for each mesh.

## References and status check

Bourget, Alvarez Loya and McMillen (2016), Problem 1, analytic banded case. [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084).

**Editorial formulation.** The symmetry $`a_{-k}=\overline{a_k}`$ gives the Hermitian case. Normality of the finite sections has boundary constraints that are absent from the scalar pointwise symbol.

## Solution claim — 2026-12-31

[Issue #541](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/541) by `magna2645` reports the following result and discloses AI assistance.

For the midpoint rule and indices $`0,\ldots,n-1`$ in the entry, normality for infinitely many $`n`$ already implies normality for every $`n`$. The exact alternatives are

1. All off-diagonal coefficients vanish identically and $`a_0`$ is arbitrary.
2. There are constants $`\alpha\in\mathbb C`$ and $`\phi\in\mathbb R`$ such that for every $`x\in[0,1]`$,

```math
e^{-i\phi}(a_0(x)-\alpha)\in\mathbb R,\qquad
a_{-k}(x)=e^{2i\phi}\overline{a_k(x)}\quad(k>0).
```

In the second case each section is a scalar shift of a fixed phase times a Hermitian matrix.

Sufficiency is immediate. Suppose some off-diagonal coefficient is nonzero and reduce $`b`$ to the actual outer bandwidth. Set $`f_k=a_k`$ and $`g_k=\overline{a_{-k}}`$ on the real interval. These are real analytic and $`g`$ gives the coefficients of the adjoint.

**Extending the interior identity past the edge.** Write $`h=1/n`$, $`x=i/n`$. For $`0\le d\le 2b`$, the untruncated expression for entry $`(i,i+d)`$ of $`AA^*-A^*A`$ is

```math
\begin{aligned}
D_d(x,h)=\sum_\ell\big[&
 f_\ell(x+\ell h/2)g_{d-\ell}(x+(d+\ell)h/2)\\
 &-g_\ell(x+\ell h/2)f_{d-\ell}(x+(d+\ell)h/2)\big],
\end{aligned}
```

summing over $`|\ell|,|d-\ell|\le b`$. Fix any integer $`r\ge 2b+1`$. In row $`i=n-r`$ nothing is truncated for large $`n`$. Thus $`D_d(1-rh,h)`$ vanishes along a sequence $`h\to 0`$ and is identically zero near zero. If $`P_j`$ is the degree-$`j`$ homogeneous Taylor part of $`D_d`$ about $`(1,0)`$, this says $`P_j(-r,1)=0`$ for every such integer $`r`$. Hence every $`P_j`$ vanishes. We may therefore use $`D_d=0`$ in a neighborhood of $`(1,0)`$ even when the actual section omits terms.

**One missing term.** At $`i=n-b`$ and $`d=0`$ the section omits precisely $`\ell=b`$. Comparing the two zero expressions gives

```math
|f_b(1-bh/2)|^2=|g_b(1-bh/2)|^2 .
```

By real analyticity the moduli agree everywhere, and neither function is identically zero. For $`d=2b`$ only $`\ell=b`$ occurs in the untruncated sum. With $`y=x+bh/2`$ it gives

```math
f_b(y)g_b(y+bh)=g_b(y)f_b(y+bh).
```

Thus the ratio is constant on an interval near the right endpoint where $`g_b\ne 0`$. Analytic continuation gives $`f_b=\sigma g_b`$ throughout with $`|\sigma|=1`$.

Return to $`i=n-b`$ with $`d=b-k`$, $`1\le k\le b`$. Again only $`\ell=b`$ is omitted, so

```math
g_b(1-bh/2)\big[\sigma g_{-k}(1-kh/2)-f_{-k}(1-kh/2)\big]=0 .
```

The first factor is nonzero for all sufficiently small positive $`h`$. Since $`k>0`$, the second factor vanishes at distinct sample points accumulating at 1. Thus $`f_{-k}=\sigma g_{-k}`$ everywhere, and conjugation gives the same relation for positive indices.

Finally $`D_b=0`$ reduces, with $`w=f_0-\sigma g_0`$, to

```math
g_b(x+bh/2)\,[w(x)-w(x+bh)]=0 .
```

Thus $`w`$ is constant on an interval and hence everywhere. Taking $`\alpha=a_0(0)`$ and $`e^{2i\phi}=\sigma`$ proves the second alternative.
