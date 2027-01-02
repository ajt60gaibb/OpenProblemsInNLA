# MF-32 — How much sign symmetry suffices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix stability  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The known endpoint tests leave a range of intermediate minor sizes whose combined effect on the spectrum is unclear. A threshold would quantify the locality of sign-based stability tests.

## Problem statement

For a real order-$`n`$ matrix with all principal minors positive, require $`\det A[I,J]\det A[J,I]\ge0`$ whenever $`|I|=|J|`$ and $`|I\setminus J|\le d`$. Find the smallest $`d=d(n)`$ forcing every eigenvalue into the open right half-plane. Is it bounded independently of $`n`$?

## Relevance

It would quantify how far a local determinant test can certify stability.

## References and status check

Holtz and Schneider (2002), Problem 2. [*Open problems on GKK tau-matrices*](https://arxiv.org/abs/math/0109030).

**Editorial formulation.** Weak sign symmetry fails in general. Carlson’s theorem handles full sign symmetry. This older question warrants a specialist literature check.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## The number of required exchanges grows linearly

For [Holtz and Schneider's Problem 2](https://arxiv.org/abs/math/0109030v1) the note proposes

```math
2+\left\lfloor\frac{n-3}{555}\right\rfloor
\le d(n)\le\left\lceil\frac n2\right\rceil-1,\qquad n\ge558.
```

The upper bound has a short argument. Put $`D=\mathrm{diag}(e^{x_i})`$, $`f(x)=\det(I+\mathrm i DA)/\sqrt{\det D}`$. Cauchy–Binet gives

```math
|f(x)|^2=\sum_{|I|=|J|}\det A[I,J]\det A[J,I]\,
e^{(\mathbf1_I+\mathbf1_J-\mathbf1)\cdot x}.
```

At the proposed exchange threshold only complementary half-sets can have unknown coefficient sign, and these give constants. The positive terms $`I=J`$ supply every sign vector, so the Hessian is positive definite. At a zero of $`f`$ its rank could be at most two. Thus for $`n\ge3`$ all positive row scalings avoid imaginary eigenvalues, by further scalar rescaling and conjugation. A scaling with simple positive eigenvalues exists by induction, first scaling a principal block and then increasing the last row factor from zero. Simplicity preserves reality and the determinant forces the new root positive. Connecting to the identity gives stability.

For the lower bound the candidate of order $`6m`$ uses $`m=\lceil185(d-1)/2\rceil`$ and $`U`$ with $`m`$ copies of each unit vector at angles $`0,2\pi/3,4\pi/3`$. Set $`b=1-10^{-5}`$, $`\epsilon=16/(25\sqrt3)`$, $`\ell=450b/(2131(d-1))`$ and let $`J`$ be rotation by $`\pi/2`$. The example is

```math
A=\begin{pmatrix}I&-I\\-B&I\end{pmatrix},
\qquad B=bI-\ell U(I+\epsilon J)U^\top .
```

Principal minors reduce to determinants of principal blocks of $`I-B`$, whose symmetric part is positive definite. The eigenvalues include $`1-\sqrt{b-x(1+\mathrm i\epsilon)}`$ for $`x=3m\ell/2`$, with negative real part since $`x^2\epsilon^2>4(1-b+x)`$. The key further check for the lower bound is the sign of **all** exchanged minors. The note applies Jacobi's identity on the union of the index sets and reduces the unmatched rows and columns to a planar Schur complement of rank at most two. The sharp threshold remains undetermined.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-32 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
