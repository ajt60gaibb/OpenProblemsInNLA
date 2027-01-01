# MF-31 — Do positive principal minors of both A and its square imply stability?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix stability  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Positivity of the principal minors of a square imposes many coupled inequalities on the original matrix. A general implication would give a striking algebraic stability criterion for nonsymmetric systems.

## Problem statement

If every principal minor of a real square matrix $`A`$ and of $`A^2`$ is positive, must every eigenvalue of $`A`$ have strictly positive real part?

## Relevance

It would give a spectral stability criterion using just two finite sets of determinants.

**Possible first step.** Search for a pair of eigenvalues crossing the imaginary axis while tracking all principal minors of both powers.

## References and status check

Hershkowitz & Keller (2003), Question 6.2, discussed by Kushel (2014), pp. 2–3. [arXiv 1403.5099](https://arxiv.org/abs/1403.5099).

Kushel proves sufficiency with a nested chain of additional conditions. The 2026 EACA proceedings, p. 151, still identify the question as open. See [paper](https://www.ugr.es/~eaca2026/EACA2026_proceedings.pdf#page=151).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Stability through order six by a parity constraint

Let $`m`$ count conjugate pairs of eigenvalues in the open left half-plane, with multiplicity. The note proposes that $`m`$ is even and $`3m< n`$, which gives stability through order six. Ashhad Khan also reports this result, a different parity proof and Lean evidence in [issue #568](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/568), with the AI assistance described there. The formalization has not been rechecked here.

Both $`\det(zI+A)`$ and $`\det(zI+A^2)`$ have strictly positive coefficients, excluding nonpositive real and purely imaginary eigenvalues of $`A`$. For either polynomial $`p`$ with upper-half-plane root arguments $`\beta_j`$, factor into linear terms and integrate the log series on either side of each root modulus. The identity $`\sum_{k\ge1}\cos(kx)/k^2=\pi^2/6-\pi|x|/2+x^2/4`$ for $`|x|\le2\pi`$ gives

```math
0<\int_0^\infty\log\frac{p(r)}{|p(re^{it})|}\frac{dr}{r}
=\frac{nt^2}{2}-2\pi\sum_j(t-\beta_j)_+,\qquad 0< t\le\pi.
```

For $`m>0`$, taking $`t=2\pi m/n`$ bounds any sum of $`m`$ upper arguments below by $`\pi m^2/n`$, strictly. An unstable eigenvalue of upper argument $`\theta`$ gives $`\pi-\theta`$ and $`2\theta-\pi`$ in the two polynomials. Twice the first bound plus the second gives $`3m< n`$.

For parity, clutch a real rank-$`n`$ bundle $`E`$ over the sphere by the triangular loop $`L`$ joining $`I,A,A^2,I`$. Every rowwise convex interpolation of two endpoints is invertible, since their quotient has positive principal minors and the determinant expands by rows. The coordinatewise median of $`x,Ax,A^2x`$ lies between either pair in each coordinate. Interpolating $`Lx`$ to this median therefore extends the boundary action over the disk by odd homogeneous maps taking nonzero vectors to nonzero vectors. This induces a map $`\mathbb P(E)\to\mathbb{RP}^{n-1}`$ preserving the tautological line. Its first Stiefel–Whitney class $`h`$ satisfies $`h^n=0`$, so the mod-two projective bundle formula forces $`w_2(E)=0`$ for $`n\ge2`$. Shrinking the Jordan couplings to zero splits the loop into real positive lines and complex planes. The triangle $`1,\lambda,\lambda^2,1`$ winds once exactly for unstable pairs. Hence $`w_2(E)`$ evaluates to $`m`$ modulo two. The bounds allow two unstable pairs starting in order seven.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-31 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
