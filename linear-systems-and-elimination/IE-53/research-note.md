# IE-53 — Attainable multipliers on three and four eigenspaces

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a nonsingular real symmetric $`A`$, set $`F(v)=(I-A)(I-\alpha(v)A)v`$, $`\alpha(v)=v^\top Av/\|Av\|_2^2`$. Can $`F(F(v))=\lambda v`$ with $`v\ne0`$, $`\lambda\ne0`$ occur when $`v`$ has components in three or four distinct eigenspaces of $`A`$? Characterize the attainable $`\lambda`$ for a given spectrum in those cases.

**Source.** He (2025), §2.3 following Thm. 2.19 in the preprint, four-step eigenproblem (2.23). [*The worst-case root-convergence factor of GMRES(1)*](https://arxiv.org/abs/2501.10248).

## Proposed solution

Both support sizes occur. The following test gives all attainable multipliers, with at most one nonzero candidate per support. It answers the question after [He, Theorem 2.19, p. 14](https://arxiv.org/pdf/2501.10248#page=14).

**Test for a prescribed spectrum.** Choose three or four distinct eigenvalues $`x_i`$ of $`A`$. Discard the support if it contains 1. Solve for $`S,P,\lambda`$ using the first three equations

```math
(1-x_i)^2(1-Sx_i+Px_i^2)=\lambda .
```

Discard a singular system and check the fourth equation if present. Keep $`\lambda`$ exactly when it is positive and both roots $`a,b`$ of $`t^2-St+P`$ are real and strictly between $`\min_i 1/x_i`$ and $`\max_i 1/x_i`$. A repeated root is allowed. Take the union over supports of the requested size.

**Necessity.** Write $`w_i>0`$ for the squared norms of the components of $`v`$. The two parameters $`a=\alpha(v)`$ and $`b=\alpha(F(v))`$ give the equations with $`S=a+b`$, $`P=ab`$. No component can disappear if $`\lambda\ne0`$. After dividing each equation by $`x_i(1-x_i)^2`$, the first two coefficient columns span the affine functions of $`x_i`$. If the system is singular, the third column is also affine, whereas the right-hand side $`1/x_i`$ cannot agree with an affine function at three distinct nonzero points.

The first parameter is the average of $`1/x_i`$ with weights $`x_i^2w_i`$. The second is another strictly weighted average on the same support. Both are interior, and the product $`(1-ax_i)(1-bx_i)`$ is positive at either extreme reciprocal, giving $`\lambda>0`$.

**Sufficiency.** Choose strictly positive $`w_i`$ to realize the average $`a`$, assigning small positive weights to the interior points first. Form $`v`$ from arbitrary unit vectors in the selected eigenspaces with coefficients $`\sqrt{w_i}`$. Then

```math
\sum_i x_i(1-bx_i)(1-x_i)^2(1-ax_i)^2w_i
=\lambda\sum_i x_i(1-ax_i)w_i=0.
```

Thus the second parameter is automatically $`b`$, and the equations give the required cycle.

**Examples.** Given $`h>0`$, choose $`0< a<1`$ with $`(1-a)^2/(4a)>h`$. The quadratic $`q(x)=(1-x)(1-ax)`$ takes the value $`-h`$ twice between $`1`$ and $`1/a`$, and $`h`$ once above $`1/a`$. These three points pass the test with $`b=a`$ and $`\lambda=h^2`$. The fourth point below 1 with $`q(x)=h`$ can be included whenever $`h\ne1`$. For $`\lambda=1`$ the general polynomial in the test, after subtracting 1, has degree at most four and a zero at zero, and equals $`-1`$ at 1. It cannot have four distinct nonzero roots. Thus as the spectrum varies the sets are $`(0,\infty)`$ and $`(0,\infty)\setminus\{1\}`$, respectively.
