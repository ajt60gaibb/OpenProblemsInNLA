# TR-39 — Which eigenpoint configurations come from a form?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor eigenproblems  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Linear constraints on the coefficients also admit forms with positive-dimensional eigenloci. Eliminating those degeneracies is essential for testing the consistency of prescribed tensor eigenvectors.

## Problem statement

For $`n\ge5`$ and $`d\ge3`$, give explicit equations in point coordinates for the Zariski closure of the unordered configurations of $`((d-1)^n-1)/(d-2)`$ distinct projective lines $`[x]`$ satisfying $`\nabla f(x)\parallel x`$ for complex degree-$`d`$ forms in $`n`$ variables.

## Relevance

The equations would detect hidden symmetry in inverse tensor eigenproblems without recovering all coefficients first.

## References and status check

Gesmundo (2023), Problem 9, higher dimensions. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

**Editorial formulation.** The survey describes low-dimensional characterizations. A general nonsymmetric contraction need not be the gradient of a form, so the compatibility problem has different input and equations.

The desired output is a family of equations in the given points alone, with the Zariski closure taken in the symmetric product of projective space.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A resultant test for eigenpoint configurations

For forms of degree $`d\ge3`$ in $`n\ge2`$ complex variables the note proposes finite equations for the Zariski closure of complete configurations with distinct eigenpoints. This follows the closed-condition interpretation of [Gesmundo, Problem 9](https://arxiv.org/abs/2304.10570). The requirement of a complete finite eigenscheme matters. For even $`d`$, every line is an eigenline of $`(\sum_i x_i^2)^{d/2}`$, so allowing arbitrary subsets would give all configurations. The rank test below is finite but can require extremely large matrices. Its sufficiency depends on the image-degree and separation arguments at the end.

Set $`a=d-1`$, $`k=d-2`$, $`D=(a^n-1)/k`$, $`M=\binom{n+d-1}{d}-1`$, $`L=na^{n-1}-D`$ and $`b=L^M`$. Write $`f_c`$ for the degree-$`d`$ form with coefficient vector $`c`$. Form the coefficient vectors in $`Z`$ of

```math
\begin{aligned}
 R(c)&=[u]\mathop{\mathrm{Res}}\nolimits_{x,s}
 \left((\partial_i f_c-s^k x_i)_{i=1}^n,\ Z^\top x+us\right),\\
 T(X)&=\prod_{i=1}^D(Z^\top p_i)^k,\qquad X=([p_1],\ldots,[p_D]).
\end{aligned}
```

Let $`v_b`$ list all degree-$`b`$ monomials. Form the constant matrix $`A`$ with columns $`v_b(R(c))`$ for $`c\in\{0,\ldots,bL\}^{M+1}`$. The test is that adjoining $`v_b(T(X))`$ leaves the rank of $`A`$ unchanged, expressed by minors.

For generic $`c`$ the first $`n`$ equations have $`a^n`$ simple projective solutions, as seen for $`\sum x_i^d/d`$. The point $`[0:1]`$ contributes the factor $`u`$ to the resultant. The others occur in groups of $`k`$ over each eigenpoint. The resultant as a polynomial in the last linear form is the product of the corresponding evaluations up to scale by its zero set and degree. Thus $`[R(c)]=[T(X)]`$. The resultant scaling rule under $`f\mapsto \tau^kf`$, $`s\mapsto\tau^{-1}s`$ gives degree $`L`$ in $`c`$, since the multiplier of the coefficient of $`u`$ is $`\tau^{kna^{n-1}-a^n+1}`$. For finite exceptional configurations, in the chart $`x_j=1`$ the extra equation $`s^k=\partial_j f`$ is monic, so total length over each eigenpoint is $`k`$ times its local length. Consequently $`D`$ distinct eigenpoints are all simple and deform to generic configurations.

The projective image closure $`W`$ of $`R`$ has degree at most $`L^{\dim W}\le b`$. Indeed intersect with a general complementary linear space, restrict the domain to a general $`\dim W`$-plane meeting those fibers away from the base locus, and apply Bézout to the isolated solutions. Every exterior point can be separated by an equation of degree at most $`\deg W`$, by finite linear projection of $`W`$ to a hypersurface in dimension $`\dim W+1`$ with the point projecting outside. Choose the center as a hyperplane of a general linear space through the point disjoint from $`W`$. Multiplying the equation by a power of a linear form nonzero at that point gives degree $`b`$. The degree-$`b`$ relations are exactly the left kernel of $`A`$ by grid interpolation. Finally, the product of linear forms determines the unordered configuration by unique factorization, and this projective map of the symmetric product is closed. The test therefore takes precisely the desired closure, without allowing arbitrary subsets of positive-dimensional eigenloci.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-39 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
