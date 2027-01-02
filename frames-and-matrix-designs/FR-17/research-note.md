# FR-17 — Finite support for irrational frame energies

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`d\ge2`$ and irrational $`p>2`$, must every probability measure $`\mu`$ minimizing $`\iint |x^Ty|^p\,d\mu(x)d\mu(y)`$ on the real unit sphere in dimension $`d`$ have finite support?

**Source.** Park (2026), §1.3, irrational remainder of the discreteness question. [*Finite-rank rigidity and Nash-curve discreteness for correlation potentials*](https://arxiv.org/abs/2610.40475).

## Proposed solution

Yes. In fact, for any positive irrational $`p`$, a set on the real unit sphere on which $`K(x,y)=|x^Ty|^p`$ is positive semidefinite must be finite. The proof enlarges a positive set locally to a complex analytic set, avoiding the finite-rank and Nash-arc hypotheses discussed by [Park, §1.3](https://arxiv.org/abs/2610.40475).

**Reduction to positivity.** For a minimizing measure $`\mu`$ of energy $`E`$, variation toward a point mass gives potential at least $`E`$ everywhere, hence equal to $`E`$ on the support by continuity. For any real linear combination $`\nu`$ of point masses on the support, approximate each mass by the normalized restriction of $`\mu`$ to a shrinking neighborhood. The resulting measure $`\nu_j`$ has bounded density with respect to $`\mu`$ and the same total mass $`b`$ as $`\nu`$. Varying $`\mu`$ by small multiples of $`\nu_j-b\mu`$ of either sign, the second variation gives $`I(\nu_j)\ge b^2 E`$, where $`I`$ is the quadratic energy. Passing to the limit proves positivity.

**A local construction.** Take the complex inner product linear in its first argument. In a ball $`B(a,r)\subset\mathbb C^s`$ with $`r<1/3`$ and $`2\|a\|r+r^2<1/2`$, use the branch of

```math
K_p(z,w)=(1+\langle z,w\rangle)^p
```

positive on the diagonal. It is a difference of Gram kernels with holomorphic Hilbert-space maps $`U,V`$. Indeed set $`e=(1,a)/\|(1,a)\|`$ and write $`(1,z)=\lambda(z)(e+\xi(z))`$ by orthogonal projection onto $`e`$. The scalar $`\lambda(z)`$ lies within $`r`$ of $`\|(1,a)\|`$ and $`\|\xi(z)\|\le r/(1-r)`$. Split the vectors

```math
\lambda(z)^p\sqrt{|\tbinom pj|}\,\xi(z)^{\otimes j},\qquad j\ge0,
```

into two Hilbert direct sums by the sign of the binomial coefficient. The series converge locally uniformly in norm. The powers agree with the chosen branch by continuity from the center.

If $`K_p`$ is positive semidefinite on $`D`$ in the ball, the assignment $`U(z)\mapsto V(z)`$ for $`z\in D`$ is contractive on linear combinations. Extend it by continuity and by zero on the orthogonal complement to a contraction $`T`$. The set

```math
Z=\{z\in B(a,r): V(z)=TU(z)\}
```

is closed and complex analytic in the ball, contains $`D`$ and has Gram map $`\Psi=(I-T^*T)^{1/2}U`$ for $`K_p`$. For analyticity, at each point finitely many scalar component equations generate the ideal of all their germs by Noetherianity. Take local irreducible representatives through the point for their common zero set. Each remaining equation vanishes near the point on each representative, hence throughout it by the identity theorem. This gives one neighborhood for all equations.

**A bounded family of germs.** If the original set is infinite, so is its projective image. Move an accumulation point to the origin of an affine chart. Near it the real kernel reduces to $`K_p`$ by positive diagonal scaling. The analytic set just constructed has positive dimension at the accumulation point. A smooth patch therefore gives a positive-dimensional complex submanifold germ with a holomorphic Gram map.

Choose a smooth germ with such a map of largest possible dimension $`k`$ in the ambient projective space. This property is independent of unitary projective coordinates, since changing local lifts multiplies the kernel by a nonvanishing holomorphic factor and its conjugate, using local branches. Restrict to the smallest projective linear space containing the germ and move its center to the affine origin. Choose a small connected representative $`D_0\subset\mathbb C^s`$. The vectors $`(1,y)`$ for $`y\in D_0`$ span $`\mathbb C^{s+1}`$.

Let $`A`$ consist of centers $`a`$ admitting a smooth $`k`$-dimensional patch $`D`$ through $`a`$ with a holomorphic Gram map $`\Phi`$ for $`K_p`$ and, for every $`y\in D_0`$, a bounded linear functional $`\ell_y`$ with

```math
|\ell_y\Phi(z)|=|1+\langle z,y\rangle|^p>0\qquad(z\in D).
```

The original map paired with its values at $`y`$ gives $`D_0\subset A`$. If $`A`$ were unbounded, normalized lifts of some $`a_j\in A`$ would converge to $`(0,b)`$ with $`\|b\|=1`$. Pairing $`(1,y)`$ with these lifts gives zero-free holomorphic functions on $`D_0`$ converging locally uniformly to a function vanishing at zero. Hurwitz's theorem forces the limit to vanish identically, contradicting the spanning property. Indeed, if the limit germ were nonzero, restriction to a suitable coordinate line through zero would give a one-variable contradiction.

**Continuation and escape.** Now fix a single $`r>0`$ satisfying the ball conditions for all $`a\in A`$. Shrink a witnessing $`D`$ into $`B(a,r)`$ and construct $`Z,\Psi`$ there. An irreducible component $`C`$ of $`Z`$ containing the germ of $`D`$ has dimension $`k`$ by maximality, since its regular part has a Gram map. Thus $`D`$ contains a nonempty relatively open piece of $`C_{\rm reg}`$, even if $`a`$ is singular. On that piece the two Gram maps yield an isometry between the closed spans of their values, sending $`\Psi(z)`$ to $`\Phi(z)`$. Composing with $`\ell_y`$ and extending by zero gives a bounded functional $`L_y`$ on the space of $`\Psi`$.

Fix $`y`$. Put $`g=L_y\Psi`$ and $`h=1+\langle z,y\rangle`$. The regular part of an irreducible complex analytic set is connected and remains so after deletion of the proper analytic subset $`h=0`$. The real analytic identity $`|g|^2=|h|^{2p}`$ therefore holds throughout that complement. At any zero of $`h`$ on the regular part, restrict to a local complex line on which the zero has finite positive order $`m`$. The order of $`g`$ would be $`mp`$, impossible. This argument holds for every $`y`$, so $`C_{\rm reg}\subset A`$ and $`C\subset\overline A`$.

Put $`\rho=r/2`$. An irreducible component of $`C\cap B(a,\rho)`$ through $`a`$ has closure meeting the boundary sphere, since a compact analytic subset of affine space has dimension zero. By the maximum modulus principle applied to $`\exp\langle z-a,a\rangle`$ on that component, some boundary point has $`\Re\langle z-a,a\rangle\ge0`$. This point lies in $`C`$ by relative closedness in the larger ball. Consequently

```math
\sup_{w\in A}\|w\|^2\ge\|z\|^2\ge\|a\|^2+\rho^2 .
```

Taking the supremum over $`a\in A`$ contradicts boundedness.
