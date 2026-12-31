# AI-02. Why the cyclic assignment is hard to beat

[Back to AI-02](README.md)

> **AI-generated supporting arguments.** These calculations are provisional and need independent verification. The global conjecture remains unresolved.

Fix $`0< a_1<\cdots< a_n`$ and $`1\le r\le n`$. After normalizing the rows in the Lyapunov problem, write

```math
H_{ij}=\frac{2\sqrt{a_i a_j}}{a_i+a_j},\qquad
X_{ij}=H_{ij}\langle u_i,u_j\rangle,
```

where each $`u_i`$ is a unit vector in $`\mathbb R^r`$. Consider $`\det X`$ as a function on a product of spheres. The cyclic choice is $`u_i=e_{1+((i-1)\bmod r)}`$.

## Two inputs, arbitrary directions

Let $`u_i=(\cos\theta_i,\sin\theta_i)^T`$, $`D=\mathop{\mathrm{diag}}\nolimits(e^{\mathrm i\theta_i})`$ and $`W=D^2`$. The identity $`2DXD^*=H+WHW^*`$ gives the complementary minor expansion

```math
2^n\det X=
\sum_{|S|=|T|}(-1)^{\Sigma S+\Sigma T}
\det H[S,T]\,\det H[S^c,T^c]\,w_S\overline{w_T},
```

where $`S,T`$ range over subsets of $`\{1,\ldots,n\}`$, $`\Sigma S=\sum_{i\in S}i`$ and $`w_S=\prod_{i\in S}e^{2\mathrm i\theta_i}`$. All minors with increasing indices are strictly positive by the Cauchy determinant formula. The triangle inequality is sharp simultaneously in every term when $`e^{2\mathrm i\theta_i}=(-1)^i`$. These are alternating orthogonal axes, up to signs. This argument also works for any strictly totally positive kernel in place of $`H`$.

The singleton terms $`S=\{i\}`$, $`T=\{j\}`$ show more. Near the maximizer the real part of each summand loses a nonnegative quadratic amount, and the singleton pairs lose positive multiples of $`(\delta\theta_i-\delta\theta_j)^2`$. The Hessian is negative definite apart from a common rotation.

## Any number of inputs, coordinate directions

Suppose each $`u_i`$ is chosen from a common orthonormal basis and call its index its color. Put $`t_i=\log a_i`$. Grouping the colors into separate blocks and applying the Cauchy determinant formula shows that the negative log determinant equals the sum over same-color pairs $`i< j`$ of $`f(t_j-t_i)`$, where for $`x>0`$,

```math
f(x)=-2\log\tanh(x/2)=\int_x^\infty (v-x)f''(v)\,dv,
\qquad f''(x)=\frac{2\cosh(x)}{\sinh^2(x)}>0.
```

For a fixed $`v`$, $`(v-|t_j-t_i|)_+`$ is the measure of left endpoints of length-$`v`$ windows containing both points. A window with $`m_c`$ points of color $`c`$ contributes $`\sum_c\binom{m_c}{2}`$. This is minimized when the counts differ by at most one. Cycling achieves the minimum in every window because its indices are consecutive. Integration proves optimality in this restricted class.

## Local optimality for all input directions

At the cyclic point a tangent variable moves a vector from color $`a`$ toward axis $`b`$. Flip each coordinate by a sign $`\epsilon_c`$ and multiply each row of color $`c`$ by $`\epsilon_c`$ to keep the base point fixed. This preserves the determinant and acts on that tangent variable by $`\epsilon_a\epsilon_b`$. Invariance forces the Hessian to split into blocks indexed by unordered color pairs.

Within one block, move only those two colors inside their plane. The determinant factors into the unchanged blocks and the two-color problem on the alternating subsequence of those colors. The previous Hessian argument applies. The only zero directions are common rotations in these planes, which span the tangent space to the orthogonal group orbit. Thus the cyclic point is a strict local maximum modulo that orbit.

## Remaining gap

For $`3\le r< n`$ these arguments do not exclude a better configuration far from the cyclic orbit.
