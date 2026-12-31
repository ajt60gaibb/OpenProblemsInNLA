# A sharp locality bound on the homogeneous square

[Back to AI-17](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

This preliminary argument addresses the unit-weight case of the two-level preconditioning problem. The independent random weights require a separate argument.

## Statement

Put $`N=m^2`$ and use the grid $`\{1,\ldots,N\}^2`$ with graph distance equal to the sum of the coordinate distances. Write $`A`$ for the Dirichlet five-point Laplacian with diagonal four, including at the boundary, and off-diagonal entries $`-1`$ on grid edges. Allow

```math
 M=B+UU^T\succ0,\qquad B\succeq0,\qquad
 B_{xy}=0\ \text{if }\mathop{\mathrm{dist}}\nolimits(x,y)>m,\qquad
 \mathop{\mathrm{rank}}\nolimits U\le m.
```

All operators in this definition are real. Then the proposed limit for this model is

```math
 \lim_{m\to\infty}\frac1m\inf_{M}
 \kappa_2(A^{1/2} M A^{1/2})=\frac{2}{\pi}.
```

The upper bound uses a polynomial. The lower bound permits arbitrary spatial variation in the entries of $`B`$.

## 1. Polynomial construction

Order the eigenvalues of $`A`$ increasingly and set $`\alpha=\lambda_{m+1}(A)`$. They are

```math
 4\sin^2\!\left(\frac{\pi j}{2(N+1)}\right)
 +4\sin^2\!\left(\frac{\pi k}{2(N+1)}\right),
 \qquad 1\le j,k\le N.
```

For fixed $`h>0`$ the number below $`h/m^3`$ is asymptotic to $`hm/(4\pi)`$. Indeed, the relevant $`j,k`$ are $`O(\sqrt m)`$ by the linear lower bound for sine on $`[0,\pi/2]`$. The small-angle approximation is then uniform. Counting lattice points in a quarter disk of squared radius $`(1+o(1))hm/\pi^2`$ gives the claim. Hence $`\alpha\sim4\pi/m^3`$.

With $`d=m+1`$ and $`T_d`$ the Chebyshev polynomial of the first kind, put

```math
 r_d(t)=
 \frac{T_d((8+\alpha-2t)/(8-\alpha))}
      {T_d((8+\alpha)/(8-\alpha))},\qquad
 p_m(t)=\frac{1-r_d(t)}{t}.
```

The removable value at zero makes $`p_m`$ a polynomial of degree at most $`m`$. On $`[\alpha,8]`$, the absolute residual is bounded by
$`\rho=\mathop{\mathrm{sech}}\nolimits(d\,\mathop{\mathrm{arcosh}}\nolimits((8+\alpha)/(8-\alpha)))<1`$.
On $`(0,\alpha)`$ the residual lies between zero and one, by monotonicity of $`T_d`$ above one. Thus $`B=p_m(A)`$ is positive definite and has the prescribed locality by finite propagation. On each eigenvector of eigenvalue $`\lambda<\alpha`$, add the positive correction $`r_d(\lambda)/\lambda`$ to the eigenvalue of $`B`$. This uses rank at most $`m`$, including when $`\alpha`$ is multiple, and makes the preconditioned eigenvalue exactly one on those modes.

Consequently

```math
 \kappa_2(A^{1/2}MA^{1/2})
 \le \frac{1+\rho}{1-\rho}
 =\coth^2\!\left(\frac{d}{2}
  \mathop{\mathrm{arcosh}}\nolimits\frac{8+\alpha}{8-\alpha}\right)
 \sim\frac{8}{d^2\alpha}\sim\frac{2m}{\pi}.
```

## 2. More smooth test vectors than coarse directions

Fix $`0<\varepsilon<1/8`$. We construct a real subspace $`W`$ of dimension greater than $`m`$ consisting of vectors supported away from the boundary. Every unit vector $`u\in W`$ will satisfy

```math
 u^TAu\le\left(\frac{1+\varepsilon}{1-\varepsilon}+o(1)\right)
                  \frac{4\pi}{m^3},\qquad
 \|\Delta_{j_1}\cdots\Delta_{j_\ell}u\|_2
       \le C_{\varepsilon,\ell}m^{-3\ell/2}\quad(1\le\ell\le16).
 \tag{1}
```

Here $`\Delta_j`$ can be any forward or backward nearest-neighbor difference and we use the zero extension outside the square. All asymptotics in this construction hold for fixed $`\varepsilon`$.

Temporarily identify opposite sides to form a discrete torus of period $`N`$. Put $`h_m^2=4\pi(1+\varepsilon)/m^3`$. Let $`V`$ be the real space of torus functions whose Fourier support is contained in $`|\omega|\le h_m`$, where $`\omega=2\pi k/N`$ for centered integer frequencies $`k\in\mathbb Z^2`$. Its dimension $`D`$ equals the number of frequencies because the disk is symmetric under negation. Counting lattice points gives
$`D=(1+\varepsilon)m+O(\sqrt m)`$. On $`V`$ the joint norm of the two forward differences is at most $`h_m`$ times the vector norm by Parseval. Any product of $`\ell`$ elementary differences has norm at most $`h_m^\ell`$ on $`V`$.

Choose a small fixed $`\delta>0`$ depending on $`\varepsilon`$. Let $`S`$ be the boundary strip of width $`2\delta N`$ and denote its coordinate projector by $`P_S`$. Let $`P_V`$ be the orthogonal projector onto $`V`$. Its diagonal is constant by translation invariance, so

```math
 \mathop{\mathrm{tr}}\nolimits(P_V P_S P_V)=D|S|/N^2\le C\delta D
```

for all large $`m`$, with an absolute $`C`$. Discard from $`V`$ the eigenspaces of this compression with eigenvalues greater than $`\varepsilon`$. This costs at most $`C\delta D/\varepsilon`$ dimensions. Taking $`\delta`$ sufficiently small leaves a subspace $`V_0`$ of dimension greater than $`m`$, with $`\|P_S v\|_2^2\le\varepsilon\|v\|_2^2`$ for every $`v\in V_0`$.

Take a smooth cutoff $`\chi`$ in $`[0,1]`$, sampled at grid spacing $`1/N`$ on the unit square, equal to one off $`S`$ and zero within $`\delta N`$ of the boundary. Choose the continuous function periodic, vanishing near the seams. Its differences of order $`\ell`$ are $`O_{\delta,\ell}(N^{-\ell})`$ in supremum norm. Multiplication by $`\chi`$ satisfies
$`\|\chi v\|_2\ge\sqrt{1-\varepsilon}\|v\|_2`$ on $`V_0`$, hence $`W=\chi V_0`$ keeps the dimension.

The discrete product rule bounds the joint norm of the first differences of $`\chi v`$ by $`(h_m+O_\delta(N^{-1}))\|v\|_2`$. For order $`\ell`$, the terms contain $`j`$ differences of $`\chi`$ and $`\ell-j`$ of $`v`$, possibly translated. Each such term has norm bounded by $`C_{\delta,\ell}N^{-j}h_m^{\ell-j}\|v\|_2`$. Since $`N^{-1}=m^{-2}`$, normalization gives (1). The cutoff ensures that the zero-extension and torus calculations agree for these fixed orders when $`m`$ is large.

## 3. What a modulation does to an inverse quadratic form

For grid coordinates $`x=(x_1,x_2)`$ define $`(D_\theta u)(x)=e^{i\theta(x_1+x_2)}u(x)`$ and put $`\lambda(\theta)=4-4\cos\theta`$. Uniformly for unit $`u\in W`$ and $`\pi/(m+1)\le\theta\le\pi`$, we claim

```math
 \lambda(\theta)\langle D_\theta u,A^{-1}D_\theta u\rangle
 \le 1+o(1).
 \tag{2}
```

To see this, write $`S_j^\pm`$ for the shifts $`v(x)\mapsto v(x\pm e_j)`$. On vectors supported away from the boundary, with $`\lambda=\lambda(\theta)`$,

```math
 D_\theta^*(A-\lambda I)D_\theta
 =(\cos\theta)A-i(\sin\theta)\sum_{j=1}^2(S_j^+-S_j^-).
```

Here $`A`$ is a sum of second differences and each centered difference is a sum of two first differences. In any product of at most eight factors applied to $`u`$ all shifts act in the interior, so the ordinary difference identities remain valid. By (1),

```math
 \frac{\|(A-\lambda I)^8D_\theta u\|_2}{\lambda^8}
 \le C_\varepsilon
 \left(\frac{m^{-3}+|\sin\theta|m^{-3/2}}{\lambda}\right)^8
 =O_\varepsilon(m^{-4}).
```

The last step uses $`\lambda\ge c\theta^2`$ on $`[0,\pi]`$ and $`\theta\gtrsim 1/m`$. Put $`\tau=m^{-1/8}`$. By the spectral theorem the squared mass of $`D_\theta u`$ on eigenvalues outside $`[(1-\tau)\lambda,(1+\tau)\lambda]`$ is $`O_\varepsilon(m^{-8}\tau^{-16})=O_\varepsilon(m^{-6})`$. On that exceptional part the cost of $`\lambda A^{-1}`$ is at most $`8\|A^{-1}\|_2=O(m^4)`$ by the explicit Dirichlet eigenvalues. The remaining part costs at most $`1/(1-\tau)`$. This proves (2).

## 4. The endpoint derivative forces the lower bound

For any admissible $`M`$, rescale $`M`$ and its two summands together so that $`\lambda_{\max}(A^{1/2}MA^{1/2})=1`$. If $`\kappa`$ is its condition number, then

```math
 \kappa^{-1}A^{-1}\preceq M\preceq A^{-1},\qquad 0\preceq B\preceq A^{-1}.
```

Since $`\dim W>m`$, there is a real unit $`u\in W`$ with $`U^Tu=0`$. Define

```math
 b(\theta)=\langle D_\theta u,B D_\theta u\rangle,\qquad
 f(\theta)=(4-4\cos\theta)b(\theta).
```

For every nonzero $`B_{xy}`$, the phase exponent satisfies
$`|(x_1+x_2)-(y_1+y_2)|\le\mathop{\mathrm{dist}}\nolimits(x,y)\le m`$. Real symmetry makes $`b`$ even. Hence $`f(\theta)=F(\cos\theta)`$ for a real polynomial $`F`$ of degree at most $`d=m+1`$. We have $`F(1)=0`$. At the remaining Chebyshev extrema $`t_j=\cos(j\pi/d)`$, $`1\le j\le d`$, positivity and (2) give

```math
 0\le F(t_j)\le 1+o(1).
```

These discrete inequalities suffice. For the Lagrange cardinal polynomials $`\ell_j`$ on $`t_0,\ldots,t_d`$, the sign of $`\ell_j'(1)`$ is $`(-1)^j`$ for $`j\ge1`$, by differentiating the factor $`t-1`$ and counting negative denominator factors. Thus the largest possible value of $`-F'(1)`$ occurs by assigning the upper bound at odd indices and zero at even indices. These are the values of $`(1+o(1))(1-T_d)/2`$. Consequently

```math
 4u^TBu=f''(0)=-F'(1)\le(1+o(1))d^2/2.
```

Finally $`u^TMu=u^TBu`$ and $`u^TA^{-1}u\ge1/(u^TAu)`$ by Cauchy–Schwarz. Using (1) gives

```math
 \kappa\ge\frac{u^TA^{-1}u}{u^TBu}
 \ge \left(\frac{1-\varepsilon}{1+\varepsilon}-o(1)\right)
        \frac{2m}{\pi}.
```

Every error term is uniform over admissible $`M`$. First let $`m`$ grow and then send $`\varepsilon`$ to zero. Combined with the polynomial upper bound, this gives the claimed homogeneous limit.

For varying weights, the trigonometric polynomial in the last step still exists. The estimate (2) used the constant-coefficient stencil and its high powers. A sharp replacement, together with a matching construction of an admissible local inverse, is a separate issue.
