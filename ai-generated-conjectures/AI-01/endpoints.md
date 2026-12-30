# Two endpoint calculations for GMRES

[Back to AI-01](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

Let $`U`$ be a unitary matrix of order $`n\ge 2`$. Apply unrestarted GMRES from zero to $`Ux=b`$ with $`b`$ uniform on the complex unit sphere and residual $`r_k(U,b)`$ after $`k`$ steps.

Write $`\rho_k=\lVert r_k(U,b)\rVert_2`$. In an eigenbasis of $`U`$ with eigenvalues $`z_i`$, the squared coordinates of $`b`$ have the law $`w_i=X_i/\sum_j X_j`$ for independent mean-one exponential variables $`X_i`$. Thus

```math
\rho_k^2=\min_{\deg p\le k,\ p(0)=1}\sum_i w_i |p(z_i)|^2.
```

The polynomial can have complex coefficients. The shift $`C_n e_j=e_{j+1}`$, with $`e_{n+1}=e_1`$, has the vertices of a regular $`n`$-gon as its eigenvalues. Can any other configuration on the unit circle make the average minimum larger?

For $`k=1`$, the spherical fourth moment gives

```math
\mathbb E\rho_1^2=1-\frac{n+|\mathop{\mathrm{tr}}\nolimits U|^2}{n(n+1)}.
```

The shift has trace zero, as do other maximizers. For $`k=n-1`$, repeated eigenvalues give zero residual. For distinct eigenvalues, put $`c_i=\prod_{j\ne i}|z_i-z_j|^{-1}`$. Lagrange interpolation at zero and weighted least squares give $`\rho_{n-1}^2=(\sum_i c_i^2/w_i)^{-1}`$. Independence of the sum and the proportions of the exponentials gives

```math
n\,\mathbb E\rho_{n-1}^2=\int_0^\infty\prod_i\phi(tc_i^2)\,dt,
\qquad \phi(u)=\int_0^\infty e^{-x-u/x}\,dx.
```

The function $`s\mapsto\log\phi(e^s)`$ is decreasing and concave. Under the density proportional to $`e^{-x-u/x}`$, integration by parts gives its derivative at $`s=\log u`$ as $`1-\mathbb E_u X`$, and $`d\mathbb E_u X/du=\mathbb E_u X\,\mathbb E_u(1/X)-1\ge0`$. Hadamard's determinant inequality for the Vandermonde matrix gives $`(\prod_i c_i)^{1/n}\ge1/n`$. Jensen's inequality now bounds the integrand by $`\phi(t/n^2)^n`$, attained by the regular polygon.
