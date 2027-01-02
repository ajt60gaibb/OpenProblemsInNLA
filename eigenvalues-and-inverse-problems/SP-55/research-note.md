# SP-55 — Removing boundary knots to control spline outliers

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** On the unit square with homogeneous Dirichlet data, take a smooth symmetric uniformly elliptic diffusion tensor $`A(x)`$ and tensor-product uniform maximum-continuity splines of fixed degree $`p\ge3`$ and mesh width $`h`$. Can one modify only a fixed number of boundary layers of basis functions, independently of $`h`$, so that every eigenvalue of $`h^2K_hv=\lambda M_hv`$ lies within $`o(1)`$ of the essential range of the interior stiffness-to-mass symbol, retaining order $`p`$ energy-norm accuracy for smooth solutions? Here $`K_h,M_h`$ are the Galerkin stiffness and mass matrices in a basis of the modified space. Merely changing basis within the same space leaves the pencil spectrum invariant.

**Source.** Serra-Capizzano (2025), RP 6, and Lamsahel et al. (2025), §5, tensor-coefficient formulation. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

## Proposed solution

Yes. In each direction merge the first $`M`$ cells into one polynomial interval and likewise the last $`M`$ cells, where $`M`$ is a sufficiently large fixed integer. Use the tensor product of the resulting maximum-continuity degree-$`p`$ splines with only the usual homogeneous Dirichlet constraints. Knot deletion gives a subspace of the original space, leaving the B-splines beyond $`M+p+1`$ boundary layers unchanged.

Write $`\nu I\preceq A\preceq BI`$. For the cardinal spline of degree $`p`$ at unit scale let $`m_p,k_p`$ be the mass and derivative-energy symbols and $`\kappa=\max k_p/m_p>0`$. The $`p+1`$ active splines on a cell restrict to a polynomial basis since they reproduce all polynomials through degree $`p`$. Their positive definite local Gram matrix, summed over cells, gives $`m_p`$ bounded below (test long phase sequences), and for finite bivariate cardinal expansions at spacing $`h`$ gives

```math
\|v\|_2^2\asymp_p h^2\sum_i|c_i|^2
```

in terms of their coefficients.

**Interior estimates.** Denote the maximum of the frozen stiffness symbol divided by $`m_p(\theta_1)m_p(\theta_2)`$ by $`\Lambda`$. The ratio is continuous on a connected domain, nonnegative and zero at zero frequency by partition of unity. Its essential range is $`[0,\Lambda]`$. Evaluating at maximizing univariate frequencies in both coordinates, choose the sign of one frequency so the mixed term is nonnegative. This works since the derivative against the undifferentiated translate has odd correlation. Thus

```math
\Lambda\ge\kappa(A_{11}(x)+A_{22}(x)),\qquad
\kappa\max_x A_{ii}(x)\le\Lambda-\kappa\nu.
```

Fourier transformation of finite expansions gives the full-line estimate $`h^2\|w'\|_2^2\le\kappa\|w\|_2^2`$ and the full-plane frozen estimate $`h^2\int(\nabla v)^* A(x_0)\nabla v\le\Lambda\|v\|_2^2`$.

Extend $`A`$ to the plane by nearest-point projection onto the square. The full-plane variable-coefficient estimate is

```math
h^2\int(\nabla v)^*A(x)\nabla v\le(\Lambda+C\sqrt h)\|v\|_2^2.
```

Indeed retain coefficients in each translate of a square of $`q=\lceil h^{-1/2}\rceil`$ indices per side. On its support of diameter $`O_p(qh)`$, freezing costs $`O(qh)`$ times its mass by Lipschitz continuity and the derivative estimates. Sum the inequalities over translates and divide by $`q^2`$. Every matrix entry for either form is weighted by $`\prod_{a=1}^2(1-|i_a-j_a|/q)_+`$. Nonzero entries have coordinate offsets at most $`p`$ and size $`O(h^2)`$ for both mass and scaled stiffness. The discrepancy is therefore $`O(h^2/q)\sum_i|c_i|^2=O(1/q)\|v\|_2^2`$ in each form, proving the estimate.

**Extension at the two junctions.** Put $`I=[Mh,1-Mh]`$ and let $`J`$ be the two outer intervals. For each univariate modified spline $`w`$ there is a compactly supported full-line uniform spline $`Ew`$ agreeing on $`I`$ such that

```math
h^2\|w'\|_J^2\le C_p M^{-2}\|w\|_J^2,\qquad
\|Ew\|_{\mathbb R\setminus I}^2\le C_p M^{-1}\|w\|_J^2.
```

The first follows by polynomial scaling. For the second, at an endpoint $`x_0`$ of $`I`$ with outward sign $`\eta`$, take

```math
(Ew)(x_0+\eta ht)=\sum_{a=0}^{p-1}(\eta h)^a w^{(a)}(x_0)\psi_a(t),\quad t\ge0.
```

Choose $`\psi_a`$ in the span of $`(j-t)_+^p`$ for $`1\le j\le p`$ with derivatives $`\psi_a^{(b)}(0)=\delta_{ab}`$ for $`0\le b< p`$. The interpolation matrix is a Vandermonde matrix up to row and column scalings and reversal. This matches the jets and vanishes past $`ph`$. On the adjacent outer interval $`J_0`$, polynomial scaling gives $`|w^{(a)}(x_0)|^2\le C_p(Mh)^{-2a-1}\|w\|_{J_0}^2`$, proving the norm bound. Such a compact uniform spline has a finite cardinal expansion by local linear independence on a larger interval with zero end cells.

**Combining the regions.** Denote the squared norms of a modified spline $`u`$ on $`I^2,J\times I,I\times J,J^2`$ by $`m_0,m_1,m_2,m_3`$. Applying the two commuting extensions in succession gives

```math
\|E_1E_2u\|_2^2\le m_0+C_p(m_1+m_2)/M+C_p^2m_3/M^2.
```

This follows by integration along each coordinate, since extending one preserves the polynomial dependence on the other outer intervals. Positivity bounds the interior scaled energy by that of this extension, controlled by the full-plane estimate.

On $`J\times I`$ put $`d_j=h\|\partial_j u\|_{J\times I}`$. The normal inverse estimate and tangential extension give

```math
d_1^2\le C_p m_1/M^2,\qquad d_2^2\le\kappa(m_1+C_p m_3/M).
```

The scaled energy here is at most $`Bd_1^2+(\max A_{22})d_2^2+2Bd_1d_2`$. Using $`2d_1d_2\le M d_1^2+d_2^2/M`$ bounds it by $`(\Lambda-\kappa\nu)m_1+C(m_1+m_3)/M`$. The other strip has the same bound with $`m_2`$, and the corners cost $`Cm_3/M^2`$. Summing yields

```math
h^2\int(\nabla u)^* A\nabla u\le
(\Lambda+C\sqrt h)m_0+
(\Lambda-\kappa\nu+C_1/M)(m_1+m_2)+(C_2/M)m_3
```

for small $`h`$, with constants independent of $`M`$. Fix $`M\ge p`$ large enough to absorb the strip and corner errors. All scaled eigenvalues then lie in $`(0,\Lambda+C\sqrt h]`$ by the Rayleigh principle.

**Accuracy.** On the open knot vector use endpoint evaluations for the two end coefficients. For any other B-spline choose one cell in its support and extract its coefficient by expanding the cellwise $`L^2`$ polynomial projection in the active local basis. This reproduces every spline. After scaling by $`h`$, finitely many local knot patterns occur for fixed $`p,M`$, giving uniformly bounded coefficient functionals in supremum norm and basis derivatives $`O(h^{-1})`$. The tensor product preserves the homogeneous traces and reproduces polynomials through degree $`p`$. On each cell subtract a degree-$`p`$ Taylor polynomial on the patch needed for evaluation, of diameter $`O_{p,M}(h)`$. The smooth remainder is $`O(h^{p+1})`$ and its derivative and the derivative of its quasi-interpolant are $`O(h^p)`$. Thus best energy approximation and the conforming Galerkin error are $`O(h^p)`$.
