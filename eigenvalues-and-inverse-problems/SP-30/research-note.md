# SP-30 — Tracing the monotone Markov boundary

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Describe the boundary of the set of individual eigenvalues of real $`n\times n`$ row-stochastic matrices whose row tail sums $`\sum_{j\ge t}a_{ij}`$ are nondecreasing in $`i`$ for every $`t`$, for arbitrary $`n\ge5`$. Give realizing matrices for the boundary.

**Source.** Vagenende, Verbeken & Guerry (2025), Theorem 5.2 and conclusion. [*Eigenvalue regions and realising monotone stochastic matrices*](https://arxiv.org/abs/2502.01314).

## Proposed solution

The following is a finite algebraic construction for each $`n`$. Its cost can be large. It returns arcs by ordered real roots of polynomials on intervals, together with realizing matrices. One additional interval on the negative real axis may degenerate to a point.

**Generating matrices.** Put $`m=n-1`$. For each nondecreasing map $`f`$ of $`\{1,\ldots,n\}`$ into itself, form

```math
(A_f)_{ij}=\mathbf1_{\{j=f(i)\}},\qquad
(B_f)_{ij}=\mathbf1_{\{ f(i)\le j< f(i+1)\}},
```

with respective orders $`n,m`$. The admissible matrices are precisely the convex combinations of the $`A_f`$. Indeed, take the quantiles of all row distributions at the same uniform random number. They are nondecreasing in the row index, and their joint law gives the coefficients of the combination. First differences intertwine $`A_f`$ with $`B_f`$ by telescoping. Their kernel is the constants, so each combination has eigenvalue $`1`$ together with the spectrum of the corresponding combination of the $`B_f`$.

The $`B_f`$ include zero, the identity and every matrix unit $`E_{ij}`$ (take values $`j,j+1`$ with a jump after $`i`$). Thus the spectral region is compact and radial, since mixing with zero scales the spectrum and the identity supplies $`1`$. It contains a disk of radius $`1/6`$. Indeed the circulant of order three with first row

```math
\left(\frac{1+\cos(\theta-2\pi j/3)}{9}\right)_{j=0}^2
```

has eigenvalues $`1/3,e^{\pm i\theta}/6`$ by the discrete Fourier formula. Pad it with zeros. Its entries sum to one, so it is a convex combination of matrix units.

**Arc construction.** For $`t>0`$ set $`h=1-t^2+2it`$ and $`w=h/(1+t^2)`$. Use $`m`$ charts for $`z\in\mathbb C^m`$, setting one coordinate equal to $`1`$ in each. Require $`\Re z,\Im z`$ to be linearly independent, as they must be for a nonreal eigenvalue of a real matrix. Let $`V`$ stack real and imaginary parts, and form columns

```math
b_f=(V(B_fz),1)^T,\qquad c=(-V(hz),0)^T,\qquad b=(0,\ldots,0,1)^T,
```

where the notation denotes concatenation into columns. For every choice of $`2m`$ columns $`b_f`$ followed by $`c`$, form their determinant $`\Delta`$ and the determinants $`\Delta_j`$ replacing column $`j`$ by $`b`$. Use the disjunction over choices and charts of the tests

```math
\Delta\ne0,\qquad \Delta_j\Delta\ge0\ \text{for all }j,\qquad
y\Delta=(1+t^2)\Delta_{2m+1}.
```

Apply cylindrical algebraic decomposition in the order $`t,y`$, then the free real coordinates of $`z`$, keeping the independence test and $`t>0`$. Mark the cells over $`(t,y)`$ admitting a passing lift. Over each base cell in $`t`$, take the highest marked section $`y=R(t)`$. At that section choose a passing lift by taking the indicated ordered roots, or interior points of sectors (midpoints for bounded sectors and a unit past a finite endpoint for rays, zero for a whole line). Output

```math
R(t)w(t),\qquad A(t)=\sum_{j=1}^{2m}(\Delta_j/\Delta)A_{f_j}.
```

Also output the conjugate arc with the same matrix.

To see why a highest section exists and gives the outer radius, fix an eigenvector at the maximum on that ray, which exists by compactness and the disk inclusion. For this $`z`$ maximize $`s`$ subject to

```math
\sum_f a_fb_f+sc=b,\qquad a_f,s\ge0.
```

The columns have full row rank by zero, the matrix units and independence. The feasible polytope is bounded since the $`a_f`$ sum to one and $`c\ne0`$. An optimal basic solution has $`s>0`$ and hence uses $`c`$ in its basis. Cramer's rule gives exactly the displayed tests with $`y=(1+t^2)s`$. Conversely each passing basis realizes that radius. Hence the maximum belongs to the marked set and must be a section.

**Real axis and completeness.** Output $`1`$ with the identity. Compute $`R_-`$ on the negative ray by the same construction with real $`z`$, $`V`$ the identity, no independence test, $`h=-1`$, $`m`$ columns $`b_f`$ followed by $`c`$, and $`y=s`$. Full row rank follows from $`z\ne0`$ and the matrix units. Denote the realizing matrix by $`A_-`$. Put $`L=\lim_{t\to\infty}R(t)`$. This limit exists by bounded semialgebraic monotonicity and can be computed as the unique ordinate in the closure of the graph at $`1/t=0`$. Output all $`-u`$ with $`L\le u\le R_-`$, using the mixture of $`A_-`$ and a constant-map matrix with weight $`u/R_-`$ on $`A_-`$.

Indeed compactness gives upper semicontinuity of the radius, in particular $`L\le R_-`$. At a nonreal outer point $`\lambda`$, mixtures of its matrix $`A`$ with $`I`$ and with $`A^2`$ give the segments to $`1`$ and to $`\lambda^2`$. Composition preserves admissibility since these matrices preserve nondecreasing vectors. The two angular derivatives at $`\lambda`$ are $`-\Im\lambda/|\lambda|^2`$ and $`\Im\lambda`$. They have opposite signs, proving lower semicontinuity there. A segment to $`1`$ also shows the limiting radius at the positive ray is one. Radial filling therefore makes every smaller radius interior away from the negative ray. On that ray radii below $`L`$ are interior and those from $`L`$ through $`R_-`$ are approached by exterior points. This exhausts the boundary.
