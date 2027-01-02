# MF-28 — Computable enclosures for the normal Sylvester constant

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Determine the least dimension-independent $`C`$ with $`d\|X\|_2\le C\|AX-XB\|_2`$ for every rectangular complex $`X`$ and normal complex matrices $`A,B`$ of compatible orders, where $`d=\mathrm{dist}(\sigma(A),\sigma(B))>0`$ and the norm is spectral.

**Source.** Seelmann (2013), Theorem 3.1 and Remark 3.2, finite-dimensional form. [*Notes on the sin2Θ theorem*](https://arxiv.org/abs/1310.2036).

## Proposed solution

**An effective value.** For an integer $`N\ge4`$, form the grid

```math
\mathcal G_N=\{s+it:s,t\in\mathbb Z,\ |s|,|t|\le N^2\}.
```

Take all disjoint nonempty $`U,V\subseteq\mathcal G_N`$ and all probability vectors $`p,q`$ on $`U,V`$ with coordinates in $`N^{-6}\mathbb Z`$. With $`\|\cdot\|_*`$ denoting the nuclear norm, set

```math
A_N=\max_{U,V,p,q}\mathop{\mathrm{dist}}\nolimits(U,V)
\left\|\left[\frac{\sqrt{p_a q_b}}{a-b}\right]_{a\in U,b\in V}\right\|_* .
```

The least constant is $`C=\lim_{N\to\infty} A_N`$, with

```math
A_N\le C\le A_N+48/N .
```

This determines the constant to arbitrary prescribed accuracy by finite algebraic operations and real root isolation. The enumeration is large. Whether a fixed lattice is extremal remains open in this argument.

**Reduction.** Diagonalize the two matrices unitarily. The inverse of $`X\mapsto AX-XB`$ acts by entrywise multiplication with $`K_{ij}=1/(a_i-b_j)`$. Write $`M(K)`$ for its norm on matrices equipped with the spectral norm. Duality gives

```math
M(K)=\max_{p,q}\|\mathop{\mathrm{diag}}\nolimits(\sqrt p)K\mathop{\mathrm{diag}}\nolimits(\sqrt q)\|_* ,
```

where the probabilities are unrestricted. Indeed, in $`|v^*(K\circ Y)w|`$ take the supremum first over $`\|Y\|_2\le1`$. The phases of the unit vectors disappear from the nuclear norm, leaving their squared moduli as weights. Repeated points can be merged by adding their weights, since splitting a weighted row into proportional rows with the same total squared weight preserves all nonzero singular values. The column argument is identical. Thus $`A_N\le C`$. We use the known bound $`C<3`$ from Seelmann, Remark 3.2.

**Localization.** Scale the original spectra to distance one. Identify the plane with $`\mathbb C`$. Let $`g(x)=\sqrt{3/\pi}(1-|x|^2)_+`$ and $`g_R(x)=R^{-1}g(x/R)`$. Direct integration gives $`\|g_R\|_{L^2}=1`$ and $`\|\nabla g_R\|_{L^2}^2=6/R^2`$. By Plancherel and radial symmetry the autocorrelation satisfies

```math
\phi_R(a-b)=\int g_R(a-x)g_R(b-x)\,dx
=\int J_0(s|a-b|)\,d\nu_R(s),
```

where $`\nu_R`$ is the distribution of the radius under the squared modulus of the unitary Fourier transform, in angular frequencies. It has second moment $`6/R^2`$. Here $`J_0(t)`$ is the circular average of $`e^{it\cos\theta}`$. For $`z\ne0`$ differentiating this average gives

```math
\frac{1-J_0(s|z|)}{z}=
-i\int_0^s\int_0^{2\pi} e^{-i\theta}
 e^{it\mathop{\mathrm{Re}}\nolimits(e^{-i\theta}z)}
 \,\frac{d\theta}{2\pi}\,dt .
```

At $`z=a-b`$ the exponential splits into unimodular row and column factors. Its multiplier norm is one. Integrating the bound $`s`$ against $`\nu_R`$ gives a multiplier norm at most $`\sqrt6/R`$ for $`[(1-\phi_R(z))/z]`$.

The norm of $`[\phi_R(z)/z]`$ is at most the supremum of $`M(K)`$ restricted to points in one common disk of radius $`R`$. In the bilinear test above, multiply the entries of $`v,w`$ by $`g_R(a_i-x),g_R(b_j-x)`$ respectively and integrate over $`x`$. At each center the restricted norm applies, since the compression of $`Y`$ has norm at most one. Cauchy–Schwarz in $`x`$ bounds the integral of the product of the two vector norms by one. This proves the disk reduction.

**Rounding.** Take $`R=N`$ and translate each disk to the origin. Let $`B_N`$ be the grid maximum with unrestricted probabilities. Round both coordinates to the nearest multiple of $`1/N`$. The sum of the two diagonal perturbation norms is at most $`r=\sqrt2/N`$ and the new separation is at least $`1-r`$. With $`Y=AX-XB`$ the perturbed right side satisfies

```math
\|Y'\|_2\le\|Y\|_2+r\|X\|_2\le(1+3r)\|Y\|_2.
```

After merging repeated points and scaling by $`N`$ the rounded spectra lie in the grid. Thus the restricted norm is at most $`B_N(1+3r)/(1-r)\le B_N+12r/(1-r)`$.

Round each probability down in units of $`N^{-6}`$ and distribute the missing units to distinct coordinates. The sum of absolute errors is at most $`|\mathcal G_N|/N^6\le9/N^2`$, so the corresponding square-root vectors change by at most $`3/N`$ in Euclidean norm. Changing the two vectors in the bilinear test costs at most $`2(3/N)C\le18/N`$ after scaling by separation. Consequently

```math
C\le A_N+\frac{18+\sqrt6}{N}+\frac{12r}{1-r}\le A_N+\frac{48}{N}.
```

