# SP-37 — The generic transpose-palindromic bundle

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

The [supporting argument from SP-35](#supporting-argument-from-sp-35) in the same submission is included below.

**Question.** For complex square grade-$`d`$ polynomials satisfying $`P(\lambda)=\lambda^dP(1/\lambda)^T`$ and normal rank at most $`r< n`$, determine the generic bundles for $`d\ge2`$, including forced elementary divisors at reciprocal fixed points and the minimal indices.

**Source.** De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

## Proposed solution

There is a single relatively open dense bundle. The normal rank is $`r`$, with both minimal-index lists balanced of length $`n-r`$ and sum $`a=\lfloor rd/2\rfloor`$. When $`rd`$ is odd the sole elementary divisor is $`z+1`$. When $`rd`$ is even there are none, including at infinity.

Use the factorization and stability facts of SP-35, first approximating by rank $`r`$ with no root at zero or infinity. The middle factor satisfies $`S_{ij}(z)=z^{g_{ij}}S_{ji}(1/z)`$, so

```math
f(z)=\det S(z)=z^D f(1/z),\qquad D=rd-2\sum_i\mu_i.
```

Comparing first nonzero Taylor terms at the fixed points shows that the multiplicity at $`1`$ is even and that at $`-1`$ has parity $`D\bmod 2`$.

Take a root $`t`$ distinct from the fixed points, or a multiple root at a fixed point. Choose $`0\ne v`$ with $`v^TS(t)=0`$. At a fixed point require also

```math
v^T S'(t)D_\mu(t)v=0.
```

For nullity at least two this is solvable over $`\mathbb C`$ as a quadratic equation on the left kernel. For nullity one, $`D_\mu(t)v`$ spans the right kernel by the reversal identity, so the condition follows by differentiating the determinant.

Choose $`i,C,A`$ as in the double-root step of SP-35, with $`v_i=1`$ and $`\mu_i`$ minimal on the support. Put

```math
C^\vee=D_\mu^{-1} C D_\mu,\qquad B=I-tz e_i e_i^T,\qquad
S_1=C^{-1}S(C^\vee)^{-T}.
```

The matrix $`C^\vee`$ is polynomial unimodular by the minimal choice. The bounds persist, since column $`i`$ receives multiples $`v_j z^{\mu_j-\mu_i}`$ of columns $`j\ne i`$ in the right multiplication. Substitution shows the same reversal relation for $`S_1`$. Its row $`i`$ vanishes at $`t`$ and its column $`i`$ at $`1/t`$. At a fixed point the diagonal entry

```math
z^{-\mu_i}v^TS(z)D_\mu(z)v
```

vanishes twice by the derivative condition. Thus one may divide the row by $`z-t`$ and the column by $`1-tz`$. This gives $`A^{-1}S_1B^{-1}`$ with the updated bounds and reversal relation for $`\mu+e_i`$. The product is unchanged with outer factor $`ECA`$ because its updated columnwise reversal is $`E^\vee C^\vee B`$.

Repeat, reducing the determinant degree by two each time, until only a constant or a multiple of $`z+1`$ remains. A final arbitrarily small perturbation of the outer factor to a minimal basis with balanced dual degrees proves density. The sum of indices is now maximal and hence locally constant by lower semicontinuity. Balance is open and the determinant identity at grade zero or one forces precisely the stated divisors. This proves openness.

## Supporting argument from SP-35

There are $`rd/2+1`$ bundles. Each has normal rank $`r`$. For each integer $`0\le a\le rd/2`$, put $`k=n-r`$ and $`D=rd-2a`$. Both lists of minimal indices are the **balanced** list of length $`k`$ and sum $`a`$. Thus if $`a=kq+s`$ with $`0\le s< k`$, there are $`k-s`$ copies of $`q`$ and $`s`$ copies of $`q+1`$. There are $`D`$ simple elementary divisors at arbitrary distinct finite points, and none at infinity. Each bundle is relatively open and their union is dense. Rank bound zero here and in SP-36 and SP-37 gives just the zero polynomial, with all indices zero. For the odd-grade symmetric case see [De Terán, Dmytryshyn and Dopico](https://arxiv.org/abs/1911.01408).

**Minimal bases used in SP-35 through SP-38.** Take a polynomial basis matrix $`E`$ of the module obtained by intersecting the rational column space with $`\mathbb C[z]^n`$. This is free of rank $`r`$ by clearing denominators and the PID property. Minimize the sum $`a`$ of its column degrees $`\mu_i`$. It has full column rank at every finite point, since a nontrivial constant combination vanishing at $`t`$ could be divided by $`z-t`$ in the module, contradicting uniqueness of coordinates. The column leading coefficients are also independent. Otherwise one could cancel a highest degree in a dependence using polynomial multiples of the other columns, an invertible basis change.

Conversely these rank tests ensure a polynomial left inverse by coprimality of maximal minors, and give

```math
\deg(Eh)=\max_i(\mu_i+\deg h_i).
```

Thus all polynomial vectors in the space are polynomial combinations and the dimension through degree $`b`$ is $`\sum_i(b+1-\mu_i)_+`$, where the subscript denotes positive part. These dimensions determine the degrees by differences. Any rational-space basis of polynomial vectors is $`EH`$ for a polynomial $`H`$ with nonzero determinant. The maximum degree of its maximal minors is $`a+\deg\det H`$, so its degree sum is at least $`a`$. This verifies minimality.

Let $`F`$ be a minimal basis of $`\ker E^T`$, with degrees $`\epsilon_j`$. Its maximal minors are proportional, up to signs, to the complementary maximal minors of $`E`$, by reducing the bases over the field to $`[I,B^T]^T`$ and $`[-B,I]^T`$ respectively. Coprimality makes the common factor constant, so $`\sum_j\epsilon_j=a`$.

Conversely any two nonnegative degree lists of lengths $`r,k`$ with equal sums occur. Start with the real matrix $`[E,F]=I_n`$. To increment columns $`i,j`$ respectively, let $`E_0,F_0`$ denote their current leading coefficient matrices. Their column spaces are orthogonal by $`E^TF=0`$. Choose $`v`$ in the first and $`u`$ in the second with $`v^TE_0=e_i^T`$, $`u^TF_0=e_j^T`$. Replace

```math
E\gets(I+zuv^T)E,\qquad F\gets(I-zvu^T)F.
```

These transformations are inverse transposes since $`v^Tu=0`$. Only the selected degrees increase. The new leading vector of column $`i`$ is $`u`$, independent of the old leading space, and the other leading vectors change only by multiples of $`u`$. The same argument uses $`-v`$ on the other side. Iteration gives the pair.

With degree bounds $`\mu_i`$ fixed, a dense open set of coefficient arrays gives minimal bases of those exact degrees with balanced dual degrees. Indeed, full rank of the columnwise homogenization at every projective point is Zariski open by closedness of projection along the projective line. On this set, for $`0\le b\le a`$, the dimensions through degree $`b`$ of $`\ker E^T`$ are upper semicontinuous by finite linear systems. Balancing the $`\epsilon_j`$ minimizes them all, by convexity of the positive part. These minima are attained simultaneously by the construction and determine the list. The resulting nonempty Zariski open set is dense also in the Euclidean topology.

**Factorization and stability.** With $`E`$ taken from the image of a rank-$`r`$ polynomial $`P`$, write

```math
P=ESR,\qquad g_{ij}=d-\mu_i-\mu_j,\qquad \deg S_{ij}\le g_{ij}.
```

Here $`R=E^T`$ for symmetry. In SP-36 use $`R=E^\star`$ (conjugate transpose on coefficients), and in SP-37 use $`R=(E^\vee)^T`$, with

```math
E^\vee(z)=E(1/z)D_\mu(z),\qquad D_\mu(z)=\mathrm{diag}(z^{\mu_i}).
```

Both operations preserve the rank tests and dual degrees, by conjugating or reversing the dual basis as well. The structure determines the row space, so polynomial one-sided inverses give a unique regular polynomial matrix $`S`$ of order $`r`$. The bound follows since at the maximum weighted degree $`\mu_i+\mu_j+\deg S_{ij}`$ the leading coefficient matrices of the outer factors act injectively on the nonzero array of contributing terms. Negative bounds force zeros. Uniqueness yields respectively $`S=S^T`$, $`S=S^\star`$, or $`S_{ij}(z)=z^{g_{ij}}S_{ji}(1/z)`$ by substitution.

Locally the outer factors can be completed to invertible matrices, so the nonzero Smith data are those of $`S`$. At infinity apply the same argument to the columnwise and rowwise reversals with middle factor

```math
(S_\infty)_{ij}(w)=w^{g_{ij}}S_{ij}(1/w),\qquad
\det S_\infty(w)=w^{rd-2a}\det S(1/w).
```

Thus the total eigenvalue multiplicity is $`D=rd-2a`$ and both kernel lists are $`\epsilon`$. Conversely the stated conditions on the factors suffice.

In all three structures rank $`r`$ is relatively open by minors and dense. At a point of maximum rank add a small real multiple of $`vv^T`$, $`vv^*`$ or $`(1+z^d)vv^T`$, respectively, avoiding zeros of the scalar factor. Choose $`v`$ outside both the column space and the transposed row space at that point (use adjoint for the Hermitian case). Rank increases by exactly one. Repeat as needed. Infinity can then be cleared by a small change

```math
(1+cz)^d P\big(z/(1+cz)\big),
```

using real $`c`$ with $`1/c`$ a full-rank point. For SP-37 use $`(z+c)/(1+cz)`$ instead, which commutes with inversion and clears zero too.

On the rank-$`r`$ set, $`a`$ is lower semicontinuous. With $`b=\lfloor rd/2\rfloor`$, the right kernel dimension through degree $`b`$ equals $`k(b+1)-a`$, since $`a\le b`$, and is upper semicontinuous. At fixed $`a`$, balanced kernel indices are relatively open by the same dimension tests as above.

**Removing a double root.** Assume now symmetry and no eigenvalue at infinity. For a repeated root $`t`$ of $`\det S`$ choose $`0\ne v`$ with

```math
v^TS(t)=0,\qquad v^TS'(t)v=0.
```

For nullity one this follows by differentiating the determinant, since the adjugate is proportional to $`vv^T`$. For larger nullity any complex quadratic form in at least two variables has a nontrivial zero. Choose $`i`$ minimizing $`\mu_i`$ on the support of $`v`$, normalize $`v_i=1`$, and set

```math
C=I-e_i(v-e_i)^T,\qquad A=I+(z-t-1)e_ie_i^T.
```

The $`i`$th row of $`C^{-1}`$ is $`v^T`$. Replacing $`E`$ by $`EC`$ and $`S`$ by $`S_1=C^{-1}SC^{-T}`$ respects all degree bounds by the choice of $`i`$. Row and column $`i`$ of $`S_1`$ vanish at $`t`$, and the diagonal entry vanishes twice. Replace the factors by

```math
E'=ECA,\qquad \widetilde S=A^{-1}S_1 A^{-T},\qquad \mu'=\mu+e_i.
```

The product is unchanged, the new bounds hold, and the determinant degree drops by two. The outer factor need only satisfy the bounds during iteration. Once all roots are simple, perturb this factor arbitrarily little to a minimal basis with balanced dual degrees. This proves density.
