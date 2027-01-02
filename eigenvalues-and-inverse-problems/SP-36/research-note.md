# SP-36 — Hermitian polynomials and admissible sign sequences

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

The [supporting argument from SP-35](#supporting-argument-from-sp-35) in the same submission is included below.

**Question.** For Hermitian-coefficient matrix polynomials of grade $`d>1`$ and normal rank at most $`r< n`$, classify the generic complete eigenstructures in the relative Euclidean topology, including the sign characteristics at real eigenvalues and the minimal indices.

**Source.** De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

## Proposed solution

Use the factorization, minimal bases and stability facts in SP-35. The generic lists have rank $`r`$ and balanced indices on both sides of length $`k=n-r`$ and common sum $`0\le a\le\lfloor rd/2\rfloor`$. The only elementary divisors are simple at $`D=rd-2a`$ arbitrary distinct finite real points $`\lambda_1<\cdots<\lambda_D`$. Write $`\sigma_j=+1`$ for a crossing that increases positive inertia and $`-1`$ for a decrease, the sign convention for simple roots. Exactly the following words occur. For some integer $`p_0`$,

```math
p_j=p_0+\sum_{\ell=1}^j\sigma_\ell,\quad
0\le p_j\le r\ (0\le j\le D),\qquad
p_D=\begin{cases}p_0&d\text{ even},\\r-p_0&d\text{ odd}.\end{cases}
```

One can prescribe $`p_0`$ as well. Each such class, allowing the ordered points to move, is relatively open, and their union is dense.

**Density.** First approximate by rank $`r`$ with no eigenvalue at infinity and write $`P=ESE^\star`$. Use the root removal in SP-35 at any nonreal root $`t`$ with $`v^TS(t)=0`$, taking adjoints in place of transposes on the right of the factorization. More explicitly, $`S_1=C^{-1}S(C^{-1})^*`$ has row $`i`$ zero at $`t`$ and column $`i`$ zero at $`\bar t`$. Divide the row by $`z-t`$ and the column by $`z-\bar t`$, while replacing $`E`$ by $`ECA`$. At a real root this works whenever the compression of $`S'(t)`$ to $`\ker S(t)`$ is not definite, by taking $`x=\bar v`$ a nonzero vector there with $`x^*S'(t)x=0`$. The diagonal entry then has a double zero. Each step removes two degrees from the determinant and preserves the product and updated bounds. As in SP-35, restore minimality only at the end.

For the remaining real roots the derivative compression is definite. Put $`H=\{i:2\mu_i>d\}`$ and let $`L`$ be its complement. Since $`S_{H,H}=0`$, each $`W=\ker S(t)`$ projects injectively onto coordinates $`L`$, otherwise the derivative would have an isotropic vector. Hence constant Hermitian perturbations $`B`$ supported on $`L\times L`$ obey the bounds and can induce arbitrary Hermitian forms on $`W`$.

At $`z=t+\delta u`$ the Schur complement of the invertible $`W^\perp`$ block of $`S(z)+\delta B`$ is

```math
\delta\big(u S'(t)|_W+B|_W\big)+O(\delta^2)
```

for bounded $`u`$, with restrictions denoting compressions. At zero perturbation the expansion in $`z-t`$ gives multiplicity exactly $`\dim W`$. By definiteness, the determinant of the linear pencil in parentheses can be made to have $`\dim W`$ distinct real roots, by diagonalizing after reducing the derivative form to $`\pm I`$. The exceptional discriminant condition is a proper real algebraic set for each $`t`$, so choose one $`B`$ good for all. After division by $`\delta^{\dim W}`$ the Schur determinant extends analytically at zero. The real implicit function theorem gives distinct real simple roots for small nonzero real $`\delta`$, accounting for all degrees. Now perturb $`E`$ to a minimal basis with balanced dual degrees.

**Necessity and openness.** At real arguments $`P`$ and $`S`$ have the same positive and negative counts by full column rank. The same local congruence identifies the simple crossing signs. For $`x\ne0`$,

```math
S(x)=x^d D_\mu(x)^{-1}S_\infty(1/x)D_\mu(x)^{-1},
```

giving the stated endpoint rule by invertibility at infinity. As in SP-35, a principal minor with $`h=\det E_I`$ factors as $`h(z)\overline{h(\bar z)}\det S(z)`$. Its unique simple zero near each original root remains real by conjugation and cannot belong to the first two factors. Lower semicontinuity of $`a`$ then forces $`a`$ constant locally and balancing persists. Inertia at fixed test points in the intervening and outer intervals persists by rank $`r`$, proving openness.

**Realizing the signs.** Suppose first that $`d`$ is even or $`D\ge r`$. At times $`0,\ldots,D`$ maintain $`r`$ bits with sum $`p_j`$, flipping just one at each step according to $`\sigma_j`$. The bounds permit this. We can arrange that all final bits agree with their initial values for even $`d`$, and are opposite for odd $`d`$.

Indeed, for even $`d`$ the mismatches pair as $`0\to1`$ and $`1\to0`$. Immediately after the first flip in such a pair the bits agree. Exchange the rest of their trajectories. For odd $`d`$ pair the failures $`0\to0`$ and $`1\to1`$, and apply the same exchange if either moves. If all remaining failures are constant, $`D\ge r`$ forces some successful trajectory to have at least three flips. Transfer its first two flips to a constant failure with the same initial bit, preserving the sums. The resulting moving failure and its partner can now be repaired. This procedure terminates.

Let $`m_i`$ be the flip counts. If two differ by at least four, extend the trajectories periodically, complementing all bits on alternate periods for odd $`d`$. Start at a time when those two bits agree, which exists because either flip changes agreement. Over the next period group their flips in consecutive pairs. They agree before and after each pair. Some pair consists of two flips of the busier bit since its count is larger. Exchange the two trajectories during that pair and at all its periodic translates. Even if the exchange crosses the original time zero, the endpoint rule and all sums persist. This transfers two flips and strictly decreases $`\sum_i m_i^2`$. At termination the counts have common parity $`d\bmod 2`$ and differ by at most two, so $`D\le rd`$ implies each is at most $`d`$.

Set $`\mu_i=(d-m_i)/2`$. For diagonal entry $`i`$ of $`S`$ take a real polynomial with the corresponding flip points as its simple roots and with sign initially positive exactly for initial bit one. Its degree is $`m_i`$ and $`\sum_i\mu_i=a`$.

Finally, if $`d=2b+1`$ and $`D< r`$, use $`D`$ entries $`\sigma_j(z-\lambda_j)`$ with $`\mu=b`$. For the remaining even number of coordinates use pairs $`\mu=b,b+1`$ with constant blocks $`\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)`$. The initial positive count is $`\#\{j:\sigma_j=-1\}+(r-D)/2=p_0`$. The weighted degree bounds hold with the required sum. In both constructions the dual basis construction of SP-35 supplies $`E`$, completing the realization.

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
