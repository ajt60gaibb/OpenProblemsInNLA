# TR-49 — Exact overcomplete recovery from three slices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Given three real $`n\times n`$ matrices $`T_k=\sum_{i=1}^r c_{ki}a_ib_i^T`$ with Zariski-generic real factors and $`r=\lfloor1.01n\rfloor`$, can one recover the rank-one summands up to common permutation in polynomial time in the exact linear algebra model allowing eigendecomposition?

**Source.** Koiran (2025 revision), §1.2, caveat (ii). [*An efficient uniqueness theorem for overcomplete tensor decomposition*](https://arxiv.org/abs/2404.07801).

## Proposed solution

**Answer.** Yes. Write $`r=n+k`$. We give a deterministic exact algorithm for $`k=0`$ or $`n\ge4k+2`$, which covers the specified ranks. All projective arguments are over $`\mathbb C`$, with ordinary transposes.

**A linear system for a candidate third factor.** Let $`K(c)v=c\times v`$. From the slices form the Koszul flattening $`M=\sum_i a_i b_i^T\otimes K(c_i)`$. The annihilator of the sum of the spaces $`a_i\otimes\mathop{\mathrm{im}}\nolimits K(c_i)`$ is, after reshaping,

```math
\mathcal W=\{L\in\mathbb C^{3\times n}:La_i\in\langle c_i\rangle\ \text{for all }i\}.
```

For the proof use the first $`n`$ vectors $`a_i`$ as a basis, writing $`a_{n+j}=(q_{ji})_{i=1}^n`$. Normalize third-factor directions to $`(1,p_i)`$ for $`i\le n`$ and $`(1,d_j)`$ for the others, with $`p_i,d_j\in\mathbb C^2`$. The first conditions give $`Le_i=\lambda_i(1,p_i)^T`$ in column notation. The rest are

```math
D\lambda=0,\qquad D_{j,i}=q_{ji}(p_i-d_j)
```

in two-row blocks. This matrix generically has rank $`2k`$. Assign disjoint pairs of columns to each block and specialize $`q_{ji}`$ to one on assigned positions and zero otherwise. Each pair gives two independent differences. Thus $`\dim\mathcal W=w=n-2k`$ and the spaces form a direct sum. The same holds simultaneously on the $`b`$ side by genericity. Factoring each $`K(c_i)`$ into full rank factors of inner dimension two and concatenating shows $`\mathop{\mathrm{rank}}\nolimits M=2r`$ and $`\ker M^T=\mathcal W`$. No unknown basis change is required to compute it.

For a basis $`L_1,\ldots,L_w`$ stack $`K(c)L_j`$ vertically to obtain $`F(c)`$. We claim that the projective pairs satisfying $`F(c)u=0`$ are exactly $`([c_i],[a_i])`$.

**Excluding extra points.** In the chart $`c=(1,x)`$ this equation means $`\sum_i u_i\lambda_i(p_i-x)=0`$ for every $`\lambda\in\ker D`$. Row-space membership gives two-by-two matrices $`R_j`$ with

```math
u_i(p_i-x)=\sum_j q_{ji} R_j(p_i-d_j),\qquad 1\le i\le n .
```

If all $`R_j`$ vanish, exactly the first $`n`$ pairs result. Otherwise each independent data column $`(p_i,(q_{ji})_j)`$ must annihilate the polynomial

```math
H(p,q)=\sum_j q_j\det(p-x,R_j(p-d_j)).
```

If $`H`$ is nonzero, for fixed $`d,x,[R_1:\cdots:R_k]`$ this imposes at least one condition per column. The incidence set therefore has dimension at most $`2k+(4k+1)+n(2+k-1)<2k+n(2+k)`$. Its projection cannot be dense in data space. Projectivizing the matrices is legitimate because these determinant conditions are homogeneous.

If $`H`$ vanishes identically, its coefficients of $`q_j`$ have quadratic parts $`\det(p,R_jp)=0`$, forcing $`R_j=t_jI`$. The remaining identity then forces $`x=d_j`$ for each nonzero $`t_j`$. Exactly one such index exists since the $`d_j`$ are distinct. Consequently $`u_i=t_jq_{ji}`$, giving the corresponding remaining pair. Permuting the three coordinates proves the assertion on all charts simultaneously on a dense open set. In particular each candidate has a one-dimensional kernel.

**Polynomial enumeration.** For any $`N\times l`$ matrix $`B`$ with $`N\ge l`$, read its columns as polynomial coefficient vectors of degree below $`N`$. Let $`V(t)`$ have rows the derivatives of orders zero through $`l-1`$ of $`(1,t,\ldots,t^{N-1})`$. The Wronskian $`\det(V(t)B)`$ is nonzero as a polynomial exactly for independent columns. Indeed one can reduce to distinct degrees by column operations, and the leading coefficient is the product of leading coefficients times a Vandermonde determinant in those degrees. Its degree is at most $`lN`$. Thus evaluations at integers zero through $`lN`$ detect full column rank at every fixed parameter.

Applied to $`F(c)`$ this gives $`J=3nw+1`$ homogeneous forms $`f_j`$ of degree $`n`$ whose common zeros are exactly the third-factor directions. Generically all these directions have coordinates $`[1:x_i:y_i]`$ with distinct $`x_i`$. Write $`g_j(s,t)=f_j(s,sx,t)`$. These have a common projective root precisely at $`x=x_i`$, since $`[0:0:1]`$ is excluded. With $`H_d`$ the binary forms of degree $`d`$ consider

```math
\mathcal D(x):H_{n-1}^J\to H_{2n-1},\qquad
(h_j)\longmapsto\sum_j h_jg_j .
```

It fails to be onto precisely at a common root. Indeed if none exists, take any nonzero form among them and a linear combination avoiding its finitely many roots. The two coprime forms already give an isomorphism from two copies of $`H_{n-1}`$ by divisibility and dimension.

Apply the Wronskian test to the $`nJ\times2n`$ transpose. Its determinants are univariate of degree at most $`2n^2`$. The square-free part of their gcd has exactly the distinct real roots $`x_i`$, obtained by companion eigendecomposition. At each $`x_i`$ the gcd of $`f_j(1,x_i,t)`$ similarly gives $`y_i`$. Coefficients can be obtained by interpolation in a fixed number of variables. All dimensions, degrees and trial counts are polynomial.

**Recovery.** Choose representatives $`\widehat c_i`$ and kernel vectors $`\widehat a_i`$. The columns $`\widehat a_i\otimes\widehat c_i`$ are independent, since applying $`K(v)`$ to the second factor for a vector parallel to none of the $`c_i`$ sends them to nonzero vectors in the direct summands above. Solve the tensor equation linearly for the remaining $`\widehat b_i`$. This restores the scales and recovers the summands.
