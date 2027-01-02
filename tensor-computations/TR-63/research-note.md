# TR-63 — Distance degree for a sum of two powers of binary forms

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** As a function of $`d\ge4`$, determine the number of smooth complex critical points of squared Bombieri–Weyl distance from a generic degree-$`d`$ binary form to the affine cone over the second secant variety of the rational normal curve. Use the bilinear extension of the real metric.

**Source.** Gesmundo (2023), Problem 14, invariant metric. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

## Proposed solution

For every $`d\ge4`$ the number is

```math
3\binom{d-1}{2}-2.
```

The first five values are $`7,16,28,43,61`$. This addresses [Gesmundo, Problem 14](https://arxiv.org/pdf/2304.10570#page=9) for the bilinear Bombieri–Weyl metric. The value at $`d=4`$ agrees with [Panah, Theorem 1.1](https://arxiv.org/pdf/2306.13464#page=2), where the secant order varies with the degree. The main correction to a determinantal count comes from the two doubled isotropic points.

**The global count.** Write $`V=\mathbb C^2`$, $`V_j=\mathrm{Sym}^j V`$, and let $`Y\subset V_d`$ be the cone in the question. Use the bilinear metric to view each $`q\in S=\mathbb P(V_2)`$ as an unordered pair of roots of $`\langle q,v^2\rangle`$ on $`\mathbb P(V)`$. On $`S`$ take subbundles $`E,N`$ of the trivial bundle with fiber $`V_d`$, given by

```math
\begin{aligned}
0\to E\to V_d\otimes\mathcal O
&\xrightarrow{q(\partial)}V_{d-2}\otimes\mathcal O(1)\to0,\\
N=V_{d-4}\otimes\mathcal O(-2)
&\xrightarrow{\ \times q^2\ } V_d\otimes\mathcal O .
\end{aligned}
```

Contraction is surjective since its adjoint is multiplication by $`q`$ up to a nonzero scalar. For distinct roots $`[v],[w]`$ the kernel $`E_q`$ is spanned by $`v^d,w^d`$. At a double root it is $`v^{d-1}V`$, by differentiation. The image of $`E`$ is $`Y`$, since the distinct-root locus is dense and projection from $`S\times V_d`$ is proper.

For $`f=av^d+bw^d`$ with distinct roots and $`ab\ne0`$, the map $`p\mapsto p(\partial)f`$ on $`V_2`$ has rank two and kernel line $`q`$. This line depends regularly on $`f`$ on the rank-two locus by taking minors. Hence the parametrization is an isomorphism over this open set, so $`Y`$ has dimension four and is smooth there. Differentiating gives

```math
T_fY=v^{d-1}V+w^{d-1}V,\qquad (T_fY)^\perp=q^2V_{d-4}=N_q,
```

since the normal forms vanish to order at least two at both roots. Other smooth points form a set of dimension at most three. Adding their normal spaces of dimension $`d-3`$ cannot reach generic data $`F\in V_d`$.

For distinct roots $`E_q\cap N_q=0`$. Indeed, if $`av^d+bw^d`$ has zero gradient at both roots, independence of $`v,w`$ forces $`a=b=0`$ since neither root vector is orthogonal to all of $`V`$. For a double root $`[v]`$, $`N_q=(v^\perp)^4V_{d-4}`$, where $`v^\perp`$ denotes a generator of the orthogonal line. This meets $`v^{d-1}V`$ nontrivially exactly at the two isotropic lines.

Consider the maximal minors of the addition map

```math
E\oplus N\oplus\mathcal O\longrightarrow V_d\otimes\mathcal O,
\qquad (f,h,c)\longmapsto f+h+cF .
```

Away from the two exceptions, they vanish precisely when $`F=f+h`$ with a unique decomposition for that $`q`$. The corresponding scheme is the fiber of the addition map on the total space of $`E\oplus N`$ there, by eliminating $`d-1`$ independent columns. Source and target both have dimension $`d+1`$. Hence a generic fiber is empty or finite and reduced by generic smoothness in characteristic zero. The double-root locus and the locus $`ab=0`$ give images of dimension at most $`d`$, so the remaining solutions count the required critical points once each.

Both exceptional points always belong to the determinantal scheme. Its codimension is therefore the expected two for a map of ranks $`d,d+1`$. By Thom–Porteous its length is the degree of $`c_2(-E-N)`$, namely, for the hyperplane class $`H`$,

```math
[H^2]\frac{(1+H)^{d-1}}{(1-2H)^{d-3}}
=\binom{d-1}{2}+2(d-1)(d-3)+2(d-3)(d-2).
```

**Local equations at a doubled isotropic point.** Take isotropic vectors $`z,w`$ with $`\langle z,w\rangle=1`$, centered at the double root $`[z]`$. In polynomial coordinates set $`w=1,z=t`$ and write $`q(t)=(t-r)(t-s)=t^2-ut+v`$. The root vectors are $`z+rw,z+sw`$. Modulo $`N_q`$ take remainders on division by $`q(t)^2`$. A local frame for $`E`$ is

```math
A=\frac{(t+r)^d+(t+s)^d}{2},\qquad
B=\frac{(t+r)^d-(t+s)^d}{r-s}.
```

These are polynomial in $`u,v`$, specializing to $`t^d,dt^{d-1}`$ at the origin. Denote the remainder coefficients by $`A_j,B_j,F_j`$, $`0\le j\le3`$. For generic $`F`$, $`F_0`$ is a unit at the origin. Eliminating the column of $`F`$ leaves the two-by-two minors of the matrix with rows

```math
M_j=(A_j-F_j A_0/F_0,\ B_j-F_j B_0/F_0),\qquad j=1,2,3 .
```

With weights $`1,2`$ on $`u,v`$, the terms $`A_j,B_j`$ are homogeneous of weights $`d-j,d-1-j`$, by giving $`t,r,s`$ weight one. The corrections have strictly higher weights.

**The homogeneous matrix.** We show that $`M^0=(A_j,B_j)_{j=1}^3`$ has rank two off the origin. Otherwise a nonzero $`f`$ in the span of $`A,B`$ would be constant modulo $`q^2`$. If $`r=s\ne0`$, then $`f=(t+r)^{d-1}(at+b)`$. Its derivative cannot have a triple zero at $`t=r`$, since after removing $`(t+r)^{d-2}`$ it is nonzero of degree at most one.

For $`r\ne s`$, put $`f=a(t+r)^d+b(t+s)^d`$ and $`k=d-1`$. The derivative conditions are

```math
a(2r)^k+b(r+s)^k=0,\qquad a(r+s)^k+b(2s)^k=0 .
```

If $`r+s=0`$ these force $`a=b=0`$. Otherwise all $`a,b,r,s`$ must be nonzero. Substitution gives $`f(r)=(r-s)a(2r)^k`$ and $`f(s)=(s-r)b(2s)^k`$. Equality forces $`a=-b`$. Thus $`2r/(r+s)`$ and $`2s/(r+s)`$ are roots of unity whose sum is two. Both must be one, contradicting $`r\ne s`$.

**Local length.** The ideal of maximal minors of $`M^0`$ in $`\mathbb C[u,v]`$ has height two. The signed minors omitting successive rows have weights $`m_i=2d-6,2d-5,2d-4`$, and the column relations have weights $`s_1=3d-7,s_2=3d-8`$. The Hilbert–Burch resolution therefore gives the quotient Hilbert series

```math
\frac{1-\sum_i T^{m_i}+T^{s_1}+T^{s_2}}{(1-T)(1-T^2)} .
```

At $`d=4`$ the resolution need not be minimal, which does not affect this formula.

The initial ideal for lowest weight of the actual minors in the completed local ring is exactly the homogeneous minor ideal. Indeed let $`g_i`$ be the signed minors of $`M`$ and write a nonzero element as $`\sum h_i g_i`$. If the terms of weight $`l=\min_i(\mathrm{ord}\,h_i+m_i)`$ cancel, the components of the $`h_i`$ of weights $`l-m_i`$ give a relation among the homogeneous minors. By Hilbert–Burch it is a homogeneous combination of the two columns of $`M^0`$. Subtract the same combination of columns of $`M`$ from the coefficient vector. This preserves the element and raises $`l`$, so the process stops by the actual order of the element. Its initial part is therefore in the homogeneous ideal. The reverse inclusion follows from the weight-$`m_i`$ parts of the $`g_i`$.

The associated graded quotient thus has the same finite length as the local quotient. Evaluating the series at $`T=1`$ gives

```math
\frac{s_1^2+s_2^2-\sum_i m_i^2}{4}
=\frac32(d-2)(d-3)
```

at each of the two points. Subtracting these two contributions from the global length yields the claimed number.
