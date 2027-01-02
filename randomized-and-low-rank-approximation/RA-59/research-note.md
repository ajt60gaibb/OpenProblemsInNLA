# RA-59 — A rank-three completion pattern with no forest certificate

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Suppose the entries $`x_i y_j`$ observed on a bipartite graph are algebraically independent over $`\mathbb C`$, where $`x_i`$ and $`y_j`$ are generic rows and columns of length $`d`$. Can one assign each vertex a real vector of coordinate sum zero so that the sum of the two endpoint vectors has a unique largest coordinate on each edge, and the edges choosing any one coordinate form a forest?

**Source.** Brakensiek, Dhar, Gao, Gopi and Larson, [Rigidity matroids and linear algebraic matroids with applications to matrix completion and tensor codes](https://arxiv.org/abs/2405.00778), Definition 5.1, Proposition 5.3 and Conjecture 5.4. The proposed converse holds for $`d=1,2`$.

## Proposed counterexample

Take $`d=3`$. The following pattern has $`60=3(10+13-3)`$ observations. For each column listed on the left, observe every row listed on the right.

```math
\begin{array}{c|l}
\text{Columns}&\text{Observed rows}\\ \hline
1,2,3 & 1,2,7,10\\
4,5,6 & 3,4,7,10\\
7,8,9 & 5,6,7,10\\
A & 1,3,5,8,9,10\\
B & 1,4,6,8,9,10\\
C & 2,3,6,8,9,10\\
D & 2,4,5,8,9,10
\end{array}
```

The obstruction is a change of characteristic. A forest certificate would imply independence over every field. For this pattern the transcendence degree is 60 over $`\mathbb C`$ and 59 in characteristic two. All generic calculations below use independent indeterminates, even over finite fields.

**Why the certificate works over every field.** Give the variables $`x_{ik},y_{kj}`$ the weights supplied by coordinate $`k`$ of their respective vertex labels. The unique leading monomial of an observation on an edge of color $`k`$ is $`x_{ik}y_{kj}`$. For a fixed color, the exponent rows of these monomials are independent over the integers. Deleting one vertex column per tree leaves a determinant of absolute value one, by expansion at leaves. Different colors use disjoint variables.

Hence distinct monomials in the observations give distinct leading monomials after substitution. In a putative polynomial relation, choose a term of maximum leading weight. Its leading monomial cannot cancel, even if other terms have the same leading weight. This uses real numbers only to order monomials and works in every characteristic.

**Eliminating the first nine columns.** By a change of basis put $`x_8,x_9,x_{10}`$ equal to the three standard rows. The observations in these rows determine $`y_A,y_B,y_C,y_D`$. Each of the first three column triples gives a fully observed $`4\times3`$ block, with row indices $`u,v,7,10`$ for $`(u,v)=(1,2),(3,4),(5,6)`$ respectively. Expressing the observed row $`v`$ in terms of the other three gives

```math
x_v=\alpha x_u+\beta x_7+\gamma x_{10},
\qquad \alpha\beta\ne0.
```

The coefficients depend on the block. The identity holds for the factor rows because the three factor columns in the block are generically independent.

These $`36+12=48`$ observations, together with the twelve coordinates of $`x_1,x_3,x_5,x_7`$, are free rational parameters. Indeed, prescribe them generically. The displayed relation determines each $`x_v`$. Inverting the matrix of rows $`x_u,x_7,x_{10}`$ recovers the three corresponding columns from the observed rows $`u,7,10`$. The prescribed row $`v`$ is then automatic. Every inversion is valid on a nonempty open set in every characteristic.

**The remaining twelve observations.** Over the field of the first 48 observations the remaining map is affine linear in the twelve free coordinates. To find its kernel, let $`h_i`$ denote row increments. Then $`h_{10}=0`$ and $`h_v=\alpha h_u+\beta h_7`$. In these homogeneous equations we can change coordinates and scale individual columns so that $`y_A,y_B,y_C,y_D`$ become $`e_1,e_2,e_3,e_1+e_2+e_3`$. Indeed the first three form a basis and the fourth has all coordinates nonzero in it.

Write $`h_7=(a,b,c)`$. Each of the other six increments must annihilate the two final columns observed on its row. The resulting directions give

```math
\begin{array}{c|c|c|c}
(u,v)& h_u\ \text{parallel to}&h_v\ \text{parallel to}&\text{condition}\\ \hline
(1,2)&(0,0,1)&(1,-1,0)&a+b=0\\
(3,4)&(0,1,0)&(1,0,-1)&a+c=0\\
(5,6)&(0,1,-1)&(1,0,0)&b+c=0
\end{array}
```

In each row the two directions are independent. Thus $`h_7`$ must lie in their span, and whenever it does, $`h_u`$ and $`h_v`$ are uniquely determined since $`\alpha\beta\ne0`$. The full kernel is therefore isomorphic to the kernel of

```math
P=\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix},
\qquad \det P=-2.
```

The affine map has rank 12 outside characteristic two and rank 11 in characteristic two. Its coordinate functions increase the transcendence degree by exactly that rank, by elementary affine elimination. This proves the asserted change from 60 to 59 without any separability assumption. It rules out the labels even if we drop the coordinate-sum constraint.

Over $`\mathbb C`$ the same computation gives a unique rational completion for generic data. Every possible rank-at-most-three completion must admit the chosen basis, since the observed submatrix on rows $`8,9,10`$ and columns $`A,B,C`$ is generically nonsingular. Likewise the observed three-row minors force the block inversions used above. The obstruction thus persists even when the observations determine every missing entry.
