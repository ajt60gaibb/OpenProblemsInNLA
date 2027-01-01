# PF-20 — Nonnegative rank of deformed hypersimplices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`n\ge6`$ and $`3\le k\le n-3`$. In the real realization space of polytopes with the face lattice of $`\{x\in[0,1]^n:\sum_i x_i=k\}`$, is the locus where the facet–vertex slack matrix has nonnegative rank $`2n`$ dense and open?

**Source.** Grande, Padrol and Sanyal (2016), Conjecture 2. [*Extension complexity and realization spaces of hypersimplices*](https://arxiv.org/abs/1601.02416).

## Proposed solution

**Claim.** The locus is the entire realization space in the stated range. We use the facet notation of Grande, Padrol and Sanyal (GPS). The main point is to control one side of the slack matrix for $`k=3`$ even when its ordinary rank drops.

Label the facets $`F_i,G_i`$ by the equations $`x_i=0,1`$ in the standard model. The homogeneous slack forms $`f_i,g_i`$ on the $`n`$-dimensional homogeneous space have positive values at a vertex $`v_S`$ precisely for $`i\in S`$ and $`i\notin S`$, respectively. For $`k=3`$ and $`n\ge6`$ the $`f_i`$ are independent. In a relation, three nonnegative coefficients including a positive one are impossible by evaluation at their triple. Likewise for the opposite sign. This also proves independence for $`k=2,n\ge4`$ by using pairs. Use $`f_i`$ as coordinates and write $`G`$ for the matrix of the $`g_i`$, $`N`$ for their slack rows. Then $`\mathop{\mathrm{rank}}\nolimits N=\mathop{\mathrm{rank}}\nolimits G`$.

**A rank deficit of five.** Suppose $`N=UV`$ is nonnegative with inner dimension at most $`n-1`$. Reduce the positive supports $`W_i`$ of the rows of $`U`$ so each uses linearly independent rows of $`V`$, moving along any dependence until a coefficient vanishes. Choose a minimal $`I`$ with $`|\bigcup_{i\in I}W_i|<|I|`$. Each used term is shared within $`I`$, since otherwise deleting its sole user preserves the inequality. Each $`i\in I`$ uses at least four terms. Otherwise choose one other user per term and extend these users to a triple excluding $`i`$. Its column vanishes on each selected user, forcing all terms of row $`i`$ to vanish there.

Write $`D\subseteq E`$ for the row spaces of $`N,V`$. Restrict to columns on $`G_i`$. The kernel on $`D`$ is one-dimensional because the facet vertices span its hyperplane. On $`E`$ it contains the independent rows indexed by $`W_i`$. Hence $`n-1\ge\dim E\ge\dim D-1+4`$. If $`\dim D\ge n-4`$ there is equality, so the two restricted spaces coincide for every $`i\in I`$. Any term shared by $`j,l\in I`$ vanishes on $`G_j,G_l`$. On any other $`G_i`$ in this family its values come from a linear form vanishing on the two distinct facets $`G_i\cap G_j,G_i\cap G_l`$ of $`G_i`$, so vanish everywhere on $`G_i`$. Every term used in $`I`$ now vanishes on every such facet, impossible. Thus $`\dim\ker G\ge5`$.

**Matrix constraints.** All principal triples of $`G`$ are singular by the vertex coordinates. Its diagonal is nonzero, since the $`f_j`$ for $`j\ne i`$ are coordinates on $`G_i`$ of type $`\Delta_{n-1,2}`$. Eliminating $`i`$ gives the Schur complement representing the remaining $`g_j`$ there. In row $`j`$ the values are zero on every pair containing $`j`$ and positive on pairs excluding it. Thus its diagonal is negative and off-diagonals positive. The original diagonal is negative too. A positive diagonal would permit at most one nonnegative off-diagonal in that row by evaluation on triples containing its index, leaving a negative triple elsewhere.

We prove these constraints force nullity at most four. Fix distinct indices $`a,b`$. Positive row and column scalings give

```math
G=\begin{pmatrix}-1&v^T\\u&B-uv^T\end{pmatrix},
\qquad B_{ii}=-1,\quad B_{ij}B_{ji}=1\quad(i\ne j),
```

using the Schur complement at $`a`$ and the triple condition. Write $`b_{ij}=B_{ij}`$, positive off the diagonal. By diagonal similarity make $`b_{ib}=b_{bi}=1`$ for $`i\ne b`$. Every principal pair of $`G`$ is nonsingular, as is every principal quadruple, since after the first elimination the normalized triple determinant is $`2+w+1/w`$ with $`w>0`$ the cyclic product.

For remaining indices $`i,j`$ put $`A=u_b`$, $`D=v_b`$, $`T=1+AD>0`$, $`x_i=v_i+D`$, $`y_i=u_i+A`$ and $`h_i=T/y_i`$. Eliminating $`b`$ first gives entries $`x_i/T,y_i/T`$ linking $`a`$ to $`i`$, hence both positive. Its remaining entries are $`b_{ij}+1-y_i x_j/T`$. Vanishing principal pairs there imply

```math
b_{ij}(h_j-x_i)=(h_j/h_i)(x_j-h_i),\qquad i\ne j. \tag{1}
```

Eliminating both $`a,b`$ leaves $`B_0+J`$, where $`B_0`$ deletes $`b`$ from $`B`$ and $`J`$ is all ones.

If $`x_i=h_j`$ the two pairs $`(x_i,h_i),(x_j,h_j)`$ are reversed. The same follows if $`x_i h_i=x_j h_j`$, since otherwise (1) gives a negative entry. Group reversed pairs together, leaving unpaired indices alone. Group identical pairs $`(c,c)`$ together. Call a group of at least two identical pairs a repeated group. Across groups no row node $`x_i`$ equals a column node $`h_j`$. A row node can occur in at most two groups, since for a common $`x_i=x_j`$ the corresponding $`h_i,h_j`$ must lie on opposite sides by (1). The same holds for column nodes.

**Compressing repetitions.** Within a repeated group $`c`$ the constants $`u=T/c-A`$ and $`v=c-D`$ are positive. Indeed eliminating one member $`i`$ gives entries $`v(1+b_{ij})/(1+uv)`$ and $`u(1+b_{ji})/(1+uv)`$ linking $`a`$ to another member $`j`$. External rows and columns agree by (1). Between two such groups $`c,d`$ the entries of $`B`$ are $`d/c`$ in that direction. Expanding a principal triple of $`G`$ with two members from $`c`$ and one from $`d`$ gives

```math
1=u_cv_c+(d/c)v_cu_d+(c/d)v_du_c.
```

Interchanging groups shows that $`u_cv_c=1+2AD-Ac-TD/c`$ is common to all repeated groups. This permits at most two such groups, since $`A=D=0`$ would contradict the displayed identity.

Let $`C`$ denote the block of $`B`$ on a repeated group of size $`s`$. We need

```math
Cz\in\mathbb C\mathbf1,\quad\mathbf1^Tz=0\quad\Longrightarrow\quad z=0. \tag{2}
```

For $`\lambda=uv`$ the singular triples of $`C-\lambda J`$ give $`1+pqr=\lambda(p+q+r+pq+qr+rp)`$ with $`p,q,r`$ the cyclic entries. Thus $`t_{ij}=(b_{ij}-1)/(b_{ij}+1)`$ off the diagonal is skew, of modulus less than one, and

```math
t_{ij}t_{jl}+t_{jl}t_{li}+t_{li}t_{ij}=\gamma=(3\lambda-1)/(1+\lambda).
```

If $`\gamma=0`$, nonzero edges form disjoint cliques. Within each, division by the three entries gives $`1/t_{ij}=w_i-w_j`$. Hence $`C-J`$ has diagonal blocks $`2/(w_i-w_j-1)`$ and zero elsewhere. Each Cauchy block is invertible, with inverse entries summing to minus half its size. Indeed solving against ones gives by interpolation

```math
2\sum_j z_j/(w-w_j-1)=1-\prod_j(w-w_j)/\prod_j(w-w_j-1),
```

and comparison at infinity gives the sum. This proves (2).

Otherwise choose $`\alpha=\sqrt{-\gamma}`$ positive real or positive imaginary, and $`\rho=(1+\alpha)/(1-\alpha)`$. The triple identity says the cyclic products of $`t+\alpha`$ and $`t-\alpha`$ coincide. Edges $`t\ne\pm\alpha`$ thus form disjoint cliques. Within one clique the ratios $`(t_{ij}+\alpha)/(t_{ij}-\alpha)=z_i/z_j`$ for distinct nonzero $`z_i`$, giving

```math
b_{ij}=(\rho z_i-z_j)/(z_i-\rho z_j)
```

also on the diagonal. Between cliques signs are constant by applying the product identity to two members of one clique and one outsider. No directed triangle of cliques is possible, so they can be ordered with upper entries $`\rho`$ and lower entries $`\rho^{-1}`$. The two matrices $`C-\rho J,C-\rho^{-1}J`$ are oppositely block triangular with invertible Cauchy blocks of respective entries

```math
\frac{(\rho^2-1)z_j}{z_i-\rho z_j},\qquad
\frac{(\rho-\rho^{-1})z_i}{z_i-\rho z_j}.
```

Their determinant ratio is $`\rho^s\ne1`$. Indeed real $`\alpha`$ lies in $`(0,1)`$. In the imaginary case there is one clique with $`z_i=e^{2\mathrm i\theta_i}`$ after rescaling, and $`t_{ij}=\sqrt\gamma\cot(\theta_i-\theta_j)`$. The circle of length $`\pi`$ has all pairwise distances greater than $`\delta=\arctan\sqrt\gamma`$, so $`s\delta<\pi`$ and $`\rho^s=e^{2\mathrm i s\delta}\ne1`$. Since $`\det(C-\xi J)`$ is affine and nonconstant, $`\mathbf1^T(C-\rho J)^{-1}\mathbf1\ne0`$. This proves (2).

Consequently there is a unique $`w`$ with $`Cw=\mu\mathbf1`$ for some $`\mu`$ and $`\mathbf1^Tw=1`$, by dimension and (2). In any kernel under consideration the coordinates in this block are a multiple of $`w`$, since all external entries agree. Retain that multiplier and just one equation. This preserves nullity and only changes the representative diagonal, to $`\mu-\lambda`$ in $`G`$ or $`\mu+1`$ in $`B_0+J`$.

Let $`m`$ be the remaining index count after compression and deletion of $`a,b`$. With at most three groups, $`m\le6`$. If $`m\ge5`$ there are at least two uncompressed indices giving a nonsingular principal pair in $`B_0+J`$, so nullity is at most four. Assume at least four groups henceforth.

**Interpolation.** Introduce projective values

```math
p_i=[x_i(T-Ah_i):h_i-D],\qquad q_i=[h_i(T-Ax_i):x_i-D].
```

They are defined since $`T-AD=1`$. By (1),

```math
h_i(h_j-x_i)g_{ij}
=x_i(T-Ah_i)(x_j-D)-(h_i-D)h_j(T-Ax_j)
```

for the original entries of $`G`$, also on the diagonal by substitution. The right side is the determinant of the two projective representatives. Making all values finite by a common projective transformation and scaling rows and columns gives the remaining principal matrix in the form

```math
L_{ij}=(p_i-q_j)/(x_i-h_j)\quad(x_i\ne h_j).
```

At coincident nodes $`p_i=q_j`$ and we use the actual scaled entry as a prescribed derivative. Denote the version with representative entries before compression by $`L^0`$. The only changes are at most two diagonal derivatives. Repeated row nodes have distinct values by invertibility of $`h\mapsto(T-Ah)/(h-D)`$, and likewise for columns.

For a principal submatrix of size $`l`$ its nullity equals the dimension of pairs of polynomials $`P,Q`$ of degree at most $`l-1`$ such that $`H(X,Y)=P(X)-YQ(X)`$ vanishes on all row and column points $`(x_i,p_i),(h_j,q_j)`$ in it, with the additional condition $`H_X+L_{ij}H_Y=0`$ at coincidences. Indeed the column conditions are $`l`$ independent constraints by interpolation at distinct nodes. Their solutions are

```math
(Q,P)=\sum_j z_j(1,q_j)\prod_{\nu\ne j}(X-h_\nu).
```

Values at simple nodes and derivatives at double column nodes recover $`z`$, using the distinct ordinates in each double pair. Substitution at row nodes, differentiating at coincidences, gives exactly $`Lz=0`$ up to nonzero row factors.

Suppose the compressed $`L`$ has nullity at least three. Two solutions satisfy $`P_1Q_2-P_2Q_1=0`$ identically. The determinant has degree at most $`2m-2`$ and $`2m`$ zeros counted with multiplicity, double at coincidences by differentiation and double at repeated abscissas with different ordinates because both pairs vanish there. Thus all pairs are polynomial multiples of one coprime pair. Cancel the two highest allowed multiplier coefficients by a linear combination to obtain a nonzero solution of degree $`d\le m-3`$.

**A common transversal.** In the six-dimensional space of two by three matrices set

```math
E(X,Y)=\begin{pmatrix}1&X&X^2\\Y&XY&X^2Y\end{pmatrix}.
```

For one representative per group take the plane $`U_i`$ spanned by the two endpoint evaluations of $`E`$, or by the evaluation and $`E_X+L^0_{ii}E_Y`$ at a coincidence. These are vector planes. By the interpolation rule for $`L^0`$, any two have direct sum (even in the degree-one coordinates), any three span less than six dimensions and any four span six, since a degree-two annihilator would also be a degree-three one.

There is a plane $`D_*`$ meeting them all in lines. In $`W=U_1\oplus U_2`$ each other plane meets $`W`$ in a line spanned by $`u_i+v_i`$ with nonzero components in the two planes. Their images modulo $`W`$ are pairwise independent by the four-group condition. Applying the three-group condition with $`U_1`$ forces all $`v_i`$ proportional, and similarly for $`u_i`$. These common directions span $`D_*`$. Its intersections give distinct projective points $`t_i`$. For a reversed pair enlarge $`U_i`$ by the two endpoint derivatives prescribed by the cross entries, obtaining a four-space $`W_i`$ by pair nonsingularity. Triple singularity makes every other $`U_l`$ meet $`W_i`$. In fact $`D_*\subset W_i`$, for otherwise each other plane meets $`D_*`$ and $`W_i`$ along distinct lines and lies in their five-dimensional sum, impossible.

**Tracking endpoints.** Write a projective point of $`D_*`$ as a matrix $`M(t)`$ with rows $`a=(a_0,a_1,a_2),b=(b_0,b_1,b_2)`$ linear in homogeneous $`t`$. Call rank-two points regular. At $`t_i`$ a rank-one matrix must be an endpoint or contact point, since the two ordinates differ at distinct nodes and original diagonal derivatives are nonzero. If the whole line had rank one, both rows would satisfy $`w_0w_2=w_1^2`$ identically by evaluation at four points. Thus the line would be on the projective surface parametrized by $`E`$. Its only lines have constant $`X`$, since the degree on a parametrized line is $`2\deg X+\deg Y=1`$. But any abscissa occurs in at most two groups. Regular points therefore exist.

At a regular point the row span cuts the conic in two points counted with multiplicity. Their abscissas and corresponding ordinates solve respectively

```math
\begin{aligned}
f(t,X)&=(a_1-Xa_0)(b_2-Xb_1)-(a_2-Xa_1)(b_1-Xb_0)=0,\\
g(t,Y)&=(b_0-Ya_0)(b_2-Ya_2)-(b_1-Ya_1)^2=0.
\end{aligned}
```

Homogenize at infinity. The first equation tests membership of $`(1,X,X^2)`$ in the span. With distinct roots the two row expansions are unique, and subtracting $`Ya`$ from $`b`$ cancels the corresponding endpoint. Hence the ordinates are distinct and uniquely matched. Near a regular contact write the first row as

```math
c(1,X_1,X_1^2)+e(0,1,X_1+X_2),
```

and the second with coefficients $`C,E'`$. Here $`e\ne0`$ at contact, since otherwise the matrix on the specified tangent would have rank one. For distinct roots

```math
Y_2=E'/e,\qquad Y_1=\frac{E'-(X_2-X_1)C}{e-(X_2-X_1)c}.
```

Thus the divided difference tends to $`(Ce-E'c)/e^2=L^0_{ii}`$.

At most one $`t_i`$ is nonregular. Two would make the line the secant joining their distinct surface points, with both coordinates different because regular points exist. Any other regular $`t_l`$ would then determine that same secant by uniqueness, contradicting disjointness of the planes. Such a regular $`t_l`$ exists by the quadratic minors. Write $`e_0=0`$ or $`1`$ for the number of exceptions. At each exception both equations vanish identically in their second variable.

**Counting zeros.** If $`f`$ generically has a double root, every regular group is a contact. Otherwise remove factors depending on $`t`$ alone and normalize the curve $`f=0`$. It gives one double cover or two single covers of the parameter line. The matched $`Y`$ is rational on each component by the row expansion, using the other quadratic root. Since the two ordinates are generically distinct, this gives a componentwise birational correspondence with the cover from $`g`$. Substituting a generic abscissa or ordinate into the respective equations yields

```math
\sum\deg X\le2-e_0,\qquad \sum\deg Y\le2-e_0 .
```

No $`X`$ is constant on a component, as it would occur at all regular groups, at least three.

The interpolating $`H`$ has at most $`d\deg X+\deg Y`$ zeros on a component where it is not identically zero, by its pole divisor. A regular single group supplies two zeros over $`t_i`$, with a possible loss of one at a changed derivative. Indeed at separate preimages the values vanish. At a branch write $`t-t_i=s^2`$. The divided difference gives $`Y'(0)=L^0_{ii}X'(0)`$ by comparison of $`s,-s`$, so the zero is double for an unchanged derivative.

A regular reversed group supplies two double zeros. Locally write $`M=\sum_{j=1}^2\alpha_j E(X_j,Y_j)`$ with nonzero coefficients. Its derivative belongs to $`W_i`$. The six vectors $`E,E_X,E_Y`$ at the two endpoints are independent. An annihilator $`P-YQ`$ of degree two would force both polynomials to vanish at both nodes, then the two derivative conditions and different ordinates force both multiples of the common quadratic to vanish. Comparing derivatives in this basis gives $`Y'_j`$ equal to the prescribed slope times $`X'_j`$, proving the double zeros.

On an irreducible cover this gives at least $`2m-2-4e_0`$ zeros against an upper bound $`(m-2)(2-e_0)`$. The former is larger, with the case $`m=4,e_0=1`$ using that the exceptional group then loses only two zeros. On a split cover $`e_0=0`$ and each $`X`$ has degree one. Each component gets at least $`m`$ zeros, one per single group and two per reversed group, against at most $`d+2\le m-1`$. Thus $`H`$ vanishes identically everywhere. After cancellation the graph $`Y=R(X)=P/Q`$ has degree $`\deg R\le2-e_0`$ by the degree bounds. It interpolates all regular representatives with the **original** contact derivatives by the divided difference. For $`e_0=0`$ this contradicts quadruple nonsingularity. For $`e_0=1`$ it contradicts pair nonsingularity.

It follows that $`L`$ has nullity at most two, giving at most four after restoring $`a,b`$, or all but at most one group are contacts. In the latter case remove the exceptional group of at most two indices from the compressed $`B_0+J`$. By (1) the remaining matrix is

```math
\mathop{\mathrm{diag}}\nolimits(d_i)+(1/x_i)_i(x_i)_i^T+J
```

with $`d_i=-2`$ except at at most two compressed repetitions. Kernel coordinates with $`d_i\ne0`$ are determined by $`\sum z_j,\sum x_jz_j`$. The others are determined by those same sums since the remaining $`x_i`$ are distinct. Thus nullity is at most two and restoring the exception gives at most four. This completes the contradiction and proves $`\mathop{\mathrm{rank}}\nolimits_+N=n`$.

**Induction.** GPS Proposition 3.3 gives rectangle covering number twelve for $`\Delta_{6,3}`$, a support bound for every realization. In a nonnegative rank-one decomposition, all terms used by one facet row vanish on the columns of that facet, which contain its own slack matrix on restriction to the corresponding other rows. Moreover a row using a single term owns it exclusively, since its support is contained in no other row support.

For $`k=3,n\ge7`$ each $`F_i`$ is of type $`\Delta_{n-1,3}`$. Inductively it requires $`2n-2`$ terms, so a total of at most $`2n-1`$ would force each $`F_i`$ to own one term, leaving fewer than $`n`$ for $`N`$. Complementation gives $`k=n-3`$. In the interior range both types of facets satisfy induction, forcing all $`2n`$ rows to own separate terms. The row count gives the matching upper bound.
