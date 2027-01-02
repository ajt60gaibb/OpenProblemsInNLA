# TR-52 — Fixed-degree recovery of fourth-order tensors

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For each fixed $`0<\epsilon<1`$, can one recover all summands of a generic real order-four side-$`n`$ tensor of CP rank $`r=\lfloor(1-\epsilon)n^2\rfloor`$ in polynomial time in the exact linear algebra model? The factors in all four modes are independently generic in the Zariski sense.

**Source.** Kothari, Moitra and Wein (2024), §2.4, third bullet. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

## Proposed solution

**Answer and scope.** For fixed $`\epsilon>0`$ and sufficiently large $`n`$ a deterministic algorithm takes $`n^{O_\epsilon(1)}`$ exact operations and eigendecompositions. A literal requirement for every size has an exception below. We use higher powers to go beyond the quadratic method studied by [Dastidar, Weicht and Wein](https://arxiv.org/abs/2504.17947).

**The dimension needed.** Work first over $`\mathbb C`$. For spaces $`A,B`$ of dimension $`n`$ let $`W`$ be spanned by $`r`$ generic rank-one matrices $`w_i=a_i\otimes b_i`$. Write $`R_{u,v}`$ for polynomials in $`x\in A,y\in B`$ of bidegree $`(u,v)`$. We prove for some $`D\ge2`$ depending only on $`\epsilon`$ that

```math
\dim R_{D,D}/(W^\perp R_{D-1,D-1})=r. \tag{1}
```

Here $`W^\perp`$ is a space of bilinear forms and products denote linear span. The dual of the quotient is

```math
\mathcal K_D=W^{\otimes D}\cap
\left(\mathop{\mathrm{Sym}}\nolimits^D A\otimes\mathop{\mathrm{Sym}}\nolimits^D B\right).
```

Indeed annihilation by the products means contraction in one paired position with every element of $`W^\perp`$ vanishes. Separate symmetry gives this in all paired positions, equivalent to membership in $`W^{\otimes D}`$ by choosing a complement. The independent powers $`w_i^{\otimes D}`$ lie in the intersection when the $`w_i`$ are independent. It suffices to attain equality at one independent configuration, since a basis of $`W^\perp`$ is locally rational and maximal rank of the multiplication map is open.

**One fixed block.** Choose $`b\ge\max(3,8/\epsilon)`$ integral and $`r_0=(b-1)^2`$. In dimension $`b`$ on each side let $`W_0`$ be spanned by $`u\le r_0`$ generic rank-one matrices. Its projectivization meets the Segre variety in precisely the specified $`u`$ reduced points for $`u>0`$.

Indeed a combination on support $`s\ge2`$ is $`U\mathop{\mathrm{diag}}\nolimits(z)V^T`$ with all coefficients nonzero and $`U,V`$ of size $`b\times s`$. For $`s< b`$ it has rank $`s`$ generically for all such coefficients. For $`s\ge b`$ and fixed full-row-rank $`U`$ and fixed $`[z]`$, the map in $`V`$ is onto. Rank at most one imposes codimension $`(b-1)^2>s-1`$, excluding such combinations even after varying $`[z]`$ by the incidence dimension bound. There are finitely many supports. This also proves independence. At $`a_i\otimes b_i`$ the quotient by the affine tangent space is

```math
(A_0/\langle a_i\rangle)\otimes(B_0/\langle b_i\rangle)
```

of dimension $`r_0`$. The other $`u-1`$ products have generically independent images, as seen by choosing distinct coordinate products there. The projective intersection has zero tangent space, so each local ring is reduced by Nakayama's lemma.

The homogeneous coordinate ring of the Segre variety is the diagonal ring $`\bigoplus_j R_{j,j}`$. Cutting by $`W_0^\perp`$ gives Hilbert polynomial $`u`$, so (1) holds for this block with right side $`u`$ in all sufficiently high degrees. Saturation only changes finitely many graded pieces. The empty block is immediate.

**Two blocks sharing a variable.** Consider independent blocks in $`A_0\otimes B_1`$ and $`A_0\otimes B_2`$. Their finite lists of first-factor lines are disjoint generically. Write their annihilator equations as $`L_i(x)y_i=0`$, with $`b`$ columns in each $`L_i`$. All maximal minors of the two matrices taken together have only the origin as a common zero in $`x`$. By the Nullstellensatz their ideal contains every homogeneous $`x`$ polynomial of sufficiently large degree $`L`$ and higher. Each minor times any coordinate of the corresponding $`y_i`$ belongs to the bilinear ideal by the adjugate identity. Hence a monomial of degree at least $`L`$ in this $`x`$ block using at least one variable from each $`y`$ block vanishes modulo that ideal. The same holds with the two sides exchanged.

Both this threshold and the single-block Hilbert threshold can be chosen uniformly for generic data. Apply the arguments over the algebraic closure of the field of rational functions in the factor entries and take maxima over finitely many allowed block counts. In each required degree the resulting rank conditions hold on a nonempty open set.

**Many blocks.** Let $`t=b^2`$. Take $`t`$ blocks on each side, with $`u_{ij}\le r_0`$ products in block pair $`(i,j)`$. Generically every monomial using one variable from each of the $`2t`$ blocks belongs to the bilinear ideal. To prove this open rank condition, in each pair independently choose $`u_{ij}`$ distinct coordinate products uniformly among $`b^2`$ to span its space. The omitted products generate the ideal. A given monomial survives only if all $`t^2`$ prescribed products are chosen. The expected number surviving is at most

```math
b^{2t}(1-1/b)^{2t^2}\le\exp(2t\log b-2t^2/b)<1.
```

Thus a specialization exists with none surviving and with independent generators in each pair.

**Assembly.** Partition each side into $`M=\lfloor n/b\rfloor`$ blocks of size $`b`$ plus a remainder. Eventually $`M^2r_0\ge(1-\epsilon)n^2`$, so distribute the $`r`$ products among pairs with $`u_{ij}\le r_0`$, supported solely in their pair. Impose the one-block, two-block and many-block open conditions for all relevant choices. They hold simultaneously since the block parameter space is irreducible and there are finitely many conditions for each $`n`$.

Take $`D\ge\max(2,tL)`$ large enough for the single-block Hilbert calculations. The annihilator equations include every product involving a remainder coordinate. For any surviving monomial of bidegree $`(D,D)`$ let $`I,J`$ be the sets of used blocks. If each has size at least $`t`$, the many-block argument eliminates the monomial. If $`|I|< t`$, some first block has degree at least $`L`$. The two-block argument eliminates the monomial if $`|J|\ge2`$. If $`|J|=1`$ and $`|I|\ge2`$, use that argument in reverse. The case $`|J|< t`$ is symmetric. Thus only single-pair monomials remain. Their total contribution is at most $`\sum u_{ij}=r`$. All eliminations are in the ideal generated in bidegree $`(1,1)`$, so its part here is precisely $`W^\perp R_{D-1,D-1}`$. This proves (1).

**Algorithm.** The open conditions apply also to generic real input. Flattening modes one and two against three and four gives a matrix with column space $`W`$ since both lists of products are independent. Compute $`\mathcal K_D`$ by linear algebra. By (1) it is the span of $`w_i^{\otimes D}`$. Contract its basis with every coordinate functional on the last $`D-2`$ positions and take the span. This gives exactly the span of $`w_i^{\otimes2}`$ since each $`w_i`$ has a nonzero entry.

In coordinates of $`W`$ this space consists of $`Z\mathop{\mathrm{diag}}\nolimits(h)Z^T`$ where the columns of the unknown invertible $`Z`$ represent the $`w_i`$. From a computed basis $`H_j`$ form $`H(t)=\sum_{j=1}^r t^{j-1}H_j`$. The corresponding diagonal coefficients are independent polynomials of degree at most $`r-1`$. Thus some integer $`0\le t_0\le r(r-1)`$ makes $`H(t_0)`$ invertible. Some integer $`0\le t\le(r-1)\binom r2`$ makes $`H(t)H(t_0)^{-1}`$ have distinct eigenvalues by counting zeros of pairwise differences of the normalized coefficients. The eigenlines recover the columns of $`Z`$. Take any representatives in $`W`$ and solve for the opposite factors linearly in the flattened tensor. Scaling cancels in each recovered summand.

One can try $`D=2,3,\ldots`$ until the intersection has dimension $`r`$. The argument bounds the stopping degree independently of $`n`$. All arrays and trial counts are therefore polynomial for fixed $`\epsilon`$.

**Small sizes.** For $`n=2,\epsilon=1/4`$ one has $`r=3`$. In each mode the three generic lines can be taken by a basis change to the coordinate lines and their sum line. The sum map on three nonzero rank-one cones has domain dimension fifteen. The first two tangent spaces span the ten coordinates indexed by subsets of $`[4]`$ of sizes zero, one, three and four, where a subset records the positions using the second coordinate. On the remaining six coordinates the third tangent gives functions $`c+\sum_{i\in S}u_i`$ on pairs $`S`$, of dimension at most four. Generic differential rank is thus at most fourteen, giving positive-dimensional real local fibers by constant rank. The flattening generically has rank three, so this is genuine nonuniqueness at the stated CP rank.
