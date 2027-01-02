# TR-40 — Real singular vector tuples in every format

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every format $`n_1\times\cdots\times n_d`$, does there exist a real tensor with exactly the generic complex number of simple projective singular vector tuples, all real? In each mode the contraction against the other vectors must be proportional to that mode’s vector.

**Source.** Gesmundo (2023), Problem 12. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

## Proposed solution

**Answer.** Yes, even with strictly positive entries. The argument first realizes affine critical points on nested coordinate sections. A second scaling then produces distinct nondegenerate critical points on products of spheres.

**Counting target.** Write $`A_i=n_i-1`$. For multi-indices $`0\le a\le A`$ put

```math
D(a)=[x^a]\prod_i\Big(\sum_{j\ne i}x_j\Big)^{a_i},
\qquad M(a)=\frac{|a|!}{\prod_i a_i!}.
```

The [Friedland–Ottaviani formula](https://arxiv.org/abs/1210.8316) gives the generic complex count

```math
N(A)=[x^A]\prod_i\sum_{a_i=0}^{A_i}
x_i^{A_i-a_i}\Big(\sum_{j\ne i}x_j\Big)^{a_i}
=\sum_{a\le A}D(a).
```

Modes of dimension one can simply be suppressed, and the one-mode count is one. Expanding each power using $`\sum_jx_j-x_i`$ gives

```math
D(a)=\sum_{b\le a}(-1)^{|a|-|b|}\Big(\prod_i\binom{a_i}{b_i}\Big)M(b). \tag{1}
```

**A regular triangulation.** Let $`P(a)=\prod_i\Delta_{a_i}`$ be a product of standard simplices. Order each factor's vertices and let $`o`$ be the corner of first vertices. Order product vertices lexicographically with the last mode most significant. Begin with one simplex. When adding a factor with ordered vertices $`w_0,\ldots,w_k`$ to an old maximal simplex with product-ordered vertices $`v_0,\ldots,v_m`$, take all paths

```math
(0,k)\longrightarrow(m,0)
```

incrementing the first index or decrementing the second. Each path gives a simplex of vertices $`(v_i,w_j)`$. This rule restricts to every product face, since the retained rows and columns give monotone subpaths and any path on a subrectangle extends by inserting omitted steps. Step differences are successive differences of old or new vertices, together a lattice basis by induction. Hence all simplices are unimodular and the total count is $`M(a)`$ by multiplying path counts.

For regularity start at height zero. Choose an affine integer-valued function $`L`$ strictly increasing on old product vertices by positional encoding of their ranks. Replace each height by

```math
h'(v,w_j)=h(v)+\eta L(v)j
```

with sufficiently small positive rational $`\eta`$. On a fixed path solve $`u_i+z_j=L(v_i)j`$ successively. If the step from $`j`$ to $`j-1`$ is in row $`i_j`$, then $`z_j-z_{j-1}=L(v_{i_j})`$. In row $`i`$ the successive differences of $`L(v_i)j-z_j`$ are $`L(v_i)-L(v_{i_j})`$, nondecreasing in $`j`$, so the minimum is precisely on the path. Extend $`u_i+z_j`$ affinely on the two simplices and add $`\eta`$ times that function to the old lower support. Strict inequalities outside the old simplex persist. Every path simplex is therefore a lower face with strict inequality off its vertices. These faces have disjoint interiors and their volumes sum to the product volume by the count above, proving the triangulation claim. Clear denominators to use integral heights.

**The corner condition.** For every maximal simplex let $`\alpha_i`$ be the affine barycentric coordinates of $`o`$ in product order, possibly signed. We prove inductively that all nonempty prefix sums are positive and that a zero coefficient has its opposite facet in the product boundary. Both hold in one factor.

For the old simplex write $`P_s=\sum_{i< s}\alpha_i`$. In path order the new prefix sums start at zero and end at one. Immediately before a step incrementing row $`i`$ the accumulated sum through the current vertex is $`P_{i+1}`$, since all earlier rows including $`i`$ are completed. Immediately before a step decrementing the column it is zero, since completed columns exclude $`w_0`$. This follows by projection onto each simplex. To restore product order, reverse the order of the column groups, keeping internal order. The last path group goes from zero to one, each other group from zero to zero, and internal partial sums are positive. Hence all nonempty product-order prefixes are positive.

In path order every coefficient is a difference of consecutive prefix sums. At a change of step type it is nonzero. Between two column changes, or initially before a column change, a zero occurs at the only vertex of its column, hence opposite a boundary facet. Between row changes, or finally after a row change, a zero is an old zero coefficient at the only vertex of its row, and induction applies. Other end coefficients are positive. A point factor requires no change.

Exactly $`D(a)`$ maximal simplices have no zero coefficient. Indeed sum $`\sum_{S}(-1)^{|S|}`$ over subsets of the zero vertices of each simplex. Deleting $`r`$ chosen vertices leaves a maximal simplex of a codimension-$`r`$ product face containing $`o`$. The opposite facets lie in distinct supporting hyperplanes through $`o`$, each omitting one nonfirst factor vertex. Conversely take any maximal simplex $`\tau`$ on such a product face. In any containing full simplex all coefficients outside $`\tau`$ vanish because $`o\in\mathop{\mathrm{aff}}\nolimits\tau`$. That containing simplex is unique, since all its facets containing $`\tau`$ lie in the product boundary and its other inequalities are strict near a relative interior point of $`\tau`$. It therefore occupies the whole product locally there. Grouping the signed sum by faces gives (1), since a face of type $`P(b)`$ has $`M(b)`$ maximal simplices and there are $`\prod_i\binom{a_i}{b_i}`$ such faces through $`o`$.

**Affine sections.** Order each mode $`A_i,A_i-1,\ldots,0`$ and choose one integral height function $`h`$ for $`P(A)`$. Assign entry $`t^{h(J)}`$ to index $`J`$. In each section retain indices $`0,\ldots,a_i`$ and fix coordinate $`a_i`$ to one. Identifying that first retained vertex with the origin in each factor leaves the polynomial

```math
f_{a,t}(x)=\sum_{v\in\mathop{\mathrm{Vert}}\nolimits P(a)}t^{h(v)}x^v,\qquad o=0 .
```

For each of the $`D(a)`$ simplices $`\sigma`$ with no zero coefficient, take its lower supporting function $`\lambda+\langle b,v\rangle`$. Substitute $`x_j=t^{-b_j}y_j`$ and multiply by $`t^{-\lambda}`$. Unimodularity makes $`b,\lambda`$ integral. The limit at zero is $`g(y)=\sum_{v\in\sigma} y^v`$, with all other terms carrying positive integral powers of $`t`$.

Choose one vertex $`v_0`$. The equations $`y^{v-v_0}=\alpha_v/\alpha_{v_0}`$ for the others have a unique solution in the real torus because the differences form a lattice basis with an integral monomial inverse. Thus $`y^v=c\alpha_v`$ for nonzero $`c`$. We have $`g(y)=c`$ and all logarithmic derivatives $`y_j\partial_jg`$ vanish. The logarithmic Hessian is $`c\sum_v\alpha_v vv^T`$, nonsingular because

```math
\sum_v\alpha_v\binom{1}{v}(1,v^T)=
\begin{pmatrix}1&0\\0&\sum_v\alpha_v vv^T\end{pmatrix}
```

is a congruence of an invertible diagonal matrix by an invertible matrix. At a critical point the ordinary Hessian differs only by invertible diagonal factors. For zero free variables use the nonzero constant value.

The implicit function theorem continues these real nondegenerate points with nonzero values for small positive $`t`$. Distinct simplices have different slopes by strict lower support, so some rescaled coordinate has different order and the points remain distinct. There are finitely many sections and simplices, so fix one common $`t`$.

**From sections to spheres.** Now multiply entry $`J`$ by $`\delta^{\sum_i j_i}`$. For each $`a`$ parametrize the unit vectors by positive normalization of

```math
(\delta^{a_i}x_{i0},\delta^{a_i-1}x_{i1},\ldots,\delta x_{i,a_i-1},
1,u_{i,a_i+1},\ldots,u_{i,A_i}).
```

Divide the multilinear form by $`\delta^{|a|}`$. It extends smoothly to $`\delta=0`$ with limit $`f_{a,t}(x)\prod_i(1+\|u_i\|^2)^{-1/2}`$. At the selected critical points with $`u=0`$ the additional Hessian block is minus the nonzero critical value times the identity and mixed derivatives vanish. Thus the points persist for small positive $`\delta`$. Within each section their scaled limits separate them, and different sections approach different tuples of coordinate axes. The positive pivot coordinate in each mode removes sign duplication.

Stationarity means each contraction has zero tangent projection, precisely the projective singular tuple equation. Locally at these real points the complex bilinear quadratic forms can also be normalized to one. Thus the nonsingular Hessians give simple complex projective solutions. We have obtained $`N(A)`$ distinct real simple solutions. A sufficiently small generic real perturbation preserves them and entrywise positivity. Such perturbations exist by Zariski density of every nonempty real open set. At a generic tensor the total complex count is exactly $`N(A)`$, so there are no additional solutions.
