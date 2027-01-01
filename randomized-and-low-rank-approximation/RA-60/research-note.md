# RA-60 — A sharp connectivity bound for bipartite rigidity

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For integers $`a,b\ge1`$, take any $`2ab`$-vertex-connected bipartite graph with parts $`X,Y`$. Form one row per edge $`xy`$ with a generic $`b`$-vector $`q_y`$ in block $`x`$, a generic $`a`$-vector $`p_x`$ in block $`y`$ and zeros elsewhere. Must the rank be $`b|X|+a|Y|-ab`$?

**Source.** Garamvölgyi et al. (2025), Conj. 8.3. [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

## Proposed solution

The kernel equations are $`q_y^\top z_x+p_x^\top w_y=0`$ on edges. The obvious solutions

```math
 z_x=-A^\top p_x,\qquad w_y=Aq_y,\qquad A\in\mathbb R^{a\times b}
```

have dimension $`ab`$. We show they exhaust the kernel. Choose the input coordinates algebraically independent over $`\mathbb Q`$, which suffices for generic rank.

**An agreement lemma.** Suppose distinct linear maps $`B_j:\mathbb R^a\to\mathbb R^b`$ agree on shared vectors from a jointly generic family $`(p_i)_i`$ indexed by their sets $`I_j`$. If $`t_i`$ sets contain $`i`$, the agreements have rank $`b\sum_i(t_i-1)_+`$ as linear equations on the maps. Here $`x_+=\max(x,0)`$.

To prove this, let $`P=(p_i)_i`$, let $`U_j`$ be the coordinate space supported on $`I_j`$ and set $`L_j=U_j\cap\ker P`$. These spaces $`L_j`$ have direct sum. Otherwise, over the rational function field $`\mathbb Q(P)`$, take a shortest relation $`\sum_{j\in J}u_j=0`$ with $`0\ne u_j\in L_j`$. This is the only relation on these vectors up to scale, since a second could eliminate a term. Differentiate their rational coordinates in a direction $`D`$ to get

```math
 \dot u_j\in U_j,\quad P\dot u_j=-D u_j,\quad \sum_{j\in J}\dot u_j=0.
```

Given $`v_j\in U_j`$ with $`P\sum_{j\in J}v_j=0`$, we can prescribe $`-Du_j=Pv_j`$ simultaneously because the sole relation is respected. Then $`v_j-\dot u_j\in L_j`$, proving

```math
 \left(\sum_{j\in J}U_j\right)\cap\ker P=\sum_{j\in J}L_j.
```

The equality remains true over the reals. On the union of these supports, the assignment $`e_i\mapsto B_jp_i`$ is well defined and annihilates each $`L_j`$, hence factors through $`P`$. Every $`I_j`$ in the relation spans the input space since $`L_j\ne0`$. This forces all those $`B_j`$ to be equal, a contradiction. Finally, for each output coordinate compare each map at a shared index to one chosen reference map there. A dependence among these differences would give coefficient vectors $`u_j\in L_j`$ summing to zero. Directness forces them all to vanish, and the nonreference coefficients recover the entire dependence. This proves the lemma.

For $`a=1`$ group the vertices $`x`$ by their common row $`A_j=-z_x^\top/p_x`$. If there are $`s\ge2`$ groups, each meets at least $`2b`$ vertices of $`Y`$ shared with other groups, since removing those vertices separates the group. At a shared $`y`$ all incident groups satisfy $`A_jq_y=w_y`$. The lemma gives at least $`\sum_{t_y\ge2}t_y/2\ge bs`$ independent equations on $`bs`$ entries, impossible since equal rows always solve the agreements. Thus there is one group, as required. The other case with one parameter equal to one follows by symmetry.

**An ordering estimate.** Suppose $`a,b\ge2`$ and put $`h=2ab`$. Independently select each $`x`$ with probability $`1/b`$ and each $`y`$ with probability $`1/a`$. Place selected vertices first in uniform order. Put the remaining vertices in two blocks, mixing the orders of the parts independently of the selections so that $`\Pr(y\prec x)=1/2`$ for every pair. This is possible since the two extreme probabilities are $`(1-1/(2b))/a`$ and $`1-(1-1/(2a))/b`$, bracketing $`1/2`$.

Fix $`x`$ and $`h`$ vertices of $`Y`$ carrying vectors of rank at least $`b+1`$ with every $`b`$ independent. We claim that the expected rank preceding $`x`$ is at least $`b`$. The preceding subset is uniform given its size $`s`$, and $`\mathbb E s=h/2`$. For $`s\ge b`$ choose first a uniform $`b`$-subset. At least one remaining vector lies outside its span and is added with probability $`(s-b)/(h-b)`$. Thus with $`D=\mathbb E(b-s)_+`$ the expected rank is at least

```math
 b-D+\frac{h/2-b+D}{h-b}.
```

It suffices that $`D\le G_{a,b}=(a-1)b/((2a-1)b-1)`$. Write $`F(u)=\mathbb E(b-\mathrm{Bin}(h,u))_+`$. Assign independent uniform times to selected vertices. Conditional on $`x`$ being selected at time $`t`$, the count has law $`\mathrm{Bin}(h,t/a)`$. Otherwise at least all selected neighbors precede it. Hence

```math
 D\le\frac ab\int_0^{1/a} F(u)\,du+(1-1/b)F(1/a)
 \le\frac{b+1}{4b}+(1-1/b)F(1/a).
```

Here the integral of each binomial mass over the full unit interval is $`1/(h+1)`$. By convexity one may replace each Bernoulli variable by an independent Poisson variable of the same mean to bound the shortfall above. Indeed, the secant through 0 and 1 lies below a convex function at all nonnegative integers. Thus

```math
 F(1/a)\le J_b=e^{-2b}\sum_{i=0}^{b-1}(b-i)(2b)^i/i!.
```

For $`a=2`$ and $`b=2,3`$ use the exact values $`5/128,93/4096`$ instead. For clarity, the following bounds follow by substitution using $`e>271/100`$ and monotonicity of $`G_{a,b}`$ in $`a`$.

```math
\begin{array}{c|c|c|c}
 b & a & 1000D\ \text{at most} & G_{a,b}\ \text{at least}\\ \hline
 2&2&395&2/5\\
 3&2&349&3/8\\
 2&\ge3&431&4/9\\
 3&\ge3&389&3/7\\
 4&\ge2&359&4/11\\
 5&\ge2&336&5/14\\
 6&\ge2&319&6/17
\end{array}
```

For $`b\ge7`$ the mass at $`b-j`$ is at most $`2^{-j}`$ times the mass at $`b`$. Thus $`J_b\le 2e^{-2b}(2b)^b/b!`$, whose successive ratio is less than $`2/e`$. Consequently $`D\le2/7+2(100/271)^{14}14^7/7!<1/3< G_{a,b}`$. This proves the estimate, also with the sides interchanged.

**Counting the kernel.** Let $`m`$ be its dimension. In a basis over $`\mathbb Q(p,q)`$ take solution coefficients algebraically independent over that field. Since the coefficients are recoverable by linear algebra,

```math
 \mathrm{trdeg}_{\mathbb Q}\mathbb Q(p,q,z,w)=a|X|+b|Y|+m.
```

Count transcendence degree incrementally, subtracting the input dimension of each vertex when its input is introduced. The total excess is $`m`$. For each $`A`$ let $`V_A`$ contain all vertices satisfying the displayed solution formula for that $`A`$. Keep the family $`\mathcal A`$ with $`|V_A|\ge h`$. It is finite since each such $`A`$ is determined on a basis on at least one side. If a set covers all vertices, $`m\le ab`$ as desired. Suppose all sets are proper.

Let $`t_v`$ count memberships and call vertices with $`t_v\ge2`$ shared. Introduce their inputs, then all kept matrices, which also determine the shared outputs. Put $`C_X=\sum_{x}(t_x-1)_+`$ and define $`C_Y`$ likewise. The agreement lemma applied separately to the maps $`-A^\top`$ and $`A`$ gives a combined constraint rank at least

```math
 \max(bC_X,aC_Y)\ge C_X+C_Y\ge\tfrac12\sum_{t_v\ge2}t_v.
```

The excess so far is at most $`ab|\mathcal A|-\frac12\sum_{t_v\ge2}t_v`$. Introduce the remaining inputs and outputs in the random order above, skipping shared vertices.

* If $`t_x=1`$, the output is determined by the input and the unique matrix $`A`$. For a fixed neighbor $`y`$ outside $`V_A`$, if one exists, the equation $`p_x^\top(w_y-Aq_y)=0`$ saves a further dimension whenever $`y`$ is already known, since its coefficient is nonzero. This happens with probability at least $`1/2`$. The same holds on the other side.
* If $`t_x=0`$, the columns $`(w_y,q_y)`$ at its neighbors have rank at least $`b+1`$. Otherwise the $`q_y`$ span and $`w_y=Aq_y`$ throughout the neighborhood, forcing $`z_x=-A^\top p_x`$ and a kept set by minimum degree. Fix $`h`$ neighbors retaining rank at least $`b+1`$. The already known columns impose their rank in linear equations on $`(p_x,z_x)`$. By the ordering estimate this rank has expectation at least $`b`$, so the expected excess is nonpositive. The argument for $`y`$ interchanges the parts.

These are field-degree bounds for every order of a fixed solution, so the choice of witnesses may use the full solution. Each proper $`V_A`$ has at least $`h`$ vertices with neighbors outside, since removing fewer would leave a nonempty interior separated from the exterior. If $`B`$ counts such boundary vertices having exactly one membership, then $`B+\sum_{t_v\ge2}t_v\ge h|\mathcal A|`$. Taking expectations gives $`m\le(ab-h/2)|\mathcal A|=0`$, contradicting the obvious solutions. This proves the rank formula.
