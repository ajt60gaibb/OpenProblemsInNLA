# RA-24 — Sparse approximation by reusing Gaussian probes

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`0<\varepsilon<1`$. Let $`s`$ be the least integer for which repeatedly deleting any row or column containing at most $`s`$ remaining ones clears a given binary $`m\times n`$ mask. Can a polynomial-time randomized algorithm, given the mask, use $`O(s/\varepsilon)`$ nonadaptive products with $`A,A^\top`$ to output a supported matrix whose Frobenius error is at most $`1+\varepsilon`$ times the best supported error with probability $`0.9`$ for every real $`A`$?

**Source.** Musco & Ramesh (2026), Thms. 2–3 and §5. [arXiv 2606.12179](https://arxiv.org/abs/2606.12179).

## Proposed solution

Yes. In fact the same Gaussian products work at all stages of the deletion order. We use exact real arithmetic.

**Decoder.** The case $`s=0`$ is immediate. Otherwise number the vertices of the bipartite mask graph in deletion order, with edge set $`E`$. The later neighbors $`N_v`$ of each vertex $`v`$ number at most $`s`$. Assign independent standard Gaussian vectors $`x_v\in\mathbb R^t`$ to all vertices, with $`t=\lceil10000s/\varepsilon\rceil`$. Observe

```math
y_v=\sum_{w\text{ on the opposite side}}a_{vw}x_w
```

using $`t`$ products in each direction, where $`a_{vw}`$ is the entry indexed by the unordered row-column pair. In reverse order define $`F_v:\mathbb R^t\to\mathbb R^E`$ to be the linear map of least Frobenius norm satisfying

```math
F_vx_w=e_{vw}-F_wx_v\qquad(w\in N_v)
```

for edge coordinate vectors $`e_{vw}`$. The design columns are almost surely independent, so each step is an ordinary polynomial-time linear solve. The rows of $`F_v`$ lie in the span of those columns, and $`F_v`$ depends only on vectors with index at least $`v`$, affinely on $`x_v`$. Return $`\hat a=\sum_v F_vy_v`$ on the mask, zero elsewhere. All on-mask contributions are exact. Thus

```math
\hat a-a_E=\sum_{vb\notin E}a_{vb}\xi_{vb},\qquad
\xi_{vb}=F_vx_b+F_bx_v,
```

summing over off-mask row-column pairs once each. Under $`x_v\mapsto\sigma_v x_v`$ for signs $`\sigma_v`$, the maps transform as $`F_v\mapsto\sigma_v D F_v`$ with $`D_{ij,ij}=\sigma_i\sigma_j`$ on edges, by the defining constraints and uniqueness. Thus $`\xi_{vb}\mapsto\sigma_v\sigma_b D\xi_{vb}`$. Distinct off-mask pairs have zero expected inner product by flipping a sign present in only one pair, once square integrability is proved.

**Interpolation estimate.** For a standard Gaussian $`x\in\mathbb R^t`$, a fixed orthogonal projector $`P`$ of rank $`d>2`$ and any affine vector function $`\phi`$,

```math
\mathbb E\frac{\|\phi(x)\|^2}{\|Px\|^2}\le\frac{\mathbb E\|\phi(x)\|^2}{d-2},\qquad
\mathbb E\frac{\|x\|^2\|\phi(x)\|^2}{\|Px\|^2}
\le\frac{t\mathbb E\|\phi(x)\|^2}{d-2}.
```

In coordinates diagonalizing $`P`$, sign symmetry removes cross terms. For a constant, a coordinate in the range, and one in the kernel, the corresponding multipliers from chi-square moments are $`1/(d-2),1/d,1/(d-2)`$ in the first expectation and $`(t-2)/(d-2),t/d,t/(d-2)`$ in the second.

For fixed $`v`$ interpolate $`Ux_w=z_w`$ for $`w\in N_v`$ in decreasing order, where $`z_w`$ depends only on $`x_v`$ and vectors of index at least $`w`$ and is affine in $`x_w`$. Let $`U`$ be the current minimum-norm map and $`P`$ the projector orthogonal to the previously used design columns. The new map is

```math
U'=U+(z_w-Ux_w)(Px_w)^\top/\|Px_w\|^2.
```

The increment has rows orthogonal to those of $`U`$. Conditional on $`x_v`$ and all later vectors than $`w`$, both $`U,P`$ are fixed and $`x_w`$ remains standard Gaussian. Using the first estimate and the squared triangle bound gives

```math
\mathbb E\|U'\|_F^2\le(1+a)\mathbb E\|U\|_F^2+a\mathbb E\|z_w\|^2,
\qquad a=2/(t-s-2).
```

Starting at zero, the final bound is $`\delta\max_w\mathbb E\|z_w\|^2`$ with $`\delta=8s/t\le1/4`$, since $`(1+a)^s-1\le\delta`$. A common nonnegative weight fixed under each conditioning may be inserted into all expectations. Initial zero targets leave the map zero.

For the original constraints, $`F_w`$ is independent of $`x_v`$, giving $`\mathbb E\|z_w\|^2=1+\mathbb E\|F_w\|_F^2`$. Reverse induction gives finiteness and

```math
\max_v\mathbb E\|F_v\|_F^2\le\delta/(1-\delta)\le4\delta/3.
```

This also holds after deleting edges.

**Dependence on one vertex.** Isolate vertex $`b`$ by deleting its incident edges, retaining the order and padding the new maps $`F_v^-`$ with zero output coordinates. They do not depend on $`x_b`$. Put $`\Delta_v=F_v-F_v^-`$, zero for $`v>b`$. For $`v< b`$ write $`\Delta_v=L_v+C_v`$. Here $`L_v`$ interpolates on the original $`N_v`$ with least norm, taking targets $`-\Delta_wx_v`$ for $`w\ne b`$ and zero for $`w=b`$. If $`b\notin N_v`$ take $`C_v=0`$. Otherwise put

```math
C_v=(e_{vb}-F_bx_v-F_v^-x_b)(Px_b)^\top/\|Px_b\|^2
```

with $`P`$ projecting off the span of all other design columns of $`v`$. This decomposition follows by matching values on every design column and noting that all rows lie in their span.

Set $`D_b=\max_{v< b}\mathbb E[\|x_b\|^2\|\Delta_v\|_F^2]`$, with empty maximum zero. All targets for $`L_v`$ with $`w\ge b`$ vanish. At subsequent steps $`\|x_b\|^2`$ is fixed in the conditioning, and $`x_v`$ is independent of $`(\Delta_w,x_b)`$ for $`v< w< b`$. The weighted interpolation estimate gives

```math
\mathbb E[\|x_b\|^2\|L_v\|_F^2]\le\delta D_b.
```

In $`C_v`$ the parenthesized residual is affine in $`x_b`$ given all other vectors. Its unconditional second moment is at most $`3(1+1/3+1/3)=5`$ by independence of $`F_b,x_v`$ and of $`F_v^-,x_b`$. The second projection estimate bounds $`\mathbb E[\|x_b\|^2\|C_v\|_F^2]`$ by $`5t/(t-s-2)\le10`$. Finiteness follows by descending induction since only later differences enter $`L_v`$. Thus $`D_b\le2\delta D_b+20\le D_b/2+20`$, so $`D_b\le40`$.

For an off-mask pair $`v< b`$ the direct term $`C_v`$ vanishes. Hence

```math
\mathbb E\|F_vx_b\|^2\le2(4\delta/3+40\delta)\le84\delta,
\qquad \mathbb E\|F_bx_v\|^2\le2\delta.
```

Consequently $`\mathbb E\|\xi_{vb}\|^2\le172\delta`$. For off-mask squared mass $`D`$, sign cancellation gives $`\mathbb E\|\hat a-a_E\|^2\le1376(s/t)D`$. Recovery is exact for $`D=0`$. Otherwise Markov's inequality makes the probability of exceeding $`2\varepsilon D`$ less than $`0.1`$, and $`1+2\varepsilon\le(1+\varepsilon)^2`$. If $`t`$ exceeds a matrix dimension one may simply recover the matrix by basis queries.
