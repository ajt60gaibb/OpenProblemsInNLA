# RA-70 — A separation for quantum hypergraph sparsification

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a nonnegatively weighted hypergraph on $`n`$ vertices with $`m`$ edges of size at most $`r`$, put

```math
H_E(x)=\sum_{e\in E}f_e(x),\qquad
f_e(x)=w_e\max_{u,v\in e}(x_u-x_v)^2 .
```

In the weighted incidence oracle and QRAM model, must producing a reweighted subfamily of $`\widetilde O(n/\varepsilon^2)`$ edges that preserves $`H_E`$ within $`1\pm\varepsilon`$ for every $`x`$, with success probability $`2/3`$, take worst-case quantum time $`\widetilde\Omega(r\sqrt{mn}/\varepsilon)`$ throughout $`\sqrt{n/m}\le\varepsilon\le1/\sqrt r`$?

**Source.** [Liu, Gao, Ji and Ying, *Quantum Speedup for Hypergraph Sparsification*](https://arxiv.org/abs/2505.01763), §§2, 4 and 6. The argument uses the star construction of their Appendix B and the chaining approach of [Jambulapati, Liu and Sidford](https://arxiv.org/abs/2209.10539). The [support bound of Liu and Zhang](https://arxiv.org/abs/2607.09074) concerns existence.

## Proposed solution

No, if the lower bound is required uniformly over the stated parameters. Let $`n`$ run through sufficiently large powers of four and fix

```math
m=n^3,\qquad r=n/2,\qquad \varepsilon=n^{-1/2}.
```

They satisfy $`\sqrt{n/m}=1/n\le\varepsilon\le1/\sqrt r`$ and are admissible even for simple hypergraphs since $`\binom{n}{n/2}>n^3`$. We give a worst-case $`\widetilde O(n^3)`$ algorithm. The proposed bound would be $`\widetilde\Omega(n^{7/2})`$. We make no claim of optimality in other regimes.

**Model and idea.** As in the source, a size query, a weight query and a query returning the full padded endpoint list each cost one oracle call. Inverse calls are available. Other gates and quantum reads or classical writes to QRAM are charged. We use the given nonnegative floating-point weights with polylogarithmic bit length. A search at a fixed position $`j`$ touches only the first and $`j`$th endpoint registers between the list query and its inverse. We never assume free quantum indexing into that list. We can afford $`m`$ independent random words and a full scan of the index set, whereas reading all $`mr`$ endpoints would exceed the budget.

We first explain how to sample with an auxiliary graph chosen from a random half of the input. Then we give the graph construction, including its bit cost, and the search procedure.

**Transferring estimates from a random half.** Ignore edges of weight zero or size at most one. Write $`Q`$ for a graph Laplacian, $`R_Q(u,v)=b_{uv}^{\top}Q^\dagger b_{uv}`$ for the effective resistance within a component, where $`b_{uv}`$ is the difference of the two coordinate vectors, and take resistance between components to be infinite. Set $`D_Q(e)=\max_{u,v\in e}R_Q(u,v)`$ and $`L=\lceil\log_2(2n)\rceil`$.

Let $`F`$ include each edge of $`E`$ independently with probability $`1/2`$. With failure probability at most $`n^{-10}`$, simultaneously for every $`x`$ and $`t>0`$,

```math
\#\{e\in E:f_e(x)\ge t\}
\le 4\#\{e\in F:f_e(x)\ge t\}+CnL .
```

Indeed, in the variable $`z=x/\sqrt t`$ there are at most $`2mr^2`$ hyperplanes $`\sqrt{w_e}(z_u-z_v)=\pm1`$. Their sign patterns, including boundary faces, number $`\exp(O(nL))`$. One can specify an equality flat by at most $`n`$ hyperplanes and use the ordinary hyperplane region bound inside it. Apply a binomial lower-tail bound to each set with at least $`CnL`$ members, then take a union bound.

Suppose $`H_F/2\le H_S\le 3H_F/2`$ for an explicit reweighted subfamily $`S`$ of $`F`$. We shall construct $`Q`$ satisfying

```math
x^\top Qx\le H_S(x),\qquad
\sum_{e\in S}w_e^S D_Q(e)\le C nL. \tag{1}
```

It follows that

```math
x^\top Qx\le 2H_E(x),\qquad
\sum_{e\in E}\min(1,w_eD_Q(e))\le C' nL^2 . \tag{2}
```

For the second inequality integrate the threshold bound from zero to one to get $`\sum_E\min(1,f_e(x))\le 8H_S(x)+CnL`$. Let $`g`$ be standard Gaussian, $`\Pi`$ the projection onto $`\ker Q`$ and $`x=(Q^\dagger)^{1/2}g+M\Pi g`$. In $`S`$ each edge stays within one component by (1). Its largest squared difference has expectation at most $`C L D_Q(e)`$ by a Gaussian tail bound over at most $`r^2`$ pairs. Hence $`\mathbb E H_S(x)\le C n L^2`$. For an edge inside one component, using just a pair of maximum resistance gives

```math
\mathbb E\min(1,f_e(x))\ge
\Pr(|g_1|\ge1)\min(1,w_e D_Q(e)).
```

For a crossing edge one pair has variance tending to infinity as $`M\to\infty`$, so the left side tends to one. This proves (2). The threshold bound preceded the choice of $`Q`$ and hence allows that choice to depend on the entire half-sample.

**An independent sample.** Put $`A=C_1 L^8/\varepsilon^2`$, rounded up to a power of two. For any probabilities $`1\ge p_e\ge\min(1,A w_e D_Q(e))`$, select each edge independently with probability $`p_e`$ and give it weight $`w_e/p_e`$. Denote the resulting form by $`H'`$. We show that its relative error is at most $`\varepsilon`$ simultaneously for all $`x`$, except with probability $`O(L^{-2})`$ with an arbitrarily small constant.

Only edges with $`p_e<1`$ contribute to the error. Their pairs lie within components. On the set

```math
T=\{Q^{1/2}x/\sqrt2:H_E(x)\le1\}\subseteq B_2^n
```

write $`y=Q^{1/2}x/\sqrt2`$ and

```math
a_{e,uv}=\sqrt{2w_e/p_e}\,(Q^\dagger)^{1/2} b_{uv},\qquad
\phi_e(y)=\max_{u,v\in e}|\langle a_{e,uv},y\rangle|.
```

Thus $`\phi_e(y)^2=f_e(x)/p_e`$ and $`\|a_{e,uv}\|\le\ell=\sqrt{2/A}`$. Fix the selected set $`I`$ of these edges. Put $`B^2=\sup_{y\in T}\sum_{e\in I}\phi_e(y)^2`$ and $`\|z\|_*=\max_{e\in I}\phi_e(z)`$. For empty $`I`$ take both $`B`$ and the seminorm to be zero. For independent uniform signs $`\sigma_e`$,

```math
\mathbb E_\sigma\sup_{y\in T}
\left|\sum_{e\in I}\sigma_e\phi_e(y)^2\right|
\le C B\ell L^{3/2}. \tag{3}
```

To see this, factor the difference of squares. The Euclidean norm of the coefficient increment at $`y,y'`$ is at most $`2B\|y-y'\|_*`$. Hence the signed increment has a subgaussian tail at that scale. For the covering number in this seminorm, at $`0< t\le\ell`$,

```math
\log N(T,t)\le
\min\{n\log(1+2\ell/t),\,C\ell^2 L/t^2\}.
```

The first bound follows by Euclidean packing. For the second put $`h=\mathbb E\|g\|_*\le C\ell\sqrt L`$ by the Gaussian maximum bound. If $`h>0`$, dilate a $`t`$-separated packing by $`4h/t`$ and center disjoint seminorm balls of radius $`2h`$ there. The ball at zero has Gaussian mass at least $`1/2`$. Translating by $`v`$ retains at least a factor $`\exp(-\|v\|^2/2)`$ by averaging the Gaussian density ratio over opposite points. Thus the packing has size at most $`2\exp(8h^2/t^2)`$. The case $`h=0`$ is immediate.

Take nets of radii $`\ell 2^{-j}`$, starting from the origin at $`j=0`$. Telescope each point through its approximants. The number of possible increments at step $`j`$ is at most the product of the adjacent net sizes. Integrating their union tail bound gives the expected maximum at most

```math
C B\ell\,2^{-j}\min\{\sqrt{n(j+1)},2^j\sqrt L\}.
```

Use the second bound for the first $`L`$ steps and the geometric tail of the first thereafter. Continuity gives (3). For $`Z=\sup_{H_E(x)\le1}|H'(x)-H_E(x)|`$, symmetrizing against an independent copy and swapping the two outcomes independently at each edge yields

```math
\mathbb E Z\le 2\mathbb E_{I,\sigma}\sup_{y\in T}
\left|\sum_{e\in I}\sigma_e\phi_e(y)^2\right|
\le C\ell L^{3/2}\sqrt{1+\mathbb E Z},
```

since $`B^2\le1+Z`$. Consequently $`\mathbb E Z\le C C_1^{-1/2}\varepsilon L^{-5/2}`$ for large $`C_1`$. Markov's inequality and homogeneity prove the sampling assertion. If $`H_E(x)=0`$, all terms vanish.

**Constructing the auxiliary graph.** For each explicit edge $`e`$ of $`S`$, round its weight down to a power of two $`w'_e`$ and form a star on its vertices. For $`T_0=\lceil\log_2(2r)\rceil`$ rounds give each star link $`f`$ conductance $`c^t_{ef}`$, initially $`w'_e/2^{\lceil\log_2(|e|-1)\rceil}`$. Denote the graph by $`G_t`$ and its resistances by $`R_f^t`$. Use upper estimates $`R_f^t\le\bar R_f^t\le C_R R_f^t`$ that are powers of two. Update by

```math
D_e^t=\sum_f c^t_{ef}\bar R_f^t,\qquad
D_e^t\le U_e^t\le4 D_e^t,\qquad
c^{t+1}_{ef}=\frac{w'_e c^t_{ef}\bar R_f^t}{U_e^t}.
```

Choose $`U_e^t`$ a power of two by rounding each summand up to a multiple of the largest summand divided by $`2^{\lceil\log_2 r\rceil}`$ and rounding the sum up to a power of two. Hence all conductances are powers of two, and a star has total conductance at most $`w'_e`$. Also $`\sum_e D_e^t\le C_R n`$ by $`\mathop{\mathrm{tr}}\nolimits(G_tG_t^\dagger)\le n`$.

For a fixed connected pair, $`\log R_f(G)`$ is convex in the conductances on the common support. Indeed it is the supremum of $`\log((b_f^\top x)^2)-\log(x^\top Gx)`$ over nonzero numerators. For the average Laplacian $`\bar G`$, the update telescopes to give

```math
w'_e R_f(\bar G)
\le\left(\frac{c^{T_0+1}_{ef}}{c^1_{ef}}\prod_{t=1}^{T_0}U_e^t\right)^{1/T_0}
\le\frac{2}{T_0}\sum_{t=1}^{T_0}U_e^t .
```

Use conductances $`2^{-\lceil\log_2 T_0\rceil}\max_t c^t_{ef}`$ for $`Q`$. Each star still has total weight at most $`w'_e`$, and $`Q\succeq\bar G/(2T_0)`$. Resistance is a squared Euclidean distance within a component, so the maximum over a star's vertices is at most four times its maximum center-to-leaf resistance. These bounds and $`w_e^S<2w'_e`$ give (1). For empty $`S`$ use $`Q=0`$.

**Resistance computation with bounded word length.** The following details ensure that even a very large weight ratio does not enter the running time. Given $`M`$ positive links, we build a table of constant-factor upper estimates for all pairs in $`\widetilde O(M+n^3)`$ time. The empty graph is immediate. Take $`B_0`$ a power of two at least $`100n(M+1)^3`$ and less than twice that. Bin conductances in $`[B_0^s,B_0^{s+1})`$. For each nonempty bin $`s`$, contract links in bins $`\ge s+2`$, keep bins $`s-1,s,s+1`$, and discard loops and isolated vertices.

Sort the links by decreasing weight and merge components in that order. If $`a_s`$ merges occur in bin $`s`$, then the graph for bin $`s`$ has at most $`2(a_{s-1}+a_s+a_{s+1})`$ vertices. Indeed the sum in parentheses is the size of its spanning forest and each component has at least two vertices. Thus the total number of vertices across these graphs is at most $`6(n-1)`$. Each link occurs at most three times. The merge tree, labeling each internal node by the merging weight and storing ancestors at powers of two, supplies contracted labels and the first common component for each pair in polylogarithmic time.

For a connected pair use the bin $`s`$ in which the vertices first joined. Deleting smaller bins below $`s-1`$ costs at most $`M B_0^{s-1}`$ in conductance, since potentials with prescribed endpoint values zero and one may be clipped to $`[0,1]`$. A surviving path gives conductance at least $`B_0^s/n`$. Contracting the heaviest links decreases resistance to some $`R'`$. A cut separating the pair using the components of bins $`\ge s+1`$ gives $`R'\ge1/(M B_0^{s+1})`$. Lift the minimum-energy unit flow through the contracted graph. Each of its currents has magnitude at most one by decomposition along decreasing potentials. Route the imbalances inside each contracted component on a spanning tree. The added energy is at most

```math
n(2M+2)^2/B_0^{s+2}\le R'/25 .
```

Thus the reduced graph estimates resistance within constant factors. Here we use the two variational descriptions of resistance. The minimum energy at unit voltage difference is the conductance, and the minimum energy of a unit flow is the resistance. Both follow from Cauchy–Schwarz, with equality for the potential proportional to the Laplacian pseudoinverse applied to the pair difference and its induced flow.

After dividing all retained conductances by $`B_0^{s-1}`$, all remaining conductances are integers in $`[1,B_0^3)`$. Ground one vertex per component. Its grounded Laplacian $`P`$ satisfies $`n^{-2}I\preceq P\preceq H I`$ by paths to ground and the total weight bound, with $`H`$ the next power of two above $`2MB_0^3`$. Starting at $`Z_0=I/H`$, iterate $`Z_{j+1}=2Z_j-Z_jPZ_j`$. The residual $`I-PZ_j`$ squares exactly, reaching norm at most $`(1000n^2H)^{-1}`$ after $`J=O(\log(nM))`$ iterations. With rounding to $`p`$ fractional bits after each full step the operator error $`e_j`$ in the residual satisfies $`e_{j+1}\le3e_j+Hn2^{-p}`$ while $`e_j\le1`$. Choose $`2^p\ge1000\cdot3^{J+1}H^2n^3`$. This keeps $`e_j\le(1000n^2H)^{-1}`$ and the inverse error at most $`2/(1000H)`$. Since $`P^{-1}\succeq I/H`$, every pair resistance has small relative error. The rounded iterates have norm at most $`3n^2`$, so integer products before rounding use $`O(\log(nM))`$ bits. Cubic work per reduced graph fits the claimed budget by the vertex count. Restore the scale, enlarge by a safe constant and round upwards to a power of two. Store infinity for disconnected pairs. The original exponents require only polylogarithmic bits throughout the star updates, since each positive resistance lies between $`1/(M c_{\max})`$ and $`n/c_{\min}`$ and there are only logarithmically many rounds.

**Recursion and search.** Starting with $`E_0=E`$, form independent half-samples $`E_{i+1}`$ of $`E_i`$ for $`d=\lceil\log_2(1000m)\rceil`$ levels. Store membership bits by input index. With probability at least $`1-1/1000`$, $`E_d`$ is empty. All threshold bounds hold except with probability at most $`dn^{-10}`$. Fix such a sequence. Starting with $`S_d=\varnothing`$, build $`S_i`$ from the original edges in $`E_i`$, using the graph of $`S_{i+1}`$ only to choose probabilities. Thus errors do not compound. At each level take fresh independent uniform integers $`U_e`$ in $`[0,m-1]`$. This costs $`\widetilde O(m)`$ time and space per level, since $`m=n^3`$ is a power of two.

For first endpoint $`a`$ and endpoint $`v_j`$ at position $`j\ge2`$, round $`\min(1,4A w_e\bar R_Q(a,v_j))`$ up to a multiple $`p_{e,j}`$ of $`1/m`$. Take zero at absent positions or excluded edges, and one for positive-weight crossing pairs. Put $`p_e=\max_j p_{e,j}`$. The factor four ensures the sampling lower bound. Each probability increases by at most $`1/m`$ through rounding. By (2) the mean sample size is at most $`1+C A n L^2`$. A Chernoff bound for independent indicators therefore permits a cap $`k=C_2 n^2 L^{10}`$ with exponentially small failure probability. Store selected weights exactly as $`w_e/p_e`$ using the input and an integer ratio. If floating-point output is required, run the last sampling step at half the prescribed tolerance and round final weights to relative error at most $`\varepsilon/4`$.

For each fixed position $`j=2,\ldots,r`$, enumerate previously unselected edges with $`U_e< mp_{e,j}`$ by quantum search. Use the same $`U_e`$ throughout this level and mark each discovery in QRAM. Correct enumeration selects an edge precisely when $`U_e< mp_e`$. Only for discovered edges do we inspect the full list, compute $`p_e`$ and write out the endpoints. During search the oracle supplies the padded list, the phase test uses two fixed registers, and the inverse clears the list before diffusion on the edge index. Each predicate thus costs polylogarithmic time.

With $`s>0`$ remaining solutions, search takes $`\widetilde O(\sqrt{m/s})`$ time with inverse-polynomial failure probability by [Boyer et al.](https://arxiv.org/abs/quant-ph/9605034). Indeed for $`\sin^2\theta=s/m\le1/2`$ the mean success probability over $`0,\ldots,T-1`$ Grover steps is $`1/2-\sin(4T\theta)/(4T\sin(2\theta))`$, at least $`1/4`$ once $`T\ge\sqrt{m/s}`$. Double $`T`$ to $`\sqrt m`$, repeating each stage logarithmically and checking outcomes. Uniform trials handle $`s>m/2`$. Certifying exhaustion costs $`\widetilde O(\sqrt m)`$ with the same error allowance. With $`N_j`$ new edges at position $`j`$, the total search cost is at most

```math
\widetilde O\left(\sum_{j=2}^r\sqrt{m(1+N_j)}\right)
\le \widetilde O\left(\sqrt{mr(r+k)}\right)=\widetilde O(n^3).
```

The full endpoint work and the number of star links are at most $`rk=\widetilde O(n^3)`$. Including the resistance tables, all levels cost $`\widetilde O(n^3)`$. Stop on exceeding the size or time budget. Taking the constants sufficiently large and summing the conditional failure probabilities over $`O(L)`$ levels and polynomially many searches keeps the total below $`1/3`$. This proves the separation in the stated oracle model.
