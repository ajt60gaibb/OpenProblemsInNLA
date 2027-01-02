# MI-46 — All binary Schur multiplier norms from two upward

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For each real $`t\ge2`$ does a countable binary matrix $`B`$ exist for which the supremum of $`\|B\circ X\|_2/\|X\|_2`$ over nonzero finitely supported complex matrices equals $`t`$, with spectral norm?

**Source.** Levene (2026), Question 6.1(b). [arXiv 2611.08419](https://arxiv.org/abs/2611.08419).

## Proposed solution

**Answer.** Yes. We first cover an interval starting at two using Levene's tree construction, then approximate larger values from below by graph spectral radii. Write $`\|\cdot\|_\bullet`$ for the multiplier norm and $`\|\cdot\|_*`$ for the nuclear norm.

**Three cores.** Start with the vertex-transitive bipartite graph of $`J_n-I_n`$. At every vertex attach identical rooted trees, with $`m_i\ge R=16`$ children from depth $`i`$ to $`i+1`$. Let $`\gamma(m)`$ denote the multiplier norm of the bipartite matrix. It is nondecreasing in each branching number by induced subgraph inclusion. For infinite lists the norm is the supremum over finite truncations by finite support.

For a list of length $`h`$ put $`P_0=1`$, $`P_{i+1}=m_iP_i`$. Given $`u_i\ge0`$ let $`c_i=u_i u_{i+1}/P_i`$ and let $`Q_i`$ be the zero-diagonal symmetric tridiagonal chain with off-diagonal entries $`c_i,\ldots,c_{h-1}`$. Levene's Theorem 3.8 with weights $`x_i=u_i^2`$ gives

```math
\begin{aligned}
\gamma(m)&=\max_{\sum u_i^2=1} F_m(u),\\
F_m(u)&=\frac1n\sum_{\nu=1}^n\|s_\nu u_0^2 E_{11}+Q_0\|_*
+\sum_{i=1}^{h-1}(P_i-P_{i-1})\|Q_i\|_*,
\end{aligned}
```

with $`s_1=n-1`$ and the other $`s_\nu=1`$. Levene uses $`nP_i`$ and the singular values $`s_\nu/n`$, so the factors $`n`$ cancel for all nonroot chains. For unnormalized weights $`F_m(u)\le\gamma(m)\sum u_i^2`$.

Each chain norm is nondecreasing in any nonnegative edge weight by convexity and evenness, since conjugating by a sign on one side of the edge reverses its sign alone. Changing $`u_i u_{i+1}`$ costs at most twice its absolute change, by telescoping the multiplicities to $`P_i`$. Group the root term with the first edge and bound the rest separately. With $`r=u_1^2/u_0^2`$ this gives

```math
\begin{aligned}
F_m(u)&\le u_0^2 f_n(r)+2\sum_{j\ge1}u_j u_{j+1},\\
f_n(r)&=\frac{\sqrt{(n-1)^2+4r}+(n-1)\sqrt{1+4r}}n .
\end{aligned}
```

Use zero extension for absent weights and continuity at $`u_0=0`$. Since $`\sqrt{v^2+4r}-v`$ decreases in $`v>0`$, $`f_n(r)\le1+\sqrt{1+4r}\le25/12+4r/3`$ by a tangent bound. Using $`2u_j u_{j+1}\le3u_j^2/4+4u_{j+1}^2/3`$ yields $`\gamma\le25/12`$.

**Weight ratios above two.** Suppose a finite truncation has $`\gamma>2`$ with maximizing $`u`$. Shrink all weights from level $`j\ge1`$ onward by $`1-\xi`$ and let $`\sigma_j=\sum_{i\ge j}u_i^2`$. The loss is at least $`\gamma(2\xi-\xi^2)\sigma_j`$. The edge bound and passage to first order give

```math
\gamma\sigma_j\le u_{j-1}u_j+2\sum_{i\ge j}u_i u_{i+1}
\le u_{j-1}u_j+2\sigma_j-u_j^2 .
```

Thus $`u_j\le u_{j-1}`$. The root estimate forces $`u_0,u_1>0`$. A first zero $`u_{i+1}`$ with $`i\ge1`$ could be increased slightly, giving linear gain in the $`Q_i`$ term, no other loss, and only quadratic normalization cost. All weights are therefore positive.

For $`1\le i< h`$ let $`S=\mathop{\mathrm{sign}}\nolimits(Q_i)`$, zero on its kernel. In the spectral measure at the first coordinate, the absolute eigenvalue $`X`$ satisfies

```math
c_iS_{12}=\mathbb EX,\quad \mathbb EX^2=c_i^2,\quad
\mathbb EX^4=c_i^2(c_i^2+c_{i+1}^2),
```

where the last missing edge is zero. Since $`c_{i+1}/c_i\le1/R`$, Hölder gives $`S_{12}\ge1/\sqrt{1+R^{-2}}`$. Increase $`u_{i+1}`$ by $`\xi`$. Testing the first edge increase against $`S`$ gives gain at least $`2\xi u_i S_{12}/P_i`$ in this chain, and other changes are nonnegative. Multiplying by its multiplicity and comparing with $`\gamma(2\xi u_{i+1}+\xi^2)`$ gives

```math
u_{i+1}/u_i\ge\frac{1-1/R}{\gamma\sqrt{1+R^{-2}}}>\frac{11}{25}.
```

**Filling intervals.** Write $`\bar d`$ for constant repetition. For any finite prefix $`p`$ of length $`l`$ and $`d\ge R`$,

```math
\gamma(p,d+1,\bar R)>2
\quad\Longrightarrow\quad
\gamma(p,d,\overline{2R})\ge\gamma(p,d+1,\bar R).
```

Use a truncation of the first tree of height at least $`l+3`$ with norm above two. Its maximizing weights are positive and nonincreasing, so Levene's Lemma 4.7(a,b) applies at those fixed weights. Reducing $`d+1`$ to $`d`$ costs at most

```math
\frac{2R}{R-1}\frac{u_{l+1}u_{l+2}}{d(d+1)} .
```

Doubling the next digit gains at least $`(1-4/R)u_{l+2}u_{l+3}/R`$. This covers the loss by the ratio bound and $`(3/4)(11/25)^2>32/(15\cdot17)`$. Increasing later digits preserves the norm inequality by inclusion. Take the supremum of truncations.

Suppose $`t>2`$, $`\gamma(\bar R)\le t`$ and some finite list has norm greater than $`t`$. Append its digits one by one to a prefix followed by $`\bar R`$. At the first crossing choose the last integer digit before crossing. The comparison gives a prefix $`q`$ with

```math
\gamma(q,\bar R)\le t\le\gamma(q,\overline{2R}).
```

Repeat using digits from $`R`$ to $`2R`$. Choose $`2R`$ if it keeps the lower bound at most $`t`$, otherwise stop immediately before crossing. For length $`l`$ of $`q`$, cut a sufficiently deep upper truncation between levels $`l,l+1`$ at its maximizing weights. The cut costs at most $`2u_lu_{l+1}\le2/(l+1)`$ by monotonicity. The front contributes at most its mass times $`\gamma(q)`$ and the tail at most its mass times two by the edge bound. Thus

```math
\gamma(q)\le t\le\max\{\gamma(q),2\}+2/(l+1).
```

The resulting infinite sequence realizes $`t`$.

**Checking the endpoints.** For constant branching $`R`$ suppose a finite truncation exceeds $`t\ge2`$. At its maximizer, in each nonroot chain group the first two edges. Relative to counting both separately this saves

```math
2(c_i+c_{i+1}-\sqrt{c_i^2+c_{i+1}^2})\ge(2-1/R)c_{i+1}.
```

Multiplying by $`P_i(1-1/R)`$ improves the bound to

```math
F_m(u)\le u_0^2 f_n(r)+2u_1u_2+2\eta\sum_{j\ge2}u_j u_{j+1},
\qquad \eta=1-\frac{(2-1/R)(1-1/R)}{2R}.
```

This contradicts the assumption whenever positive $`D,w`$ satisfy

```math
\begin{aligned}
D+\eta^2/D&\le t,\\
\frac{n-1}n\left(1+\frac{1+w^2}{2w}\right)&\le t,\\
\frac2{n(n-1)}+\frac{2(n-1)}{nw}&\le t-1/D.
\end{aligned}
```

Indeed tangent bounds at $`r=0`$ for the first square root and $`1+4r=w^2`$ for the other give $`f_n(r)\le t+(t-1/D)r`$. Use $`2u_1u_2\le u_1^2/D+D u_2^2`$ and $`2\eta u_j u_{j+1}\le\eta^2u_j^2/D+D u_{j+1}^2`$.

For the upper endpoint $`T=\beta+1/\beta`$ with $`\beta>1`$ take $`b>1`$ and $`r=(b^2-1)/4\le n`$. It suffices that

```math
\frac{n-1}n(1+b)+\frac{2r}{n^2}>T+\beta r .
```

Indeed $`\sqrt{(n-1)^2+4r}\ge n-1+2r/n`$. With $`u_0=1`$ and $`u_j=\sqrt r\,\beta^{1-j}`$ for $`j\ge1`$ the geometric series gives

```math
f_n(r)+2\sum_{j\ge1}u_j u_{j+1}-T\sum_{j\ge0}u_j^2
=f_n(r)-T-\beta r>0 .
```

Truncate deeply enough to preserve strictness. With all digits a large integer $`M`$, keeping just the first edge of each chain gives the same lower estimate with the edge sum multiplied by $`1-1/M`$. Hence some finite truncation exceeds $`T`$.

Use successive endpoints $`t_0=2`$ and $`t_i=\beta_i+1/\beta_i`$. In row $`i`$ set $`t=t_{i-1}`$ and $`T=t_i`$. The following integer array gives the exact data.

```math
\begin{array}{c|rrrr}
n&1000D&1000w&1000b&1000\beta_i\\\hline
21&1330&1535&1640&1165\\
34&1377&1500&1580&1230\\
57&1410&1478&1545&1273
\end{array}
```

Substitution gives all four inequalities in each row with slack greater than $`1/4000`$. The last endpoint is $`2620529/1273000>\sqrt{2+\sqrt5}`$.

**From graphs to masks.** For a finite simple graph with adjacency matrix $`A`$ and spectral radius $`\lambda`$, replace vertex $`v`$ by $`X_v=[q]^{E(v)}`$ where $`E(v)`$ is its set of incident edges and $`q\ge2`$. Index both sides by these blocks. Put a one between $`x\in X_v`$ and $`y\in X_w`$ exactly when $`e=vw`$ is an edge and $`x_e=y_e`$. This mask satisfies

```math
(1-1/q)\lambda\le\|B(q)\|_\bullet\le\lambda.
```

Indeed each nonzero block is a union of disjoint matching rectangles, hence acts contractively by entrywise multiplication. Testing on two unit vectors whose block norms are $`a_v,b_v`$ bounds the amplification by $`a^TAb\le\lambda`$. For the reverse inequality take a unit nonnegative top eigenvector $`u`$, and on $`X_v`$ set $`d_x=u_v/\sqrt{|X_v|}`$. With $`D=\mathop{\mathrm{diag}}\nolimits(d)`$, testing on $`d,d`$ and using spectral–nuclear duality yields $`\|B(q)\|_\bullet\ge\|DB(q)D\|_*`$.

Within each vertex the mean-zero functions of one edge coordinate form pairwise orthogonal spaces of dimension $`q-1`$. Across $`e=vw`$ the corresponding block of $`DB(q)D`$ acts between those two spaces as $`u_vu_w/q`$ times the canonical isometry, since each fixed-coordinate fiber has a fraction $`1/q`$ of the vertices. All other incident edge blocks kill that space. Thus each edge supplies $`q-1`$ eigenvalue pairs $`\pm u_vu_w/q`$, giving the claimed lower bound on summation.

Consequently whenever finite graph radii approach $`t`$ from below, taking $`q\to\infty`$ and the countable direct sum of the masks realizes $`t`$ exactly. The direct sum kills off-block entries and finite tests detect each block. Repeating a four-cycle gives $`t=2`$.

**Larger values.** We give the one-sided graph approximation using Shearer's caterpillar construction, also discussed by [Oliveira and Trevisan](https://arxiv.org/abs/2404.10953). Fix $`t>\sqrt{2+\sqrt5}`$. Write $`a+b=t`$, $`ab=1`$, $`0< a<1< b`$, so $`b-a>1/t`$ and $`a^4+a^2-1<0`$. Along a ray start at $`x_1=1,z_1=t`$ and set

```math
k_i=\lfloor t(z_i-a)\rfloor,\quad d_i=z_i-k_i/t,\quad
x_{i+1}=d_i x_i,\quad z_{i+1}=t-1/d_i .
```

Then $`a\le d_i< a+1/t< b`$ and $`z_{i+1}\ge a`$. Attach $`k_i`$ leaves at vertex $`i`$, assigning weight $`x_i`$ there and $`x_i/t`$ to each leaf. These positive weights satisfy the eigenvalue equation with value $`t`$. Truncating after vertex $`h`$ and its leaves leaves only a deficit $`x_{h+1}`$ at $`h`$. Testing against a nonnegative Perron vector and using the Rayleigh quotient gives

```math
0\le t-\lambda_h\le x_hx_{h+1}/\sum_{i\le h}x_i^2 .
```

For $`\phi(y)=(y-a)(b-y)`$ one has $`d^2\phi(t-1/d)=\phi(d)`$. For $`i\ge2`$,

```math
z_i\le t-1/(a+1/t)\le(t+1/t)/2
```

since $`t^2((t-1/t)(a+1/t)-2)=a^4+a^2-1<0`$. Thus $`\phi(d_i)-\phi(z_i)=(k_i/t)(2z_i-t-k_i/t)\le0`$. Hence $`x_i^2\phi(d_i)`$ is nonincreasing. If $`d_i\to a`$ then $`x_i\to0`$. Otherwise along an infinite subsequence $`d_i`$ stays away from both endpoints and $`x_i`$ is bounded. If the sum of squares diverges, the Rayleigh gap tends to zero there since $`x_{i+1}\le b x_i`$. If it converges the numerator tends to zero anyway. These finite trees supply the required lower approximations. Together the two ranges cover every $`t\ge2`$.
