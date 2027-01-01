# IE-29 — A symmetric multigrid cycle with linear application cost

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`M`$ be a real symmetric matrix of order $`n`$ with nonpositive off-diagonal entries, nonnegative row sums and at least one positive row sum in each connected component. Put $`m=\mathop{\mathrm{nnz}}\nolimits(M)`$. Assume that for a fixed $`a>0`$ the entries have magnitude at most $`n^a`$ and become integral on multiplication by $`n^a`$. Can algebraic multigrid construct, in $`\widetilde O(m)`$ work, a symmetric operator spectrally equivalent to $`M^{-1}`$ that costs $`O(m)`$ to apply?

**Source.** Amsel et al., [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394), §2.2, Problem 2.3.

## Proposed solution

Yes, in real arithmetic with randomized setup and spectral sparsification of the Galerkin matrices. With high probability the resulting single symmetric V-cycle satisfies

```math
\tfrac12 M^{-1}\preceq Z\preceq 2M^{-1}.
```

The same deterministic linear map then works for every right-hand side. The argument gives no finite-precision analysis or deterministic setup bound.

**Ingredients.** Strongly diagonally dominant elimination sets and summable error budgets come from [Lee, Peng and Spielman, §5](https://arxiv.org/abs/1506.08204) and [Kyng et al., §§3.2–3.3](https://arxiv.org/abs/1512.01892). The key cost issue is to keep the coarse grids linear in size while constructing them quickly. We use [Jambulapati, Reis and Tian, Theorem 1](https://arxiv.org/abs/2305.08434). For a connected weighted graph with $`v`$ vertices and $`e`$ edges it gives, with high probability, a reweighted subgraph with $`O(v/\eta^2)`$ edges and relative spectral error $`\eta`$, in $`\widetilde O(e\eta^{-7/2})`$ work. We first make the implicit Galerkin graph accessible to that theorem using a version of the walk sampling in [Cheng et al., §3](https://arxiv.org/abs/1502.03496).

**Splitting a level.** Add a ground vertex $`o`$, use edge weights $`-M_{uv}`$ for $`u\ne v`$, and join $`u`$ to $`o`$ with weight equal to its row sum. Omit zero edges. The resulting graph is connected. Its energy with the ground coordinate fixed at zero is precisely the quadratic form of $`M`$.

Start with $`A_0=M`$. At level $`i`$ let $`A=A_i`$ have $`n_i`$ ungrounded vertices and $`m_i`$ edges including the ground edges. Stop at $`n_i\le\max(128,n^{1/3})`$ and factor the remaining matrix exactly. Otherwise choose $`F`$ of size $`\lfloor n_i/32\rfloor`$ with each vertex sending at most $`1/8`$ of its weighted degree to $`F`$. To see this, select the ungrounded vertices independently with probability $`1/16`$. From the selected count subtract eight times the sum, over selected vertices, of their fractions of weight sent to selected neighbors. The expectation is at least $`n_i/32`$. The score is a quadratic polynomial with one interaction per edge, so conditional expectations fix the choices in $`O(m_i)`$ work. Removing any violator increases the score. Trim the remaining set to the required size.

Order the coordinates as $`F,C`$, where $`C`$ is the ungrounded complement. Write

```math
A=\begin{pmatrix}H&-B\\-B^\top&G\end{pmatrix},
 \qquad H=X+L,\qquad Q=X^{-1/2}LX^{-1/2}.
```

Here $`L`$ is the Laplacian of the edges internal to $`F`$, and $`X`$ is the positive diagonal of degrees leaving $`F`$, counting the ground. Bounding an edge energy by twice the weighted sum of the endpoint squares gives $`0\preceq Q\preceq(2/7)I`$. Set $`R=I-Q`$, $`Y=(I+Q)^{-1}`$. The entries of $`R`$ are nonnegative.

**Smoother and interpolation.** Take $`\delta=10^{-3}/(i+1)^2`$ and the least $`K`$ with $`4^{-K}\le\delta`$. Define

```math
\begin{aligned}
Y_K&=\sum_{j=0}^{K-1}2^{-j-1}R^j+2^{-K}R^K,
& W&=X^{-1/2}Y_KX^{-1/2},\\
D&=\mathop{\mathrm{diag}}\nolimits(W,0),
& P&=\binom{WB}{I}.
\end{aligned}
```

Apply $`D`$ to the residual for both smoothing steps. Use $`P`$ for prolongation and $`P^\top`$ for restriction. With $`T=2W-WHW`$, direct multiplication gives

```math
\begin{aligned}
 S&=P^\top A P=G-B^\top T B,\\
 X^{1/2}TX^{1/2}
 &= Y\big[I-(R/2)^{2K}Q^2\big]\\
 &=\sum_{j=0}^{2K-1}2^{-j-1}R^j+2^{-2K}R^{2K+1}.
\end{aligned}
```

Indeed $`Y_K-Y=(R/2)^K(I-Y)`$, and $`Y(I-Q^2)=R`$. The first polynomial identity controls error. For $`0\le x\le2/7`$, let $`h=((1-x)/2)^{2K}x^2`$. Then $`(1+x)h/(1-h)\le4^{-K}x`$. Spectral calculus and congruence give

```math
0\preceq T^{-1}-H\preceq\delta L.
```

The second identity makes the coefficients of the walk representation nonnegative and of sum one. In particular $`TX\mathbf1=\mathbf1`$.

**Constructing the coarse grid.** Temporarily include $`o`$ in $`C`$. Write $`x_u=X_{uu}`$ and give the internal graph on $`F`$ loop weights $`x_u-\sum_{v\in F}w_{uv}`$, with the sum taken before adding the loops. Its row sums are $`x_u`$. Thus $`I-X^{-1}L`$ is stochastic, with entries $`w'_{uv}/x_u`$ for these internal weights. Exiting directly to $`C`$ also defines a probability distribution, of masses $`w_{ua}/x_u`$.

Denote the coefficients of $`R^j`$ in the second identity by $`p_j`$. The energy of $`S`$, setting $`y_o=0`$, is the sum of the direct coarse-edge energy $`y^\top S_{\rm dir}y`$ and

```math
\frac12\sum_j p_j\sum_{\pi} w(\pi)(y_a-y_b)^2,\qquad
 w(\pi)=\frac{w_{au_0}\big(\prod_{\ell=1}^j w'_{u_{\ell-1}u_\ell}\big)w_{u_jb}}
 {\prod_{\ell=0}^j x_{u_\ell}}.
```

The ordered walks $`\pi=(a,u_0,\ldots,u_j,b)`$ have endpoints in $`C`$ and interior in $`F`$. This follows by expanding $`B^\top T B`$ with the ground column restored, since $`X^{-1/2}R^jX^{-1/2}=(I-X^{-1}L)^j X^{-1}`$. The restored matrix in the Galerkin formula has zero row sums by $`TX\mathbf1=\mathbf1`$, so the off-diagonal expansion determines the diagonal too.

Sample $`j`$ with law $`p_j`$. Among all pairs of a position on the walk and an allowed oriented edge there, choose one uniformly. There are $`N_j=O((j+2)m_i)`$ pairs. The first edge enters $`F`$, the last leaves it, and internal positions allow either direction of each internal edge and one orientation of each loop. Starting at the chosen edge, grow the walk independently in both directions by the internal transitions, exiting at either end as needed. For $`r(\pi)=\sum_{e\in\pi}1/w_e`$, counting occurrences and using the loop weights, the conditional probability of $`\pi`$ given $`j`$ is

```math
\frac{w(\pi)r(\pi)}{N_j}.
```

Indeed fixing the chosen position removes just its edge weight from the numerator of $`w(\pi)`$. Each interior vertex occurrence contributes one denominator, also on the reversed segment by symmetry. Return the grounded edge matrix $`U`$ for endpoints $`a,b`$ with weight $`N_j/(2r(\pi))`$, or zero for equal endpoints. Thus $`\mathbb E U=S-S_{\rm dir}`$.

Extend $`y`$ by $`z=Py`$ and $`z_o=0`$. By Cauchy–Schwarz,

```math
(y_a-y_b)^2\le r(\pi)\sum_{uv\in\pi}w_{uv}(z_u-z_v)^2
 \le r(\pi)(j+2)y^\top S y.
```

Loops cost zero and each original edge occurs at most $`j+2`$ times. Consequently $`0\preceq U\preceq O(m_i(K+1)^2)S`$. Apply [Tropp's matrix Chernoff bound, Theorem 1.1](https://arxiv.org/abs/1004.4389) to independent copies of $`S_{\rm dir}+U`$ normalized by $`S^{-1/2}`$ on both sides. Their mean after normalization is the identity. Averaging $`O(m_i(K+1)^2\delta^{-2}\log(2n))`$ copies with a sufficiently large constant gives relative error $`\delta/4`$ with high probability. Merge parallel edges, restore the ground and sparsify with error $`\delta/4`$ using the theorem above. Restrict its guarantee to zero ground coordinate. The next grounded matrix satisfies

```math
(1-\delta)S\preceq A_{i+1}\preceq(1+\delta)S,\qquad
 m_{i+1}=O(n_{i+1}/\delta^2).
```

All selected edges occur in the Galerkin graph. No dense interpolation matrix or dense product has to be formed.

**One recursive call.** At the last level take $`Z_i=A_i^{-1}`$. At an earlier level, given $`b`$, compute $`x=Db`$, then $`y=x+PZ_{i+1}P^\top(b-Ax)`$ and $`Z_i b=y+D(b-Ay)`$. As $`(I-DA)P=\binom{TB}{I}`$, this yields the symmetric positive definite map

```math
Z_i=\mathop{\mathrm{diag}}\nolimits(T,0)+
 \binom{TB}{I} Z_{i+1}\begin{pmatrix}B^\top T&I\end{pmatrix}.
```

Substituting $`A_{i+1}^{-1}`$ for $`Z_{i+1}`$ gives a map $`Z'_i`$. Block elimination gives

```math
(Z'_i)^{-1}=\bar A+\mathop{\mathrm{diag}}\nolimits(0,A_{i+1}-S),
 \qquad \bar A=A+\mathop{\mathrm{diag}}\nolimits(T^{-1}-H,0).
```

The internal edges give $`\mathop{\mathrm{diag}}\nolimits(L,0)\preceq A`$, hence $`A\preceq\bar A\preceq(1+\delta)A`$. The Schur complement in $`\bar A`$ equals $`S`$, so $`\mathop{\mathrm{diag}}\nolimits(0,S)\preceq\bar A`$. Thus $`(1-\delta)A\preceq (Z'_i)^{-1}\preceq(1+\delta)^2A`$. In the formula for $`Z_i`$ both summands are positive semidefinite. Any lower and upper comparison factors for $`Z_{i+1}`$ against $`A_{i+1}^{-1}`$ bracketing one therefore carry over to $`Z_i`$ against $`Z'_i`$. Multiplying the resulting factors $`(1+\delta)^{-2}`$ and $`(1-\delta)^{-1}`$ down the levels gives the claimed bounds on $`Z=Z_0`$, since the errors sum to less than $`0.002`$.

**Work and probability.** The sizes satisfy $`n_i\le n(63/64)^i`$, with $`m_0=O(m)`$ and $`m_i=O(n_i(i+1)^4)`$ thereafter. Each walk costs $`O((K+1)\log(2n))`$ work with cumulative weight tables. Since $`K=O(1+\log(i+1))`$, the setup at a level costs $`m_i`$ times a fixed polynomial in $`\log(2n)`$. The final dense factorization costs $`O(n)`$. Every sparsification before stopping has at least $`n^{1/3}/2`$ vertices. Conditioning on earlier successes and summing failure probabilities over $`O(\log(2n))`$ levels preserves high probability. Reject disconnected outputs and outputs exceeding the edge budget to bound setup work also on failure.

For application, evaluate the polynomials by sparse products. Each level is visited once, with work $`O((K+1)m_i)`$, and the final solve costs $`O(n^{2/3})`$. The tail is bounded by a constant times

```math
n\sum_{i\ge1}(63/64)^i(i+1)^4(1+\log(i+1))=O(n).
```

This leaves $`O(m)`$ work per cycle with no logarithm hidden in the application bound.
