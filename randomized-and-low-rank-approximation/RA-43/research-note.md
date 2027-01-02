# RA-43 — Communication for additively shared regression below exponent two

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Server $`j`$ holds polynomially bounded integer arrays $`A_j,b_j`$ with $`n`$ rows and $`d`$ predictors. Write $`A=\sum_j A_j`$ and $`b=\sum_j b_j`$. For fixed $`1< p<2`$ and sufficiently large $`n`$, how many bits must $`s`$ servers exchange with an input-free coordinator to let it output $`x`$ satisfying $`\|Ax-b\|_p\le(1+\varepsilon)\min_y\|Ay-b\|_p`$ with probability at least $`2/3`$?

**Source.** Y. Li, H. Lin and D. P. Woodruff, [*Lp-Regression in the Arbitrary Partition Model of Communication*](https://arxiv.org/abs/2307.05117), COLT 2023, Table 1 and Theorems 3.7, 3.10 and 5.7. They give the multi-server lower bound below and an upper bound with a factor $`1/\varepsilon`$ on the quadratic term.

## Proposed solution

For $`s\ge2`$ the answer is $`\widetilde\Theta_p(sd^2+sd/\varepsilon)`$ bits. For one server it is $`\widetilde\Theta_p(d^2)`$. We take $`0<\varepsilon\le1/2`$, $`n\ge d/\varepsilon`$ and suppress powers of $`\Lambda=\log T`$, where $`T=2nsd/\varepsilon`$. Larger tolerances use the protocol at $`1/2`$ and the exact-fit lower bound. We allow public randomness and unrestricted local computation. Polynomial ranges refer to $`T`$ with constants depending on $`p`$ and on the input bit bound.

Exchange indices and probabilities for $`\widetilde O_p(d/\varepsilon)`$ rows, then obtain all entries of only $`\widetilde O_p(d)`$ rows per iteration. The gradient uses the entire selected sample, while a smaller sample suffices for the nonlinear part of each step.

**Normalization.** Sketch $`[A,-b]`$ on the left by an independent sign matrix $`S`$ with $`k=O(d+\Lambda)`$ rows, normalized by $`\sqrt{k}`$. Each server sends its unnormalized integer sketch. The coordinator broadcasts the sum. With failure probability $`T^{-c}`$ for arbitrary fixed $`c`$, squared lengths in the column space are preserved within factors $`1/2,2`$. The squared sign sums concentrate by Bernstein's inequality. Use error $`1/4`$ on a $`1/8`$-net of size at most $`17^{d+1}`$ and multiply by $`(1-2/8)^{-1}`$ for the operator bound.

The sketch detects consistency and yields an exact solution if the residual can vanish. Otherwise let $`X`$ consist of independent columns spanning $`A`$, followed by $`-b`$. With $`r`$ columns in $`X`$, set

```math
U=(X^\top S^\top SX)^{-1/2},\qquad C=XU,\qquad
\ell=U^\top e_r/\|U^\top e_r\|_2.
```

Writing $`c_i^\top`$ for the rows of $`C`$, minimize $`F(z)=\sum_i|c_i^\top z|^p`$ on $`\ell^\top z=1`$. The original coefficients are the first $`r-1`$ components of $`Uz/\|U^\top e_r\|_2`$ in the selected basis, with zeros elsewhere. This gives all feasible residuals up to a common scale. Since $`I/2\preceq C^\top C\preceq2I`$, the minimum is at least $`2^{-p/2}`$ and at most polynomial by testing $`z=\ell`$. Nonzero rows have norm at least $`1/\|SX\|_{\rm op}`$ by integrality.

Local shares of $`C`$ can be huge. When only a sum of magnitude at most $`B`$ is needed, each party rounds its contribution to an integer in units of $`\gamma`$ and transmits the residue modulo an integer larger than $`4(B/\gamma+s+1)`$. Centered reconstruction has error at most $`s\gamma`$. Polynomial $`B`$ and inverse polynomial $`\gamma`$ cost $`O(\Lambda)`$ bits per party. For linear operations agree on the same rounded coefficients before aggregation, so their errors multiply the bounded sum $`C`$. All parties compute the same $`U`$ locally from the exact sketch. Fetching a full row means summing the integer rows of $`X`$.

**Selecting indices.** Ignore zero rows in formulas. Define

```math
\mathcal F(M)=\sum_i (c_i^\top M^{-1}c_i)^{(p-2)/2}c_i c_i^\top,\qquad
M_*=\mathcal F(M_*),\qquad w_i=\|M_*^{-1/2}c_i\|_2^p.
```

The map is increasing in the positive semidefinite order and homogeneous of degree $`a=(2-p)/2<1/2`$. Since $`\mathcal F(I)`$ lies between constant and polynomial multiples of $`I`$, iteration from a sufficiently large polynomial multiple decreases to a positive definite fixed point bounded below by a constant multiple of $`I`$. Comparing two fixed points within factors $`L`$ improves the factors to $`L^a`$, proving uniqueness. Taking a trace gives $`\sum_i w_i=r`$.

Suppose $`M`$ is public with polynomially bounded eigenvalues and inverse eigenvalues and $`\mathcal F(M)\preceq2M`$. Write $`z_i=\|M^{-1/2}c_i\|_2^p`$, so $`\sum z_i\le2r`$. For a polynomial rate $`\theta\ge1`$, use $`t=O(\Lambda)`$ independent public sign vectors $`g_k`$ and let $`v_{ik}=c_i^\top M^{-1/2}g_k`$. Their root mean square $`b_i`$ over $`k`$ approximates $`z_i^{1/p}`$ within a factor two simultaneously by the same concentration argument. Define $`\pi_i`$ by clipping $`\theta b_i^p`$ at one, using predetermined rounded direct sums for $`v_{ik}`$ and rounding the probability on a common dyadic grid. Nonzero $`b_i`$ have an inverse polynomial lower bound. Threshold below this bound to discard zeros and round finely enough that

```math
\min(1,c_p\theta z_i)\le\pi_i\le\min(1,C_p\theta z_i).
```

The ideal selection uses independent public $`U_i`$ uniform on the positive grid up to one and tests $`U_i\le\pi_i`$. Compute $`\pi_i`$ only for candidates. Every selected index satisfies $`|U_i^{-1/p}v_{ik}|\ge h=(C'_p\theta)^{-1/p}`$ for some $`k`$. Integration on $`(0,1)`$ gives

```math
\mathbb E\min(1,(b_i/h)^2 U_i^{-2/p})\le C_p(b_i/h)^p.
```

The grid rounds upward, decreasing the integrand. By concentration of bounded independent summands and $`v_{ik}^2\le t b_i^2`$, each column $`y_i=U_i^{-1/p}v_{ik}`$ obeys $`\sum_i\min(1,y_i^2/h^2)\le D=O_p(t(\theta r+\Lambda))`$ with high probability.

Hash the indices uniformly into $`C'D`$ buckets and communicate signed bucket sums with fresh independent signs. For each coordinate the probability of collision with another of size at least $`h/4`$ is at most $`16/C'`$. Smaller coordinates contribute variance at most $`h^2/C'`$. Thus the signed bucket estimate has error below $`h/4`$ with probability above $`0.9`$ for large $`C'`$, including rounding. Medians of $`O(\Lambda)`$ copies give this accuracy simultaneously. Keep candidates above $`h/2`$ in absolute estimated value, at most $`16D`$ per column. Recompute their projections directly to implement the original test, costing $`\widetilde O_p(s\theta d)`$ bits overall. Concentration below applies to the ideal independent sample. Add the recovery failure probability separately.

Start at the large scalar matrix above. With $`\theta=C_p\Lambda`$, fetch selected full rows and estimate $`\mathcal F(M)`$ by inverse-probability weighting. After conjugation by $`M^{-1/2}`$ the summands have norms $`z_i`$ and sum bounded by $`2I`$. Unsaturated weighted summands have norm $`O_p(1/\theta)`$ and total matrix variance at most $`O_p(1/\theta)I`$, since each rank-one square equals $`z_i`$ times its summand. Matrix Bernstein gives error at most $`M/32`$ in both directions in the original coordinates, with high probability. Add $`M/16`$ and round symmetrically within $`M/32`$. The update satisfies

```math
\mathcal F(M)\preceq M'\preceq \mathcal F(M)+M/8.
```

Thus $`\mathcal F(M')\preceq(2+1/8)^a\mathcal F(M)\preceq2M'`$. The invariant $`M_*\preceq M\preceq L M_*`$ holds next with $`L^a+L/8`$, so $`O_p(\Lambda)`$ iterations suffice for $`L\le16`$. Now sample at rate $`\theta=C_p\Lambda^3/\varepsilon`$, sharing only indices and probabilities. The same probability bounds hold with $`w_i`$ in place of $`z_i`$ after adjusting constants. The cost so far is $`\widetilde O_p(s(d^2+d/\varepsilon))`$.

**Accuracy near the optimum.** In coordinates $`y=M_*^{1/2}z`$, set $`v_i=M_*^{-1/2}c_i/w_i^{1/p}`$, so $`\|v_i\|_2=1`$ and $`\sum w_i v_i v_i^\top=I`$. Write $`f(y)=\sum w_i|v_i^\top y|^p`$, $`K=\{f\le1\}`$, $`h(y)=\max_i|v_i^\top y|`$. Use hats for sampled functions with weights $`\hat w_i=\xi_i w_i/\pi_i`$ and independent selection indicators $`\xi_i`$.

The $`h`$-covering numbers satisfy $`\log N(K,\eta)\le C_p\Lambda\eta^{-p}`$ for $`0<\eta\le1`$. Indeed $`\|y\|_2^2\le h(y)^{2-p}f(y)`$, so $`K`$ lies in the Euclidean unit ball and a cell of radius $`t`$ in $`h`$ has Euclidean diameter $`O_p(t^{1-p/2})`$. In a Euclidean ball of radius $`R`$, a set separated by $`\rho`$ in the maximum of $`n`$ unit projections has log cardinality $`O(1+R^2\log(2n)/\rho^2)`$. The symmetric set with all projections at most $`B=C\sqrt{\log(2n)}`$ in magnitude has Gaussian mass at least $`1/2`$. Translate it by $`2B/\rho`$ times each centered point. The translates are disjoint up to boundaries and each mass is at least $`\exp(-2B^2R^2/\rho^2)/2`$ by averaging opposite Gaussian shifts. Subdivide each cell by a maximal $`t/2`$-separated set and sum the log bounds over dyadic scales.

For fixed $`y_0\in K`$, $`0<\delta\le1`$, let $`D(y_0,\delta)`$ be the supremum over $`u\in K`$ of the absolute increment of $`\hat f-f`$ from $`y_0`$ to $`y_0+\delta u`$. We claim

```math
\mathbb E D(y_0,\delta)
\le C_p\delta\sqrt{\Lambda^3/\theta}\,(1+\mathbb E D(0,1)).
```

Symmetrize by subtracting an independent copy, swapping each pair at random and applying the triangle inequality. It suffices to bound twice the expected supremum of the signed sample increments, omitting $`\pi_i=1`$. Given the sample put $`M_0=\sup_K\hat f`$, $`t_i=|v_i^\top(u-u')|`$ and $`b_i=|v_i^\top(y_0+\delta u)|+|v_i^\top(y_0+\delta u')|`$. By the mean value theorem and $`\hat w_i\le C_p/\theta`$ on unsaturated rows the variance proxy of a signed difference is at most

```math
\frac{C_p\delta^2}{\theta}\sum_i\hat w_i t_i^2 b_i^{2p-2}
\le \frac{C'_p\delta^2}{\theta}M_0 h(u-u')^p.
```

Apply Hölder with exponents $`p/(2-p)`$ and $`p/(2p-2)`$, bound the excess powers of $`t_i`$ by the maximum and use $`\sum\hat w_i(t_i^p+b_i^p)\le C_p M_0`$. Link each dyadic net center to its parent starting at zero. The expected maximum absolute signed difference at each level is bounded by the square root of the variance proxy times $`O(\sqrt{\log(2N)})`$ for $`N`$ links by the sign exponential moment. The scale factors cancel. Sum $`O_p(\Lambda)`$ levels, with remaining error bounded by $`C_p\delta n2^{-J}/\theta`$ after $`J`$ levels by the mean value theorem. Since $`\mathbb E M_0\le1+\mathbb E D(0,1)`$ this proves the claim.

Scale the feasible hyperplane so its true minimizer $`y_0`$ has $`f(y_0)=1`$. The scalar remainder satisfies

```math
|a+t|^p-|a|^p-p\,\mathop{\mathrm{sgn}}\nolimits(a)|a|^{p-1}t
\asymp_p t^2(|a|+|t|)^{p-2}.
```

At $`(0,0)`$ take both sides zero. Otherwise normalize $`|a|+|t|=1`$ and use strict convexity and Taylor expansion at $`t=0`$. For a feasible displacement $`\delta u`$ with $`f(u)=1`$, the linear terms sum to zero. Hölder applied to $`|t|^p=[t^2(|a|+|t|)^{p-2}]^{p/2}(|a|+|t|)^{p(2-p)/2}`$ yields an increase at least $`c_p\delta^2`$, since the weighted sum of $`(|a|+|t|)^p`$ is at most $`2^p`$.

Apply the claim first at $`(0,1)`$ and then at $`(y_0,\sqrt\varepsilon)`$. For large enough sampling constant, Markov's inequality gives $`D(0,1)\le1/2`$ and $`D(y_0,\sqrt\varepsilon)\le\min(1,c_p)\varepsilon/8`$ simultaneously with probability $`0.99`$. Thus $`\hat F`$ is globally comparable to $`F`$. The sampled increase on the boundary is at least $`7c_p\varepsilon/8`$ and convexity extends this outside. Any feasible point within $`b_p\varepsilon`$ of the sampled optimum in original units lies inside for small $`b_p`$, since $`\min F\ge2^{-p/2}`$. Applying the increment bound inside gives $`F\le(1+\varepsilon)\min F`$.

**Solving the sampled problem.** Relabel the $`m=\widetilde O_p(d/\varepsilon)`$ sampled rows and put $`\lambda_i=1/\pi_i`$. The unweighted sampled Gram matrix has polynomially bounded eigenvalues and inverse eigenvalues by global comparability and the polynomial upper bound on $`\lambda_i`$. Write $`z=\ell+(I-\ell\ell^\top)u`$ with $`u`$ in a polynomial box containing an optimizer, starting at zero. At each step communicate all $`m`$ residuals to inverse polynomial accuracy $`\beta`$, then their derivative coefficients for $`\hat F`$ and the summed gradient $`\tilde g`$. This costs $`\widetilde O_p(s(m+d))`$ bits. For $`\delta`$ a small constant times $`\varepsilon`$, take $`\beta`$ small enough that the gradient error paired with every box displacement $`x`$ is at most $`\delta`$, by $`(p-1)`$-Hölder continuity. Set $`\rho_i`$ to the larger of $`\beta`$ and the absolute approximate residual. Define

```math
h_i(t)=\lambda_i\min(\rho_i^{p-2}t^2,|t|^p),\qquad H(x)=\sum_i h_i(c_i^\top x).
```

For constants $`c_1,C_1>0`$ depending on $`p`$, the true nonlinear remainder is between $`c_1 H-\delta`$ and $`C_1 H+\delta`$ by the scalar estimate. For residuals smaller than $`2\beta`$ the only ambiguity occurs for $`|c_i^\top x|\le3\beta`$, costing $`O_p(\lambda_i\beta^p)`$ per row.

We construct $`\widetilde H`$ from $`\widetilde O_p(d)`$ full rows, with $`|\widetilde H-H|\le H/2+\delta`$ uniformly in the box. Use all pairs $`\alpha=(L,\eta)`$ of dyadic levels from $`\delta`$ up to a polynomial upper bound on $`H`$ and dyadic scales from $`1`$ down to $`T^{-2}`$. For positive weights $`w_i`$ (fresh notation), define

```math
\begin{aligned}
h_i(t_{i\alpha})&=L\eta^2 w_i,\quad t_{i\alpha}>0,\qquad b_{i\alpha}=w_i/t_{i\alpha}^2,\\
M_\alpha&=\sum_i b_{i\alpha} c_i c_i^\top,\qquad
l_{i\alpha}=b_{i\alpha}c_i^\top M_\alpha^{-1}c_i .
\end{aligned}
```

Choose $`w_i\asymp_p g_i(w)=1/m+\sum_\alpha l_{i\alpha}`$. Iterate $`u\mapsto(u+\log g(e^u))/2`$ in log weights. At a fixed scale, $`\log b_i`$ has slopes $`0`$ or $`1-2/p`$ in $`u_i`$, and

```math
\frac{\partial\log l_i}{\partial\log b_j}
=\mathbf1_{i=j}-\frac{b_j(c_i^\top M^{-1}c_j)^2}{c_i^\top M^{-1}c_i}.
```

The subtracted matrix is nonnegative with row sums one. Hence the averaged update has nonnegative derivatives with row sums at most $`1/p`$, including convex mixing across scales. Integrate along segments across the finitely many breakpoints. The fixed weights lie in $`[1/m,1+J]`$ for $`J`$ pairs since the $`l_i`$ are leverage scores. Clip to this interval and use constant-factor estimates at each step. Contraction gives bounded log error after $`O_p(\Lambda)`$ steps from zero log weights. At each scale sketch the rows $`\sqrt{b_i}c_i^\top`$ as in the initial normalization to approximate $`M`$ within a constant factor. Broadcast this estimate and aggregate $`O(\Lambda)`$ random sign projections after whitening, estimating all $`l_i`$ as in the index selection. All nonzero scales and eigenvalues are polynomially bounded above and below. This costs $`\widetilde O_p(s(d^2+m))`$ bits in total. We have $`\sum w_i=O_p(1+r\Lambda^2)`$ and $`c_i^\top M_\alpha^{-1}c_i/t_{i\alpha}^2=O_p(1)`$.

Fix $`L`$, suppress it from subscripts and use $`K_L=\{H\le L\}`$ with distances $`d_\eta(x,y)=\max_i |c_i^\top(x-y)|/t_{i\eta}`$. The square root of each loss is concave increasing on the positive axis and vanishes at zero, so $`H(x-y)\le4L`$ on this set. The ratio $`h_i(bt)/h_i(t)`$ lies between $`b^2`$ and $`b^p`$ for $`b\ge0`$, $`t>0`$. At $`\eta=1`$ put $`D^2=x^\top M_1 x`$. Then $`d_1(x,0)\le C_pD`$ and $`1\ge D^2/(1+C_pD)^{2-p}`$, giving a fixed root radius $`R_0`$. Within a cell of $`d_\eta`$-radius $`R_0`$ the ratio bound implies

```math
4L\ge H(x-y)\ge c_p L\eta^2(x-y)^\top M_\eta(x-y).
```

In $`M_\eta^{1/2}`$ coordinates the defining projections for $`d_\eta`$ have bounded norm. Also $`d_{\eta/2}\le4^{1/p}d_\eta`$. The Gaussian packing argument above therefore refines cells to radius $`R_0`$ in the next distance with total log count $`O_p(\Lambda/\eta^2)`$, summing geometric bounds.

Sample independently with probabilities $`q_i=\min(1,Rw_i)`$ rounded upward within a factor two, $`R`$ a large fixed power of $`\Lambda`$ times a large constant. Use inverse-probability weighting to obtain $`\widetilde H`$. For parent and child centers write $`h_i[x]=h_i(c_i^\top x)`$. Subadditivity of the square roots gives

```math
(h_i[x]-h_i[y])^2\le2h_i[x-y](h_i[x]+h_i[y])
\le C_pL\eta^2w_i(h_i[x]+h_i[y]).
```

As above, symmetrize and omit saturated terms. With $`M_L=\sup_{K_L}\widetilde H/L`$, the signed increment has variance proxy at most $`C_p L^2\eta^2 M_L/R`$. The maximum per level thus has conditional expectation $`O_p(L\sqrt{M_L\Lambda/R})`$. The final error is $`O_p(LmT^{-2}/R)`$ since $`h_i[x]\le C_pLw_i`$ on the root cell. For $`D_L=\mathbb E\sup_{K_L}|\widetilde H-H|/L`$ this gives

```math
D_L\le C_p\left(\sqrt{(1+D_L)\Lambda^3/R}+mT^{-2}/R\right).
```

Markov's inequality and a union bound over $`L`$ give error at most $`L/4`$ on each set with any desired inverse logarithmic failure probability. Take the first level at or above $`H(x)`$ to obtain the required error. The expected row count is at most $`2R\sum w_i`$. Cap it at a further logarithmic multiple, charging overflow to failure.

**Descent.** Locally minimize $`Q(x)=\tilde g^\top x+A_0\widetilde H(x)`$ over feasible box displacements within additive $`\delta`$, taking $`A_0\ge2C_1`$. A dyadic grid suffices since all Lipschitz constants on the box are polynomial. The actual increase is at most $`Q(x)+(2+A_0)\delta`$. If $`x_*`$ points to a sampled optimum and $`\Delta`$ is the current sampled gap, then for $`0< t<1`$,

```math
Q(tx_*)\le-t\Delta+
(3A_0t^p/2-c_1t)H(x_*)+(2t+A_0)\delta.
```

This follows from $`H(tx_*)\le t^pH(x_*)`$ and the lower remainder bound. Choose a small constant $`t`$ so the coefficient is nonpositive. The new gap is at most $`(1-t)\Delta+(5+2A_0)\delta`$. Taking $`\delta`$ sufficiently small relative to $`b_p t\varepsilon`$ and iterating $`O_p(\Lambda)`$ times reaches the needed accuracy. Each step uses fresh randomness after fixing the current point. All sample sizes and message lengths can be capped and all failure probabilities summed to less than $`1/3`$. This proves the communication bound. The communication cap also applies if a preliminary sketch fails. The norm guarantee follows by taking the $`p`$th root. If necessary, hardwire a rational $`p'`$ in a compact subinterval of $`(1,2)`$ with $`|1/p'-1/p|\le\varepsilon/(16\log(2n))`$ and solve to accuracy $`\varepsilon/2`$. Norm comparison costs at most $`n^{2|1/p'-1/p|}`$.

**Lower bounds.** We give details to handle the stated success probability. To force $`\Omega(sd^2)`$ bits take $`a=\lfloor d/2\rfloor`$ and impose $`x_1=1`$, $`x_i=2x_{i-1}`$ for $`2\le i\le a`$, and $`y_j=\sum_{i=1}^a Z_{ji}x_i`$ for $`j\le d-a`$. The optimum is zero and the binary digits of $`(y_j+2^a-1)/2`$ recover the signs $`Z_{ji}`$. Split each independent uniform sign uniformly among sign tuples with that sum on the largest odd number of servers. Given all other shares, each position on one link remains an independent fair bit whenever the others sum to zero, with probability at least $`1/2`$. The binary entropy bound for error $`1/3`$ gives $`\Omega(d^2)`$ expected bits per active link on this same distribution. For $`d=1`$ just impose $`x_1=Z`$. A single server also achieves $`\widetilde O_p(d^2)`$ by sending independent exact equations for consistent systems, or otherwise the column indices, $`X^\top X`$ and a dyadic optimizer in the normalized box to additive error $`\varepsilon`$. Here take $`S=I`$.

For $`s\ge2`$ and small $`\varepsilon`$ let $`N=\lfloor c_p/\varepsilon\rfloor`$ for a small constant. Give each variable $`z_j`$ its own $`N`$ residuals $`a_{ji}z_j-b_{ji}`$ with independent uniform signs. One server holds all $`b`$ and the largest odd number among the others split all $`a`$ as above. On a given active link condition on the other $`a`$ shares and on $`b`$ outside the free positions. In block $`j`$ the remaining inputs are independent uniform sign strings $`X_j,Y_j`$ of length $`m_j`$, one on each side. With probability $`1-e^{-\Omega(N)}`$, $`m_j\ge N/4`$. The inner product $`W_j=X_j^\top Y_j`$ differs from $`S_j=\sum_i a_{ji}b_{ji}`$ by a known offset.

The average block loss is $`f_u(z)=((1+u)|1-z|^p+(1-u)|1+z|^p)/2`$ for $`u=S_j/N`$. Its minimizer satisfies

```math
u=k(z)=\frac{(1+z)^{p-1}-(1-z)^{p-1}}{(1+z)^{p-1}+(1-z)^{p-1}}.
```

On $`[-1/2,1/2]`$, $`k`$ is Lipschitz and $`f_u`$ uniformly strongly convex. Clip the output to this interval, estimate $`S_j`$ by $`Nk(z)`$ and subtract the offset. Except for blocks with $`|u|>k(1/2)`$ the squared error is bounded by $`C_pN^2`$ times the excess average block loss. On success total squared error is at most $`C_p\varepsilon dN^2+4N^2B`$ where $`B`$ counts exceptions and $`\mathbb E B\le 2de^{-cN}`$ by sign concentration. Repeat independently $`R`$ times and take coordinate medians. Except with probability $`e^{-cR}`$ at least $`7R/12`$ runs succeed, so the bound inflates at most twelvefold by summing errors over successful runs. Clip each estimate to $`[-D\sqrt N,D\sqrt N]`$, round to integers and append these estimates from the coordinator side to the link transcript for analysis. The mean squared error divided by $`dN`$ is at most

```math
C_p(\varepsilon N+Ne^{-cN}+D^2 e^{-cR}+e^{-cD^2}+1/N),
```

using the sign-sum tail for $`W_j`$. This can be made arbitrarily small by taking $`D,R`$ large constants in that order, $`c_p`$ small and $`N`$ large.

For completeness, a distribution on $`m`$ signs with entropy at least $`m(\log 2-\eta)`$ has at least $`(1/2+\gamma)m`$ covariance eigenvalues above $`\gamma`$ for small absolute $`\gamma,\eta>0`$. Add independent uniform noise on $`[-1,1]^m`$. The shifted cubes have disjoint interiors. Gaussian maximal entropy gives $`\det(\mathop{\mathrm{Cov}}\nolimits+I/3)^{1/m}\ge8e^{-2\eta}/(\pi e)`$. If a fraction $`1/2-\gamma`$ of the eigenvalues are at most $`\gamma`$, the trace bound $`m`$ and concavity of log in each group give an upper bound tending to $`\sqrt7/3<8/(\pi e)`$ as $`\gamma\to0`$.

Condition further on the coins and augmented transcript. The two sides remain independent by the rectangle property of a deterministic two-party protocol. Where both block entropies satisfy the bound, $`\mathop{\mathrm{Var}}\nolimits(W_j)`$ is at least the trace of the product of the covariances, hence at least $`2\gamma^3m_j`$ by intersecting their large-eigenvalue subspaces. The estimates are transcript functions, so the small error above forces expected total block entropy deficit $`\Omega(dN)`$ by choosing the normalized error below $`\gamma^3/8`$ and discarding short blocks. By subadditivity this deficit is at most the information in the transcript. The appended estimates cost only $`O_D(d\log(2N))`$ bits and $`R`$ is constant. Summing over the active links yields $`\Omega_p(sd/\varepsilon)`$, as required.
