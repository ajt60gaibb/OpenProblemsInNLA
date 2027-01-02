# TR-66 — Subcubic quantum fitting with classical CP factors

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed $`k`$ and $`0<\varepsilon<0.1`$, given coherent fiber access to a real $`n\times n\times n`$ tensor $`A`$ at cost $`O(n)`$ per fiber and access to QRAM, can a quantum algorithm in $`O_{k,\varepsilon}(n^{3-c})`$ time for some $`c>0`$ output classical factors of CP rank at most $`k`$ with squared Frobenius error at most $`(1+\varepsilon)\mathop{\mathrm{OPT}}\nolimits`$ with probability $`0.9`$? Assume an attained positive optimum and the bit-size, factor-norm and residual promises of Thm. G.7 with sufficiently small bit exponent.

**Source.** Song, Woodruff & Zhang (2025, revised 2026), concluding questions and Thm. G.7. [*Sublinear Time Quantum Sensitivity Sampling*](https://arxiv.org/abs/2509.16801).

## Proposed solution

**Answer and model.** Yes, with $`k,\varepsilon`$ fixed and sufficiently small bit exponent. Use coherent access to all three fiber orientations as in Appendix K of Song, Woodruff and Zhang, with ordinary binary rational or fixed-point entries. The intermediate spaces can have much larger dimension than $`k`$. Enforcing CP rank only at the final fit avoids the restriction illustrated in their Remark G.5. Constants below can be very large.

Fix an attained optimum $`A_*`$, put $`D=\|A-A_*\|_F=\sqrt{\mathrm{OPT}}>0`$, and choose rational $`0<\eta\le\varepsilon/100`$. Use Frobenius norms unless indicated. Let $`L=O(n^\delta)`$ be an integer at least the input bit bound, $`n^\delta`$ and $`\log_2(2n)`$. A nonzero entry has magnitude at least $`2^{-L}`$. The residual promise yields $`D\ge\lambda=2^{-2L}`$. Round queried entries on demand to a common dyadic grid with error at most $`\eta\lambda/n^2`$. The resulting $`A'`$ has $`O_\varepsilon(L)`$ bits per entry,

```math
\|A'-A\|\le\eta D,\qquad \|A'-A_*\|\le D'=(1+\eta)D.
```

Neither $`D`$ nor $`D'`$ is needed by the algorithm. For each mode $`j`$ there is an orthogonal projector $`R_j`$ of rank at most $`k`$ such that

```math
(A_*)_{(j)}=A_{(j)}R_j .
```

Indeed fixing the other two factor matrices, the rows of an admissible unfolding can vary independently over the span of their paired column products. Optimality is precisely rowwise least squares.

**Sampling the mode spaces.** First use ideal sampling. For $`M=A'_{(j)}`$ start at $`S=0`$ and up to $`k`$ times add a column sampled proportionally to $`\|(I-P_S)M_i\|^2`$, where $`P_S`$ projects onto the current span. Stop if all residuals vanish. Then

```math
\mathbb E\|(I-P_S)M\|^2\le k!(k+1)(D')^2 .
```

For rank at most $`k`$ the residual vanishes. Otherwise let $`\mu_i`$ denote the squared singular values in decreasing order. For a given ordered selection the product of numerators is its Gram determinant. Best rank approximation bounds the product of denominators below by $`\prod_{a=1}^k\sum_{i\ge a}\mu_i\ge e_k(\mu)`$, the latter by keeping increasing index lists. For unordered selections include a factor $`k!`$. By appending one column and applying Cauchy–Binet,

```math
\sum_{|I|=k}\det(M_I^TM_I)\|(I-P_{\mathop{\mathrm{im}}\nolimits M_I})M\|^2
=(k+1)e_{k+1}(\mu).
```

Each product in $`e_{k+1}`$ uses an index exceeding $`k`$, so $`e_{k+1}\le e_k\sum_{i>k}\mu_i`$. The last tail is at most $`(D')^2`$ by comparison with the optimum unfolding. This proves the estimate.

With $`C=1000k!(k+1)`$ the residual $`Z=(I-P_S)M`$ satisfies $`\|Z\|^2\le C(D')^2`$ except with probability $`0.001`$. Freeze $`S`$. If $`Z\ne0`$, take $`t=\lceil1000Ck/\eta^2\rceil`$ independent draws with replacement at probabilities $`p_i=\|Z_i\|^2/\|Z\|^2`$, and add the corresponding original columns of $`M`$. Let $`P_j`$ project onto the enlarged space. With $`R=R_j`$ consider the analytical estimator

```math
P_SMR+\frac1t\sum_{\nu=1}^t\frac{Z_{i_\nu}R(i_\nu,:)}{p_{i_\nu}}.
```

Its columns lie in the enlarged space. It is unbiased for $`MR`$ and has mean square error at most $`\|Z\|^2\|R\|_F^2/t\le k\|Z\|^2/t`$ by independence. Thus except with conditional probability $`0.001`$, $`\|(I-P_j)MR\|\le\eta D'`$, also immediate for zero residual. Adding rounding error gives $`\|(I-P_j)(A_*)_{(j)}\|\le3\eta D`$.

Put $`P=P_1\otimes P_2\otimes P_3`$. The three mode projections commute and their squared losses bound that of their product by summation. With failure probability at most $`0.006`$,

```math
\|A_*-PA_*\|\le6\eta D,\quad
\|A-PA_*\|\le(1+6\eta)D,\quad
\|(I-P)A'\|\le2D .
```

The projected competitor still has CP rank at most $`k`$.

**Estimating the projection.** Take independent sampled columns as rational basis matrices $`C_j`$ with $`d_j\le k+t`$ columns. The conceptual matrix $`B=C_1\otimes C_2\otimes C_3`$ has $`d=d_1d_2d_3`$ columns and projector $`P`$. Put $`Q=B(B^TB)^{-1/2}`$ for analysis. Sample $`u=\lceil10^4(d^2+d/\eta^2)\rceil`$ rows independently at probabilities

```math
\pi_i=\|Q(i,:)\|^2/d=\prod_{j=1}^3 \frac{P_j(i_j,i_j)}{d_j} .
```

These are three independent length-$`n`$ distributions computed from the diagonals of $`C_j(C_j^TC_j)^{-1}C_j^T`$. Query only the sampled entries of the vectorization $`a'`$ of $`A'`$. Let $`S`$ now have rows $`e_i^T/\sqrt{u\pi_i}`$ and compute

```math
\widehat z=(B^TS^TSB)^{-1}B^TS^TSa',\qquad
\widehat a=B\widehat z .
```

Only the rational weights $`1/(u\pi_i)`$ and sampled rows are needed. Declare failure if singular. For $`e=(I-P)a'`$, independence and $`Q^Te=0`$ give

```math
\mathbb E\|Q^TS^TSQ-I\|_F^2\le d^2/u,\qquad
\mathbb E\|Q^TS^TSe\|^2\le d\|e\|^2/u .
```

Indeed a single unaveraged Gram contribution has Frobenius norm $`d`$, while the cross term has second moment at most $`\sum_{i:\pi_i>0}\|Q(i,:)\|^2 e_i^2/\pi_i\le d\|e\|^2`$. Except with probability $`0.001`$ the first difference has operator norm at most $`1/2`$ and the second vector has norm at most $`\eta\|e\|`$. The normal equations in orthonormal coordinates then give

```math
\|\widehat a-Pa'\|\le2\eta\|e\|\le4\eta D,\qquad
\|\widehat a-PA\|\le5\eta D .
```

**A small CP fit.** For $`d_j\times k`$ variables $`U_j`$ let $`z(U)=\sum_{i=1}^k U_1(:,i)\otimes U_2(:,i)\otimes U_3(:,i)`$. Find a rational point with

```math
g(U)=(z(U)-\widehat z)^TB^TB(z(U)-\widehat z)
```

within $`(\eta\lambda)^2`$ of its infimum. This polynomial has degree at most six in a fixed number of variables and $`B^TB=\bigotimes_j(C_j^TC_j)`$. Return the three classical matrices $`C_jU_j`$, giving tensor $`X`$. Since $`PA_*`$ is feasible,

```math
\|\widehat a-X\|\le\|\widehat a-PA_*\|+\eta D,\qquad
\|PA-X\|\le\|PA-PA_*\|+11\eta D.
```

Adding the same orthogonal residual $`(I-P)A`$ to the two comparisons gives $`\|A-X\|\le(1+17\eta)D`$. Squaring proves the required error.

**Coherent sampling.** At each step the current basis is classical. Clear the common dyadic denominator, store independent integer basis columns $`C`$ in QRAM, and precompute $`G=C^TC`$, its determinant and adjugate. For a candidate integer fiber $`x`$ the integer

```math
w_i=\det(G)\|x\|^2-(C^Tx)^T\mathop{\mathrm{adj}}\nolimits(G)(C^Tx)
```

is proportional to its squared residual. Use $`\|x\|^2`$ for empty $`C`$. All integers have $`O_{k,\varepsilon}(L+\log n)`$ bits because the number of columns is fixed.

Allow total variation error $`\xi`$ per call, with $`\xi`$ at most $`0.001`$ divided by the fixed maximum number of calls. Use quantum search for $`w_i\ge2^a`$ and binary search in the bit range to find the largest such exponent, including the possibility of no positive weight. Take the smallest power of two $`M_0\ge32 n^2/\xi`$ and set $`b_i=\lfloor M_0 w_i/2^{a+1}\rfloor`$. Search uniformly for a pair $`(i,j)`$ with $`0\le j< M_0`$ and $`j< b_i`$, padding the index range to a power of two with rejected candidates. The maximum $`b_i`$ is at least $`M_0/2`$, so the marked fraction is at least $`1/(4n^2)`$. Conditional on success the index has probabilities proportional to $`b_i`$, within total variation $`2n^2/M_0`$ of the target by summing rounding losses.

In both searches a nonempty marked fraction is $`\Omega(n^{-2})`$. Try direct measurement and also choose a uniform number of Grover iterations from zero through $`R-1`$ for $`R`$ a sufficiently large multiple of $`n`$. For fraction $`\sin^2\theta\le1/2`$, positive, the latter success probability is $`1/2-\sin(4R\theta)/(4R\sin(2\theta))`$, bounded below by a constant. Direct measurement covers larger fractions. Verify answers and amplify to total failure at most $`\xi/2`$ per call including all threshold tests. Symmetry gives uniformity on marked pairs. This uses $`O_{k,\varepsilon}(n\mathop{\mathrm{polylog}}\nolimits n)`$ weight evaluations per call.

**Bit costs.** Put $`H=L+\lceil\log_2(2n)\rceil`$. A weight test uses one coherent fiber read, reversible arithmetic and uncomputation, in $`O_{k,\varepsilon}(nH^{O(1)})`$ time. Even logarithmic auxiliary quantum space beyond the fiber register suffices. For each binary position count the signed contributions to that position of the products in a dot product. Each count has magnitude $`O_{k,\varepsilon}(nH)`$ and can be accumulated reversibly in $`O_{k,\varepsilon}(\log n)`$ bits, copied as needed and uncomputed by reversing the scan. From these binary counts, shifts, sums and a constant number of multiplication layers give the comparison bit. Carry-save addition trees followed by parallel carry propagation give bounded fan-in depth $`O(\log H)+O_{k,\varepsilon}(1)`$, including multiplication via partial products. For non-dyadic rationals initial conversion to fixed point also has logarithmic depth by the [Hesse–Allender–Barrington division theorem](https://doi.org/10.1016/S0022-0000%2802%2900025-9), replacing majority gates with sums and comparisons. A depth-$`h`$ binary circuit can evaluate one output reversibly with $`O(h)`$ work bits and $`O(4^h)`$ leaf calls by recursively computing children and uncomputing them after use. Recomputing counts and input bits this way preserves the stated time.

The fixed-size Gram matrices use $`O_{k,\varepsilon}(H)`$-bit entries after clearing common denominators. Their inverses do also, by determinants. Each length-$`n`$ leverage distribution therefore uses a common denominator and can be sampled classically by integer rejection from the next power of two, capping attempts at total failure probability $`0.001`$. Regression uses only constantly many samples and rational operations. The coefficients of $`g`$ have $`O_{k,\varepsilon}(H)`$ bits.

Bisect $`[0,g(0)+1]`$ for the infimum, testing $`g(U)< c`$ and retaining a rational witness for the feasible upper end. This takes $`O_{k,\varepsilon}(H)`$ tests and needs no minimizer for the compressed problem. For clarity, fixed-dimensional real algebraic sampling here needs only open cells. For a finite family of nonzero testing polynomials, take the square-free part of their product in the last variable over the rational function field of the others. Project its leading coefficient, discriminant and all denominators, including those in divisibility identities preserving the same zero set under specialization. Include polynomials independent of the last variable directly and omit identically zero projection factors. Recursively partition a dense open subset of the base into connected open cells avoiding their zeros. On each cell the distinct ordered real roots are continuous with constant count. Between them, including exterior intervals, the original signs are constant. At each rational base sample isolate roots by Sturm sequences and take a rational point per open interval. These cells cover a dense open set, enough to hit every nonempty strict sublevel set. Constant polynomials are handled directly.

The number of variables, degrees, projection stages and cells depend only on $`k,\varepsilon`$. After clearing denominators the bit lengths remain $`O_{k,\varepsilon}(H)`$ at each fixed stage. Cauchy's bound and the nonzero integer discriminant give logarithmic root magnitude and separation bounds of this order for square-free univariate polynomials. Bisecting only root-containing intervals therefore takes $`O_{k,\varepsilon}(H)`$ sign evaluations per stage and yields rational samples of the same bit order. These tests take polynomial bit time in $`H`$, with constants depending on $`k,\varepsilon`$. Forming the classical factors costs $`O_{k,\varepsilon}(nH^{O(1)})`$.

Coupling the adaptive calls adds at most $`0.001`$ to failure. Combining all bounds gives failure at most $`0.009`$ and worst-case time $`O_{k,\varepsilon}(n^2 H^{O(1)}\mathop{\mathrm{polylog}}\nolimits n)`$, subcubic for sufficiently small $`\delta`$.
