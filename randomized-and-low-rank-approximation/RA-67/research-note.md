# RA-67 — A fixed-rank scheme for entrywise cubic loss

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed $`k`$ and $`\epsilon>0`$, given a rational $`m\times n`$ matrix $`A`$, can one produce in polynomial time a rank-at-most-$`k`$ matrix $`B`$ satisfying

```math
\|A-B\|_{\ell_3}\le(1+\epsilon)\min_{\mathop{\mathrm{rank}}\nolimits X\le k}\|A-X\|_{\ell_3},
```

where $`\|Y\|_{\ell_3}=(\sum_{ij}|Y_{ij}|^3)^{1/3}`$?

**Source.** Anderson, Bakshi and Hopkins (2026), abstract and introduction, first uncovered integer exponent. [arXiv 2604.22699](https://arxiv.org/abs/2604.22699).

## Proposed solution

**A regression rule with a constant-size description.** All constants below may depend on fixed $`k`$ and the required accuracy. In a subspace of dimension $`1\le r\le k`$ choose a basis $`U`$ maximizing absolute determinant in fixed coordinates among columns of $`\ell_3`$ norm at most one. Each column has norm one. Replacing one column by a normalized combination and using maximality gives

```math
 \|x\|_\infty\le\|Ux\|_3\le r\|x\|_\infty .
```

For row $`u_i^\top`$ of $`U`$ put $`w_i=\sum_l|u_{il}|^3/r`$. These are probabilities, and $`b_i=u_i/w_i^{1/3}`$ has bounded $`\ell_1`$ norm on their support. For a response $`f`$ write $`L(x)=\|Ux-f\|_3^3`$, let $`x_*`$ minimize it, and set $`R=L(x_*)`$ and $`D(x)=L(x)-R`$.

Take five independent blocks, each of $`t`$ independent samples with replacement from $`w`$. Define

```math
 L_j(x)=t^{-1}\sum_{i\ \mathrm{in\ block}\ j}
             |u_i^\top x-f_i|^3/w_i .
```

Rows of zero weight are zero in the design and contribute nothing to loss differences. For any fixed small $`\delta,\eta>0`$ a constant $`t`$ suffices for both facts below.

* With probability at least $`1-\eta`$, every block satisfies $`t^{-1}\sum_i|b_i^\top v|^3\ge\frac12\|v\|_\infty^3`$ for all $`v`$, summing over its samples. Call this response-independent event $`\mathcal E`$. The expectation is $`\|Uv\|_3^3`$. On the unit cube the summands are uniformly bounded and Lipschitz, so Chebyshev's inequality on a finite net of the unit sphere in the infinity norm, followed by homogeneity, proves the claim.
* For each fixed response, with probability at least $`1-\eta`$, all five blocks simultaneously satisfy

```math
 |L_j(x)-L_j(x_*)-D(x)|\le\delta(R+D(x))\qquad\text{for every }x .
```

To prove the second fact set $`\zeta_i=(u_i^\top x_*-f_i)/(w_i R)^{1/3}`$ on the support, taking zero if $`R=0`$. Then $`\mathbb E_w|\zeta_i|^3\le1`$. Put $`a=\max(R^{1/3},\|x-x_*\|_\infty)`$ and ignore the trivial case $`a=0`$. Dividing the sample difference by $`a^3`$ gives the empirical mean of

```math
 H_i(v,s)=|s\zeta_i+b_i^\top v|^3-|s\zeta_i|^3,\quad
 v=(x-x_*)/a,\quad s=R^{1/3}/a .
```

Its expectation is $`D(x)/a^3`$. Uniformly on $`\|v\|_\infty\le1`$, $`0\le s\le1`$, the absolute value is bounded by $`C_k(1+|\zeta_i|^2)`$. The envelope on $`|\zeta_i|>K`$ has expectation $`O_k(1/K)`$ for $`K\ge1`$. Choose $`K`$ large enough that both the true and empirical tails are small to any prescribed constant tolerance and failure probability, by Markov's inequality on the empirical envelope. On the remaining samples the functions are uniformly bounded and Lipschitz with constants depending only on $`k,K`$. A finite net and Chebyshev's inequality give the desired uniform accuracy by increasing $`t`$. Finally $`a^3\le4(L(x)+R)\le8(R+D(x))`$. These choices use only fixed parameters.

**Controlling failed responses.** For blocks of full design rank define $`\widehat x`$ to be the lexicographically least minimizer of

```math
 F(x)=\sup_y\ \mathrm{median}_{1\le j\le5}\{L_j(x)-L_j(y)\}.
```

Each block loss is continuous and coercive. On compact sets of $`x`$ the supremum is therefore attained over a common compact set of $`y`$. Thus $`F`$ is continuous and, by testing $`y=0`$, coercive. Its minimizer set is nonempty and compact. On the second event above, $`F(x_*)\le\delta R`$ and testing $`y=x_*`$ gives $`F(\widehat x)\ge(1-\delta)D(\widehat x)-\delta R`$. Hence $`D(\widehat x)\le2\delta R/(1-\delta)`$.

On $`\mathcal E`$ alone put $`T=\mathrm{median}_j L_j(x_*)`$. We have $`F(x_*)\le T`$, and in each block $`\|x-x_*\|_\infty^3/2\le4(L_j(x)+L_j(x_*))`$. Testing $`y=x_*`$ thus gives $`F(x)\ge\|x-x_*\|_\infty^3/8-2T`$. The basis bounds imply $`D(\widehat x)\le C_k(R+T)`$. Each block has $`\mathbb E L_j(x_*)\le R`$, so independence and Markov give $`\Pr(T>uR)\le10u^{-3}`$ for $`R>0`$, and $`T=0`$ almost surely for $`R=0`$. In particular $`\mathbb E T^2=O(R^2)`$. Cauchy–Schwarz on failure of the second event and $`\Pr(\mathcal E)\ge1-\eta`$ now give

```math
 \mathbb E[D(\widehat x)\mid\mathcal E]
 \le C'_k(\delta+\sqrt\eta)R\le\rho R
```

for any desired small rational constant $`\rho>0`$ by choosing $`\delta,\eta<1/2`$ small enough. Sum these conditional expectations over all response columns using the same blocks. Some common choice has total cubic loss at most $`1+\rho`$ times the optimum for that subspace.

**Two descriptions.** Write $`O`$ for the optimal norm error on the given $`m\times n`$ matrix. Apply the rule to its columns using the column space of a best rank-at-most-$`k`$ fit. Stack the coefficient vectors as the rows of $`V\in\mathbb R^{n\times r}`$. Then $`UV^\top`$ has loss at most $`(1+\rho)O^3`$. Apply the rule again, to columns of $`A^\top`$ in the column space of $`V`$. Its best loss is bounded by the preceding fit transposed. If $`W`$ consists of basis columns of $`V`$, its determinant-maximizing basis is $`WH`$ for a constant-size matrix $`H`$. With the second coefficient vectors as rows of $`Z`$ the fit

```math
 B=ZH^\top W^\top
```

has loss at most $`(1+\rho)^2O^3`$. Include the zero matrix separately for zero-dimensional cases.

Enumerate dimensions, sample indices in both rounds and basis column indices. There are polynomially many choices. The unknown real parameters are the sampled design rows and positive reciprocal weights for each block, and $`H`$. Their total number is constant. Allow these to vary freely subject to full block ranks and positive weights. This includes the good description above and preserves the rank bound on every candidate. Each $`B_{ij}`$ uses just the first fit for response $`j`$ and the second for response $`i`$, together with $`H`$ and the chosen basis indices.

**Bit complexity and rational output.** Threshold tests on $`|A_{ij}-B_{ij}|^3`$ are first-order real formulas of constant size and degree. Absolute values and medians use finitely many order cases. The attained supremum, minimum and lexicographic tie rule use comparison with all feasible points and an attaining witness. Apply quantifier elimination per test, then a sign-invariant cylindrical algebraic decomposition for the resulting polynomials in the constant number of parameters, including all lower-dimensional cells. The fixed-dimension, bounded-degree algorithms in [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.](https://link.springer.com/book/10.1007/3-540-33099-2) give polynomial bit complexity, with algebraic sample points of bounded degree and polynomial description length. Each coefficient vector at such a point is determined by its own constant-size formula, so it too can be approximated to polynomially many bits in polynomial time. No continuity of the tie rule is required.

Return $`A`$ if its rank is at most $`k`$ and zero if $`k=0`$. Otherwise take a nonsingular minor of size $`l=k+1`$ with determinant $`D`$ and set $`M=mn`$, $`U_0=1+\max|A_{ij}|`$. By telescoping each determinant product against a rank-$`k`$ competitor of error at most one,

```math
 L_0=\min\{1,|D|/(l!\,l\,U_0^{l-1})\}\le O\le R_0=M U_0 .
```

Use thresholds $`T_j=(\rho L_0^3/M)(1+\rho)^j`$ starting at $`j=0`$ and ending strictly above $`(1+\rho)^2R_0^3`$. Their count and bit lengths are polynomial. For each entry round its loss up to the first strictly larger threshold. Ignore cells with an overflow and minimize the sum of these rational scores. The good description has no overflow. Each rounded score is at most $`1+\rho`$ times its true loss plus $`T_0`$, so the chosen sample has loss at most $`((1+\rho)^3+\rho)O^3`$.

Finally take a polynomial-bit rational bound $`P\ge1`$ on absolute entries of both factors $`ZH^\top,W`$ at the sample. Round each factor entry within $`\rho L_0/(Mk(2P+1))`$ before multiplying. Each product entry changes by at most $`\rho L_0/M`$, hence the norm changes by at most $`\rho O`$. The rational product has rank at most $`k`$. Choosing $`\rho`$ so that $`((1+\rho)^3+\rho)^{1/3}+\rho\le1+\epsilon`$ completes the proof.
