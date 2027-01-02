# RA-47 — Logarithmic gains from oversampling columns

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For each fixed $`2< p<\infty`$ and constant $`C>0`$, are there real $`n\times d`$ matrices for arbitrarily large $`k`$ such that every approximation $`A_{:,S}X`$ with $`|S|\le Ck\log d`$ has entrywise $`\ell_p`$ error at least $`\Omega_{p,C}(k^{1/2-1/p})`$ times the positive optimal rank-$`k`$ error in the same norm?

**Source.** Woodruff & Yasuda (2023), Question 1.14, Thm. 1.15 and p. 15. [*New Subset Selection Algorithms for Low Rank Approximation: Offline and Online*](https://arxiv.org/abs/2304.09217).

## Proposed solution

**Answer and notation.** Fix $`p>2`$ finite and $`C>0`$. Put $`q=p/(p-1)`$, $`\alpha=1/2-1/p`$ and $`\beta=\min(1,p-2)`$. We show that $`Ck\log d`$ columns suffice for distortion $`O_{p,C}(k^\alpha(\log k)^{-\beta/p})`$ for all sufficiently large $`k`$ and $`d>k`$. All matrix norms with a single subscript $`p`$ or $`q`$ below are entrywise.

**A column close to the others.** Choose $`8\le L\le c_p(\log k)^\beta`$ and $`m=\lceil kL\rceil`$. Let $`A_0=P+E`$ have $`m`$ columns, $`\mathrm{rank}\,P\le k`$, each column of $`E`$ of $`p`$-norm at most one. Write $`K`$ for the minimum distance of a column to the span of the rest in this norm. We prove

```math
 K\le D_p k^\alpha L^{-1/p}.
```

Suppose $`K>0`$. By duality there is a matrix $`\Phi`$ with $`\Phi A_0=K I_m`$ and each row of $`q`$-norm at most one. Let $`\Pi`$ project orthogonally onto the row space of $`P`$. For every $`m\times m`$ matrix $`G`$, cyclicity of trace, $`P(I-\Pi)=0`$ and Hölder give

```math
 K\,\mathrm{tr}((I-\Pi)G)
 =\mathrm{tr}((I-\Pi)G\Phi E)
 \le m^{1/p}\|(I-\Pi)G\Phi\|_q .
```

Write the nonzero columns of $`\Phi`$ as $`w_\ell^{1/q}x_\ell`$ where $`\|x_\ell\|_q=1`$. Thus $`\sum_\ell w_\ell\le m`$ and $`\sum_\ell w_\ell|x_{\ell i}|^q\le1`$ for each $`i`$. Set

```math
 h=L^{p/(p-2)},\quad \Lambda=h^{2/p},\quad
 y_{\ell i}=x_{\ell i}\mathbf1_{\{|x_{\ell i}|\ge h^{-1/q}\}},
 \quad M=\sum_\ell w_\ell y_\ell y_\ell^\top .
```

Each $`y_\ell`$ has support at most $`h`$, hence $`\|y_\ell\|_1\le h^{1/p}`$. Also $`|y_{\ell i}|\le h^{1/p}|x_{\ell i}|^q`$. It follows that $`\mathrm{tr}\,M\le m`$, all absolute row and column sums are at most $`\Lambda`$, and $`\|x_\ell-y_\ell\|_2^2\le h^{-(2-q)/q}=1/L`$. In particular $`\|M\|_{u\to u}\le\Lambda`$ for all $`1\le u\le\infty`$.

For $`r=\lfloor\sqrt\Lambda/8\rfloor`$, $`0\le t\le\Lambda`$ and $`\cos\theta=1-2t/\Lambda`$ take the polynomial

```math
 g(t)=\left(\frac{1+2\sum_{j=1}^r\cos(j\theta)}{2r+1}\right)^2
 =\left(\frac{\sin((2r+1)\theta/2)}{(2r+1)\sin(\theta/2)}\right)^2,
```

with $`g(0)=1`$. We have $`0\le g\le1`$, $`1-g(t)\le4r^2t/\Lambda`$ by $`1-\cos(j\theta)\le j^2(1-\cos\theta)`$, and $`t g(t)^2\le\Lambda/(2r+1)^2\le64`$ by the sine formula. Therefore $`G=g(M)`$ is a positive semidefinite contraction with

```math
 \mathrm{tr}((I-\Pi)G)\ge m-k-4r^2m/\Lambda\ge m/2,\qquad GMG\preceq64I .
```

Since $`Z=I-2M/\Lambda`$ has induced $`q`$-norm at most three, the Chebyshev recurrence gives $`\|T_j(Z)\|_{q\to q}\le7^j`$. The squared average defining $`g`$ gives $`\|G\Phi\|_q\le7^{2r}m^{1/q}`$. For the projected term,

```math
 \sum_\ell w_\ell\|\Pi G y_\ell\|_2^2
 =\mathrm{tr}(\Pi GMG)\le64k,\qquad
 \sum_\ell w_\ell\|\Pi G(x_\ell-y_\ell)\|_2^2\le m/L .
```

Use $`\|v\|_q\le m^\alpha\|v\|_2`$ on each column, then weighted Hölder with $`q<2`$. This yields

```math
 \|\Pi G\Phi\|_q\le m^{\alpha+1/q}(8\sqrt{k/m}+L^{-1/2}).
```

The trace inequality now gives $`K=O(7^{2r}+m^\alpha/\sqrt L)`$. Since $`r\le L^{1/(p-2)}/8`$, taking $`c_p`$ small makes $`7^{2r}\le k^{\alpha/2}`$. This proves the asserted bound.

**From one column to the whole matrix.** Let $`P`$ now be an optimal rank-at-most-$`k`$ fit to $`A`$ and $`b_i=\|(A-P)_{:,i}\|_p`$. Select a basis of the columns with $`b_i=0`$, at most $`k`$ columns. Normalize each remaining column and its fit by $`b_i`$, and give it mass $`b_i^p`$.

On any remaining set sample $`4m`$ columns independently proportional to mass. Some realization leaves at most one quarter of the mass at normalized distance greater than $`D_p k^\alpha L^{-1/p}`$ from the sampled span. Indeed, draw one further sample. Among the $`4m+1`$ positions fewer than $`m`$ can be farther than this threshold from the span of all other positions. Otherwise retaining just $`m`$ such positions contradicts the preceding bound, as distances can only increase. Repeated columns have zero distance. By exchangeability the probability of failure for the last position is below $`1/4`$, which bounds the expected fraction of mass left over.

Take $`L_j=2^{-j}L_0`$ with $`L_0=c(\log k)^\beta`$ and $`0< c<\min(c_p,C/16)`$. While $`L_j\ge8`$ apply this selection to the remaining failures using $`L=L_j`$. At step $`j`$ the entering mass is at most $`4^{-j}\|A-P\|_p^p`$. The final residual mass is $`O(L_0^{-2})\|A-P\|_p^p`$. Apply [Woodruff and Yasuda, Lemma 7.1](https://arxiv.org/abs/2304.09217) to these final columns in their original scaling. It supplies $`O(k)`$ columns with distortion $`O_p(k^\alpha)`$ relative to their own optimum, bounded in error by using the restriction of $`P`$ as a competitor. If fewer than $`k`$ remain, select them all.

Using the union of all selected columns, the total error to the power $`p`$ is bounded by

```math
 O_p(k^{p\alpha})\|A-P\|_p^p
 \left(\sum_{j:L_j\ge8}\frac{4^{-j}}{L_j}+O(L_0^{-2})\right)
 =O_p(k^{p\alpha}/L_0)\|A-P\|_p^p .
```

The column count is at most $`8kL_0+O(k)\le Ck\log d`$ for large $`k`$. Taking roots gives the claimed strict asymptotic improvement. This argument makes no assertion at $`p=\infty`$.
