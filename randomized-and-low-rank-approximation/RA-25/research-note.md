# RA-25 — Unmasked Gaussian probes for irregular sparsity patterns

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

## Relationship to the follow-up

For each fixed input and mask, the original note uses a fresh batch of width $`4s+1+\lceil80s/\varepsilon\rceil`$ at each elimination layer. An edge estimate contributes noise at most once to a later regression. This leads to the proposed $`O(s\log(m+n)/\varepsilon)`$ probe count.

[Nima Sahraneshinsamani’s follow-up](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/571) uses constant accuracy in the layers and a fresh batch for the final correction, giving a proposed $`O(s\log(m+n)+s/\varepsilon)`$ count. The separate analysis of batch reuse in that manuscript is unnecessary for the original target.

## Original note

**Question.** Fix $`0<\varepsilon<1`$. Let $`s`$ be the maximum, over nonempty submatrices of a prescribed binary $`m\times n`$ mask, of the smallest row or column sum in that submatrix. Using only $`O(s\log(m+n)/\varepsilon)`$ independent standard Gaussian probes of $`A`$ and $`A^\top`$, can one return in polynomial time a matrix on the mask within $`1+\varepsilon`$ of best Frobenius error with probability $`0.9`$ for every real $`A`$?

**Source.** Musco & Ramesh (2026), §5, Algorithm 2 question. [arXiv 2606.12179](https://arxiv.org/abs/2606.12179).

## Proposed solution

Yes. Use a fresh batch of dense probes at each elimination layer. The key is to subtract the estimates from earlier layers and account for each resulting error at most once. This modifies [Musco and Ramesh, Algorithm 2 and §5](https://arxiv.org/pdf/2606.12179#page=10). The guarantee is for each fixed input and mask.

**Layers.** View the mask as a bipartite graph on the rows and columns. If $`s=0`$, return zero. Every induced subgraph on $`v`$ vertices has at most $`sv`$ edges, by deleting one vertex of degree at most $`s`$ at a time. Thus at least half of its vertices have degree at most $`4s`$. Remove all such vertices simultaneously to form one layer and repeat. There are at most $`1+\lceil\log_2(m+n)\rceil`$ layers. Assign each edge to its earlier endpoint, breaking ties in favor of the row.

**Regression.** For each layer obtain $`AG`$ and $`A^\top H`$ with fresh independent standard Gaussian matrices $`G,H`$ of sizes $`n\times t,m\times t`$, where

```math
t=4s+1+\lceil 80s/\varepsilon\rceil .
```

All queries can be made in advance. If $`t>n`$, one square Gaussian matrix of $`n`$ forward probes already recovers $`A`$ almost surely by inversion, so in that case return its restriction to the mask.

Initially set $`B=0`$. At the start of a layer, compute $`AG-BG`$ and $`A^\top H-B^\top H`$. For a row $`i`$ in this layer let $`J`$ contain all its remaining neighbors, **including those in the same layer**. Regress the $`i`$th row of $`AG-BG`$ on the rows of $`G`$ indexed by $`J`$. Do the analogous regression for each column using $`H`$. Skip empty neighborhoods. Only after completing the whole layer, write the estimated coefficients into $`B`$ for the edges assigned to each vertex.

**Error bound.** Conditional on all earlier layers, the regression at vertex $`v`$ has a standard Gaussian design $`Z`$ of size $`t\times d`$, $`d\le4s`$. Its noise is independent of $`Z`$ because it uses only coordinates outside the remaining neighborhood. The noise covariance is $`\nu_v I_t`$, where $`\nu_v`$ is the sum, at this vertex, of squared off-mask entries and squared estimation errors on edges from earlier layers.

The expected squared error of all $`d`$ coefficients, conditionally on earlier layers, is

```math
\nu_v\,\mathbb E\mathop{\mathrm{tr}}\nolimits((Z^\top Z)^{-1})
=\nu_v\frac d{t-d-1}\le\frac{\varepsilon}{20}\nu_v .
```

Indeed, each inverse Gram diagonal entry is the reciprocal squared length of one column projected off the other columns. That squared length has the $`\chi^2_{t-d+1}`$ law, whose reciprocal has mean $`1/(t-d-1)`$. Keeping only assigned coefficients can only decrease the error.

Write $`D`$ for the squared off-mask norm and $`X`$ for the total squared error on the mask. Every off-mask entry contributes to at most two noise variances. An estimated edge contributes to at most one, at its opposite endpoint if that endpoint is removed later. Hence $`\sum_v\nu_v\le 2D+X`$ pointwise. The conditional bounds give finite second moments by induction over layers, and summing gives

```math
\mathbb E X\le\frac{\varepsilon}{20}(2D+\mathbb E X)
\quad\Longrightarrow\quad
\mathbb E X\le\frac{2\varepsilon}{19}D .
```

If $`D=0`$ recovery is exact almost surely. Otherwise Markov's inequality gives $`X\le 2\varepsilon D`$ with probability at least $`18/19`$. Thus $`\|A-B\|_F^2=D+X\le(1+\varepsilon)^2D`$ on success. The graph operations and least-squares solves take polynomial time, and the total number of probes is $`O(s\log(m+n)/\varepsilon)`$.
