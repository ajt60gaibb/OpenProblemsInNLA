# SP-34 — Which component counts force an orthogonal join?

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`m,n`$ list the component sizes of two graphs, with lengths $`k\le\ell`$. Put $`\psi=\lceil\ell/k\rceil`$, $`|v|=\sum v_i`$, and $`v_j^*=\#\{i:v_i\ge j\}`$. Assume $`|n|-n_2^*-n_3^*\le|m|\le|n|+m_{\psi+1}^*+m_{\psi+2}^*`$ and $`\min m_i\ge\psi`$. If $`k<\ell`$, also assume

```math
\#\{i:n_i=1\}\le\max\{(\psi-1)k,\psi(\ell-k)/(\psi-1)\}.
```

For which $`(k,\ell)`$ do these tests guarantee that every such graph join is the exact off-diagonal support of a symmetric orthogonal matrix?

**Source.** Levene, Oblak & Šmigoc (2025), Question 5.5 and Theorem 1.1. [arXiv 2503.20582](https://arxiv.org/abs/2503.20582).

## Proposed solution

Write $`u=k\psi-\ell`$, so $`0\le u\le k-1`$. The exact criterion is

```math
u\le\psi-1\quad\text{or}\quad u=k-1.
```

Use the binary compatibility criterion of Levene, Oblak and Šmigoc (Theorem 2.1, Remarks 2.3(b) and 3.2, and Lemma 2.4). For the universal assertion one may reduce each size by zero, one or two. The resulting lists $`m',n'`$ must be column sums of two binary matrices $`V,W`$ with equal row sums row by row, such that every column of $`V`$ meets every column of $`W`$ in a common one. This condition suffices for every internal graph, and necessity follows by taking the components to be paths. A symmetric matrix with two distinct eigenvalues can be affinely rescaled to eigenvalues $`\pm1`$ while keeping off-diagonal support.

Each left column needs at least $`\psi`$ ones since one row meets at most $`k`$ right columns. Each right column needs at least one. Subject to these minima, the attainable totals are the integer intervals

```math
[|m|-m_{\psi+1}^*-m_{\psi+2}^*,|m|],\qquad
[|n|-n_2^*-n_3^*,|n|].
```

They intersect by hypothesis. Choose reductions with a common total, then trim $`n'`$ to a positive list $`c`$ of sum $`k\psi`$, possible since $`\ell\le k\psi\le |n'|`$. It suffices to realize $`(\psi,\ldots,\psi)`$ and $`c`$. The omitted units on the two sides can be paired arbitrarily and restored by appending rows having one entry equal to one on each side.

If $`u\le\psi-1`$, then $`c_j\le1+u\le\psi`$. Use $`\psi`$ all-one rows for $`V`$. In $`W`$ place the $`c_j`$ ones of each successive column cyclically down the rows, resuming where the preceding column stopped. No column repeats a row, and every row gets $`k`$ ones.

If $`u=k-1>0`$, then $`\ell=(\psi-1)k+1`$. Choose $`s`$ maximizing $`c_s`$. Start with $`\psi-1`$ all-one rows in $`V`$ and partition the right columns other than $`s`$ into groups of $`k`$, one group per row in $`W`$. Add $`c_s`$ rows, all containing $`s`$ in $`W`$, and place the $`c_j-1`$ remaining ones of each $`j\ne s`$ in distinct new rows. The new rows contain $`k`$ ones altogether. Assign each left column to exactly one of them to match the row sums. This supplies all intersections.

Finally suppose $`\psi\le u\le k-2`$. Take

```math
m=(\psi,\ldots,\psi),\qquad n=(u+3,2,\ldots,2).
```

There are no singleton sizes on the right and the lower endpoint of its total interval is $`k\psi=|m|`$, so all tests pass. The reductions are forced to be $`m'=m`$ and $`n'=(u+1,1,\ldots,1)`$. Each of the $`\ell-1>(\psi-1)k`$ right singleton columns requires an all-one left row. At least $`\psi`$ such rows are necessary, exhausting the left column sums. The first right column then needs $`u+1>\psi`$ distinct active rows, which is impossible.
