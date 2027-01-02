# RA-28 — Adaptive queries for the top singular value

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`n^{-1/4}<\varepsilon<1/4`$ and arbitrary $`A\in[-1,1]^{n\times n}`$, determine up to logarithms the worst number of adaptively chosen entries a deterministic algorithm must inspect to estimate $`\sigma_1(A)`$ within $`\varepsilon\max\{n,\|A\|_*\}`$.

**Source.** Bhattacharjee et al. (2024 version), Thms. 6–7. [*Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra*](https://arxiv.org/abs/2305.05826).

## Proposed solution

The deterministic adaptive complexity is $`\widetilde\Theta(n/\varepsilon^4)`$. The lower bound holds even on binary inputs of nuclear norm at most $`n`$.

**Lower bound.** Adapt the lightly queried row set from [Bhattacharjee et al., Theorem 6](https://arxiv.org/pdf/2305.05826#page=13). Run the algorithm on the zero matrix and let $`E`$ be the set of distinct positions it reads, with $`q=|E|`$. Suppose $`q\le n/(4096\varepsilon^4)`$. Take the $`t=\lceil9\varepsilon^2 n\rceil`$ least queried rows as a set $`T`$. Then $`t\le10\varepsilon^2 n< n`$ and $`|E\cap(T\times[n])|\le tq/n`$.

Let $`J=\mathbf 1_T\mathbf 1^\top`$ and let $`S`$ be the indicator matrix of $`E\cap(T\times[n])`$. Use the **difference** $`A=J-S`$ as the alternative input. It vanishes on every position in $`E`$. By determinism, induction over the queries shows that the entire transcript, stopping time and output agree with those on zero.

Since $`S`$ has at most $`t`$ nonzero rows,

```math
\|S\|_*\le\sqrt t\,\|S\|_F\le t\sqrt{q/n}\le 10n/64,
\qquad
\|A\|_*\le\sqrt{tn}+10n/64
\le(\sqrt{10}/4+10/64)n< n.
```

Testing against the normalized indicator of $`T`$ and the normalized all-ones vector gives

```math
\sigma_1(A)\ge\frac{tn-|E\cap(T\times[n])|}{\sqrt{tn}}
\ge\sqrt{tn}(1-q/n^2)>2\varepsilon n,
```

since $`\varepsilon>n^{-1/4}`$ implies $`q/n^2<1/4096`$. Both inputs allow error $`\varepsilon n`$, so their acceptable output intervals are disjoint.

**Upper bound.** Apply [Bhattacharjee et al., Theorem 4 and Remark 1](https://arxiv.org/pdf/2305.05826#page=4) at accuracy $`\varepsilon/2`$ to the symmetric dilation

```math
H=\begin{pmatrix}0&A\\A^\top&0\end{pmatrix}.
```

Its order and nuclear norm are $`2n`$ and $`2\|A\|_*`$, respectively. The upper-right block of the resulting approximation therefore has operator-norm error at most $`\varepsilon\max(n,\|A\|_*)`$. Return its largest singular value, which changes by at most that error. The nonadaptive query count is $`O(n\log^4(1/\varepsilon)/\varepsilon^4)`$.
