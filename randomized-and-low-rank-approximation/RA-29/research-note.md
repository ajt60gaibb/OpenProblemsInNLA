# RA-29 — Deterministic reconstruction by merging Gram samples

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Can deterministic adaptive entry queries to an arbitrary real positive semidefinite $`A\in[-1,1]^{n\times n}`$ produce any representation of $`\widetilde A`$ with $`\|A-\widetilde A\|_2\le\varepsilon n`$ using $`\widetilde O(n/\varepsilon)`$ entries for $`0<\varepsilon<1`$?

**Source.** Bhattacharjee et al. (2024 version), question following Thm. 10. [*Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra*](https://arxiv.org/abs/2305.05826).

## Proposed solution

Yes. Write $`A=X^\top X`$ with columns $`x_i`$ of norm at most one. The algorithm never needs explicit coordinates. Pad with zero vectors to the next power of two $`N<2n`$, allowing $`N=n`$. Put

```math
H=\log_2(2N),\quad \tau=\varepsilon/2,\quad
\alpha=1/(2H),\quad R=1+1/\tau,\quad
s=\lceil8RH/\alpha^2\rceil.
```

**Local reduction.** Given a list of $`d\le N`$ vectors with average outer product $`S`$, retain it if $`d\le s`$. Otherwise one can deterministically choose $`s`$ of them, with repetition, so their average outer product $`B`$ satisfies

```math
B+\tau I\succeq(1-\alpha)(S+\tau I).
```

On their span set $`M=S+\tau I`$ and $`Y_i=M^{-1/2}(x_ix_i^\top+\tau I)M^{-1/2}`$. These positive matrices average to $`I`$ and are bounded by $`RI`$. Starting at $`Z=0`$, repeatedly add a $`Y_i`$ minimizing $`\mathrm{tr}\exp(-\lambda(Z+Y_i))`$ with $`\lambda=\alpha/R`$. The Golden–Thompson inequality and the chord bound for the exponential on $`[0,R]`$ give

```math
\frac1d\sum_i\mathrm{tr}\exp(-\lambda(Z+Y_i))
\le\left(1-\frac{1-e^{-\alpha}}R\right)\mathrm{tr}\exp(-\lambda Z).
```

After $`s`$ steps the potential is at most $`N\exp(-s(\alpha-\alpha^2/2)/R)<\exp(-s\alpha(1-\alpha)/R)`$, so $`Z\succeq s(1-\alpha)I`$. Congruence gives the asserted inequality, automatic outside the span. Only the list's Gram matrix is needed. For a purely finite comparison rule, enumerate the multisets in lexicographic order and take the first satisfying the inequality. This test is a PSD test after compression by the matrix of list columns and uses only their Gram matrix. The question bounds queries, so exhaustive search suffices.

**Assembly.** Place the $`N`$ leaves on a balanced binary tree. Concatenate the two child lists and apply the local reduction at each node. At a fixed height all lists have equal length, so concatenation averages the two child covariances. Induction at height $`j`$ gives

```math
B+\tau I\succeq(1-\alpha)^j(S_0+\tau I),
```

where $`S_0`$ is the original average on those leaves. At the root the multiplier is at least $`1/2`$, and $`S_0=XX^\top/N`$. Compressing to the orthogonal complement of the final span with projector $`I-\Pi`$ yields $`\|(I-\Pi)X\|_2^2\le N\tau<\varepsilon n`$.

Choose a maximal independent sublist $`J`$ at the root using its Gram matrix. Read the corresponding columns and return $`A_{:,J}A_{J,J}^{-1}A_{J,:}=X^\top\Pi X`$, interpreted as zero for empty $`J`$. This gives the required spectral error. The entries for the local Gram matrices and the final columns cost at most

```math
\sum_{j=0}^{\log_2 N}\frac{N}{2^j}\min(2^j,2s)^2+ns
=O(Ns)=O(n\log^3(2n)/\varepsilon).
```

The sum splits into two geometric series at $`2^j=2s`$.
