# RA-48 — Square-root distortion for Huber column selection

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Given $`A\in\mathbb R^{n\times d}`$ and $`1\le k\le\min(n,d)`$, can one select $`O(k\log\log(3k)\log(2d))`$ columns whose linear combinations approximate $`A`$ within $`O(\sqrt{k})`$ of the optimal rank-$`k`$ total entrywise Huber loss, with $`H(t)=t^2/2`$ for $`|t|\le1`$ and $`H(t)=|t|-1/2`$ otherwise?

**Source.** Woodruff & Yasuda (2023), Thm. 1.6 and p. 15. [*New Subset Selection Algorithms for Low Rank Approximation: Offline and Online*](https://arxiv.org/abs/2304.09217).

## Proposed solution

**One coefficient matrix for both regimes.** For any rank-$`r`$ matrix $`V`$ with $`m`$ columns and $`r\le k`$ we can take a list $`S`$ of $`8k`$ columns, allowing repetitions, and coefficients $`C`$ satisfying

```math
 V_{:,S}C=V,\quad \|C\|_2^2\le m/k,\qquad
 \sum_{i,j}|C_{ij}|\le\sqrt{8k}\,m .
```

For $`r=0`$ take $`C=0`$. Otherwise let $`U=[u_1,\ldots,u_m]`$ have orthonormal rows spanning the row space of $`V`$. Starting with $`B=0`$ and $`\ell=-k/m`$, maintain $`B-\ell I\succ0`$ and $`\mathrm{tr}(B-\ell I)^{-1}\le m`$. The initial trace is $`rm/k`$. Raise $`\ell`$ by $`\Delta=1/(4m)`$. Since every old gap is at least $`1/m`$, the new shifted matrix $`M=B-(\ell+\Delta)I`$ is positive definite, with $`\mathrm{tr} M^{-1}\le4m/3`$. The trace increase is at most $`\Delta\,\mathrm{tr}M^{-2}`$ by comparing eigenvalues. Adding $`u_i u_i^\top`$ to $`B`$ decreases the new trace by

```math
 \frac{u_i^\top M^{-2}u_i}{1+u_i^\top M^{-1}u_i}
```

by Sherman–Morrison. The numerators sum to $`\mathrm{tr}M^{-2}`$ and the denominators to at most $`7m/3`$. Some choice therefore offsets the increase. After $`8k`$ steps the barrier is $`k/m`$ and $`U_{:,S}U_{:,S}^\top\succeq(k/m)I`$. Take $`C=U_{:,S}^\dagger U`$. This reconstructs $`V`$, has the stated spectral bound and has $`\|C\|_F^2\le k\|C\|_2^2\le m`$. Cauchy–Schwarz gives the entry sum.

**Loss within a group.** Write $`\mathcal H`$ for summed Huber loss, let $`V`$ be a best rank-at-most-$`k`$ fit and put $`E=A-V`$. A minimum exists by closedness and coercivity. Restrict to a group of $`m`$ columns whose individual losses are at most $`M`$. Split $`E=E_s+E_l`$ at magnitude one. Each small-part column has squared norm at most $`2M`$ and each large-part column has absolute sum at most $`2M`$. With the above coefficients for the group's $`V`$,

```math
 A-A_{:,S}C=E-(E_s)_{:,S}C-(E_l)_{:,S}C .
```

Since $`H(t)\le\min(t^2/2,|t|)`$, the two propagated losses satisfy

```math
\begin{aligned}
 \mathcal H((E_s)_{:,S}C)&\le\tfrac12(8k\cdot2M)(m/k)=8mM,\\
 \mathcal H((E_l)_{:,S}C)&\le2M\sum_{ij}|C_{ij}|\le2\sqrt{8k}\,mM .
\end{aligned}
```

Convexity and $`H(3t)\le9H(t)`$ give $`H(a+b+c)\le3(H(a)+H(b)+H(c))`$. The group loss is thus at most $`3(9+2\sqrt{8k})mM`$. Repetitions can be merged by adding coefficient rows without changing the fit.

**Summation.** Sort column losses $`b_j`$ in nonincreasing order and group ranks $`2^\ell`$ through $`\min(2^{\ell+1}-1,d)`$ as $`I_\ell`$. Select the first column exactly. Every later group satisfies $`|I_\ell|\max_{I_\ell}b_j\le2\sum_{j\in I_{\ell-1}}b_j`$. Summing bounds the loss by $`6(9+2\sqrt{8k})\mathcal H(E)`$ and uses at most $`1+8k\lfloor\log_2 d\rfloor`$ columns. This is an existence proof since the groups and their coefficients use an optimal fit.
