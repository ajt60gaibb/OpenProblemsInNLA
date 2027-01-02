# RA-69 — Quantum estimation of all row sums

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For an entry oracle to an $`n\times n`$ nonnegative matrix of total mass one, determine up to logarithms the worst-case quantum queries to output a classical vector within $`\ell_1`$ distance $`\varepsilon`$ of its row sums with probability $`2/3`$, when $`1/n\le\varepsilon\le 1/10`$.

**Source.** Gribling & Nieuwboer (2021), §1.3, Thm. 1.2. [*Improved quantum lower and upper bounds for matrix scaling*](https://arxiv.org/abs/2109.15282).

## Proposed solution

**Upper bound.** Put $`k=\lceil1/\varepsilon\rceil\le n`$. Find each row's largest $`k`$ entries with positions, breaking ties by column index. The quantum selection algorithm of [Dürr, Heiligman, Høyer and Mhalla](https://arxiv.org/abs/quant-ph/0401091), with a distinct type per index and reversed order, costs $`O(\sqrt{nk})`$ queries per row at constant success probability. Read the selected entries too. Repetition and taking the top $`k`$ from the union succeeds if any repetition succeeds.

For a row of sum $`R`$ let $`t`$ be the smallest selected value. Then $`kt\le R`$, and the remaining sum $`S`$ is known to vanish if $`t=0`$ or $`k=n`$. Otherwise, on a uniform column superposition use success probability zero at selected columns and entry value divided by $`t`$ elsewhere. State preparation and inversion each use constantly many queries. The mean success probability is $`p=S/(nt)`$. By [Brassard, Høyer, Mosca and Tapp, Theorem 12](https://arxiv.org/abs/quant-ph/0005055), with $`O(M)`$ queries and probability at least $`8/\pi^2`$,

```math
 |nt\widehat p-S|\le 2\pi\sqrt{ntS}/M+\pi^2nt/M^2
 \le R\left(2\pi\sqrt{n/k}/M+\pi^2 n/(k M^2)\right).
```

Taking $`M=\lceil32\sqrt{n/k}/\varepsilon\rceil`$ bounds this by $`\varepsilon R/2`$. Amplify selection and estimation to failure probability at most $`1/(12n)`$ each, taking medians for estimation. Summing the row errors and applying a union bound gives the target with room to spare in

```math
 \widetilde O(n\sqrt{nk}+n\sqrt{n/k}/\varepsilon)
 =\widetilde O(n^{3/2}/\sqrt\varepsilon)
```

queries. Values may first be rounded down on a binary grid of step at most $`\varepsilon/(8n^2)`$ at total additional error at most $`\varepsilon/8`$. The rounded mass is at most one. The bound counts entry queries, excluding auxiliary gate costs.

**Lower bound.** Put $`q=\lfloor n/2\rfloor`$, $`k=\max(1,\lfloor1/(20\varepsilon)\rfloor)`$ and $`w=1/(q(2k-1))`$. In each of $`q`$ row pairs put $`k`$ entries of value $`w`$ in one row and $`k-1`$ in the other, at arbitrary positions. All other entries are zero. The total mass is one. Predict the heavier row by comparing estimates with fixed tie breaking. Each wrong prediction costs at least $`w`$ in absolute error, so on success at most a fraction $`\varepsilon(2k-1)\le1/10`$ of the bits are wrong. Over uniform inputs and pairs the average correctness probability is at least $`3/5`$.

Let $`X`$ be this input set. Join inputs when a mark is removed from the heavier row of one pair and added to an empty position of its lighter row. This flips that bit. The symmetric adjacency matrix $`\Gamma`$ has degree $`q\Delta`$, where $`\Delta=k(n-k+1)`$. Restrict to edges differing at position $`j`$ to obtain $`\Gamma_j`$. These connect inputs where that position is marked in a heavier row to inputs where it is empty in a lighter row. The two degrees are at most $`n-k+1`$ and $`k`$, so the bipartite block has norm at most their geometric mean and $`\|\Gamma_j\|_2\le\sqrt\Delta`$.

Purify the computation, retaining all randomness and deferring measurement. For states $`\psi_x`$ use the progress quantity

```math
 W=\frac{1}{|X|q\Delta}\sum_{x,y}\Gamma_{xy}
 \mathrm{Re}\langle\psi_x,\psi_y\rangle.
```

It starts at one and is unchanged by input-independent operations. If $`b_j(x)`$ is the norm of the component querying $`j`$, the inner product change from that component is at most $`2b_j(x)b_j(y)`$ on pairs differing there and zero otherwise. Thus

```math
 |\Delta W|\le\frac{2\sum_j b_j^\top\Gamma_j b_j}{|X|q\Delta}
 \le\frac{2}{q\sqrt\Delta},
```

since $`\sum_j\|b_j\|^2=|X|`$. Dummy queries can pad early stopping.

For a uniform directed edge $`xy`$ with changed pair $`h`$, both $`(x,h)`$ and $`(y,h)`$ are uniform. If $`s_{x,h}`$ is the probability of predicting that bit correctly, the trace distance of final pure states satisfies

```math
 D_{xy}=\sqrt{1-|\langle\psi_x,\psi_y\rangle|^2}
 \ge s_{x,h}+s_{y,h}-1
```

by measuring the predicted bit, whose correct values are opposite. Hence $`\mathbb E D_{xy}\ge1/5`$ and $`W_{\mathrm{final}}\le\mathbb E\sqrt{1-D_{xy}^2}\le\sqrt{24/25}`$ by concavity. The required $`\Omega(q\sqrt\Delta)`$ queries are $`\Omega(n^{3/2}/\sqrt\varepsilon)`$ since $`1/(40\varepsilon)\le k\le n/2`$.
