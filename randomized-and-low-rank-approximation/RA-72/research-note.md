# RA-72 — Correcting exceptional row sums in quantum attention

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For real $`n\times d`$ matrices $`Q,K,V`$, put $`A=\exp(QK^\top/\sqrt d)`$ entrywise, $`D=\mathop{\mathrm{diag}}\nolimits(A\mathbf1)`$ and

```math
\beta=[1-(\varepsilon\|A\|_2+\lambda\sqrt n)\|D^{-1}\|_2]^{-1}>0.
```

Under the rank hypothesis and quantum row access model of Thm. 3.1, can a data structure with the same preprocessing and row query times return rows of $`R`$ satisfying

```math
\|R-D^{-1}AV\|_F\le C\beta\|D^{-1}\|_2(\varepsilon\|A\|_F+\lambda)\|V\|_F
```

with probability $`0.9`$?

**Source.** Song, Xue, J. Zhang & L. Zhang (2026), Thm. 3.1 and p. 13, question 2. [*Sublinear Time Quantum Algorithm for Attention Approximation*](https://arxiv.org/abs/2602.00874).

## Proposed solution

Yes, under the coherent arithmetic and row-access assumptions of [Song et al.](https://arxiv.org/abs/2602.00874), including the full column rank of $`U_2`$ in Theorem 9.2. One weighted sample suffices for the numerator. The main step is to correct the denominator on a sparse set of rows.

Let $`E`$ be the exponential kernel of the stacked, $`d^{-1/4}`$-scaled rows of $`Q,K`$. Its upper right block is $`A`$. Write $`s=\mathop{\mathrm{tr}}\nolimits(E(E+\lambda I)^{-1})`$ and $`D_*=\min_i D_{ii}>\varepsilon\|A\|+\lambda\sqrt n`$. Here unmarked norms are spectral. In particular $`\lambda<\|A\|`$, since $`D_*\le\|A\|`$, so $`s\ge1/2`$.

Use the paper's Nyström factor $`U=(U_1^\top,U_2^\top)^\top`$, so $`0\preceq H=E-UU^\top\preceq\lambda I`$. Put $`F=U_1U_2^\top`$. Then $`\|A-F\|\le\lambda,\ \|F\|\le2\|A\|`$ and $`\|F\|_F\le2\|A\|_F`$. A row of $`U`$ or an entry of $`H`$ is computable coherently in $`\widetilde O(s^2+sd)`$ time using the saved landmarks. In the proof of Theorem 7.4 use Lemma 2.7 at precision $`\varepsilon/16`$ and Corollary 7.3 on $`F\mathbf1`$. This gives a vector $`\mu`$ with

```math
\|U_1\mu-F\mathbf1\|_2\le(\varepsilon/16)\|F\|\le(\varepsilon/4)\|A\|.
```

**Correcting the residual.** Set $`\delta=\varepsilon/4,\ h_i=H_{ii}`$. In the eigenbasis of $`E`$ sum the diagonal bounds from $`H\preceq E,\lambda I`$ to get $`\mathop{\mathrm{tr}}\nolimits H\le\sum_j\min(\lambda,\lambda_j(E))\le2\lambda s`$. Also $`H^2\preceq\lambda H`$, so

```math
\sum_j H_{i,n+j}^2\le\lambda h_i,\qquad
 |((A-F)\mathbf1)_i|\le\sqrt{n\lambda h_i}.
```

Only rows with $`h_i>\delta^2\lambda`$ need correction. Enumerate these $`M\le2s/\delta^2`$ indices using quantum search with already found indices excluded. With an unknown remaining count $`j`$, search by doubling the iteration budget up to $`O(\sqrt n)`$ and amplify success. Summing $`\widetilde O(\sqrt{n/j})`$ over positive counts and adding the final empty test costs $`\widetilde O(\sqrt{n(M+1)})`$ evaluations with high probability.

For each marked row estimate the uniform mean of $`X_j=\sqrt n H_{i,n+j}/\sqrt{\lambda h_i}`$ to precision $`\theta=\delta\sqrt{\lambda/h_i}`$. Its second moment is at most one. This costs $`\widetilde O(1/\theta)`$ queries. To see this, split by sign and dyadic magnitudes up to the first power of two above $`\min(\sqrt n,4/\theta)`$, starting with $`[0,1]`$. Omitted values cost at most $`\theta/4`$ in mean. In a bin of upper endpoint $`b`$ use amplitude estimation for the mean $`p`$ of the absolute value divided by $`b`$, set to zero outside the bin. Since $`p\le4/b^2`$, the error after rescaling is $`O(1/J+b/J^2)`$ with $`J`$ iterations, by the usual amplitude error $`O(\sqrt p/J+1/J^2)`$. Take $`J`$ a sufficiently large multiple of $`\log(2n)/\theta`$, using medians to bound the joint failure probability by $`0.01`$ including enumeration.

Rescaling the estimated means by $`\sqrt{n\lambda h_i}`$ gives a sparse table $`c`$, zero elsewhere, with $`\|c-(A-F)\mathbf1\|_\infty\le\delta\lambda\sqrt n`$. By Cauchy–Schwarz the cost in evaluations is $`\widetilde O(\delta^{-1}\sqrt{M\sum_i h_i/\lambda})=\widetilde O(\sqrt{ns}/\varepsilon)`$, as is the enumeration bound.

**Assembly.** Put $`\widehat D=\mathop{\mathrm{diag}}\nolimits(U_1\mu+c)`$, $`P=D^{-1}A`$. The denominator bounds give $`\|\widehat D^{-1}\|\le\beta\|D^{-1}\|`$. Each row of $`P`$ is a probability vector, so treating the two errors separately yields

```math
\|(\widehat D-D)P\|_F\le\delta\|A\|+\delta\lambda\sqrt n\,\|A\|_F/D_*
 \le2\delta\|A\|_F .
```

For nonzero $`V`$, condition on $`F`$ and use Theorem 8.8 with one fresh sample $`S`$, test matrix $`F^\top`$, precision $`\delta`$, failure probability $`0.01`$ and sampling parameter $`C_0/\delta^2`$ for a sufficiently large constant. Thus $`\|FSS^\top V-FV\|_F\le2\delta\|A\|_F\|V\|_F`$, apart from the stated failure and inverse-polynomial sampling errors. Detect $`V=0`$ separately by quantum search and return zero in this case.

Store $`W=U_2^\top SS^\top V`$ and return $`R_{i,:}=(U_1)_{i,:}W/\widehat D_{ii}`$. There are at most $`\min(n,O(\varepsilon^{-2}+\log(2n)))=\widetilde O(\sqrt n/\varepsilon)`$ sampled rows. Each outer product costs $`\widetilde O(s^2+sd)`$. Combining these costs with Theorems 7.4 and 8.8 gives preprocessing time

```math
\widetilde O\left(\varepsilon^{-1}\sqrt n(s^3+s^2d+d)+s^\omega+\varepsilon^{-2}sd\right)
```

and row time $`\widetilde O(s^2+sd)`$. Finally

```math
R-PV=\widehat D^{-1}\big[(FSS^\top V-FV)+(F-A)V-(\widehat D-D)PV\big].
```

Use $`\|(F-A)V\|_F\le\lambda\|V\|_F`$ to get the proposed inequality with $`C=1`$. Joint success is at least $`0.98-o(1)`$. Bounded small sizes can be handled directly.
