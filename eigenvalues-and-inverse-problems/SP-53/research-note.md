# SP-53 — A common-node comparison on moving domains

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let open positive finite-volume domains in a common Euclidean space with null boundaries satisfy $`1_{\Omega_t}\to1_\Omega`$ in $`L^1`$. On the interior grids of §6 take unbounded GLT sequences $`A_{n,t},A_n`$ with symbols $`f_t,f`$ whose zero extensions converge in measure. Pad both matrices by zeros onto the union of the two grids, matching common nodes. Must

```math
\lim_{t\to\infty}\limsup_{n\to\infty}N^{-1}\#\{j:s_j(\widetilde A_{n,t}-\widetilde A_n)>\varepsilon\}=0
```

for every $`\varepsilon>0`$, where $`N`$ is the union size?

**Source.** Adriani and Schiavoni-Piazza (2026), §8(c)–(d), common-node comparison. [arXiv 2602.23879](https://arxiv.org/abs/2602.23879).

## Proposed solution

The answer is yes for the stated matching of physical nodes. Write $`U=\Omega_t\cup\Omega`$, $`I=\Omega_t\cap\Omega`$ and $`d\nu=dx\,d\theta/(2\pi)^d`$. For fixed $`t`$, let $`H_n=\widetilde A_{n,t}-\widetilde A_n`$ and $`h_\varepsilon(H)=\#\{j:s_j(H)>\varepsilon\}`$. We will show

```math
\limsup_n\frac{h_\varepsilon(H_n)}N
\le\frac{2|\Omega_t\triangle\Omega|+
\nu\{(x,\theta)\in I\times\mathbb T^d:|f_t-f|\ge\varepsilon\}}{|U|}.
```

Write $`\Theta_{n,D}`$ for the interior grid and $`d_n(D)`$ for its size. Membership requires the entire mesh cell to be in $`D`$. Thus the intersection of the two grids is exactly $`\Theta_{n,I}`$. We do not need a corresponding equality for their union. By inclusion-exclusion and [Adriani and Schiavoni-Piazza, Lemma 6.3(iii)](https://arxiv.org/pdf/2602.23879#page=22), with mesh density $`N(n)`$,

```math
N/N(n)\longrightarrow |\Omega_t|+|\Omega|-|I|=|U|.
```

Fix $`R>0`$ and put $`D=I\cap(-R,R)^d`$. This bounded open set has null boundary. By [Theorem 6.9](https://arxiv.org/pdf/2602.23879#page=27), the two principal submatrices on $`\Theta_{n,D}`$ in common physical order are reduced GLT sequences with the restricted symbols. Their difference $`M_n`$ therefore has singular value distribution given by $`|f_t-f|`$ on $`D\times\mathbb T^d`$. For $`|D|>0`$ this gives

```math
\limsup_n\frac{h_\varepsilon(M_n)}{d_n(D)}
\le \frac{\nu\{(x,\theta)\in D\times\mathbb T^d:|f_t-f|\ge\varepsilon\}}{|D|}.
```

Indeed, convergence on compactly supported continuous tests implies weak convergence here since the limit has mass one. Apply the closed-set bound to $`[\varepsilon,\infty)`$. If $`D`$ is empty, the count is zero.

The difference between $`H_n`$ and the zero extension of $`M_n`$ is supported on the omitted rows and columns, with rank at most $`2(N-d_n(D))`$. The singular value min-max principle bounds the increase in the count by this rank. Use $`d_n(D)/N\to |D|/|U|`$ and then let $`R\to\infty`$ to obtain the displayed estimate.

Finally $`|U|\ge|\Omega|>0`$. The symmetric difference has vanishing volume, and the symbol term is bounded by the measure where the zero extensions differ by more than $`\varepsilon/2`$. This tends to zero with $`t`$, as required.
