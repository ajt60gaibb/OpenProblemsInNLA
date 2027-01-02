# RA-51 — A bit lower bound for weighted Laplacian streams

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Must every randomized one-pass algorithm returning a $`1\pm0.1`$ spectral sparsifier with probability $`2/3`$ use $`\widetilde\Omega(n^{6/5})`$ bits on some polynomial-length stream of signed integer edge updates, with polynomially bounded nonnegative final weights on $`n`$ vertices?

**Source.** Y. Chen, Y. Chen & M. Yang (2026), streaming discussion. [arXiv 2611.32524](https://arxiv.org/abs/2611.32524).

## Proposed solution

**Model.** We prove a lower bound of $`\Omega(n^{6/5}\log n)`$ bits for streams of at most $`n^{400}`$ signed unit updates with output determined from the final memory state and public coins. Even a symmetric matrix satisfying the spectral inequalities suffices for the reduction. We use [Chen, Chen and Yang, §§4 and 6](https://arxiv.org/abs/2611.32524) (CCY) and [Jiang, Liu and Yu, §§3.1, 6.2 and B.2](https://arxiv.org/abs/2604.22052) (JLY). The constants in the accuracy and success requirements matter, so we use the distribution comparison inside the proof of CCY's lower bound.

**Two continuous inputs.** Take CCY's sizes $`b=(10^8+1)t+1`$, $`\ell=10^7 b^4`$, $`n=2\ell b`$ for integers $`t\ge1`$, and put $`N=\binom n2`$. Independently choose a uniform bit $`a`$ and a uniform permutation $`\pi`$ assigning vertices to $`\ell b`$ anchor slots and $`\ell`$ cyclic blocks of size $`b`$. Base weights are $`n^2`$ within the anchor clique and within each block, zero between anchors and blocks, and $`\ell/(16b^2 d^4)`$ between blocks at cyclic distance $`d`$. Independently multiply each positive weight by a variable of density $`30(z-1/2)^2(3/2-z)^2`$ on $`[1/2,3/2]`$. Add $`a`$ to the edge between designated slots of blocks $`0,\ell/2`$. Call the resulting weights $`w\in[0,2n^2]^N`$.

For some absolute $`c>0`$ every fixed real matrix $`J`$ of at most $`c n^{6/5}`$ rows satisfies

```math
 d_{\rm TV}\big(\mathcal L(\pi,Jw\mid a=0),\mathcal L(\pi,Jw\mid a=1)\big)
 <1/\sqrt{10}.
```

Indeed CCY §6.3 bounds their expression (13) by less than $`1/100`$ for row count at most $`10^{-12}nt`$, and the proof of CCY Lemma 6.1 gives this total variation comparison including the permutation. The permutation is available at decoding only.

For any assignment $`\sigma`$ take potential $`\phi_\sigma`$ zero on anchors and $`2\min(i,\ell-i)/\ell`$ on block $`i`$. Put $`E_\sigma(x)=\phi_\sigma^\top L_x\phi_\sigma`$. Its coefficients lie in $`[0,1]`$. For the actual assignment,

```math
 a=0\ \Longrightarrow\ E_\pi(w)\le3/4,\qquad
 a=1\ \Longrightarrow\ E_\pi(w)\ge1 .
```

Indeed at distance $`d`$ there are at most $`\ell`$ block pairs and the potential difference is at most $`2d/\ell`$. Thus the background contributes at most $`(3/8)\sum_{d\ge1}d^{-2}\le3/4`$. The added edge has unit potential difference.

**Rounding and smoothing.** Put $`R=n^{80}`$, $`\Lambda=n^{90}`$ and $`\rho=\Lambda/\sqrt{2\pi}`$. Set

```math
 F=n^6w+n^3\mathbf1,\qquad V=\rho F,\qquad G=\rho G_0
```

for a standard Gaussian vector $`G_0`$ independent of the input. The displayed total variation bound still holds for $`J(F+G_0)`$ by data processing. Let $`X`$ be independent of $`(a,\pi,V)`$ with JLY's discrete Gaussian law $`D(0,\Lambda^2 I_N)`$ and put $`Y=X+[V]`$ with coordinatewise nearest-integer rounding. By JLY Lemma B.2.3, $`X`$ can be coupled to $`G`$ so that $`\|Y-(G+V)\|_2\le\sqrt N`$ except with probability $`O(N/\rho)`$. Since $`\|G_0\|_\infty\le n`$ with probability $`1-o(1)`$, the event

```math
 \mathcal A=\{\|Y/\rho-F\|_\infty\le2n\}
```

has probability $`1-o(1)`$. Let $`\mathcal I`$ be the marginal law of $`Y`$ conditioned on $`\mathcal A`$. On its support each coordinate lies between $`\rho n^3/2`$ and $`3\rho n^8`$ and $`\|Y\|_2\le3\rho n^9\le R^{5/4}`$ for large $`n`$.

JLY's truncation radius $`T_R=100R(\sqrt N+\ln R)`$ is $`o(\rho)`$. Thus $`Y+z`$ remains positive for every $`\|z\|_2\le T_R`$ on this support. For $`P_\sigma(x)=E_\sigma(x)/(\rho n^6)`$ the following bounds hold simultaneously over all permutations, the first on $`\mathcal A`$ and the second for all such perturbations.

```math
\begin{aligned}
 |P_\sigma(Y)-E_\sigma(w)|&\le N(n^3+2n)/n^6=o(1),\\
 |P_\sigma(Y+z)-P_\sigma(Y)|&\le NT_R/(\rho n^6)=o(1).
\end{aligned}
```

**A finite relation.** The output alphabet consists of bit tables $`o`$ indexed by all permutations. Define $`\mathcal R`$ by requiring, for every $`\sigma`$,

```math
 P_\sigma(x)\le0.77\ \Longrightarrow\ o_\sigma=0,\qquad
 P_\sigma(x)\ge0.97\ \Longrightarrow\ o_\sigma=1 .
```

Let $`\mathcal R'`$ use thresholds $`0.76,0.98`$ instead. For large $`n`$ every output valid under $`\mathcal R`$ at $`Y+z`$ is valid under $`\mathcal R'`$ at $`Y`$ whenever $`\|z\|_2\le T_R`$. JLY Remark 6.1.3 bounds the untruncated noise mass outside this ball by $`R^{-100}`$. This proves average smoothness in JLY Definition 6.2.1(2) with $`\delta=10^{-4}`$. Moreover on $`\mathcal A`$, validity under $`\mathcal R'`$ at $`Y`$ forces $`o_\pi=a`$.

Apply the mollified stream distribution in JLY Definition 6.2.2 with target $`\mathcal I`$ and radius $`R`$. Its endpoint is $`Y+Z`$ for independent truncated noise $`Z`$. By Remark 6.2.3 the length in signed unit updates is at most

```math
 O(R^3\sqrt N(\sqrt N+\ln R)+\sqrt N R^{5/4})\le R^4 .
```

Even nonnegative intermediate weights can be enforced by adding $`R^4`$ to each coordinate at the start and removing it at the end, using fixed sequences of unit updates. No coordinate can decrease by more than $`R^4`$ in the middle sequence, and the endpoint is positive. The length is at most $`(2N+1)R^4\le R^5=n^{400}`$. Fixed pre- and postprocessing can be absorbed into initialization and decoding.

Given the algorithm's output $`\widehat L`$, use the table entry $`\mathbf1\{\phi_\sigma^\top\widehat L\phi_\sigma>0.86\,\rho n^6\}`$. Since $`1.1\cdot0.77<0.86<0.9\cdot0.97`$, one successful approximation validates the entire table under $`\mathcal R`$. With a constant number of independent repetitions and entrywise majority, failure is at most $`\delta`$ since a majority of successful runs suffices simultaneously. The table is a function of final states as in JLY §3.1 and requires no storage during the stream. For an $`S`$-bit algorithm the amplified state uses $`O(S+\log n)`$ bits, allowing a clock.

Since $`R\ge N^8`$ and $`R\ge\delta^{-10}`$ for large $`n`$, JLY Theorem 6.2.4(2) yields an integer matrix $`A_0`$ with entries bounded by $`R`$ and $`m=O((S+\log n)/\log R)`$ rows, and a deterministic decoder $`g`$ valid under $`\mathcal R'`$ at $`Y\sim\mathcal I`$ with probability at least $`1-6\delta`$. Fix these choices and remove the conditioning. Then

```math
 \Pr\{g(A_0Y)_\pi=a\}\ge1-6\delta-o(1).
```

**Return to continuous measurements.** If $`m>N/4`$ the claimed lower bound already follows. Otherwise apply JLY Theorem B.2.1 with finite label $`B=(a,\pi)`$, offset $`[V]`$, bound $`Q=R\ge N^5`$ and scale matrix $`\Lambda I_N`$. Indeed $`NR\log R\le\Lambda\le R^{6/5}`$. Here draw $`X,G`$ mutually independently and independently of $`(B,V)`$. The earlier coupling was only used to establish a marginal probability and the last display is unchanged. The enlarged integer row space from the theorem contains that of $`A_0`$, so its postprocessing can recover $`A_0Y`$ and apply $`g`$. We obtain a fixed row-orthonormal $`J`$ of at most $`4m`$ rows and decoder $`h`$ with

```math
 d_{\rm TV}\big(\mathcal L(B,g(A_0Y)),\mathcal L(B,h(J(G+[V])))\big)
 \le R^{-1/5}.
```

Conditionally on each label, JLY Lemma B.2.3 bounds the additional distance from replacing $`[V]`$ by $`V`$ by $`O(\sqrt N/\rho)`$. Thus $`\pi`$ and $`J(F+G_0)`$ determine the bit with success at least $`1-6\delta-o(1)`$. For $`4m\le c n^{6/5}`$ the original total variation comparison bounds this by $`(1+1/\sqrt{10})/2`$, a contradiction. Consequently $`S=\Omega(n^{6/5}\log n)`$. The ratios of successive allowed graph sizes tend to one, so padding with isolated vertices proves the statement for all sufficiently large sizes.
