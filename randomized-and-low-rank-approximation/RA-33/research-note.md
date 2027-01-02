# RA-33 — Deterministic sliding-window covariance in real arithmetic

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a stream of unit vectors in $`\mathbb R^d`$, let $`A`$ contain the last $`N`$ rows. Can a deterministic algorithm maintain a sketch $`B`$ with $`\|A^\top A-B^\top B\|_2\le\varepsilon\|A\|_F^2`$ at every step using $`O(d/\varepsilon)`$ words and $`O(d/\varepsilon)`$ amortized work per arrival, for $`1/d\le\varepsilon<1`$?

**Source.** Yin et al. (2026), Problem 2, Thm. 3.1 and §6. [*AeroSketch: Near-Optimal Time Matrix Sketch Framework for Persistent, Sliding Window, and Distributed Streams*](https://arxiv.org/abs/2601.02019).

## Proposed solution

**Model and state.** Count one real or timestamp per word and unit cost for exact arithmetic, comparisons and square roots. No exact spectral decomposition primitive is needed. The argument does not supply a fixed-precision rounding analysis. Put

```math
 h=\lceil8/\varepsilon\rceil,\qquad m=4h,\qquad \theta=\varepsilon N/32 .
```

Keep a residual matrix $`C`$ of fewer than $`m`$ rows with $`CC^\top\prec\theta I`$ and a Cholesky factor of the difference. Also keep a queue of extracted rows $`u`$ timestamped within the current window, each with $`\|u\|^2\ge\theta`$. Output their vertical concatenation with $`C`$. Starting with empty state, on arrival of unit row $`a_t`$ maintain

```math
 C_{t-1}^\top C_{t-1}+a_t^\top a_t
 =C_t^\top C_t+\sum_{u\ \mathrm{extracted\ at}\ t}u^\top u+E_t,
 \qquad E_t\succeq0 .
```

**Extraction.** With $`r`$ old rows and one pending row $`a`$, initially $`a_t`$, set

```math
 M=\theta I-CC^\top=R^\top R,\quad b=Ca^\top,\quad z=M^{-1}b,
 \quad \Delta=\theta-\|a\|^2-b^\top z .
```

If $`\Delta>0`$ append $`a`$. The Schur complement test succeeds and the new last column of the triangular factor is $`(-R^{-\top}b,\sqrt\Delta)`$. Otherwise extract

```math
 u=(z^\top C+a)/\sqrt{1+\|z\|^2}.
```

The quadratic form of the enlarged difference matrix at $`(z,1)`$ is $`\Delta\le0`$, proving the size guarantee. If $`r=0`$ stop. Otherwise rotate the old rows by $`O`$ with $`Oz=\|z\|e_r`$, using the identity for zero $`z`$. If $`v`$ is the last rotated row, the extracted $`u`$ and

```math
 a'=(v-\|z\|a)/\sqrt{1+\|z\|^2}
```

are an orthogonal transformation of $`v,a`$. Keep the first $`r-1`$ rotated rows as old rows and repeat the test on pending $`a'`$. Each extraction reduces the number under consideration by one and preserves covariance exactly.

Use adjacent Givens rotations on pairs $`(1,2),(2,3),\ldots,(r-1,r)`$ to form $`O`$, adjusting signs if needed. The corresponding right rotations on $`RO^\top`$ in that order create only an upper Hessenberg matrix. At most $`r-1`$ left rotations restore triangular form with diagonal signs adjusted, giving a factor of $`OMO^\top`$. Take its leading block of order $`r-1`$. Thus each test including updates costs $`O(dm+m^2)=O(dh)`$ since $`h=O(d)`$.

**Compression at exactly $`m`$ rows.** Write $`G=CC^\top`$. Test $`s=1,2,4,\ldots`$ until $`G-sI`$ has at most $`2h`$ positive eigenvalues, counting signs by congruence elimination. This gives a subspace $`V_-`$ of dimension at least $`2h`$ with Rayleigh quotient at most $`s`$. When $`s>1`$ the previous test also gives $`V_+`$ of dimension above $`2h`$ with quotient above $`s/2`$. Each test including bases costs $`O(h^3)`$. Use nonzero diagonal pivots. If all diagonal entries vanish but an off-diagonal entry is nonzero, summing its two basis vectors creates a nonzero pivot. A zero remaining block needs no further elimination.

For $`s=1`$ take any $`h`$ orthonormal vectors in $`V_-`$. For $`s>1`$ construct $`h`$ orthonormal vectors $`v_i`$ with $`v_i^\top Gv_j=0`$ for $`i\ne j`$ and quotients in $`[s/2,s]`$. After $`l< h`$ choices, impose orthogonality to each $`v_i,Gv_i`$ on both spaces. Each retains dimension at least $`2h-2l`$. Take a unit vector from each remaining space. Use either if in the required interval. Otherwise one quotient is below $`s/2`$, the other above $`s`$. Along $`u_-+x u_+`$ the quadratic form of $`G-(3s/4)I`$ has negative constant and positive leading coefficient. Normalize the combination at its positive root. Maintaining orthonormal bases costs $`O(h^2)`$ per constraint by rotating the projected normal to the final axis and dropping that axis if nonzero. All choices can use fixed orders.

With these vectors as columns of $`V`$, discard $`V^\top C`$ after orthogonal row transformation and retain the complementary $`3h`$ rows. Rebuild the Cholesky factor, valid by compression. The extra work is $`O(dh^2+h^3)`$ and

```math
 E_t=C^\top VV^\top C,\quad \|E_t\|_2\le s,\qquad
 s>1\ \Longrightarrow\ \mathrm{tr}\,E_t\ge hs/2.
```

Without compression $`E_t=0`$.

**Window and work bounds.** For $`\theta\le1`$ every unit row is extracted immediately and $`N\le32/\varepsilon`$. Otherwise put $`l=\max(0,t-N)`$ and $`n=t-l`$. Expiring old queue entries gives

```math
 A^\top A-B^\top B=\sum_{i=l+1}^t E_i-C_l^\top C_l .
```

Over this interval the combined extracted squared norms and discarded traces sum to at most $`n+\|C_l\|_F^2\le n+4h\theta`$ by telescoping. The queue thus has at most $`N/\theta+4h`$ rows. Including $`O(h^2)`$ auxiliary storage gives $`O(dh)`$ words.

For $`l=0`$ at most $`t/h`$ compressions occur. These bound the total cost in spectral error of the $`s=1`$ cases, and larger $`s`$ contribute at most $`2t/h`$ by trace, giving error at most $`3t/h`$. For $`l>0`$ there are at most $`1+N/h`$ compressions since successive ones need at least $`h`$ arrivals. The error is at most

```math
 1+N/h+2(N+4h\theta)/h+\theta\le3N/h+10\theta\le\varepsilon N .
```

Over any prefix of $`T`$ arrivals the total number of extracted and discarded rows is at most $`T`$. Thus at most $`2T`$ pending-row tests and $`T/h`$ compressions occur. The extra inertia tests satisfy $`\sum_{s>1}\log_2 s\le\sum_{s>1}s\le2\sum_t\mathrm{tr}(E_t)/h\le2T/h`$, counting multiplicities. Total work is $`O(Tdh)`$, including queue operations and even reading out the entire sketch after each arrival.
