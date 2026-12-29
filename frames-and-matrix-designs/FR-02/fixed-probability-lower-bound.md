# FR-02 fixed-probability lower bound

This argument was supplied in the maintainer's 29 December 2026 status
review and checked against the catalog's cyclic sampling model. The
frequency test uses translates of the vector in §2 of Lewko's preprint.
[FR-02](README.md) · [Lewko, §2](https://hexagonmath.org/pdf/2612.04943v1).

Let $`F_N`$ be the unitary cyclic Fourier matrix and let $`A`$ sample
$`m`$ rows independently and uniformly with replacement, scaled by
$`\sqrt{N/m}`$. Suppose that
$`\Pr(\delta_s(A)\le 1/3)\ge 2/3`$, with $`2\le s\le N`$.
Then $`m\ge c s\log N`$ for an absolute $`c>0`$.

## A packing bound

Fix any successful sample. Restricting $`A`$ to a coordinate subspace
of dimension $`s`$ gives $`m\ge s`$ by injectivity. Put
$`t=\lfloor s/2\rfloor`$ and $`q=\lfloor N/t\rfloor`$. If $`q<16`$,
then $`\log(eN/s)`$ is bounded, so the rank bound gives
$`m\gtrsim s\log(eN/s)`$.

Otherwise choose $`t`$ disjoint blocks of $`q`$ coordinates each.
Each word of length $`t`$ over $`q`$ symbols gives a unit vector by
placing $`1/\sqrt t`$ at the selected coordinate in each block.
Greedy selection at Hamming distance at least $`t/2`$ removes at most
$`2^t q^{t/2}`$ words per choice and yields at least $`q^{t/4}`$
selected words, since $`q\ge16`$. The selected vectors have pairwise
Euclidean distance at least one, and their differences have support
size at most $`2t\le s`$. The images under $`A`$ lie in the ball of
radius $`\sqrt{4/3}`$ in $`\mathbb R^{2m}`$ and are separated by
$`\sqrt{2/3}`$. Packing the balls of half that separation gives
$`q^{t/4}\le(1+2\sqrt2)^{2m}`$. This proves
$`m\gtrsim s\log(eN/s)`$.

## A missed-frequency bound

Assume $`s\ge4096`$. Set $`K=\lfloor4N/s\rfloor`$ and
$`L=2K+1\le9N/s`$. There are $`B=\lfloor N/L\rfloor\ge s/18`$
pairwise disjoint cyclic intervals of length $`L`$. Use the unit
vector $`x_b(j)=s^{-1/2}e^{2\pi i bj/N}`$ for $`0\le j<s`$, zero
elsewhere, for each interval center $`b`$. At cyclic distance $`d>0`$
from $`b`$, the geometric sum and $`\sin(\pi d/N)\ge 2d/N`$ give
$`|(F_Nx_b)(\xi)|^2\le N/(4sd^2)`$. Each distance occurs at most
twice, so the Fourier energy outside the interval is at most

```math
\frac{N}{2s}\sum_{d>K}d^{-2}\le\frac{N}{2sK}\le\frac16 ,
```

where the last inequality uses $`K\ge3N/s`$. Conditional on missing
the interval, the rows are uniform on its complement. Thus
$`\mathbb E(\|Ax_b\|_2^2\mid\mathrm{miss})\le (1/6)/(1-L/N)\le 2/9`$.
Markov's inequality gives conditional probability at least $`2/3`$
of $`\|Ax_b\|_2^2<2/3`$.

Let $`Z`$ count missed intervals and $`W`$ count those for which the
corresponding lower RIP inequality fails. If
$`m\le s\log s/36`$, then

```math
\mu=\mathbb E Z=B(1-L/N)^m
 \ge (s/18)e^{-18m/s}\ge\sqrt{s}/18>3.
```

Here $`\log(1-x)\ge -2x`$ for $`0\le x\le1/2`$.
The joint probability of missing two disjoint intervals is
$`(1-2L/N)^m\le(1-L/N)^{2m}`$, so
$`\mathbb E Z^2\le\mu^2+\mu`$. Since $`W\le Z`$ and
$`\mathbb E W\ge2\mu/3`$, Cauchy–Schwarz gives

```math
\Pr(\delta_s(A)>1/3)\ge\Pr(W>0)
 \ge\frac{(\mathbb E W)^2}{\mathbb E W^2}
 \ge\frac{4\mu}{9(1+\mu)}>\frac13.
```

This proves $`m\gtrsim s\log s`$ for $`s\ge4096`$. For smaller
$`s`$, the rank bound absorbs $`\log s`$ into an absolute constant.
Taking the larger of this bound and the packing bound proves
$`m\gtrsim s\log N`$ for the full range.
