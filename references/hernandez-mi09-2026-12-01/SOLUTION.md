# MI-09 — Exact Schatten constants in dimension two, for every exponent

**Target:** `matrix-inequalities-and-norms/MI-09` (T. Zhang, arXiv:2603.01046, Problem 1.17; restated as Problem 7.14 of Bourin–Zhang, arXiv:2610.30538, 21 October 2026).

**Outcome:** partial resolution. The whole dimension-two case is settled: $`c_p^{\rm sym}(m,2)`$ for every real $`1\le p<\infty`$ and every $`m\ge2`$, and more generally the sharp constant for every unitarily invariant norm on $`M_2(\mathbb C)`$. For $`n\ge3`$ a lower bound is proved that improves the published one for every finite $`p`$. The exact value for $`n\ge3`$, $`1<p<\infty`$ remains open.

## What was known, and what is new

| Statement | Status |
| --- | --- |
| $`c_1^{\rm sym}=1`$; $`c_\infty^{\rm sym}(m,n)=\sqrt2`$ for $`n\ge3`$ | known (Zhang; Bourin–Lee) |
| $`c_\infty^{\rm sym}(m,2)=\sqrt{6\sqrt3-9}`$, also the best constant valid simultaneously for all unitarily invariant norms on $`M_2`$ | known (Colbrook, catalog partial result, 2026-09-11) |
| $`c_p^{\rm sym}\le\min\{2^{1-1/p},\sqrt2\}`$; $`c_p^{\rm sym}(m,n)\ge((2^{p/2}+2^{1-p/2})/3)^{1/p}`$ for $`n\ge3`$ | known (Zhang) |
| Numerical witness $`c_2^{\rm sym}(m,2)\ge1.0144`$ | known (Zhang, Example 8.2) |
| **Exact $`c_p^{\rm sym}(m,2)`$ for every $`1<p<\infty`$ and $`m\ge2`$** (Theorem 1) | **new** |
| **Exact sharp constant on $`M_2`$ for each individual unitarily invariant norm** (Theorem 2) | **new**; $`p=\infty`$ recovers Colbrook |
| **$`c_2^{\rm sym}(m,2)^2`$ is the positive root of $`x^3+16x^2-8x-10`$** (Corollary 3) | **new** |
| **$`c_p^{\rm sym}(m,n)\ge(3/(2\sqrt2))^{1/p}\cdot(\text{Zhang's bound})`$, $`n\ge3`$, all $`p<\infty`$** (Theorem 4) | **new** |
| Exact value for $`n\ge3`$, $`1<p<\infty`$ | open |

Checked for overlap on 2026-11-30: the catalog entry and its reference files, open pull requests #401, #405, #407, the four papers above, and Aouichaoui–Lee, arXiv:2609.20094 (a different eigenvalue question). This is a bounded search.

## Notation

$`S(X)=(|X|+|X^*|)/2`$. For $`X\in M_2(\mathbb C)`$ put $`\tau(X)=\|X\|_1`$; then $`\tau(X)^2=\|X\|_F^2+2|\det X|`$. For $`p\ge1`$ and $`r\in[0,1]`$ let

```math
\Phi_p(r)=\frac{(1+r^p)^{\frac12-\frac1p}\,\bigl((1+r-r^p)^p+r^p\bigr)^{1/p}}{(1+2r-r^p)^{1/2}} .
```

**Theorem 1.** For every $`1\le p<\infty`$ and every $`m\ge2`$,

```math
c_p^{\rm sym}(m,2)=\max_{0\le r\le1}\Phi_p(r).
```

The supremum defining $`c_p^{\rm sym}(m,2)`$ is a maximum, is attained by two real rank-one matrices (padded by zero matrices), and does not depend on $`m`$.

**Theorem 2.** Let $`|||\cdot|||`$ be a unitarily invariant norm on $`M_2(\mathbb C)`$ with symmetric gauge $`g`$. For every $`m\ge2`$ its sharp constant is

```math
c_g(m,2)=\max_{0\le P\le v\le1,\;v>0}\ \sqrt v\,\frac{g(1+P,\,1-P)}{g(P+v,\,1-P)} .
```

**Corollary 3.** $`c_2^{\rm sym}(m,2)=\sqrt{x_0}=1.0178984906\ldots`$, where $`x_0`$ is the unique positive root of $`x^3+16x^2-8x-10`$. Also $`c_p^{\rm sym}(m,2)>1`$ for every $`1<p<\infty`$.

**Theorem 4.** For every $`n\ge3`$, $`m\ge2`$ and $`1\le p<\infty`$,

```math
c_p^{\rm sym}(m,n)\ \ge\ \Bigl(2^{\frac{p-3}2}+2^{-\frac{p+1}2}\Bigr)^{1/p}
=\Bigl(\tfrac{3}{2\sqrt2}\Bigr)^{1/p}\Bigl(\tfrac{2^{p/2}+2^{1-p/2}}{3}\Bigr)^{1/p}.
```

For example $`c_2^{\rm sym}(m,n)\ge\sqrt{3/(2\sqrt2)}=1.02988\ldots`$ when $`n\ge3`$, where the earlier general bound gives only $`1`$.

Sample values of $`c_p^{\rm sym}(m,2)`$ (decimals for orientation; the script in this directory gives rational enclosures for $`p=2,3,4`$):

| $`p`$ | 1.25 | 1.5 | 2 | 3 | 4 | 8 | 10 | $`\infty`$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`c_p^{\rm sym}(m,2)`$ | 1.001923 | 1.006291 | 1.017898 | 1.042099 | 1.062586 | 1.110628 | 1.123156 | 1.179960 |

## Proof

### Lemma 1 (explicit polar phase in dimension two)

Let $`0\ne X\in M_2(\mathbb C)`$, $`\delta=|\det X|`$, $`\tau=(\|X\|_F^2+2\delta)^{1/2}`$, and choose $`|\varepsilon|=1`$ with $`\varepsilon\det X=\delta`$. Then $`W=\tau^{-1}(X^*+\varepsilon\,{\rm adj}X)`$ is unitary and

```math
WX=|X|=\tau^{-1}(X^*X+\delta I),\qquad XW=|X^*|=\tau^{-1}(XX^*+\delta I).
```

*Proof.* With $`G=X^*X`$, Cayley–Hamilton gives $`(G+\delta I)^2=(\operatorname{tr}G+2\delta)G=\tau^2G`$, and $`\tau^{-1}(G+\delta I)\succeq0`$, so it is $`|X|`$; similarly for $`|X^*|`$. Since $`({\rm adj}X)X=X({\rm adj}X)=(\det X)I`$, the two displayed products follow. Finally $`XX^*+({\rm adj}X)^*({\rm adj}X)=\|X\|_F^2I`$ in dimension two, so

```math
W^*W=\tau^{-2}\bigl(XX^*+({\rm adj}X)^*{\rm adj}X+\varepsilon\det X\,I+\overline{\varepsilon\det X}\,I\bigr)=I.\qquad\square
```

In particular $`\operatorname{tr}(WX)=\tau(X)`$. The expression for $`|X|`$ is the square-root identity used in Colbrook's normal form. [Colbrook's manuscript](../../references/colbrook-matrix-2026-09-11/original-proofs/MI-09-partial.tex).

### Lemma 2 (certificates)

For $`X\in M_2(\mathbb C)`$, $`V`$ unitary and $`Z=Z^*`$, $`\operatorname{Re}\operatorname{tr}(VZXZ)\le\operatorname{tr}(Z\,S(X)\,Z)`$. Consequently, for $`T=\sum_jA_j`$ and $`D=\sum_jS(A_j)`$,

```math
\|ZTZ\|_1\le\operatorname{tr}(Z^2D). \tag{1}
```

*Proof.* Let $`X\ne0`$, $`P=|X|`$, $`X=W^*P`$ as in Lemma 1, and $`A=VZW^*`$. From $`\operatorname{tr}((A-Z)P(A-Z)^*)\ge0`$,

```math
2\operatorname{Re}\operatorname{tr}(APZ)\le\operatorname{tr}(APA^*)+\operatorname{tr}(ZPZ).
```

Here $`APZ=VZXZ`$, and $`\operatorname{tr}(APA^*)=\operatorname{tr}(Z\,W^*PW\,Z)=\operatorname{tr}(Z\,XW\,Z)=\operatorname{tr}(Z|X^*|Z)`$. This is the first claim, which also holds for $`X=0`$. If $`ZTZ=0`$, (1) follows from $`D\succeq0`$. Otherwise apply Lemma 1 to $`ZTZ`$ to obtain a unitary $`V`$ with $`\operatorname{tr}(VZTZ)=\|ZTZ\|_1`$ and sum the first claim over $`j`$. $`\square`$

### Lemma 3 (the key identity)

Let $`0\ne T\in M_2(\mathbb C)`$ be such that $`S(T)={\rm diag}(s_1,s_2)`$, and let $`Z={\rm diag}(\sqrt{y_1},\sqrt{y_2})`$ with $`y_i\ge0`$. Then $`s_1+s_2=\|T\|_1=:\tau`$ and

```math
\|ZTZ\|_1^2=\tau\,y_1\bigl((s_1-s_2)y_1+2s_2y_2\bigr)+(y_1-y_2)^2|t_{22}|^2. \tag{2}
```

*Proof.* Put $`a=|t_{11}|^2`$, $`b=|t_{22}|^2`$, $`\beta=|t_{12}|^2+|t_{21}|^2`$, $`\delta=|\det T|`$. The diagonal of the formula $`2\tau S(T)=T^*T+TT^*+2\delta I`$ (Lemma 1) reads $`2\tau s_1=2a+\beta+2\delta`$ and $`2\tau s_2=2b+\beta+2\delta`$. Adding, $`\tau(s_1+s_2)=a+b+\beta+2\delta=\tau^2`$. Also

```math
\|ZTZ\|_1^2=\|ZTZ\|_F^2+2|\det ZTZ|=y_1^2a+y_2^2b+y_1y_2(\beta+2\delta),
```

and substituting the two diagonal equations gives (2) identically. $`\square`$

No ordering of $`s_1,s_2`$ or of $`y_1,y_2`$ is used, and the off-diagonal entries of $`T`$ have disappeared.

### The upper bound

Let $`T=\sum_jA_j\ne0`$. Simultaneous unitary similarity of the summands lets us assume $`S(T)={\rm diag}(s_1,s_2)`$ with $`s_1\ge s_2`$. Write $`s_{1,2}=\frac\tau2(1\pm P)`$ with $`0\le P\le1`$, and let $`\delta_i=D_{ii}`$. By (1) and (2),

```math
y_1\delta_1+y_2\delta_2\ \ge\ \tau\sqrt{y_1(Py_1+(1-P)y_2)}\qquad(y_1,y_2\ge0), \tag{3}
```

and by pinching $`|||D|||\ge g(\delta_1,\delta_2)`$.

*Schatten norms.* For $`p=1`$, use $`y=(1,1)`$ in (3) to obtain $`\operatorname{tr}D\ge\tau=\|S(T)\|_1`$, while $`\Phi_1(r)=1`$. For $`p>1`$, the map $`r\mapsto(1-r^p)/(1+2r-r^p)`$ is continuous on $`[0,1]`$ with values $`1`$ and $`0`$ at the ends, so there is $`r\in[0,1]`$ with $`P=(1-r^p)/K`$ and $`K=1+2r-r^p`$. It follows that $`1-P=2r/K`$. Use (3) with $`y=(1,r^{p-1})`$. The right side is $`\tau\sqrt{(1+r^p)/K}`$, and Hölder bounds the left side by $`\|(\delta_1,\delta_2)\|_p(1+r^p)^{1-1/p}`$. Since $`\|S(T)\|_p=\frac{\tau}{K}\bigl((1+r-r^p)^p+r^p\bigr)^{1/p}`$,

```math
\frac{\|S(T)\|_p}{\|D\|_p}\le\frac{\|S(T)\|_p}{\|(\delta_1,\delta_2)\|_p}\le\Phi_p(r).
```

*General unitarily invariant norms.* If $`P=1`$, (3) with $`y=(1,0)`$ gives $`\delta_1\ge\tau=s_1`$ and $`s_2=0`$, so the ratio is at most one. Let $`P<1`$. Letting $`y_2\to\infty`$ in (3) shows $`\delta_2>0`$. Put $`\sqrt v=\max\{\tau(1-P)/(2\delta_2),\sqrt P\}`$. In either case $`\delta_2\ge\frac\tau2(1-P)/\sqrt v`$. If $`\sqrt v=\tau(1-P)/(2\delta_2)`$, use (3) with $`y=(1,(v-P)/(1-P))`$; if $`\sqrt v=\sqrt P`$, use $`y=(1,0)`$. Both give $`\delta_1\ge\frac\tau2(P+v)/\sqrt v`$. Hence $`|||D|||\ge\frac{\tau}{2\sqrt v}g(P+v,1-P)`$, while $`|||S(T)|||=\frac\tau2g(1+P,1-P)`$. If $`v\le1`$ this is the bound in Theorem 2. If $`v>1`$, then $`(P+v)/\sqrt v\ge1+P`$ (the left side is increasing in $`v\ge P`$) and the sum of the two entries $`(1+v)/\sqrt v\ge2`$, so $`(1+P,1-P)`$ is weakly majorized by $`((P+v)/\sqrt v,(1-P)/\sqrt v)`$ and the ratio is at most one, which is the value of the formula at $`v=1`$.

### Attainment

Let $`0\le P\le v\le1`$, $`v>0`$, $`h=\sqrt P`$, $`b=\sqrt{1-P}`$, $`q=\sqrt v`$, and

```math
A_1=\begin{pmatrix}q-h\\ b\end{pmatrix}\begin{pmatrix}-(q-h)&b\end{pmatrix},\qquad
A_2=\begin{pmatrix}q+h\\-b\end{pmatrix}\begin{pmatrix}q+h&b\end{pmatrix}.
```

In both products $`uw^{T}`$ the factors have equal norms, so $`|uw^T|=ww^T`$, $`|(uw^T)^*|=uu^T`$ and $`S(uw^T)=\frac12(uu^T+ww^T)`$. Therefore

```math
S(A_1)+S(A_2)=2\,{\rm diag}(q^2+h^2,\,b^2)=2\,{\rm diag}(P+v,\,1-P),\qquad
A_1+A_2=2q\begin{pmatrix}2h&b\\-b&0\end{pmatrix}.
```

Since $`h^2+b^2=1`$, Lemma 1 gives $`\|A_1+A_2\|_1=4q`$ and $`S(A_1+A_2)=2q\,{\rm diag}(1+h^2,b^2)=2\sqrt v\,{\rm diag}(1+P,1-P)`$. The ratio is exactly the expression in Theorem 2. In the Schatten case the choice $`P=(1-r^p)/K`$, $`v=(1+r^p)/K`$ gives $`P+v=2/K`$, $`1-P=2r/K`$, $`1+P=2(1+r-r^p)/K`$ and the ratio $`\Phi_p(r)`$. The maxima exist: $`\Phi_p`$ is continuous on $`[0,1]`$, and the function in Theorem 2 is continuous on its domain, tends to $`0`$ at $`(P,v)\to(0,0)`$, and equals $`1`$ at $`v=1`$. This proves Theorems 1 and 2. $`\square`$

### Corollary 3

For $`p=2`$, $`\Phi_2(r)^2=N(r)/K(r)`$ with $`N=1+2r-2r^3+r^4`$ and $`K=1+2r-r^2`$. The cubic $`r^3-3r^2-r+1`$ changes sign between zero and one, so choose a root $`r_0\in(0,1)`$. Modulo that cubic,

```math
N(r_0)K(s)-N(s)K(r_0)=(s-r_0)^2\bigl[(1-s)(1-r_0)^2+2sr_0^2+K(r_0)s(1-s)\bigr]\ge0\qquad(0\le s\le1),
```

so the maximum is $`x_0=N(r_0)/K(r_0)`$, and $`N^3+16N^2K-8NK^2-10K^3`$ is a multiple of $`r^3-3r^2-r+1`$. Two positive roots $`x,y`$ of the cubic in $`x`$ satisfy $`(x-y)(xy(x+y+16)+10)=0`$, hence coincide. For $`p>1`$, $`\log\Phi_p(r)=\frac12r^2+o(r^2)`$ as $`r\downarrow0`$ (the $`r^p`$ terms cancel), so $`c_p^{\rm sym}(m,2)>1`$. $`\square`$

For $`p=\infty`$ the maximum in Theorem 2 is over
$`\sqrt v(1+P)/\max(P+v,1-P)`$. For $`P\le1/3`$, the ratio
increases up to $`v=1-2P`$ and decreases thereafter. On the branch
where the denominator is $`P+v`$, this follows by differentiating
$`\sqrt v/(P+v)`$ for $`v\ge P`$. The maximum of the squared
ratio $`(1+P)^2(1-2P)/(1-P)^2`$ for $`0\le P\le1/3`$ is
$`6\sqrt3-9`$ at $`P=2-\sqrt3`$, by differentiation. For
$`P\ge1/3`$ the denominator is always $`P+v`$. The maximizing
$`v=P`$ gives $`(1+P)/(2\sqrt P)\le2/\sqrt3<\sqrt{6\sqrt3-9}`$.
At the optimum, dividing the two summands above by $`2\sqrt v`$
gives Colbrook's pair in reverse order. [Colbrook's manuscript](../../references/colbrook-matrix-2026-09-11/original-proofs/MI-09-partial.tex).

### Proof of Theorem 4

On the first three coordinates let $`u=(a,1,0)`$, $`w=(0,1,a)`$, $`u'=(a,-1,0)`$, $`w'=(0,1,-a)`$, $`X=uw^T`$, $`Y=u'w'^T`$, with $`a>0`$. All four vectors have the same norm, so $`S(X)+S(Y)={\rm diag}(a^2,2,a^2)`$, while $`X+Y=2a(E_{12}+E_{23})`$ and $`S(X+Y)=a\,{\rm diag}(1,2,1)`$. With $`a^2=2^{1-1/p}`$ the ratio of the $`p`$-norms is the stated value. $`\square`$

This is an exponent-dependent rescaling of Zhang's construction.
At $`a=\sqrt2`$, expressing Zhang's matrices in the orthonormal
basis $`(1,0,1)/\sqrt2,\ (0,-1,0),\ (-1,0,1)/\sqrt2`$ gives
$`Y/3,\ X/3`$. [Zhang, proof of Theorem 8.1](https://arxiv.org/html/2603.01046v1#S8).

## Exact verification

- `verify_mi09.py` uses standard-library rational arithmetic to check the polynomial identities and give rational enclosures of $`c_p^{\rm sym}(m,2)`$ for $`p=2,3,4`$. All 26 checks passed on independent replay.
- `Proof.lean` is the submitted formalization. The author reports a successful Lean 4.36.0 and Mathlib build and an axiom audit of 177 declarations using only `propext`, `Classical.choice`, and `Quot.sound`. The catalog audit did not replay this build.

**Pinned Lean project (added by the author after the review).** From this directory, with Elan:

```bash
lake exe cache get
lake build Proof CheckAxioms
```

`lean-toolchain` and `lake-manifest.json` pin Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `CheckAxioms.lean` audits all 177 declarations compiled from `Proof.lean` and fails the build on any axiom other than `propext`, `Classical.choice`, and `Quot.sound`. The author's run on macOS (arm64) passed; this is author-reported and is not an independent replay.

| Lean declaration | Content |
| --- | --- |
| `MI09.symMod`, `MI09.schatten` | definitions for general $`n`$: `CFC.sqrt`-based symmetric modulus; Schatten norm from the singular values (square roots of the eigenvalues of $`X^*X`$) |
| `MI09.ratios`, `MI09.cSym` | the set of ratios over all nonzero $`(A_1,\dots,A_m)`$ and its supremum, exactly as in the catalog statement |
| `MI09.denominator_pos` | the denominator is positive for every nonzero tuple, any $`n`$ |
| `MI09.MI09_dimension_two` | Theorem 1: for every real $`p\ge1`$, $`m\ge2`$, one number is the greatest element of both $`\Phi_p([0,1])`$ and the ratio set |
| `MI09.cSym_dimension_two` | $`c_p^{\rm sym}(m,2)=\sup\Phi_p([0,1])`$ |
| `MI09.frobenius_dimension_two`, `MI09.cubic_unique` | Corollary 3, $`p=2`$ |
| `MI09.lower_bound_three`, `MI09.improves_published` | Theorem 4 and the comparison with the published bound |

Theorem 2 for norms other than the Schatten norms, and the remark $`c_p>1`$, are proved above but not formalized.

The catalog's written proof review, exact-script replay, and instructions for attempting a pinned Lean replay are recorded in the [shared audit](../../reviews/2026-12-01-hernandez-submissions.md).

## What remains open

The exact value for $`n\ge3`$, $`1<p<\infty`$. Two obstructions found while working on it, both numerical and not claimed as theorems: (i) the constants appear to increase strictly with $`n`$ at fixed finite $`p`$ (for $`p=2`$: $`1.01790,\,1.02988,\,1.04219,\,1.04234`$ for $`n=2,3,4,5`$ with $`m`$ large enough), and (ii) from $`n=4`$ on they appear to depend on $`m`$. The dimension-two argument uses $`\|G\|_1^2=\|G\|_F^2+2|\det G|`$, which has no analogue for $`n\ge3`$.

## Disclosure

Prepared with substantial AI assistance (Claude). The written proof received an independent AI-agent audit. External human peer review has not been reported.
