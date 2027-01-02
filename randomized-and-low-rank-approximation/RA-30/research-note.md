# RA-30 — Removing additive error for positive Toeplitz matrices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every $`1\le k\le n`$ and $`0<\varepsilon<1/2`$, does every real PSD Toeplitz $`T`$ of order $`n`$ admit a symmetric Toeplitz $`B`$ of rank $`\widetilde O(k/\varepsilon)`$ satisfying $`\|T-B\|_F\le(1+\varepsilon)\|T-T_k\|_F`$, with logarithmic factors depending only on $`n,k,1/\varepsilon`$ and $`T_k`$ the unconstrained truncated SVD?

**Source.** Kapralov et al. (2022), Thm. 2 and §5, Question 1. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

## Proposed solution

**Frequency bins.** Let $`R=\|T-T_k\|_F`$. Return $`T`$ if $`R=0`$. For $`x(\omega)=n^{-1/2}(e^{it\omega})_{0\le t< n}`$ we have

```math
 T=\sum_{\alpha=1}^N w_\alpha x(\omega_\alpha)x(\omega_\alpha)^*,
 \qquad N\le n,\quad w_\alpha>0.
```

Indeed, shifting the first $`n-1`$ Gram vectors to the last $`n-1`$ preserves their Gram matrix, hence extends to a unitary on the full span. Its spectral decomposition gives the representation, merging identical frequencies.

Partition the circle into $`n`$ equal half-open bins. For any positive measure with mass at most $`W`$ in each bin the resulting matrix has operator norm at most $`16W`$. For unit $`y`$ put $`f(\omega)=\sqrt n\,y^*x(\omega)`$. Bounding each supremum by the average plus total variation, Parseval and Cauchy–Schwarz give

```math
 \sum_I\sup_I|f|^2\le\frac n{2\pi}\int|f|^2+2\int|ff'|
 \le n+4\pi n<16n .
```

Keep the $`L_0=\lceil16384k/\varepsilon\rceil`$ heaviest bins, returning $`T`$ if $`L_0\ge n`$. Let $`W`$ be the largest remaining mass. Extract mass $`W`$ from each kept bin to form $`0\preceq U\preceq T`$. The vectors at the bin centers form an orthonormal basis and have inner product of magnitude at least $`2/\pi`$ with atoms in their respective bins by the geometric sum formula. Thus $`L_0`$ diagonal entries of $`U`$ in that basis are at least $`W/4`$. Eigenvalue monotonicity gives

```math
 R^2\ge\sum_{i>k}\lambda_i(U)^2
 \ge (L_0/16-256k)W^2 .
```

Even if more bins are kept later, the discarded matrix $`T_{\rm light}`$ lies between zero and $`T`$ and has norm at most $`16W`$. Hence

```math
 \|T_{\rm light}\|_F^2\le R^2+256kW^2\le(1+\varepsilon/2)R^2 .
```

**Compression of one interval.** For an interval $`J`$ of length at most $`2\pi L/n`$, $`1\le L\le2k`$, write $`T_J=YY^*`$ with columns $`\sqrt{w_\alpha}x(\omega_\alpha)`$ in $`J`$. Set $`M=n^8R`$ and let $`d(J)=d`$ count eigenvalues of $`T_J`$ above $`M`$. Then $`d\le k`$ by positivity. In the top $`d`$ left singular coordinates of $`Y`$ choose $`d`$ columns of maximum absolute determinant, at angles $`\theta_1,\ldots,\theta_d`$. Call the original selected matrix $`Y_0`$. By Cramer's rule each projected column is a combination of the chosen ones with coefficients of magnitude at most one. Applying those coefficients in the original space gives

```math
 w_\alpha\,\mathrm{dist}(x(\omega_\alpha),\mathrm{ran}\,Y_0)^2
 \le(1+d)M,
```

since the residual operator norm is at most $`\sqrt M`$. The bound includes $`d=0`$. The coefficients of $`\prod_j(z-e^{i\theta_j})`$ have absolute sum at most $`2^d`$ and annihilate the chosen vectors as a linear functional on their first $`d+1`$ coordinates. The interval has length below $`\pi`$, so chord length is at least $`2/\pi`$ times angular distance. Applying the functional to the residual and summing at most $`n`$ atoms gives

```math
 \sum_{\omega_\alpha\in J}w_\alpha\prod_j|\omega_\alpha-\theta_j|^2
 \le n^2\pi^{2d}(1+d)M .
```

Take $`p=\lceil100(L+(d+1)\log_2(2n/\varepsilon))\rceil`$ and $`a=2d+p`$. By Carathéodory's theorem on normalized angular moments, at most $`a`$ positive atoms in the interval preserve moments through degree $`a-1`$. Skip empty intervals. Interpolate $`e^{it\omega}`$ for $`|t|< n`$ at each $`\theta_j`$ with multiplicity two and at one further point with multiplicity $`p`$. The degree-$`a-1`$ Hermite remainder, bounding real and imaginary parts separately, is at most

```math
 \frac{2n^a}{a!}(2\pi L/n)^p\prod_j|\omega-\theta_j|^2 .
```

The final product is itself a matched polynomial. Summing both remainder integrals and using the $`1/n`$ normalization per entry, the matrix Frobenius error is at most

```math
 4n^{2d}\frac{(2\pi L)^p}{p!}n^2\pi^{2d}(1+d)M
 \le4n^{11}(\pi^2n^2)^d\,2^{-2p}R\le\varepsilon R/(4n)
```

by $`p!\ge(p/e)^p`$. This bound is independent of the total mass in $`J`$.

**Concentration of a frequency cluster.** Suppose $`m\ge10\log_2(2n)`$ distinct frequencies lie in an interval of width at most $`2\pi m/n`$. Their span contains a subspace of dimension at least $`m/2`$ whose unit vectors have projection of norm at least $`3/4`$ onto the discrete Fourier frequencies within circular distance $`2^{20}m/n`$ of the left endpoint.

If the window covers the circle this holds immediately. Otherwise $`n>100m`$. Modulate the left endpoint to zero, shifting the Fourier grid accordingly. Vectors in the span have entries $`f_j=\sum_\alpha c_\alpha z_\alpha^j`$, $`0\le j< n`$, with $`|\arg z_\alpha|\le2\pi m/n`$. Put $`h=\lfloor n/(100m)\rfloor\ge n/(200m)`$. The $`w_\alpha=z_\alpha^h-1`$ are distinct and satisfy $`|w_\alpha|\le1/8`$. For every integer $`p\ge0`$,

```math
 \left|\sum_\alpha c_\alpha(z_\alpha-1)^p\right|
 \le8^m(2/h)^p\|f\|_2 .
```

Indeed $`((1+w)^{1/h}-1)^p`$ on the principal branch is bounded by $`(2/h)^p`$ on $`|w|=1/2`$ using $`|\log(1+w)|\le\log2`$. Its order-$`j`$ Newton divided difference at these nodes is bounded by $`(8/3)^{j+1}(2/h)^p/2`$ by the Cauchy integral formula. Summing the corresponding Newton basis polynomial at the nodes against $`c_\alpha`$ yields a combination of $`f_0,f_h,\ldots,f_{jh}`$ with absolute coefficient sum at most $`2^j`$, by expanding $`\prod_{\ell=1}^j(z_\alpha^h-z_\ell^h)`$. Sum over $`0\le j< m`$. Similarly using $`z_\alpha^{-h}-1`$ and the function $`(1+w)^{-1/h}((1+w)^{-1/h}-1)^p`$ with samples from $`f_{n-1}`$ backwards gives

```math
 \left|\sum_\alpha c_\alpha z_\alpha^n(z_\alpha-1)^p\right|
 \le2\cdot8^m(2/h)^p\|f\|_2 .
```

The shifted grid points $`\zeta`$ have a common $`n`$th power $`\rho`$. Impose $`\sum_\alpha c_\alpha(1-z_\alpha^n/\rho)(z_\alpha-1)^p=0`$ for $`0\le p< j_0=\lfloor m/2\rfloor`$. Vandermonde independence leaves dimension at least $`m/2`$. At a distant grid point, $`|\zeta-1|\ge(2/\pi)2^{20}m/n`$. Summing the geometric progression and expanding $`1/(\zeta-z_\alpha)`$ around $`z_\alpha=1`$ gives

```math
 \left|\frac1{\sqrt n}\sum_{j=0}^{n-1}f_j\zeta^{-j}\right|
 \le\frac{3\cdot8^m\|f\|_2}{\sqrt n\,|\zeta-1|}
 \sum_{p\ge j_0}\left(\frac{2}{h|\zeta-1|}\right)^p .
```

The ratio is below $`2^{-10}`$, so each coefficient is at most $`128\sqrt n\,2^{-2m}\|f\|_2`$. The combined distant norm is below $`\|f\|_2/4`$, proving the claim.

**Counting intervals.** Pad the bin list on the right with empty bins to a power of two and build a dyadic tree. For each initially kept leaf ascend to the first node $`J`$ of length $`L`$ bins satisfying $`d(J)\le L`$. This happens by $`L\le2k`$. Retain only maximal such nodes, now disjoint, numbering at most $`L_0`$. Each retained node of length $`2m>1`$ has a child $`I`$ of length $`m`$ with $`d(I)>m`$.

In this child use the maximum determinant argument on the top $`m`$ coordinates. If $`Z_0`$ denotes the projected selected columns, all projected columns equal $`Z_0 C`$ with $`|C_{ij}|\le1`$. Hence $`M I_m\preceq Z_0 CC^* Z_0^*\preceq mn Z_0 Z_0^*`$. The original selected matrix $`Y_0`$ has least singular value at least $`\sqrt{M/(mn)}`$. For the projection $`P`$ onto the leading $`k`$ eigenvectors of $`T`$, positivity gives $`\|(I-P)Y_0\|\le\sqrt R`$. Every unit $`f`$ in the selected span thus satisfies $`\|(I-P)f\|\le\sqrt{Rmn/M}\le n^{-3}`$.

For $`m\ge10\log_2(2n)`$ the concentration claim supplies at least $`m/2`$ orthonormal vectors there with $`\|Q_I f\|\ge3/4`$, where $`Q_I`$ projects onto the corresponding Fourier window. Thus $`\|Q_I P f\|\ge1/2`$ and $`\mathrm{tr}(P Q_I)=\|Q_I P\|_F^2\ge m/8`$. At fixed scale the left endpoints of the children are separated on the line by at least $`2\pi m/n`$. The circular windows have bounded overlap, including wraparound, so $`\sum_I Q_I\preceq C I_n`$ for an absolute constant. Summing the trace bounds gives total retained length $`O(k)`$ per such scale. Smaller nodes have combined length $`O(L_0\log(2n))`$. Hence $`\sum_J L=O((k/\varepsilon)\log(2n))`$.

Compress each retained node as above. Since $`d(J)\le L`$, the combined atom count is $`O((k/\varepsilon)\log^2(2n/\varepsilon))`$. With at most $`n`$ nodes the error is at most $`\sqrt{1+\varepsilon/2}\,R+\varepsilon R/4\le(1+\varepsilon)R`$. Taking the real part preserves positivity and Toeplitz symmetry, cannot increase the error and costs at most two real ranks per atom.
