# RA-36 — Exact linear measurement cost for the nuclear norm

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed $`0<\varepsilon<1`$, determine up to constant factors the smallest dimension of a random oblivious real linear map from $`\mathbb R^{n\times n}`$ whose output lets a decoder estimate $`\|A\|_*`$ within $`1\pm\varepsilon`$ with probability $`2/3`$ for each fixed $`A`$.

**Source.** L. F. Yang (2026), Thm. 1.1 and concluding discussion. [arXiv 2608.22247](https://arxiv.org/abs/2608.22247).

## Proposed solution

The dimension is $`\Theta_\varepsilon(n^2/\log^2(en))`$ for fixed $`0<\varepsilon<1`$. The decoder may use the measurement map. The estimates are pointwise in the input. All measurements are real and no bound on decoding time is claimed.

**Upper bound.** We construct a sketch with $`O_\varepsilon(n^2/\log^2(en))`$ real measurements. The decoder uses two independent pairs of Gaussian matrices. The first pair identifies large singular values and sets the scale for the rest. The second estimates moments of a residual. All four blocks, including the mixed products needed to form the residual sketch, are measured in advance.

Write $`T=\|A\|_*`$, use $`\|\cdot\|`$ for operator norm and put $`F_h(B)^2=\sum_{i>h}\sigma_i(B)^2`$ with singular values in decreasing order and padded by zeros. Fix $`0<\alpha<\min(1/4,\varepsilon/2)`$. For a sufficiently small $`0<\eta<10^{-6}`$ depending only on $`\alpha`$, an integer $`1\le h\le n`$ chosen below and $`s=\lceil C_\eta h\rceil`$, draw independent $`s\times n`$ matrices $`G,H,G',H'`$ with independent $`N(0,1/s)`$ entries. Measure

```math
 Y=GAH^\top,\quad G'AH^\top,\quad GA(H')^\top,\quad G'A(H')^\top .
```

**Gaussian estimates.** If a fixed matrix $`B`$ has $`\|B\|\le a`$ and $`\|B\|_F^2\le sa^2`$ with $`a>0`$, then

```math
 \Pr(\|GB\|>ua)\le e^{-su^2/32}\quad(u\ge10),\qquad
 \mathbb E\|GB\|^{2j}\le(132a^2)^j\quad(1\le j\le s).
```

Indeed, for fixed unit $`z\in\mathbb R^s`$, $`s\|(GB)^\top z\|^2`$ has the law of $`\sum_i\sigma_i(B)^2 g_i^2`$ with independent standard normal $`g_i`$. Its exponential moment at $`1/(4a^2)`$ is at most $`e^{s/2}`$ by $`-\log(1-t)\le2t`$ for $`0\le t\le1/2`$. Using a $`1/2`$-net of at most $`5^s`$ vectors and bounding the norm by twice the maximum on the net gives probability at most $`5^s e^{s/2-su^2/16}`$. Integration gives normalized moment at most $`100^j+(32/s)^j j!\le132^j`$.

**Estimating the scale.** For the analysis set $`L=\max(\sigma_h(A),F_h(A)/\sqrt h)`$. Then $`hL\le T`$ because $`\sigma_h(A)\le T/h`$ and $`F_h(A)^2\le\sigma_h(A)T`$. The decoder uses $`\widehat L=\sigma_h(Y)+F_h(Y)/\sqrt h`$.

Split $`A=A_0+A_1`$ by retaining in $`A_0=U_0\Sigma_0 Q_0^\top`$ the singular values above $`\eta L`$. Thus $`d=\mathrm{rank}(A_0)\le h+h/\eta^2`$, $`\|A_1\|\le\eta L`$ and $`\|A_1\|_F^2\le2hL^2`$. If $`L=0`$ then $`A_1=0`$ and $`d< h`$. Put $`Y_i=GA_iH^\top`$. Let $`B=A-A_h`$ for the top $`h`$ terms in the same SVD and let $`B_1`$ be the part of $`B`$ with singular values at most $`\eta L`$. For sufficiently large $`C_\eta`$ the following hold simultaneously with probability at least $`0.95`$.

* Both $`GU_0`$ and $`HQ_0`$ have singular values in $`[1-\eta,1+\eta]`$. On a $`1/4`$-net of at most $`9^d`$ unit vectors of either subspace the squared norm deviations exceed $`\eta/4`$ with probability at most $`2\cdot9^d e^{-s\eta^2/128}`$ by the chi-square tail. Passing to the full sphere costs at most a factor two in the deviation of the quadratic form.
* We have $`\|GA_1\|,\|A_1H^\top\|\le10\eta L`$ and $`\|Y_1\|,\|GB_1H^\top\|\le100\eta L`$. Apply the preceding Gaussian bound with $`s\eta^2\ge2h`$. For the second multiplication, condition on $`G`$ and restrict $`H`$ to the row space of $`GA_1`$ or $`GB_1`$, of dimension at most $`s`$. The same bound applied to an orthonormal basis gives norm at most ten with exponentially high probability.
* We have $`F_h(A)/2\le\|GBH^\top\|_F\le2F_h(A)`$. For fixed $`D`$, $`\|GD\|_F^2`$ has mean $`\|D\|_F^2`$ and variance at most $`2\|D\|_F^4/s`$ by Gaussian moments. Apply Chebyshev twice, conditioning on $`G`$ for the second multiplication. The two squared norms are each within a factor two except with total probability at most $`16/s`$.

Work on this event. The singular values of $`Y_0`$ are bounded by those of $`A_0`$ times $`(1\pm\eta)^2`$. The small parts and singular value perturbation give

```math
\begin{aligned}
 |\sigma_i(Y)-\sigma_i(A)|&\le 3\eta\sigma_i(A)+101\eta L,\\
 \|GBH^\top\|&\le(1+\eta)^2\sigma_{h+1}(A)+100\eta L .
\end{aligned}
```

For the second bound the large part of $`B`$ uses subspaces of $`A_0`$. Since $`F_h(Y)\le\|GBH^\top\|_F`$ we obtain $`\widehat L\le5L`$. If $`\sigma_h(A)\ge L/100`$, the first inequality gives $`\widehat L\ge L/200`$. Otherwise $`F_h(A)=\sqrt h L`$ and $`\|GBH^\top\|< L/30`$. Subtracting $`GA_h H^\top`$ from a best rank-$`h`$ fit to $`Y`$ gives a rank-at-most-$`2h`$ fit to $`GBH^\top`$, so

```math
 F_h(Y)^2\ge F_{2h}(GBH^\top)^2
 \ge(h/4-2h/900)L^2.
```

Thus $`L/200\le\widehat L\le5L`$ in all cases. If $`\widehat L=0`$ return $`\|Y\|_*`$, which has relative error at most $`3\eta`$ on this event, including exact recovery of zero.

**Residual.** For $`\widehat L>0`$ retain only singular values of $`Y`$ strictly larger than $`\tau=1000\widehat L`$, forming $`Y_*`$ of rank $`\ell< h`$. Let $`J=Y_*^\dagger`$ and define $`C=A-AH^\top JGA`$. Then $`YJY=Y_*`$, $`\|YJ\|,\|JY\|\le1`$ and $`\|J\|\le1/(5L)`$. The four measured blocks give

```math
 G'C(H')^\top=G'A(H')^\top-(G'AH^\top)J(GA(H')^\top).
```

For analysis only put $`X=U_0(GU_0)^\dagger`$ and $`Z=Q_0(HQ_0)^\dagger`$, zero for empty bases. Both norms are at most $`(1-\eta)^{-1}`$. Since $`A_0=XY_0Z^\top`$, $`A_0H^\top=XY_0`$ and $`GA_0=Y_0Z^\top`$, we have

```math
 A=XYZ^\top+E_0,\quad AH^\top=XY+E_1,\quad GA=YZ^\top+E_2
```

with $`\|E_i\|\le500\eta L`$ by the small-part bounds. Consequently

```math
 C-X(Y-Y_*)Z^\top=E_0-E_1JYZ^\top-XYJE_2-E_1JE_2
```

has norm at most $`3000\eta L`$. This estimate avoids dependence on the largest singular value. Since $`\tau\le5000L`$, we get $`\|C\|\le11000L`$. The identity $`\sigma_i(Y-Y_*)=\sigma_{i+\ell}(Y)`$ gives $`\sigma_i(C)\le(1-\eta)^{-2}\sigma_{i+\ell}(Y)+3000\eta L`$. Combining with the earlier comparison and interlacing for the rank-at-most-$`\ell`$ difference $`A-C`$ gives

```math
\begin{aligned}
 0&\le\sigma_i(C)-\sigma_{i+\ell}(A)\le5000\eta(\sigma_{i+\ell}(A)+L),\\
 \sigma_i(C)&\le\sigma_{i-\ell}(A)\qquad(i>\ell).
\end{aligned}
```

For $`r=\lceil16h/\alpha\rceil`$ compare the top $`\ell`$ values of $`Y`$ to those of $`A`$ and the first $`r`$ values of $`C`$ to the next $`r`$ values of $`A`$. By $`hL\le T`$ the sum of absolute discrepancies is at most $`5000\eta(3+r/h)T`$. The remaining difference is nonnegative and at most $`\sum_{i=r-\ell+1}^{r+\ell}\sigma_i(A)\le2\ell T/(r-\ell)\le\alpha T/4`$. Thus by taking $`\eta`$ sufficiently small in terms of $`\alpha`$,

```math
 \left|\sum_{i\le\ell}\sigma_i(Y)+\|C\|_*-T\right|\le\alpha T .
```

For the observable scale $`U=10^7\widehat L`$ put $`D=C/U`$. We have $`50000L\le U\le5\cdot10^7 T/h`$. Also $`F_{h+\ell}(C)\le F_h(A)`$, so $`\|C\|_F^2\le2h(11000L)^2+hL^2`$. In particular $`\|D\|\le1`$ and $`\|D\|_F^2\le h\le s`$.

**Estimating moments.** Condition on $`G,H`$. Use the available $`M=G'D(H')^\top`$. For $`1\le j\le\sqrt s/2`$ write $`(s)_j=s(s-1)\cdots(s-j+1)`$ and set

```math
 V_j=\frac{s^{2j}}{(s)_j^2}
 \sum_{\substack{a_1,\ldots,a_j\ \mathrm{distinct}\\ b_1,\ldots,b_j\ \mathrm{distinct}}}
 \prod_{i=1}^j M_{a_i b_i}M_{a_{i+1} b_i},\qquad a_{j+1}=a_1 .
```

Both lists range over $`1,\ldots,s`$ with distinctness imposed separately. Rotate the independent Gaussian factors so $`D`$ is diagonal with its singular values. Writing $`P=\sqrt s\,G'`$, $`Q=\sqrt s\,H'`$ in this basis gives $`M_{ab}=s^{-1}\sum_t \sigma_t(D)P_{at}Q_{bt}`$. In each cycle every Gaussian row occurs twice, forcing equal internal indices at each occurrence for a nonzero expectation. One common index remains throughout. Thus $`\mathbb E V_j=\mathrm{tr}((D^\top D)^j)`$, also for $`j=1`$.

Allowing all repeats, the unnormalized sum is $`f=\mathrm{tr}((MM^\top)^j)`$. Any two cycle products have nonnegative covariance. They expand into nonnegative combinations of monomials in independent standard Gaussians. For a pair of monomials with at least one zero mean the product expectation is nonnegative. Otherwise all powers are even and each variable satisfies $`\mathbb E g^{2a+2b}\ge\mathbb E g^{2a}\mathbb E g^{2b}`$ by the Gaussian moments. Independence completes the comparison. Hence

```math
 \mathrm{Var}(V_j)\le(s^j/(s)_j)^4\mathrm{Var}(f)
 \le e\,\mathrm{Var}(f),
```

using $`\log(s^j/(s)_j)\le j^2/s`$. Differentiation gives

```math
 \nabla_P f=(2j/\sqrt s)(MM^\top)^{j-1}MH'D^\top,\qquad
 \|\nabla_P f\|_F^2\le4j^2\|M\|^{4j-2}\|H'D^\top\|^2 ,
```

since the rank is at most $`s`$. Conditional on $`H'`$, bound $`\|M\|`$ by $`\|H'D^\top\|`$ times the norm of $`G'`$ on the image of $`D(H')^\top`$, of dimension at most $`s`$. The Gaussian moment bound first for this restriction and then for $`H'D^\top`$ gives $`\mathbb E\|\nabla_P f\|_F^2\le4j^2\,132^{4j-1}`$ since $`2j\le s`$. The other gradient has the same bound by transposition. Gaussian Poincaré therefore gives $`\mathrm{Var}(V_j)\le B_*^j`$ for an absolute $`B_*>1`$.

**Decoding and dimension.** A degree-$`K`$ polynomial $`p_K(x)=\sum_{j=0}^K b_j x^j`$ approximates $`\sqrt x`$ on $`[0,1]`$ with uniform error at most $`C/K`$ and $`\sum_j|b_j|\le B^K`$ for absolute constants. Indeed use the first $`K`$ nonconstant terms of the absolutely convergent cosine series of $`|\cos\theta|`$ together with its constant. Its coefficients are $`O((1+j)^{-2})`$ by integration by parts on the smooth pieces. Replace $`\cos(2j\theta)`$ by $`T_{2j}(\sqrt x)`$, where the Chebyshev polynomial is even and has absolute coefficient sum at most $`3^{2j}`$ by its recurrence.

Put $`V_0=n`$ and return

```math
 \widehat T=\sum_{i\le\ell}\sigma_i(Y)+U\sum_{j=0}^K b_j V_j .
```

Conditionally on the first pair of matrices on the good event, the bias relative to $`\sum_{i\le\ell}\sigma_i(Y)+\|C\|_*`$ is at most $`CnU/K`$ by the polynomial approximation. The standard deviation is at most $`U(B\sqrt{B_*})^K`$ by the triangle inequality in $`L^2`$, without independence between degrees.

Take $`K=\lfloor c\log n\rfloor`$ with $`c>0`$ small enough that $`(B\sqrt{B_*})^K\le\sqrt n`$ and $`h=\lceil C_\alpha n/K\rceil`$. For all sufficiently large $`n`$ we have $`1\le h\le n`$ and $`K\le\sqrt s/2`$. Since $`U\le5\cdot10^7 T/h`$, a sufficiently large $`C_\alpha`$ gives bias at most $`\alpha T/2`$ and standard deviation $`O(\sqrt n\,T/h)=o(T)`$. By Chebyshev's inequality the conditional estimation error relative to that sum is at most $`\alpha T`$ with probability at least $`0.99`$ for large $`n`$. Together with the residual comparison and the zero-scale branch this gives relative error at most $`2\alpha<\varepsilon`$ with probability at least $`1-0.05-0.01`$. The dimension is $`4s^2=O_\varepsilon(n^2/\log^2(en))`$. For bounded smaller sizes measure all entries and enlarge the constant.

**Lower bound.** We use the moment-matching strategy of [Yang, §4](https://arxiv.org/abs/2608.22247v3). The extra ingredient is to smooth by two low-rank terms. In this part take $`K=\lceil4\log_2 n\rceil`$.

*Amplitudes.* There are two laws $`\mu_0,\mu_1`$ on $`[0,K]`$ with matching even moments through order $`2K`$, bounded second moments, and means at most $`Ca`$ and at least $`c\sqrt a`$, respectively, for any $`0< a<1/100`$, with absolute constants. Indeed put $`b=1/4`$, use the nodes $`\mathcal X=\{0,a,b,1^2,\ldots,K^2\}`$, and set

```math
w_x=\frac{\prod_{y\in\mathcal X\setminus\{0\}}(-y)}
 {\prod_{y\in\mathcal X\setminus\{x\}}(x-y)}.
```

Lagrange interpolation at the highest coefficient gives $`\sum w_x P(x)=0`$ through degree $`K+1`$. The signs alternate starting at $`w_0=1`$. The product formula gives

```math
|w_a|=\frac{b}{b-a}\prod_{j=1}^K(1-a/j^2)^{-1}\asymp1,\qquad
 w_b=\frac{a}{b-a}\prod_{j=1}^K(1-b/j^2)^{-1}=O(a),
```

```math
|w_{j^2}|=\frac{2ab}{(j^2-a)(j^2-b)}
 \frac{(K!)^2}{(K-j)!(K+j)!}\lesssim a/j^4 .
```

Normalize the positive and negative parts separately by their common mass and push forward by square root. These bounds give all the claimed properties.

*Replacing one summand.* Let $`z=gh^\top`$ for independent standard Gaussian vectors of length $`n`$, let $`B_0`$ be any linear map on the Frobenius space, and put $`P=B_0^\top B_0\ne0`$. Let $`\xi`$ be independent standard Gaussian noise in the output. For an independent $`d`$ with either amplitude law, the total variation distance between the laws of $`\xi+\theta d B_0z`$ is at most $`2\Delta+O(2^{-K})`$ if

```math
M^2\ge\mathop{\mathrm{Tr}}\nolimits(P^2),\qquad
 \Delta=e^{-n/2}+2\exp(-M^2/(2n\|P\|^2))\le1/2,\qquad
 \theta^2 K^2 M\le1/32 .
```

To see this condition on $`\|Pz\|_F\le4M`$. Its complement has probability at most $`\Delta`$. In fact for $`C_h g=P(gh^\top)`$, we have $`\|C_h\|\le\|P\|\|h\|`$ and $`\|C_h\|_F^2=h^\top Q_0 h`$, where $`\mathop{\mathrm{Tr}}\nolimits Q_0=\mathop{\mathrm{Tr}}\nolimits P^2`$ and $`\|Q_0\|\le n\|P\|^2`$ by summing over the coordinate basis. For standard Gaussian $`u`$ and $`A\succeq0`$, $`\mathbb E e^{t u^\top A u}\le e^{2t\mathop{\mathrm{Tr}}\nolimits A}`$ when $`4t\|A\|\le1`$ by diagonalization. Apply this to $`I,Q_0`$ with $`t=1/4,1/(4n\|P\|^2)`$ respectively to ensure $`\|h\|^2\le4n,\ \|C_h\|_F^2\le4M^2`$, then condition on $`h`$ and apply it to $`C_h^\top C_h`$ with $`t=1/(16n\|P\|^2)`$. The three tail bounds sum to $`\Delta`$.

For the two conditional densities relative to standard Gaussian measure $`\gamma`$, completing the square gives, with $`\nu=\mu_0-\mu_1`$ and independent conditioned copies,

```math
\int(f_0-f_1)^2\,d\gamma
 =\mathbb E_{z,z'}\iint\exp(\theta^2dd'\langle Pz,z'\rangle)\,d\nu(d)\,d\nu(d').
```

The conditioned shifts are bounded since $`P`$ is invertible on its range. Odd powers cancel by sign symmetry and the even powers through $`2K`$ by matching. The remaining exponential series at $`x`$ is bounded by $`2^{-2K}e^{2|x|}`$. For this nonnegative bound remove conditioning on $`z'`$ at cost at most two. Reading $`Pz`$ as a matrix $`A_z`$ and setting $`u=2\theta^2 K^2`$, we have $`u\|A_z\|_F\le1/4`$, so

```math
\mathbb E\exp(\pm u(g')^\top A_z h')
 =\det(I-u^2 A_z^\top A_z)^{-1/2}\le e.
```

The squared distance is $`O(2^{-2K})`$. Cauchy–Schwarz and removing both truncations prove the total variation estimate.

**Resolvent lemma.** Let $`B:\mathbb R^{n\times n}\to\mathbb R^k`$ satisfy $`BB^\top=I_k`$ for the Frobenius inner product. For independent standard Gaussian $`n\times r`$ matrices $`U,V`$ put

```math
\mathcal D(X)=(UU^\top X+XVV^\top)/r,\qquad
Q=(r/n)I_k+B\mathcal D B^\top.
```

There are absolute $`c_*,C_*>0`$ such that for $`\sqrt n\le r\le n`$, $`1\le k\le c_*r^2`$ and sufficiently large $`n`$, each fixed $`B`$ satisfies

```math
\Pr\{\mathop{\mathrm{tr}}\nolimits (Q^{-2})\le C_*k\}\ge0.98.
```

**One column.** Let $`D\succ0`$ be of order $`k`$ with $`\|D\|\le r`$, and take maps $`\Gamma_i:\mathbb R^k\to\mathbb R^n`$ with $`\sum_{i=1}^n\Gamma_i^\top\Gamma_i=I_k`$. For independent standard normals $`g_i`$ set

```math
A=\sum_i g_i\Gamma_i,\quad T=\sum_i\Gamma_iD\Gamma_i^\top,\quad
F=(I_n+T/r)^{-1},\quad\Phi(C)=\sum_i\Gamma_i^\top C\Gamma_i .
```

For $`J=I_n+ADA^\top/r`$ we claim

```math
\mathbb E A^\top J^{-1}A\succeq\tfrac13\Phi(F).
```

Indeed $`J^{-1}\succeq2aF-a^2FJF`$ by completing the square. Gaussian fourth moments give

```math
\begin{aligned}
\mathbb E A^\top F A D A^\top F A
&=\Phi(F)D\Phi(F)+\Phi(FTF)\\
&\quad+\sum_{i,j}\Gamma_i^\top F\Gamma_j D\Gamma_i^\top F\Gamma_j .
\end{aligned}
```

The last sum is at most $`\Phi(FTF)`$ in the positive semidefinite order. Its quadratic form at $`z`$ is $`\sum_{ij}\langle v_{ji},v_{ij}\rangle`$ with $`v_{ij}=D^{1/2}\Gamma_i^\top F\Gamma_j z`$, bounded by $`\sum_{ij}\|v_{ij}\|^2=z^\top\Phi(FTF)z`$. Since $`0\preceq\Phi(F)\preceq I`$ and $`D\preceq rI`$,

```math
\mathbb E A^\top FJF A\preceq\Phi(F)+\Phi(F^2+2FTF/r)
=\Phi(F)+\Phi(2F-F^2)\preceq3\Phi(F).
```

Taking $`a=1/3`$ proves the claim. For $`D_+=(D^{-1}+A^\top A/r)^{-1}`$, the update is $`D-D_+=DA^\top J^{-1}AD/r\succeq0`$. Hence for $`p=1,2`$

```math
\mathbb E\mathop{\mathrm{tr}}\nolimits (D^p-D_+^p)\ge(3r)^{-1}\mathop{\mathrm{tr}}\nolimits (D^{p+1}\Phi(F)),
```

using $`\mathop{\mathrm{tr}}\nolimits (D^2-D_+^2)=\mathop{\mathrm{tr}}\nolimits ((D-D_+)(D+D_+))\ge\mathop{\mathrm{tr}}\nolimits ((D-D_+)D)`$.

**Paired update.** Expose the columns of $`U,V`$ in pairs. With the exposed columns only, form the inverse $`D`$ of the compressed covariance as in $`Q`$, replacing $`r/n`$ by $`\lambda\in[r/n,1]`$ and retaining the divisor $`r`$. Then $`\|D\|\le n/r\le r`$. Let $`\widetilde D`$ be the inverse after the next pair at unchanged $`\lambda`$. Use

```math
\Gamma_{L,i}z=(B^\top z)^\top e_i,\qquad
\Gamma_{R,i}z=(B^\top z)e_i .
```

Each family satisfies the isometry condition. The paired inverse is below either one-sided update, so eigenvalue monotonicity and averaging give, conditionally on the past,

```math
\mathbb E\mathop{\mathrm{tr}}\nolimits (D^p-\widetilde D^p)\ge
(6r)^{-1}\mathop{\mathrm{tr}}\nolimits (D^{p+1}W),\qquad
W=\Phi_L(F_L)+\Phi_R(F_R).
```

Write $`x=\mathop{\mathrm{tr}}\nolimits D`$, $`u=\mathop{\mathrm{tr}}\nolimits D^2`$. The matrix $`W`$ compresses $`X\mapsto F_R X+XF_L`$ by $`B^\top`$. If $`s_i,t_j`$ are the eigenvalues of $`T_L,T_R`$, both lists sum to $`x`$. The full operator eigenvalues are $`(1+s_i/r)^{-1}+(1+t_j/r)^{-1}`$, whose inverse squares are at most $`2+2s_i t_j/r^2`$ by taking the smaller of the individual inverse squares. By compression interlacing, keeping only $`k`$ constant terms and summing all product terms yields

```math
\mathop{\mathrm{tr}}\nolimits W^{-2}\le2k+2x^2/r^2.
```

In an eigenbasis of $`D`$ write its eigenvalues $`d_i`$ and the diagonal of $`W`$ as $`w_i`$. Convexity gives $`\sum_iw_i^{-2}\le\mathop{\mathrm{tr}}\nolimits W^{-2}`$, so Hölder gives

```math
\sum_i d_i^{2(p+1)/3}\le
(\mathop{\mathrm{tr}}\nolimits (D^{p+1}W))^{2/3}(\mathop{\mathrm{tr}}\nolimits W^{-2})^{1/3}.
```

The left side is $`u`$ for $`p=2`$ and at least $`\lambda^{2/3}u`$ for $`p=1`$ since $`d_i\le1/\lambda`$. Whenever $`x\le A_* k`$ and $`k\le r^2/A_*^2`$, for a constant $`A_*>1`$, it follows that

```math
\mathbb E(x-\mathop{\mathrm{tr}}\nolimits \widetilde D)\ge\frac{\lambda u^{3/2}}{12r\sqrt k},\qquad
\mathbb E(u-\mathop{\mathrm{tr}}\nolimits \widetilde D^2)\ge\frac{u^{3/2}}{12r\sqrt k}.
```

**Lowering the regularization.** For $`s=\lfloor r/2\rfloor`$, set

```math
\lambda_a=\left(1-\frac as(1-(r/n)^{1/4})\right)^4\quad(0\le a\le s),
```

then keep $`\lambda_a=r/n`$. Denote the inverse and traces after $`a`$ pairs at $`\lambda_a`$ by $`D_a,x_a,u_a`$ and the history by $`\mathcal F_a`$. Initially $`D_0=I`$. For $`a< s`$, put $`\lambda=\lambda_a`$ and $`h=\lambda_a-\lambda_{a+1}`$. Then $`h\le12\lambda^{3/4}/r`$ and $`h/\lambda\le12(n/r)^{1/4}/r\le1/2`$ for large $`n`$. From $`D_{a+1}=(\widetilde D^{-1}-hI)^{-1}`$ and $`b/(1-hb)-b\le2hb^2`$ for $`0\le b\le1/\lambda`$,

```math
x_{a+1}\le\mathop{\mathrm{tr}}\nolimits \widetilde D+2hu_a .
```

Under the trace and dimension conditions above, with $`v=\lambda^{1/2}u_a/k`$,

```math
\mathbb E[x_{a+1}-x_a\mid\mathcal F_a]
\le\frac{k\lambda^{1/4}}r(24v-v^{3/2}/12)\le C_0 k/r,
```

where $`C_0=\sup_{v\ge0}(24v-v^{3/2}/12)`$ is absolute. Set $`A_*=100(1+C_0)`$ and $`c_*=A_*^{-2}`$. Stop at the first $`a\le s`$ with $`x_a>A_*k`$, using $`\tau=s+1`$ if none occurs. Summing the drift with the indicator $`\mathbf1_{\{\tau>a\}}`$ gives $`\mathbb E x_{s\wedge\tau}\le(1+C_0)k`$, so $`\Pr(\tau\le s)\le0.01`$.

Fix any history at $`s`$ without a stop. Subsequent inverses decrease, so the trace condition persists. For $`y_a=\mathbb E[u_a\mid\mathcal F_s]/k`$, the second paired estimate and Jensen give $`y_{a+1}\le y_a-y_a^{3/2}/(12r)`$. Convexity of the inverse square root gives $`y_{a+1}^{-1/2}\ge y_a^{-1/2}+1/(24r)`$. Since $`r-s\ge r/2`$, we have $`y_r\le48^2`$. Conditional Markov gives $`u_r\le100\cdot48^2 k`$ with probability at least $`0.99`$. Combining with the stopping bound and $`D_r=Q^{-1}`$ proves the lemma.

*Testing.* Let $`m=\lfloor c_0 n\rfloor`$ for a small absolute $`c_0>0`$, $`r=\lfloor\beta n/K\rfloor`$ with fixed small $`\beta>0`$, and consider the two input laws

```math
X_i=G\mathop{\mathrm{diag}}\nolimits(d_1,\ldots,d_m)H^\top+
 \sigma\sqrt n\,W+\frac{\sigma n}{r}(UZ^\top+YV^\top).
```

Here the $`d_j`$ are independent with law $`\mu_i`$. All matrices on the right are independent standard Gaussians, also independent of the amplitudes, with $`n`$ rows and respectively $`m`$ columns for $`G,H`$, $`n`$ for $`W`$, and $`r`$ for the other four.

With probability $`1-o(1)`$, all singular values of $`G,H`$ are in $`[\sqrt n/2,2\sqrt n]`$, by Gaussian length concentration on a fixed fine net for small $`c_0`$. Hence the nuclear norm of the first term lies between $`n\sum d_j/4`$ and $`4n\sum d_j`$. The sample mean differs from its mean by $`o(1)`$ in probability by the uniform second moment bound. The noise has nuclear norm at most $`6\sigma n^2`$ with high probability by $`\|W\|_*\le\sqrt n\|W\|_F`$, $`\|UZ^\top\|_*\le\|U\|_F\|Z\|_F`$ and the analogous bound on the other product. Thus for absolute $`C,c>0`$ the two norms are respectively at most $`(Ca+6\sigma)n^2`$ and at least $`(c\sqrt a-6\sigma)n^2`$ with high probability. Choose $`a`$ and then $`\sigma>0`$ small so that these intervals remain separated after the allowed relative errors.

Fix a measurement map and replace its rows by an orthonormal basis $`B`$ of their span of dimension $`1\le k\le c_* r^2`$. Zero rank is trivial. Conditional on $`U,V`$, the noise in the observations has covariance $`(\sigma^2 n^2/r)Q`$ with $`Q`$ as in the covariance estimate. On the good event whiten the observations and set

```math
B_0=Q^{-1/2}B,\quad\theta=\sqrt r/(\sigma n),\quad
 P=B_0^\top B_0,\quad M=C' r
```

for a sufficiently large absolute $`C'`$. Then $`\mathop{\mathrm{Tr}}\nolimits P^2=\mathop{\mathrm{Tr}}\nolimits Q^{-2}\le M^2,\ \|P\|\le n/r`$, so $`M^2/(n\|P\|^2)\gtrsim_\beta n/K^4`$. Also $`\theta^2K^2M\le C'\beta^2/\sigma^2`$. Fix $`\beta`$ small enough for the replacement bound. Replace the $`m`$ amplitudes one at a time, using contraction of total variation under convolution with the other summands. The conditional cost is $`m(2\Delta+O(2^{-K}))=o(1)`$. Adding the exceptional covariance probability once gives total variation at most $`0.1+o(1)`$.

This bound is uniform over fixed choices of measurement map and hence also applies when the independent random seed is revealed. With equal priors no test can succeed above $`0.55+o(1)`$. A pointwise estimator would succeed in the separated test with probability at least $`2/3-o(1)`$, a contradiction. Thus $`\Omega_\varepsilon(n^2/\log^2(en))`$ measurements are necessary.
