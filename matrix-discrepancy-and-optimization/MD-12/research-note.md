# MD-12 — A spurious critical point below the synchronization threshold

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`p\ge d+2`$, $`d\ge2`$, and let a real positive semidefinite matrix $`L`$ of order $`nd`$ have kernel spanned by the columns of a stack $`Z`$ of orthogonal $`d\times d`$ blocks. If $`\lambda_{\max}(L)/\lambda_{d+1}(L)<2p/(d+1)`$, must every second-order critical point of $`\min\mathop{\mathrm{tr}}\nolimits(S^\top LS)`$ subject to $`S_i S_i^\top=I_d`$, $`S_i\in\mathbb R^{d\times p}`$, satisfy $`SS^\top=ZZ^\top`$? Eigenvalues are ordered increasingly.

**Source.** Shuyang Ling, [*Improved Global Landscape Guarantees for Low-rank Factorization in Synchronization*](https://arxiv.org/abs/2601.20292), Conjecture 2.11. Example 2.10 attains equality in the spectral threshold with $`Z^\top S=0`$. The construction below uses a small nonzero mean.

## Proposed solution

No. Use $`d=128`$, $`p=130`$, $`Z_i=I_d`$ and set

```math
\kappa=\frac{651}{323}=\frac{260}{129}-\frac1{41667},
 \qquad k=\kappa-1.
```

We construct a finite stack $`S`$ and a matrix $`L`$ whose positive eigenvalues lie in $`[1,\kappa]`$. The second-order check reduces to four scalar quadratics. We give rational bounds for all four, including the smallest margin.

**Blocks.** Throughout, $`\mathbb E`$ denotes a block average. Choose $`s=1,2`$ with probabilities $`1/33,32/33`$, respectively. Let $`R_0`$ have diagonal entries $`+1,-1,0`$ of multiplicities $`67-s,61,s`$, in that order. Let the first $`s`$ columns of the $`d\times2`$ matrix $`Q_0`$ be the last $`s`$ coordinate vectors, with any remaining column zero. For independent Haar orthogonal $`U,O`$ of orders $`d,2`$ put

```math
R=UR_0U^\top,\qquad Q=UQ_0O^\top,\qquad S_i=[R,Q].
```

The finite version of these averages is given below. We have $`R^2+QQ^\top=I`$, $`RQ=0`$, and

```math
\begin{aligned}
 M&=\mathbb E S_i=[aI,0],\quad a=\frac{133}{4224},
 &\mathbb E R^2&=uI,\quad u=\frac{4159}{4224},\\
 e&=-1/25000,\quad b=a(1-e)/u,
 & D_i&=bR+eR^2.
\end{aligned}
```

Thus $`\mathbb E D_i S_i=M`$. Set $`B_i=kI+D_i\succ0`$, $`\Lambda_i=I-D_i`$, $`J_i=B_i S_i-\kappa M`$, and $`W=\mathbb E S_i^\top J_i`$. Then $`\mathbb E J_i=0`$ and $`W`$ is block diagonal with scalar blocks $`ku+ba+eu-\kappa a^2`$ and $`k\mathbb E s/2`$, both positive. Expanding $`J_i^\top J_i`$ gives

```math
\begin{aligned}
 kW-\mathbb E J_i^\top J_i &=\mathop{\mathrm{diag}}\nolimits(\gamma I_d,0_2),\\
 \gamma&=a^2+k(a^2-ba-eu)-(b^2u+2bea+e^2u)\\
 &=\frac{680559504503623}{78022174560000000000}>0 .
\end{aligned}
```

For a finite equal-weight stack of $`n`$ blocks, stack the $`J_i`$ vertically in $`J`$ and put the $`\Lambda_i`$ on the diagonal of $`\Lambda`$. Define

```math
L=\kappa(I-ZZ^\top/n)-JW^{-1}J^\top/n .
```

The subtracted matrix kills $`Z`$ and has norm at most $`k`$ by the preceding inequality. This proves the spectral assertion and $`\ker L=\mathop{\mathrm{ran}}\nolimits Z`$. Since $`J^\top S/n=W`$, we have $`LS=\Lambda S`$, the first-order condition. The mean has $`MM^\top=a^2I\ne I`$, so the blocks cannot all be equal. Hence $`SS^\top\ne ZZ^\top`$.

**A sufficient second-order test.** Write $`\mathop{\mathrm{sym}}\nolimits A=(A+A^\top)/2`$. A tangent vector $`T`$ has $`\mathop{\mathrm{sym}}\nolimits(T_iS_i^\top)=0`$. The constrained Hessian on $`T`$, divided by two, is $`\langle T,(L-\Lambda)T\rangle`$ in the Frobenius inner product. For $`A_i=T_i+S_i V`$, with $`V`$ any $`p\times p`$ matrix, completion of the square gives

```math
\frac1n\langle T,(L-\Lambda)T\rangle
 =\min_V\left(\mathbb E\langle A_i,B_i A_i\rangle
                     -\kappa\|\mathbb E A_i\|_F^2\right).
```

Indeed the linear coefficient in $`V`$ is $`2J^\top T/n`$ and the quadratic term is $`\mathop{\mathrm{tr}}\nolimits(V^\top W V)`$. For a lower bound valid for every tangent $`T`$, we may absorb the skew part of $`V`$ into $`T`$.

For $`B\succ0`$ with eigenvalues $`\beta_i`$, define on symmetric matrices, in an eigenbasis of $`B`$,

```math
\phi_B(H)=\sum_{i,j}\frac{2\beta_i\beta_j}{\beta_i+\beta_j}H_{ij}^2 .
```

This is the minimum of $`\langle X,BX\rangle`$ over $`\mathop{\mathrm{sym}}\nolimits X=H`$, by minimizing each pair of off-diagonal entries separately. Write $`\mathbb E B_i^{-1}=(\rho+1/\kappa)I`$. We claim that for every $`d\times p`$ matrix $`G`$ and symmetric $`V`$,

```math
\mathbb E\,\phi_{B_i}\big(\mathop{\mathrm{sym}}\nolimits(B_i^{-1}G S_i^\top)
                         -S_i V S_i^\top\big)\ \ge\ \rho\|G\|_F^2 .
```

To see sufficiency, bound $`\|B_i^{1/2}(B_i^{-1}G-A_i)\|_F^2`$ from below by multiplying inside the norm on the right by $`S_i^\top`$, then minimizing at fixed symmetric part. The claim and expansion of the square yield

```math
\mathbb E\langle A_i,B_i A_i\rangle
 \ge 2\langle G,\mathbb E A_i\rangle-\|G\|_F^2/\kappa .
```

Take $`G=\kappa\mathbb E A_i`$.

**Four quadratics.** Write $`G=[A,H]`$. Under the orthogonal changes of basis the test is invariant under $`A\mapsto U^\top A U`$, $`H\mapsto U^\top H O`$ and conjugation of $`V`$ by $`\mathop{\mathrm{diag}}\nolimits(U,O)`$. The square part of $`G`$ splits into scalar, skew and traceless symmetric parts, and the rectangular part is separate. To check this directly, sign flips isolate each off-diagonal pair, exchanging its indices separates its symmetric and skew parts, and permutations separate the trace from diagonal differences. Rotation through $`\pi/4`$ sends a diagonal difference to a symmetric off-diagonal pair of equal norm. Independent row and column sign flips and permutations isolate and equate the rectangular coefficients. The same reasoning applies to mixed terms by polarization. The only possible coupling to the lower right block of $`V`$ is between scalars, and even this vanishes since $`R`$ and $`QQ^\top`$ have disjoint supports in the diagonal basis of $`R`$.

Thus for scalar or traceless symmetric $`A`$ the minimizing upper left block of $`V`$ can be taken as $`tA`$. For skew $`A`$ take $`V=0`$. For rectangular $`H`$ take the upper right block $`tH`$ and its transpose below. All unused blocks can be zero, since terms in $`V`$ alone are nonnegative. For a unit Frobenius input in each part write the left side of the claim as $`P-2tC+t^2D`$.

**Arithmetic certificate.** The following sums give the coefficients using only the two diagonal representatives. Indeed a sum over an orthonormal basis of an invariant part is unchanged by the rotations, and dividing by the dimension gives the common unit value. Write $`r_i=(R_0)_{ii}`$, $`\beta_i=k+br_i+er_i^2`$ and $`f_{ij}=\beta_i\beta_j/(\beta_i+\beta_j)`$. In the next formulas the average is only over $`s`$. In particular $`\rho=\mathbb E\sum_i\beta_i^{-1}/d-1/\kappa`$. Define

```math
\begin{aligned}
 I(t)&=\frac1d\mathbb E\sum_i\beta_i(r_i/\beta_i-tr_i^2)^2,\\
 K&=\frac14\mathbb E\sum_{i\ne j}f_{ij}(r_j/\beta_i-r_i/\beta_j)^2,\\
 A_*(t)&=dI(t)+\mathbb E\sum_{i\ne j} f_{ij}(r_j/\beta_i-tr_i r_j)^2,\\
 H_*(t)&=\mathbb E\sum_{j:r_j=0}
    \left[\frac1k+\sum_{i\ne j} f_{ij}(1/\beta_i-2tr_i)^2\right].
\end{aligned}
```

Here $`K`$ sums the skew basis $`(E_{ij}-E_{ji})/\sqrt2`$ for $`i< j`$. The all-square trace $`A_*`$ sums over matrix units with upper left block $`t\mathop{\mathrm{sym}}\nolimits A`$ in $`V`$. For $`E_{ij}`$ off the diagonal, the two symmetric entries in the argument of $`\phi`$ equal $`(r_j/\beta_i-tr_i r_j)/2`$. For $`H_*`$ a unit in a column of $`Q_0`$ supported at $`j`$ gives the displayed sum over input rows, and unused columns contribute zero.

The four unit polynomials, in order, are $`I(t)`$, $`K/8128`$, $`(A_*(t)-I(t)-K)/8255`$ and $`H_*(t)/256`$. For reproducibility the entries below are floors after multiplication by $`10^8`$. Also $`\lfloor10^8\rho\rfloor=48861971`$.

```math
\begin{array}{lrrr}
 & P & C & D\\
 \text{Scalar}&96962578&3148674&100082097\\
 \text{Skew}&48862353&0&0\\
 \text{Traceless symmetric}&48899243&1587367&98505549\\
 \text{Rectangular}&48884445&1563148&196963623
\end{array}
```

These integer bounds can be checked by grouping the ordered pairs with values $`r,z\in\{1,-1,0\}`$ using multiplicity $`n_r(n_z-\mathbf1_{r=z})`$, where $`n_r`$ are the three counts above. For each polynomial $`q`$ use $`P=q(0)`$, $`4C=q(-1)-q(1)`$ and $`2D=q(-1)+q(1)-2P`$. With the lower bounds for $`P,D`$ and upper bounds for $`C,\rho`$, the three nonconstant rows have $`P-C^2/D-\rho>10^{-4}`$. The skew row has $`C=D=0`$ exactly and $`P-\rho>3.8\cdot10^{-6}`$. This proves the claim.

**Finite realization.** For $`r=128,2`$, let $`F_r`$ be the normalized Sylvester Hadamard matrix of order $`r`$. Start from $`I_r`$ with probability $`2/(r+2)`$ and from $`F_r`$ otherwise. Multiply on both sides by independent uniform signed permutation matrices. Use independent copies of this construction for $`U,O`$.

This law matches Haar moments through degree four. Odd row or column multiplicities vanish by sign symmetry, and the second moment of one entry is $`1/r`$. Its fourth moment is $`3/(r(r+2))`$ by the mixture. For Haar this follows by rotating the first two coordinates by $`\pi/4`$, giving a fourth moment three times the mixed square moment in one row, and using the unit row norm. The unit row and column norms now fix every mixed square moment for both laws, including the case of two distinct rows and columns. Orthogonality of two rows, squared and averaged, fixes the remaining rectangle moment.

In the eigenbasis of $`B_i`$, the variables $`G,V`$ in the test are transformed as above. Each transformed entry has degree at most two in each orthogonal matrix, so every coefficient of the test is preserved. The lower moments used for $`M,W`$ and $`J`$ are preserved as well. All probabilities are rational, so repetition gives a finite list of equally weighted blocks. The constructed $`L`$ and $`S`$ therefore satisfy every hypothesis and violate the proposed conclusion.
