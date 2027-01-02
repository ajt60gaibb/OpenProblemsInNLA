# TR-61 — Recovering nearly twice as many cubes as variables

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every fixed $`0<\epsilon<1`$, given $`T=\sum_{i=1}^r a_i^{\otimes3}`$ with Zariski-generic $`a_i\in\mathbb R^n`$ and $`r=\lfloor(2-\epsilon)n\rfloor`$, is there a polynomial-time algorithm in the exact linear algebra model to recover all the cubes up to permutation?

**Source.** Kothari, Moitra and Wein (2024), §2.4, final question. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

## Proposed solution

**Answer.** Yes, for each fixed $`\epsilon`$ and all sufficiently large $`n`$. We use Theorem 2.8 and Definition 2.6 of Kothari, Moitra and Wein (KMW).

Choose an odd $`q\ge\max(19,16/\epsilon)`$, put $`p=(q-1)/2`$ and $`m=n-q`$, and split each original vector as $`x_i=(a_i,b_i)\in\mathbb R^q\oplus\mathbb R^m`$. Read off the subarray $`T_0=\sum_i a_i\otimes b_i\otimes b_i`$. The two lists of coordinates here are independently generic.

**Specializing the flattening.** First consider independent lists $`a_i,b_i,c_i`$ of dimensions $`q,m,m`$. In the balanced case KMW's bound (17) is $`r\le2m(1-4/q)-q^3/4`$, which holds eventually since $`8/q\le\epsilon/2`$. Their flattening is

```math
M=\sum_i K(a_i)\otimes b_i c_i^T,\qquad
K(a)=\iota_a:\Lambda^{p+1}\mathbb R^q\longrightarrow\Lambda^p\mathbb R^q,
```

where $`\iota_a`$ contracts by $`a^T`$ with alternating signs. Each nonzero $`a`$ gives rank $`\rho=\binom{q-1}p`$ by a change of basis. The KMW full rank condition $`\mathop{\mathrm{rank}}\nolimits M=r\rho`$ is equivalent to directness of both sums

```math
\sum_i\mathop{\mathrm{im}}\nolimits K(a_i)\otimes\langle b_i\rangle,\qquad
\sum_i\mathop{\mathrm{im}}\nolimits(K(a_i)^T)\otimes\langle c_i\rangle .
```

Necessity follows from the row and column spaces. Sufficiency follows by concatenating the left and right factors of rank factorizations of the summands. Each condition is a nonempty Zariski open condition in just two lists. On setting $`c_i=b_i`$ the two opens remain dense in the same affine space and intersect. Thus the rank condition still holds. The full column rank conditions on $`N,P`$ in KMW (14), (15) already involve only $`a,b`$ and are unchanged.

**Recovering lines.** The vectors $`K(a_i)e_U`$ for $`1\in U`$, $`|U|=p+1`$ form a basis of the image, by restricting to rows omitting one and using $`(a_i)_1\ne0`$. Hence the flattening of $`T_0`$ has column space with basis $`K(a_i)e_U\otimes b_i`$. Intersect it with the coordinate space keeping only rows with exterior index $`S\subseteq[p+1]`$. On discarded rows the columns with $`U=[p+1]`$ vanish and the other columns form exactly $`N`$. Its full column rank leaves just the former columns. Ordering rows by missing index and correcting signs yields the space

```math
\mathcal B=\mathop{\mathrm{span}}\nolimits\{D_i=d_i b_i^T\},\qquad
d_i=((a_i)_1,\ldots,(a_i)_{p+1})^T.
```

In any computed basis of $`\mathcal B`$ let $`Z=[z_1,\ldots,z_r]`$ be the unknown invertible coordinate matrix of the $`D_i`$. Treat all two-by-two minors on this space as linear functionals on symmetric coordinate matrices. Their common kernel contains each $`z_i z_i^T`$. The mixed coefficients for pairs $`D_i,D_j`$ form the columns of $`P`$ in KMW (15), up to harmless nonzero scalings and row signs. Thus the kernel is exactly $`\{Z\mathop{\mathrm{diag}}\nolimits(h)Z^T:h\in\mathbb R^r\}`$.

From a basis $`H_1,\ldots,H_r`$ of the kernel form $`H(t)=\sum_j t^{j-1}H_j`$. In diagonal coordinates its entries $`h_i(t)`$ are independent polynomials of degree at most $`r-1`$. Try integers from zero through $`r(r-1)`$ to find an invertible $`H(t_0)`$. Next try zero through $`(r-1)\binom r2`$ to find $`H(t)H(t_0)^{-1}`$ with distinct eigenvalues. Each tie is the zero of a nonzero polynomial of degree at most $`r-1`$. The eigenlines give the $`z_i`$ up to scale and order. Mapping back to $`\mathcal B`$ and taking nonzero rows gives representatives $`\widehat b_i=\lambda_i b_i`$.

**Restoring scales.** The squares $`b_i\otimes b_i`$ are generically independent since $`r\le m(m+1)/2`$ eventually and squares of coordinate vectors and their pairwise sums give a basis. Solve linearly for the unique $`y_i`$ in

```math
T_{:,\ q+1:n,\ q+1:n}=\sum_i y_i\otimes\widehat b_i\otimes\widehat b_i .
```

Then $`y_i=\lambda_i^{-2}x_i`$. Dividing one nonzero entry of $`\widehat b_i`$ by the corresponding entry of the tail of $`y_i`$ gives $`\gamma_i=\lambda_i^3`$, and $`\gamma_i^2 y_i^{\otimes3}`$ is the requested cube. All dimensions and trial counts are polynomial for fixed $`q`$.
