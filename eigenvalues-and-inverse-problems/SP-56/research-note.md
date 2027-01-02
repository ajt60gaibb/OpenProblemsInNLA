# SP-56 — The lower edge of quaternion block Toeplitz matrices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Take fixed quaternion matrix coefficients $`C_{-j}=C_j^*`$ of finite support and $`T_n=[C_{i-j}]`$. In the standard complex representation $`\chi`$ form $`H(t)=\sum_j\chi(C_j)e^{ijt}`$. Suppose $`H(t)\succ0`$ off $`0`$ modulo $`2\pi`$, its two lowest eigenvalues both equal $`ct^{2p}+o(t^{2p})`$ near zero with $`p\ge2`$ integral and $`c>0`$, and all higher branches stay bounded away from zero. Is

```math
\lim n^{2p}\lambda_{\min}(T_n)=c\inf_{0\ne u\in H_0^p(0,1)}\|u^{(p)}\|_2^2/\|u\|_2^2?
```

**Source.** Lailoune, Loi and Serra-Capizzano (2026), §6, extremal eigenvalue program, two-branch formulation. [*Weyl distributions, spectral properties, and circulant approximation results for quaternion block multilevel Toeplitz matrix sequences*](https://arxiv.org/abs/2511.22422).

## Proposed solution

The formula holds. The standard complex representation doubles every eigenvalue of a quaternion Hermitian matrix. After a block permutation it gives the finite Toeplitz section with symbol $`H`$. Its quadratic form is

```math
\int_{-\pi}^{\pi}v(t)^*H(t)v(t)\,\frac{dt}{2\pi},\qquad
v(t)=\sum_{j=0}^{n-1}v_j e^{ijt},
```

with squared norm $`\sum_j\|v_j\|^2`$.

**Upper bound.** Near zero let $`E(t)`$ project onto the two low branches. The gap to the other branches makes this projection analytic by a fixed resolvent contour. Use the identity if there are no other branches. Choose a unit vector $`w`$ in the image at zero and take the degree-$`p`$ Taylor polynomial of $`E(t)w`$ in the local variable $`e^{it}-1`$. The resulting vector polynomial $`W(t)`$ satisfies

```math
\|W(0)\|=1,\qquad W(t)^*H(t)W(t)=c|t|^{2p}+o(|t|^{2p}).
```

Indeed the high component is $`O(|t|^{p+1})`$ in norm, the two components have no mixed term, and both low branches have the same leading coefficient.

Extend $`u\in C_c^\infty(0,1)`$ by zero and put $`B_n(t)=n^{-1/2}\sum_{j\in\mathbb Z}u(j/n)e^{ijt}`$. For large $`n`$, $`WB_n`$ has the required support. Parseval for finite differences and Riemann sums give, for every fixed nonnegative integer $`s`$,

```math
n^{2s}\int_{-\pi}^{\pi}|e^{it}-1|^{2s}|B_n(t)|^2\,\frac{dt}{2\pi}
\longrightarrow\|u^{(s)}\|_2^2.
```

The cases $`s=0,1`$ give the limiting denominator $`\|u\|_2^2`$. Outside any fixed neighborhood of zero the scaled numerator contributes $`O(n^{-2})`$ by $`s=p+1`$. Inside, the quotient $`W^*HW/|e^{it}-1|^{2p}`$ tends to $`c`$ at zero, giving the limit $`c\|u^{(p)}\|_2^2`$ by $`s=p`$ and shrinking the neighborhood. Density gives the upper bound.

**Lower bound.** On $`[-\pi,\pi]`$ the least branch $`\lambda(t)`$ is bounded below by $`a|t|^{2p}`$ for some $`a>0`$. For minimizing unit arrays, the upper bound implies $`\int |t|^{2p}\|v_n(t)\|^2\,dt=O(n^{-2p})`$. Hölder and Parseval give $`\sum_j\|v_{n,j+1}-v_{n,j}\|^2=O(n^{-2})`$ with zero extension.

Put $`u_n=\sqrt n\,v_{n,j}`$ on $`[j/n,(j+1)/n)`$. These functions have norm one and support in $`[0,1]`$. Translation by a grid multiple changes the normed vector in $`L^2`$ by at most a constant times the shift length by telescoping. For $`0< h<1/n`$ the squared difference is $`nh`$ times the difference sum above, hence $`O(h/n)`$. The Fréchet–Kolmogorov criterion gives a strongly convergent subsequence along the lower limit with limit $`u`$. For the positive-sign Fourier transform,

```math
\widehat u_n(\xi)=n^{-1/2}v_n(\xi/n)\int_0^1 e^{is\xi/n}\,ds.
```

Bounded support gives $`L^1`$ convergence too, so the first factor tends pointwise to $`\widehat u(\xi)`$. After $`t=\xi/n`$, Fatou's lemma applied on expanding intervals gives

```math
\liminf_n n^{2p}\lambda_{\min}(T_n)
\ge c\int_{\mathbb R}|\xi|^{2p}\|\widehat u(\xi)\|^2\,\frac{d\xi}{2\pi}.
```

Thus $`u\in H^p(\mathbb R)`$ and its restriction belongs to $`H_0^p(0,1)`$ by support, for instance by shrinking slightly toward the midpoint and mollifying. Apply the scalar variational inequality componentwise and use $`\|u\|_2=1`$ to obtain the matching bound.
