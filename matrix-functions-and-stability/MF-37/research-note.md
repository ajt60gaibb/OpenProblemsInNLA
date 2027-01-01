# MF-37 — The jump coefficient for the Toeplitz Karcher mean

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For fixed $`k\ge3`$ and piecewise smooth uniformly positive definite Hermitian matrix symbols $`F_i`$ of fixed block size with finitely many jumps, put $`X_n=G(T_n(F_1),\ldots,T_n(F_k))`$ and $`Y_n=T_n(G(F_1,\ldots,F_k))`$, with $`G`$ the equal-weight Karcher mean applied pointwise to symbols. Does $`\|X_n-Y_n\|_F^2/\log n`$ have a finite limit determined solely by the one-sided jump data, and if so what is its formula?

**Source.** Ferri et al. (2026), §§1 and 6, quantitative starting-point problem, jump-symbol specialization. [arXiv 2611.27335](https://arxiv.org/abs/2611.27335).

## Proposed solution

Let $`J`$ be the union of the jump sets. At $`a\in J`$ write $`L_a F(s)=(1-s)F(a-)+sF(a+)`$, $`0\le s\le1`$. Put

```math
H_a(s)=G\big((L_aF_i(s))_{i=1}^k\big),\qquad
D_a(s)=H_a(s)-(1-s)H_a(0)-sH_a(1).
```

Then

```math
\lim_{n\to\infty}\frac{\|X_n-Y_n\|_F^2}{\log n}
=\frac1{2\pi^2}\sum_{a\in J}\int_0^1\frac{\|D_a(s)\|_F^2}{s(1-s)}\,ds.
```

We use only Lipschitz continuity up to the endpoints on each smooth arc. No commutation between block matrices is required.

**Local product rule.** Write $`U\simeq V`$ for $`\|U-V\|_F=O(1)`$. All products below have bounded operator norms. With $`P`$ the projection onto Fourier indices $`0,\ldots,n-1`$ and $`M_F`$ multiplication by $`F`$, write $`T(F)=T_n(F)`$. Then

```math
\begin{aligned}
E(F,B)&=T(F)T(B)-T(FB)=-PM_F(I-P)M_BP,\\
\|(I-P)M_BP\|_F^2&=\sum_j\min(n,|j|)\|\widehat B_j\|_F^2 .
\end{aligned}
```

The sum is $`O(\log(n+1))`$ by bounded variation, and $`O(1)`$ for a continuous piecewise Lipschitz symbol by its square-integrable weak derivative. Hence $`E(F,B)\simeq0`$ if either symbol is continuous.

Let $`b_a`$ indicate the semicircle $`(a,a+\pi)`$ and $`S_a=T(b_a)`$. Choose smooth real cutoffs $`\chi_a`$ equal to one near $`a`$ with mutually disjoint small supports avoiding their respective antipodes. Set $`W_a=T(\chi_a)`$. For a Lipschitz matrix curve $`D`$ vanishing at both ends define

```math
C_a(D)=W_a D(S_a) W_a ,
```

where on each scalar eigenspace of $`S_a`$ with eigenvalue $`s`$ we act on the block factor by $`D(s)`$. Since $`\|D(s)\|_F^2\le C s(1-s)`$ and $`\mathop{\mathrm{tr}}\nolimits(S_a-S_a^2)=O(\log(n+1))`$, the Frobenius norm of $`D(S_a)`$ is $`O(\sqrt{\log(n+1)})`$.

For symbols with jumps in $`J`$ one has

```math
\begin{aligned}
E(F,B)&\simeq\sum_a C_a((L_aF)(L_a B)-L_a(FB)),\\
T(F)C_a(D)&\simeq C_a((L_aF)D),\\
C_a(D)C_b(K)&\simeq\mathbf1_{a=b} C_a(DK).
\end{aligned}
```

Indeed the cutoffs commute modulo $`\simeq`$ with all Toeplitz matrices. Multiplying $`E`$ by $`T(1-\sum_a\chi_a^2)`$ kills it modulo $`\simeq`$, as the corresponding localized first symbol is continuous. Each remaining $`W_aE(F,B)W_a\simeq E(\chi_a F,\chi_a B)`$ is unchanged modulo $`\simeq`$ on replacing $`F,B`$ by their step models $`(L_aF)(b_a),(L_aB)(b_a)`$, because the cutoff differences are continuous. Their Toeplitz matrices before cutoff are the linear interpolants evaluated at $`S_a`$. This gives the first identity.

For the second, $`A=\chi_a(F-(L_aF)(b_a))`$ and $`A b_a`$ are continuous. Thus $`T(A)S_a(I-S_a)\simeq T(Ab_a)(I-S_a)\simeq0`$. Since $`D(s)/(s(1-s))`$ is bounded on the open interval, $`T(A)D(S_a)\simeq0`$. This proves the substitution, and adjoints give right multiplication. In the last identity $`W_aW_b\simeq0`$ at distinct jumps. At a common jump $`[W_a,D(S_a)]\simeq0`$ by comparing entries with $`[W_a,S_a]`$ in the eigenbasis and using the Lipschitz bound. The extra cutoff contributes $`T(\chi_a^4-\chi_a^2)(DK)(S_a)\simeq0`$ by the same endpoint argument.

**Functional calculus.** Augment a symbol $`F`$ by Lipschitz curves $`F_a`$ joining its two limits. With operations componentwise define

```math
Q(\mathcal F)=T(F)+\sum_a C_a(F_a-L_a F).
```

This unital linear map respects adjoints and satisfies $`Q(\mathcal F)Q(\mathcal B)\simeq Q(\mathcal F\mathcal B)`$ by the three identities. The errors are uniform for bounded supremum and piecewise Lipschitz norms on a fixed partition. If $`A_n\simeq Q(\mathcal F)`$ is Hermitian and the spectra of all components and $`A_n`$ lie in a fixed compact real interval, then

```math
f(A_n)\simeq Q(f(\mathcal F))
```

for $`f`$ holomorphic near that interval. Indeed on a surrounding contour the component resolvents have uniform bounds of the indicated kind. Multiply their image under $`Q`$ by $`zI-A_n`$, use the product rule, invert and integrate.

If $`mI\le\mathcal F\le MI`$ with $`m>0`$, spectral clipping of $`Q(\mathcal F)`$ to $`[m/2,2M]`$ changes it by $`O(1)`$ in Frobenius norm. In fact $`Q(\mathcal F)-mI/2\simeq Q(\mathcal B)^*Q(\mathcal B)`$ for $`\mathcal B=(\mathcal F-mI/2)^{1/2}`$, so its negative part has bounded Frobenius norm. Apply the same argument to $`2MI-\mathcal F`$.

**From residual to mean.** Suppose $`mI\le A_i\le MI`$, $`mI/2\le Z\le2MI`$ and $`X=G((A_i)_i)`$. Put $`R(Z)=k^{-1}\sum_i\log(Z^{-1/2}A_iZ^{-1/2})`$. We claim

```math
\|X-Z\|_F\le C(m,M)\|R(Z)\|_F.
```

First $`mI\le X\le MI`$ by $`R(X)=0`$ and operator monotonicity of the logarithm. Put $`H=\log(Z^{-1/2}XZ^{-1/2})`$ and $`K_i(t)=e^{-tH/2}Z^{-1/2}A_iZ^{-1/2}e^{-tH/2}`$. In an eigenbasis of $`K_i(t)`$ the divided-difference derivative is

```math
\frac{d}{dt}\mathop{\mathrm{tr}}\nolimits(H\log K_i(t))
=-\sum_{j,l}|H_{jl}|^2\frac{\lambda_j+\lambda_l}{2}
\frac{\log\lambda_j-\log\lambda_l}{\lambda_j-\lambda_l}
\le-\|H\|_F^2 ,
```

using continuity at ties and the arithmetic bound on the logarithmic mean. At one, the $`K_i`$ are common unitary conjugates of $`X^{-1/2}A_iX^{-1/2}`$. Integrating and averaging gives $`\|H\|_F^2\le\mathop{\mathrm{tr}}\nolimits(HR(Z))`$. Since $`\|H\|_2`$ is bounded in terms of $`m,M`$, exponentiating proves the claim. In coordinates centered by congruence at the mean this derivative estimate also shows that the derivative of the equation in the Hermitian unknown is invertible. Thus the fixed-size mean is real analytic by the implicit function theorem, hence Lipschitz on our compact input range.

Use linear curves for the input symbols, so $`Q(\mathcal F_i)=T(F_i)`$. Apply the mean componentwise to form $`\mathcal X`$ and clip $`Q(\mathcal X)`$ as above to give $`Z_n`$. The product rule and functional calculus for the inverse square root and logarithm give $`R(Z_n)\simeq Q(0)=0`$ with inputs $`T(F_i)`$. All logarithm arguments have spectra in $`[m/(2M),2M/m]`$. The residual bound yields

```math
X_n-Y_n\simeq \sum_a C_a(D_a).
```

**One endpoint.** Distinct summands have Frobenius inner product $`O(\sqrt{\log(n+1)})`$ by pairing the bounded Frobenius norm of $`W_aW_b`$ with that of a remaining curve factor. Reflect the cutoff at one endpoint of the semicircle to the other by $`\theta\mapsto2a+\pi-\theta`$. Reversing the Fourier indices with diagonal phases implements this reflection unitarily, fixes $`S=S_a`$ and sends $`W=W_a`$ to the reflected $`W'`$. The two cutoffs have disjoint support. The endpoint argument above gives $`D(S)\simeq WD(S)W+W'D(S)W'`$, since $`1-\chi^2-(\chi')^2`$ vanishes near both ends. Thus for $`h(s)=\|D(s)\|_F^2`$,

```math
\|C_a(D)\|_F^2=\tfrac12\mathop{\mathrm{tr}}\nolimits h(S)+o(\log n).
```

**Scalar trace.** Rotation by $`\pi`$ exchanges $`S`$ and $`I-S`$. Symmetrize $`h`$ under $`s\mapsto1-s`$. Since $`D`$ is continuously differentiable and vanishes at both ends, the symmetrized function divided by $`w^2`$ is continuous in $`w=s(1-s)\in[0,1/4]`$. Uniform polynomial approximation and $`\mathop{\mathrm{tr}}\nolimits(S-S^2)=O(\log(n+1))`$ reduce the calculation to powers $`w^p`$, $`p\ge2`$.

Rotate to $`(0,\pi)`$. Write $`U=S-S^2=K_-K_-^*+K_+K_+^*`$ by splitting exterior Fourier indices into negative ones and those at least $`n`$. For $`0\le i< n,\ j\ge0`$, the left matrix has entries $`1/(\pi\mathrm i(i+j+1))`$ for even $`i+j`$ and zero otherwise. The right matrix is the conjugate with reversed rows. Retain only the first half of the left rows and the complementary right rows. Discarded squared Frobenius norms are $`O(\sum_{n/2\le i\le n}1/i)=O(1)`$. Splitting rows and columns by parity gives four blocks proportional to $`1/(i+j+\gamma)`$, $`\gamma=1/2,3/2`$, with $`q=n/4+O(1)`$ rows. Dropping columns $`j\ge q`$ costs bounded squared Frobenius norm by summing the inverse squares. Replacing $`\gamma`$ by one costs a bounded sum of inverse fourth powers. Hence up to permutation $`U`$ differs by bounded Frobenius norm from four blocks

```math
(2\pi)^{-2}H_q^2,\qquad H_q=[1/(i+j+1)]_{0\le i,j< q}.
```

The factors have bounded operator norm by the original compression and bounded perturbations. Their Frobenius norms are $`O(\sqrt{\log(n+1)})`$. Telescoping powers and trace Cauchy–Schwarz therefore cost $`o(\log n)`$ for $`p\ge2`$.

Realize $`H_q`$ as a step kernel on unit cells of $`[1,q+1]`$. Replacing it by $`1/(x+y)`$ costs bounded Hilbert–Schmidt norm by the same inverse fourth powers. The unitary logarithmic change of variables gives convolution by $`k(u)=1/(2\cosh(u/2))`$ compressed to an interval of length $`L=\log(q+1)`$. Its operator norm is bounded by $`\|k\|_1`$ and its Hilbert–Schmidt norm is $`O(\sqrt L)`$. The same telescoping estimate applies. In the cyclic integral for the trace of the $`2p`$th power, fix all relative positions. The allowed length of common translation divided by $`L`$ tends to one and is bounded by one. The remaining product is integrable with integral $`k^{*2p}(0)`$. Dominated convergence and Fourier inversion give

```math
\lim_{q\to\infty}\frac{\mathop{\mathrm{tr}}\nolimits H_q^{2p}}{\log q}
=\frac1{2\pi}\int_{\mathbb R}\left(\frac{\pi}{\cosh(\pi\xi)}\right)^{2p}d\xi,
```

where the transform follows from the beta integral with $`t=e^u`$. Restoring the four blocks and substituting $`s=(1+e^{2\pi\xi})^{-1}`$ gives

```math
\lim_{n\to\infty}\frac{\mathop{\mathrm{tr}}\nolimits U^p}{\log n}
=\frac4{2\pi}\int_{\mathbb R}(4\cosh^2(\pi\xi))^{-p}d\xi
=\frac1{\pi^2}\int_0^1(s(1-s))^{p-1}\,ds .
```

Polynomial approximation now gives the trace limit for $`h`$. The factor one half per endpoint and the negligible cross terms give the stated formula.
