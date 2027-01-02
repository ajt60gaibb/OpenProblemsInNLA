# RA-68 — Limit laws for small random initializations

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`E(W)=\tfrac12\sum_{j=1}^2(W_{jj}-1)^2`$ for real $`2\times2`$ matrices. For fixed $`N\ge2`$, run

```math
\dot W=-\sum_{k=1}^N(WW^T)^{(N-k)/N}\nabla E(W)(W^TW)^{(k-1)/N}
```

from $`W(0)=\delta G`$ with independent standard Gaussian entries in $`G`$. Identify the limiting law as $`t\to\infty`$ followed by $`\delta\downarrow0`$, conditional on the sign of $`\det G`$.

**Source.** Menon (2024), §14.1 equations (14.1)–(14.5), Gaussian specialization. [*The geometry of the deep linear network*](https://arxiv.org/abs/2411.09004).

## Proposed solution

The limiting matrix is $`\left(\begin{smallmatrix}1&X\\ X&1\end{smallmatrix}\right)`$. Conditional on either sign of the initial determinant, $`X`$ is uniform on $`\{-1,1\}`$ **except** at depth two with positive determinant. In that case its density on $`(-1,1)`$ is

```math
f(x)=\frac{1}{\sqrt{2}(1+x^2)^{3/2}}.
```

Here the Gaussian initialization is on the product matrix itself. [Treviño, Theorems 11.5 and 11.7](https://arxiv.org/pdf/2610.05551#page=41) analyzes special initial families and identifies the Gaussian endpoint problem in [§12.3](https://arxiv.org/pdf/2610.05551#page=45). We use one signed singular value to cover both determinant signs.

**Coordinates.** Write

```math
W=\begin{pmatrix}a+b&c-z\\c+z&a-b\end{pmatrix},
\qquad (a,z)=R(\cos\theta,\sin\theta),\quad
(b,c)=S(\cos\phi,\sin\phi).
```

Put $`p=R+S`$, $`q=R-S`$, $`Q=|q|`$, $`C=\cos\theta`$, $`B=\cos\phi`$, $`\nu=2/N`$ and $`\gamma=2-\nu`$. Then $`\det W=pq`$ and $`E=(a-1)^2+b^2`$. Subscripts $`G`$ indicate coordinates of $`G`$. Fix any $`G`$ with $`c_G z_G\det G\ne0`$, an event of probability one.

Rotations $`U,V`$ through $`(\phi+\theta)/2,(\phi-\theta)/2`$ give $`W=U\,\mathrm{diag}(p,q)V^T`$. In these frames the operator applied to the negative gradient multiplies the diagonal directions by $`Np^\gamma,NQ^\gamma`$ and both off-diagonal directions by

```math
H=\sum_{j=0}^{N-1}p^{(N-1-j)\nu}Q^{j\nu}
=\frac{4RS}{p^\nu-Q^\nu},\qquad
p^\gamma\le H\le Np^\gamma .
```

The coordinate directions for $`p,q,\theta,\phi`$ are mutually orthogonal, of squared lengths $`1,1,2R^2,2S^2`$. The two angular directions are off-diagonal in these frames. Differentiating $`E`$ gives

```math
\begin{aligned}
\dot p&=Np^\gamma((1-a)C-SB^2),&
\dot q&=NQ^\gamma((1-a)C+SB^2),\\
\dot C&=(H/R)(1-a)(1-C^2),&
\dot B&=-HB(1-B^2).
\end{aligned}
```

In particular $`(p^\nu-Q^\nu)\sin\theta\sin\phi`$ is constant. Indeed the logarithmic derivative of $`p^\nu-Q^\nu`$ is $`H((1-a)C/R-B^2)`$, using $`\dot Q=\mathrm{sgn}(q)\dot q`$. The two sine factors cancel these terms.

**Convergence for fixed scale.** Use time $`d\tau=H\,dt`$, denoting its derivative by a prime. With $`K_\pm=N(p^\gamma\pm Q^\gamma)/(2H)`$ we have $`1/2\le K_+\le N`$, $`0\le K_-\le N`$ and

```math
\begin{aligned}
R'&=K_+(1-a)C-K_-SB^2,\\
S'&=K_-(1-a)C-K_+SB^2,\\
a'&=(1-a)(K_+C^2+1-C^2)-K_-SB^2 C.
\end{aligned}
```

Work first while $`R,S,Q>0`$ and both sines are nonzero. Outside $`C\ge0,\ a\le1`$ the variable $`p`$ is nonincreasing. This region is forward invariant since $`\dot C>0`$ at $`C=0`$ and $`a'\le0`$ at $`a=1`$. Once inside, $`C`$ is nondecreasing and soon positive, bounding $`R`$ by $`1/C`$. If $`q>0`$ then $`S< R`$, and if $`q<0`$ then $`S=R+Q`$ with $`Q`$ nonincreasing there. Thus $`p`$ stays bounded.

The nonzero invariant now bounds $`p^\nu-Q^\nu`$ and the absolute sines away from zero, so $`p,R,S`$ are bounded below by positive constants for each fixed scale. Since $`|\dot Q|\le KQ^\gamma`$ for a constant $`K`$ and $`\gamma\ge1`$, $`Q`$ cannot vanish in finite time. These bounds extend the smooth solution to all positive times, with the signs of $`q,c,z`$ fixed, and imply $`\tau\to\infty`$.

As $`B'=-B(1-B^2)`$, we have $`B^2=O(e^{-2\tau})`$. The equation for $`1-a`$ has damping coefficient at least $`1/2`$ and forcing $`O(e^{-2\tau})`$. Hence $`1-a`$ tends to zero and is absolutely integrable in $`\tau`$. The formulas for $`R',S'`$ give finite limits for $`R,S`$. Thus $`b\to0`$ and $`c,z`$ converge by their fixed signs and convergent squares. Write $`\infty`$ for these time limits.

**Alignment as the scale tends to zero.** Couple all scales by the same $`G`$. For small $`\delta`$, $`a(0)<1`$, so $`a\le1`$ throughout and $`C`$ is nondecreasing. Use a second time $`du=H\,dt/p`$ starting at zero. Up to the first hitting time $`u_r`$ of $`p=r=1/8`$, which exists since $`a\to1`$,

```math
\frac{d}{du}\mathop{\mathrm{arctanh}}\nolimits C=\frac pR(1-a)\ge1-r,
\qquad \left|\frac{d\log p}{du}\right|\le3N .
```

Since $`p(0)=\delta p_G`$, we have $`u_r\to\infty`$. Consequently $`C_\infty\to1`$, $`R_\infty=1/C_\infty\to1`$ and $`z_\infty\to0`$. For small $`\delta`$, after hitting $`r`$ we have $`C\ge1/2`$ and $`p\ge r`$, since $`\dot p>0`$ at $`p=r`$ there.

If $`q<0`$, then $`Q\le p\le\delta p_G`$ while $`C<0`$ and $`Q`$ is nonincreasing thereafter. Thus $`S_\infty=R_\infty+Q_\infty\to1`$.

If $`q>0`$ and $`N>2`$, put $`\alpha=\gamma-1\in(0,1)`$. Then

```math
\frac d{dt}(Q^{-\alpha}-p^{-\alpha})=-2N\alpha SB^2 .
```

The integral of $`SB^2`$ over physical time is bounded uniformly for small $`\delta`$. Indeed, choose $`u_0`$ independent of $`\delta`$ so that $`C(u_0)\ge1/2`$ and $`u_0\le u_r`$, by the preceding angular bound. Before $`u_0`$ we have $`SB^2\,dt/du\le p^{1-\alpha}\le r^{1-\alpha}`$. From $`u_0`$ to $`u_r`$, $`\dot p\ge(N/4)p^{1+\alpha}`$, giving a bound $`(4/N)\int_0^r p^{-\alpha}\,dp`$. Afterwards $`S< R\le2`$ and $`H\ge r^\gamma`$, so the bound is $`2r^{-\gamma}\int_0^\infty B^2\,d\tau`$, finite and independent of scale since $`B(0)`$ is fixed. The initial difference of inverse powers is $`\delta^{-\alpha}(Q_G^{-\alpha}-p_G^{-\alpha})\to+\infty`$. Thus $`Q_\infty\to0`$ and $`S_\infty\to1`$. In both cases just treated, $`c_\infty\to\mathrm{sgn}(c_G)`$.

If $`q>0`$ and $`N=2`$, then $`H=2R`$ and

```math
\frac d{dt}\log|c|=\frac{\dot S}{S}+HB^2
=2(1-a)C=\frac d{dt}\log\sqrt{pQ}.
```

Hence $`c/\sqrt{\det W}`$ is conserved. Squaring and clearing denominators, then using $`b_\infty=0`$ and the fixed sign, gives

```math
c_\infty=R_\infty\,\frac{c_G}{\sqrt{c_G^2+\det G}} .
```

**Conditional laws.** The four coordinates of $`G`$ are independent centered Gaussians of variance $`1/2`$, so the sign of $`c_G`$ is fair given either determinant sign. Also $`R_G^2,S_G^2`$ are independent unit-rate exponentials with independent uniform angles. Conditional on $`\det G>0`$, the joint density of $`V=\det G`$ and $`S_G^2`$ is $`2e^{-v-2s}`$ on $`v,s>0`$. Thus $`c_G`$ is centered Gaussian of variance $`1/4`$, independent of $`V`$. In the exceptional case $`X=c_G/\sqrt{c_G^2+V}`$, so for $`0< x<1`$,

```math
\Pr(|X|\le x\mid\det G>0)
=\mathbb E[e^{-(x^{-2}-1)c_G^2}\mid\det G>0]
=\frac{\sqrt2\,x}{\sqrt{1+x^2}}.
```

Differentiation and symmetry give the stated density. This proves the limits almost surely under the coupling, in the prescribed order.
