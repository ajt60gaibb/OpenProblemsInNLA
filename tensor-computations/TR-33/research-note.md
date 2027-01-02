# TR-33 — A singular-value tail test for convergence in rank

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`u_t-\nabla\cdot(D\nabla u)=f`$ on the unit square with zero Dirichlet conditions and constant symmetric positive definite $`D`$ having nonzero off-diagonal entry, find verifiable regularity and singular-value tail conditions ensuring that rank-$`r`$ Dirac–Frenkel solutions initialized by truncated Schmidt expansions converge to $`u`$ in $`C([0,T];L^2)`$ as $`r\to\infty`$. Assume the constrained flows exist throughout that interval.

**Source.** Bachmayr, Eisenmann, Kieri and Uschmajew (2020), Problem 2.1 and final paragraph before Appendix A, concrete diffusion case. [*Existence of dynamical low-rank approximations to parabolic problems*](https://arxiv.org/abs/2002.12197).

## Proposed solution

Here is a sufficient test involving only the exact solution. Write $`H=L^2(\Omega)`$, $`V=H^1_0(\Omega)`$, $`L=-\nabla\cdot D\nabla`$ and $`\alpha=\lambda_{\min}(D)`$. Assume $`f\in L^2(0,T;H)`$, $`u_0\in V`$ and

```math
u\in H^1(0,T;H)\cap L^2(0,T;H^2(\Omega)\cap V).
```

Require infinite Schmidt rank at every time. Denote the decreasing singular values by $`s_j(t)`$ and put

```math
a_q=\min_t s_q(t),\quad
b_q=\max_t\left(\sum_{j>q}s_j(t)^2\right)^{1/2},\qquad
\sum_{q\ge1}a_q\log(b_{q-1}/b_q)=\infty .
```

Here $`b_0`$ is allowed. The last condition is the tail test. Continuity in $`H`$ gives $`a_q>0`$ and uniform tail convergence $`b_q\downarrow0`$ by Dini's theorem. We use rank-$`r`$ solutions $`w`$ in $`H^1(0,T;H)\cap L^2(0,T;V)`$ satisfying the tangent weak equation of [Bachmayr et al., (2.20)](https://arxiv.org/abs/2002.12197) with the prescribed initialization.

**Uniform residual estimate.** At almost every time write $`w=\sum_{i=1}^r\sigma_i\phi_i\otimes\psi_i`$. The Schmidt factors belong to $`H^1_0(0,1)`$ by contracting $`w`$ in the opposite variable, so $`w_{xy}\in H`$. Testing against $`\xi\otimes\psi_i`$ for $`\xi\in H^1_0(0,1)`$ gives in distributions

```math
-D_{11}\sigma_i\phi_i''=
\int_0^1(f-w'+2D_{12}w_{xy})\psi_i\,dy
-D_{22}\sum_j\sigma_j(\psi_j',\psi_i')\phi_j ,
```

where the time derivative is $`w'`$. This proves pointwise-in-time $`H^2`$ regularity of the factors, by the same argument in the other variable. The equation now holds in the $`H`$ pairing against the whole tangent space by density, since the latter is the sum of the two spaces with one Schmidt factor fixed. In particular $`-\Delta w`$ is an admissible tangent test in this pairing.

The double sine expansion gives $`(w_{xx},w_{yy})=\|w_{xy}\|^2`$. Expanding both sides therefore gives

```math
(Lw,-\Delta w)=\sum_{i=1}^2\int_\Omega(\nabla\partial_i w)^T D\nabla\partial_i w
\ge\alpha\|\nabla^2w\|^2=\alpha\|\Delta w\|^2 .
```

First $`\alpha\|\Delta w\|\le\|f-w'\|`$ proves square integrability in time for each rank. The identity $`(w',-\Delta w)=\tfrac12(d/dt)\|\nabla w\|^2`$ now follows by Dirichlet spectral truncation and passage to the limit in the integrated identity. Applying it also to differences of truncations gives continuity in $`V`$. Testing and using Young's inequality yields

```math
\|\nabla w(t)\|^2+\alpha\int_0^t\|\Delta w\|^2
\le\|\nabla u_0\|^2+\alpha^{-1}\int_0^T\|f\|^2 .
```

Indeed either directional derivative of the initial truncation is the projection of that derivative onto the retained space in the opposite variable.

Let $`QZ=(I-P_x)Z(I-P_y)`$ be normal projection in the Hilbert–Schmidt picture, with the two Schmidt projections of $`w`$. Then $`Qw'=0`$ almost everywhere. At a differentiability time of rank $`r`$, use nearby rank-$`r`$ times and block the matrices by the current Schmidt spaces. The upper left block stays invertible. The lower right block equals the product of the lower left block, the inverse and the upper right block, hence is quadratic in the time increment. Thus $`\lambda=w'+Lw-f=Q(Lw-f)`$ has uniformly bounded $`L^1(0,T;H)`$ norm by the last estimate.

**Tail comparison.** Set $`y=\|w-u\|^2`$. For the leading $`q`$-term sum $`U_q`$ of $`u`$, the identity $`uU_q^\dagger u=U_q`$ gives

```math
QU_q=(I-P_x)(u-w)U_q^\dagger(u-w)(I-P_y).
```

Hence $`\|Qu\|\le\omega(y)=\inf_{q\ge1}(y/a_q+b_q)`$, independently of $`r`$. Taking the error inner product and using normality gives

```math
y'+2\alpha\|\nabla(w-u)\|^2\le2\|\lambda\|\omega(y).
```

The increasing concave modulus $`\omega`$ is positive for positive arguments and continuous at zero with value zero. On the intervals $`[a_qb_q,a_q b_{q-1}]`$ with disjoint interiors it is at most $`2y/a_q`$. Thus $`\int_{0+}dy/\omega(y)=\infty`$. Starting at $`y(0)\le b_r^2`$, reaching any fixed positive $`\delta`$ would require $`\int_{b_r^2}^{\delta}dy/\omega(y)\le2\int_0^T\|\lambda\|`$ by integrating the inequality first with $`y`$ shifted upward by a vanishing positive constant. This is impossible for large $`r`$. Uniform convergence in $`H`$ follows, and integration also gives convergence in $`L^2(0,T;V)`$.

For example take $`u=(1+t)\sum_j c_j h_j\otimes h_j`$ with $`h_j=\sqrt2\sin(2j\pi x)`$, $`c_1=1/4`$, $`c_{j+1}=c_j\exp(-1/(jc_j))`$ and $`f=u'+Lu`$. The ratios are at most $`e^{-4}`$ by induction, so the tail summands are $`1/q+O(c_q)`$. The truncated sums themselves are constrained solutions since all mixed derivative terms of omitted modes are orthogonal to both retained spaces by reflection symmetry. The test is strong and does not follow from ordinary exponential decay alone.
