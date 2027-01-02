# SP-45 — Counting small singular values via determinants

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`X_{ij}=\sqrt{s_{ij}}\xi_{ij}`$ with independent centered unit-variance entries $`\xi_{ij}`$ whose absolute moments of every fixed order are bounded uniformly. Suppose $`S=(s_{ij})`$ is doubly stochastic, $`\max_{ij}s_{ij}\le C/W`$, $`W\ge N^{c_0}`$ for fixed $`c_0>0`$, and the following inverse bound holds. For each fixed $`0<|z|<1`$ assume there exist $`a,b>0`$ independent of $`N,W`$ such that for $`|y_1+1-|z|^2|,|y_2+|z|^2|\le a`$, the inverse of

```math
I_{2N}-\begin{pmatrix}y_2 S&y_1S^\top\\ y_1 S& y_2 S^\top\end{pmatrix}
```

has induced infinity norm at most $`b(\log N)^b`$. Fix a small $`\tau>0`$ and $`\tau\le |z|\le 1-\tau`$. Is the probability that $`\#\{j:s_j(X-zI)\le W^{-1}\}\ge N^{1+\varepsilon}/W`$ of order $`O_{D,\varepsilon,\tau}(N^{-D})`$ for all $`\varepsilon,D>0`$, where $`s_j`$ denotes a singular value?

**Source.** Han (2026 revision), Appendix A, Conjecture A.4 and (A.6). [arXiv 2508.18143](https://arxiv.org/abs/2508.18143).

## Proposed solution

Yes. We bound two regularized determinant moments. Only the moment and variance-profile conditions enter the proof. The target here is the singular-value count, without an entrywise local law. For the connection between determinant second moments and permanents see also [Han and Song](https://arxiv.org/abs/2611.25547).

**Reduction.** Write $`\delta=\max\{W^{-1},\max_{ij}s_{ij}\}`$, $`q=|z|^2`$, $`Y=X-zI`$, and $`Z_t=\det(Y^*Y+t^2 I)`$. Choose $`0<\eta<\min(c_0,\varepsilon)/4`$ and truncate the standardized entries at $`N^\eta`$, then recenter and rescale to unit variance. For every fixed $`D`$ the chance of any truncation is $`O_D(N^{-D})`$, and all deterministic mean and variance corrections are smaller than any fixed inverse power of $`N`$ by the moment assumptions. Thus outside such an event the operator norm change is below $`N^{-2}`$. Use the same notation for the new variables and put

```math
v=9N^{2\eta}\delta,\qquad L=\log(eN).
```

We have $`|X_{ij}|\le\sqrt v`$, $`1/N\le\delta\le v=o(1)`$ and $`W\le CN`$. At both scales $`t=2/W,4/W`$ we have $`t=O(\delta)`$ and $`\delta\le\max(1,C)/W`$. Thus both $`Nt`$ and $`Nt^4`$ are $`O(Nv)`$. It suffices to show

```math
\log\mathbb E Z_t\le N(q-1)+O(NvL^2),\qquad
\log\mathbb E Z_t^{-1}\le N(1-q)+O(NvL^2).
```

Indeed Markov's inequality gives the corresponding two-sided bounds on $`\log Z_t`$ with constants depending on $`D`$ and failure probability $`O_D(N^{-D})`$. Every singular value below or equal to $`2/W`$ contributes a factor at least $`5/2`$ to $`Z_{4/W}/Z_{2/W}`$ and the others contribute at least one. The count is therefore $`O_D(NvL^2)=o(N^{1+\varepsilon}/W)`$. This handles the original threshold by singular-value perturbation.

**Positive moment.** Use a singular value decomposition $`S=U\Sigma V^*`$ and a standard circular complex Gaussian vector $`g`$. Put $`\xi=U\sqrt\Sigma g`$, $`\zeta=\overline{V\sqrt\Sigma g}`$ and

```math
F(x,y)=q+(t+x)(t+y),\qquad
\mathbb E Z_t=\mathbb E_g\prod_i F(\xi_i,\zeta_i).
```

For the identity, expand by Cauchy–Binet in squared absolute minors of $`Y`$. Independence and centering require identical random edges in the two determinants. Remaining selected entries are common deterministic diagonal entries. The weights are $`s_{ij}`$ per random edge, $`q`$ per deterministic index and $`t`$ per unused row or column. Wick expansion gives exactly those matchings since $`\mathbb E\xi_i\zeta_j=s_{ij}`$ and same-side unconjugated covariances vanish.

Let $`c_t=\max_{r\ge0}(\log(q+(t+r)^2)-r^2)`$. At the positive maximum $`r=(t+r)/(q+(t+r)^2)`$, so $`r\le1`$. At $`t=0`$ the maximum is $`q-1`$. Hence $`c_t=q-1+O_\tau(t)`$ and by Cauchy–Schwarz

```math
|F(w)|\le e^{c_t+|w|^2/2},\qquad w\in\mathbb C^2 .
```

Split the Gaussian pairs as $`u_i+w_i`$ according as the singular values of $`S`$ exceed a sufficiently small fixed $`\kappa>0`$ or do not. The two fields are independent, $`\sum_i u_i^*w_i=0`$, and $`\|\Sigma\|\le1`$, $`\mathop{\mathrm{tr}}\nolimits \Sigma^2\le N\delta`$ by double stochasticity. For the real covariance $`\Gamma`$ of $`w`$,

```math
\|\Gamma\|\le C\kappa,\quad \mathop{\mathrm{tr}}\nolimits \Gamma^2\le C N\delta,\quad
\max_i\mathbb E|w_i|^2\le 2\sqrt\delta.
```

The first two follow from the two isometries applied to the weighted Gaussian vector. For the third, $`\sum_\alpha \sigma_\alpha |U_{i\alpha}|^2\le(\sum_\alpha \sigma_\alpha^2 |U_{i\alpha}|^2)^{1/2}\le\sqrt\delta`$ and similarly for $`V`$.

We prove the conditional estimate

```math
\mathbb E_w\prod_i|F(u_i+w_i)|
\le \exp\big(Nc_t+\tfrac12\|u\|^2+C_\kappa N\delta\big).
```

Here are the details that prevent losses of order $`N\sqrt\delta`$. For each $`u`$ there exist $`d\ge0`$ and homogeneous holomorphic polynomials $`P_j`$ of degrees $`j=1,2,3`$ such that

```math
\begin{aligned}
\log|F(u+w)|&\le c_t+|u|^2/2-d\\
&\quad+\Re(P_1(w)+P_2(w)+\chi(w)P_3(w))+C\Psi(w),\\
\|P_1-u^*(\cdot)\|^2&\le C d,\quad \|P_2\|+\|P_3\|\le C,\qquad
\Psi(w)=|w|^4/(1+|w|^2).
\end{aligned}
```

Use coefficient norms and an even smooth cutoff $`\chi`$ equal to one near zero with small fixed support. If $`|F(u)|e^{-c_t-|u|^2/2}>1/2`$, then $`u`$ stays bounded and a local holomorphic log has uniformly bounded derivatives through order four on a fixed ball. Take its Taylor terms and the actual gap $`d`$. The squared gradient of the nonnegative gap is at most $`Cd`$ by stepping a small fixed multiple of the negative gradient and using bounded first and second derivatives. Away from the ball the global exponential bound suffices since $`\Psi`$ dominates a constant times $`|w|^2`$ there. Otherwise take all polynomials zero and $`d=c(1+|u|^2)`$ for small $`c>0`$. The gap holds for uniformly small $`w`$ by compactness for bounded $`u`$ and polynomial growth for large $`u`$. For the remaining $`w`$ the estimate follows from $`\log|F(u+w)|\le C+\tfrac14|u|^2+C|w|^2`$ by increasing the coefficient of $`\Psi`$.

Sum these estimates over sites with $`u`$ fixed. The real linear sum has variance at most $`C\kappa\sum_i d_i`$ by orthogonality. The real quadratic sum is $`w^T B w`$ in real coordinates with $`\|B\|\le C`$. Its expectation is $`O_\kappa(N\delta)`$ since holomorphic quadratics see only the diagonal of the small-singular-value part of $`S`$. Its diagonal absolute sum is at most $`\sum_i s_{ii}`$ plus the nuclear norm of the large part, at most $`N\delta+N\delta/\kappa`$. The log moment generating function at any fixed positive argument is therefore $`O_\kappa(N\delta)`$ for sufficiently small $`\kappa`$, by diagonalizing $`\Gamma^{1/2}B\Gamma^{1/2}`$ and using the quadratic remainder of the log, since its squared Frobenius norm is at most $`C\mathop{\mathrm{tr}}\nolimits \Gamma^2`$.

Write $`J`$ for the real cutoff cubic sum and $`P=\sum_i\Psi(w_i)`$. Then $`\mathbb E J=0`$, $`\mathbb E P\le CN\delta`$ by fourth moments, and $`\|\nabla J\|^2+\|\nabla P\|^2\le CP`$. For $`G(s)=\log\mathbb E e^{sP}`$ the Gaussian logarithmic Sobolev inequality gives $`sG'-G\le C\kappa s^2 G'`$. Integrating the derivative of $`G(s)/s`$ gives $`G(s)/s\le\mathbb E P+C\kappa G(s)`$, hence $`G(s)=O_s(N\delta)`$ for bounded positive $`s`$ and small $`\kappa`$. Integrability follows from $`P\le\|w\|^2`$. For $`H(s)=\log\mathbb E e^{sJ}`$ the same inequality and the entropy variational bound under the tilt by $`e^{sJ}`$ give

```math
sH'-H\le C\kappa s^2\mathbb E_s P\le C\kappa s^2(sH'-H+G(1)).
```

Absorb the first term and integrate as before, using $`H'(0)=0`$. Hölder's inequality on the four sums now proves the conditional estimate, taking $`\kappa`$ small enough that the Gaussian linear log moment is absorbed by $`\sum_i d_i`$.

There are at most $`N\delta/\kappa^2`$ large complex Gaussian coordinates. On their squared norm ball of radius squared $`C_0N`$, multiplication by the Gaussian density bounds the exponential factor by one up to normalization, since $`\|u\|^2/2\le\|g_{\rm large}\|^2`$. The normalized volume in complex dimension $`m`$ is $`(C_0N)^m/m!`$, with logarithm $`O_\kappa(N\delta L)`$. Outside this ball, polynomial growth gives

```math
\prod_i|F(u_i+w_i)|^2\le e^{2Nc_t+C N+\|g\|^2/2}
```

since the squared norm of all pairs is at most $`2\|g\|^2`$. Cauchy–Schwarz and the Gaussian tail make this outside contribution to the first moment at most $`e^{Nc_t-N}`$ for large fixed $`C_0`$. This proves the positive bound.

**Two tools for the inverse moment.** Suppose $`P`$ is a product law of a centered row $`Z`$ with coordinate variances $`s_j`$, $`|Z_j|\le\sqrt v`$, and $`Q`$ is a changed law of finite relative entropy. With $`\mu=\mathbb E_Q Z`$ there exists a rectangular factor $`A`$ such that

```math
\mathbb E_Q Z^*Z=\mu^*\mu+A^*A,\qquad
\|\mu\|^2+\|A-D\|_F^2\le Cv\,D_{\rm KL}(Q\Vert P),\qquad
D=\mathrm{diag}(\sqrt{s_j}),
```

padding $`D`$ with zero rows. For an individual coordinate under a change of entropy $`h`$, both the absolute mean and the change of its $`L^2`$ norm are at most $`C\sqrt{vh}`$. Indeed the $`L^2`$ distance between the square roots of densities is at most $`\sqrt h`$ by Jensen applied to their affinity. Apply the triangle inequality for the norm and factor the density difference for the mean. Apply these estimates conditionally given earlier coordinates and denote expected conditional entropies by $`h_j`$. Their sum is the row entropy by the chain rule. The conditional means $`M_j`$ have squared $`L^2(Q)`$ norms at most $`Cvh_j`$, and unconditional coordinate norms differ from $`\sqrt{s_j}`$ by at most $`C\sqrt{vh_j}`$ by the reverse triangle inequality. The differences $`Z_j-M_j`$ are mutually orthogonal. Normalize them to orthonormal vectors $`e_j`$, enlarging the space for zero vectors. Then $`\|(Z_j-\mu_j)-\sqrt{s_j}e_j\|_{L^2(Q)}^2\le Cvh_j`$. Taking these centered coordinates as columns in a basis beginning with the whole orthonormal family $`(e_j)_j`$ proves the factor bound.

Second, set $`\beta=q`$, $`\gamma=t`$, $`a=1-\beta-\gamma>0`$ for large $`N`$. For $`C_i\succ0`$, rows $`m_i`$ and $`\tau_0>0`$ put

```math
p(x,y)=\det\left(\tau_0 I+\sum_i x_i C_i+\sum_i y_i m_i^*m_i\right),
\qquad \mathrm{cap}(p)=\inf_{x,y>0}p(x,y)\prod_i x_i^{-a}y_i^{-\beta}.
```

Let $`\mathcal Lp`$ sum coefficients of terms with combined degree at most one in each pair $`(x_i,y_i)`$. Then

```math
\mathcal Lp\ge\left(e^{-a}(1-\beta)^{1-\beta}\gamma^{-\gamma}\right)^N\mathrm{cap}(p).
```

Indeed $`p`$ has nonnegative coefficients by Cauchy–Binet, is affine in each $`y_i`$, and is real stable (nonvanishing when all variables have positive imaginary part) by positivity of the imaginary part of the matrix. Identify a pair with a variable $`s`$, apply $`1+\partial_s`$, then set $`s=0`$. This retains stability by the logarithmic derivative, whose imaginary part is strictly negative in the upper half-plane for a nonconstant polynomial with all roots in the closed lower half-plane. Real specialization follows by Hurwitz's theorem. The positive constant term persists.

At positive values of the other variables write the pair polynomial as $`g(x)+yh(x)`$. The polynomial $`g`$ has only nonpositive real zeros. In the upper half-plane $`\Im(h/g)\le0`$, since otherwise $`y=-g/h`$ would violate stability. Thus $`h/g`$ is nonincreasing on the positive axis by its boundary derivative. Both $`g,h`$ are bounded for $`x\ge0`$ by their values at zero times $`\exp(xg'(0)/g(0))`$. Minimizing in $`y`$ and choosing $`x=a g(0)/g'(0)`$ gives

```math
\begin{aligned}
\inf_{x,y>0}\frac{g(x)+yh(x)}{x^a y^\beta}
&\le\frac{e^a g(0)^\gamma g'(0)^a h(0)^\beta}
{(1-\beta)^{1-\beta}\beta^\beta a^a}\\
&\le\frac{e^a\gamma^\gamma}{(1-\beta)^{1-\beta}}
(g(0)+g'(0)+h(0)).
\end{aligned}
```

The last step is weighted AM–GM. An absent variable makes the infimum zero, and vanishing coefficients can also be handled by translating both variables by a small positive constant, which only increases the infimum. Infimizing over remaining variables and iterating proves the coefficient inequality.

**Tilting the rows.** Fix the diagonal of $`X`$ and use the product $`P=\prod_iP_i`$ of the off-diagonal row laws. Set

```math
B=NvL+\sum_i|X_{ii}|^2+\left|\sum_i X_{ii}\right|,\quad
F_i=\sum_{j\ne i}(|X_{ij}|^2-s_{ij}),\quad
\psi(f)=\min(f^2,|f|).
```

Here $`F_i\ge-1`$. Bernstein's bound with summands bounded by $`v`$ and total variance at most $`v`$ gives

```math
\log\mathbb E_{P_i}e^{\lambda F_i}\le C\lambda^2v
\quad(|\lambda|v\le c),\qquad
\mathbb E_{P_i}e^{\psi(F_i)/(Cv)}\le2
```

by integrating the two-sided tail. Use $`d\mu(u)=\pi^{-N}d^{2N}u`$ on $`\mathbb C^N`$. Gaussian integration gives

```math
\begin{aligned}
\mathbb E_P Z_t^{-1}&=\int e^{-t^2\|u\|^2}\mathbb E_P e^{-\|Yu\|^2}\,d\mu(u),\\
\int e^{-t^2\|u\|^2}\mathbb E_P[e^{-\|Yu\|^2-a\sum_iF_i}Z_t]\,d\mu(u)
&=\mathbb E_P e^{-a\sum_i F_i}\le e^{CNv}.
\end{aligned}
```

For fixed $`u`$ put $`\phi_i=\mathbb E_{P_i} e^{-|Y_i u|^2}`$ for row $`Y_i`$, and tilt $`P_i`$ by $`e^{-|Y_i u|^2}/\phi_i`$ to obtain $`Q_i`$. Where $`\prod_i\phi_i< e^{-C_0 NL}`$ the first integral contributes at most $`t^{-2N}e^{-C_0 NL}\le e^{-N}`$ for large enough $`C_0`$. Else the sum of the entropies $`h_i=D_{\rm KL}(Q_i\Vert P_i)`$ is at most $`C_0 NL`$. With $`Q=\prod_iQ_i`$, it remains to prove on this region

```math
\log\mathbb E_Q[e^{-a\sum_i F_i}Z_t]\ge N(q-1)-CBL.
```

Indeed comparison of the two integrals then gives the conditional inverse bound.

Tilt $`Q_i`$ once more by $`e^{-aF_i}/Z_i'`$ with $`Z_i'=\mathbb E_{Q_i}e^{-aF_i}`$, obtaining $`Q_i'`$ and product $`Q'`$. Jensen gives $`\sum_i\log Z_i'\ge-a\sum_i\mathbb E_{Q_i}F_i`$. Put $`b_i=\mathbb E_{Q_i}\psi(F_i)`$. The entropy variational bound gives $`\sum_i b_i\le Cv\sum_i(h_i+1)\le CB`$. Call rows with $`b_i>1`$ bad. Their number and the sum of $`\mathbb E_{Q_i}|F_i|`$ over them are $`O(B)`$ since $`\mathbb E_{Q_i}|F_i|\le\sqrt{b_i}+b_i`$. On good rows $`Z_i'\ge e^{-2}`$, so $`dQ_i'/dQ_i\le e^3`$ and

```math
D_{\rm KL}(Q_i'\Vert P_i)\le C(h_i+1),\qquad
|\mathbb E_{Q_i'}F_i-\mathbb E_{Q_i}F_i|\le Cb_i .
```

The first uses $`\mathbb E_{Q_i}(\log(dQ_i/dP_i))_+\le h_i+1/e`$. The second follows by expanding the covariance with $`e^{-aF_i}`$ and using $`|e^{-af}-1|\le C\min(|f|,1)`$ for $`f\ge-1`$.

Let $`D_i=\mathrm{diag}(\sqrt{s_{ij}})_j`$. Apply the first tool on good off-diagonal rows under $`Q_i'`$ to write $`\mathbb E_{Q_i'}Y_i^*Y_i=m_i^*m_i+A_i^*A_i`$, where $`m_i`$ is the mean of $`Y_i`$ and column $`i`$ of $`A_i`$ is zero. On bad rows substitute $`m_i=-ze_i^*`$ and $`A_i=D_i`$, with $`e_i`$ the coordinate vector. We have

```math
\begin{aligned}
\|m_i\|^2+\|A_i\|_F^2&\le C,\\
\sum_i(\|m_i+ze_i^*\|^2+\|A_i-D_i\|_F^2)&\le CB,\qquad
\left|\sum_i(m_i e_i+z)\right|\le CB,\\
\sum_i(\|A_i\|_F^2-1)&=\sum_i\mathbb E_{Q_i}F_i+O(B).
\end{aligned}
```

Indeed the off-diagonal second moment on a good row is $`1-s_{ii}+\mathbb E_{Q_i'}F_i`$. Subtracting squared off-diagonal means costs $`O(B)`$ in total by the entropy factor bound, as does the missing diagonal variance $`\sum_i s_{ii}`$. Omitting bad diagonal entries in the trace costs at most $`\sqrt{\#\mathrm{bad}\sum_i|X_{ii}|^2}`$.

**Using part of the regularization.** Put $`\rho=t^4`$, $`\tau_0=t^2-\rho`$. Stack $`m_i`$ into $`M_0`$ and choose a unitary polar factor $`U_*`$ of $`M_0`$ with rows $`u_i`$. Let $`M=\sqrt{1-\rho}(M_0+(\rho/2)U_*)`$ have rows $`m_i'`$. Then $`\sigma_{\min}(M)\ge\rho/3`$ for large $`N`$, and changing each row by $`O(\rho)`$ preserves the preceding bounds. Completing the square gives $`(m_i')^*m_i'\preceq m_i^*m_i+(\rho/4)u_i^*u_i`$. Put

```math
C_i=A_i^*A_i+\rho I/(4N),\qquad
R_i=\frac\rho4(I/N+D_i^2+e_ie_i^*+u_i^*u_i).
```

Column sums give $`\sum_i R_i=\rho I`$. Then

```math
\mathbb E_{Q_i'}Y_i^*Y_i+R_i\succeq
\lambda_i(C_i+(m_i')^*m_i'),\qquad
\lambda_i=\begin{cases}1&\text{good},\\\rho/4&\text{bad}.\end{cases}
```

On bad rows $`R_i`$ alone suffices since $`q\le1`$. Use the coefficient inequality with rows $`m_i'`$ and matrices $`C_i`$. Expand $`\det(\tau_0 I+\sum_i z_i(Y_i^*Y_i+R_i))`$ at all $`z_i=1`$, where it equals $`Z_t`$. Keep only terms of degree at most one per variable. These coefficients are multilinear in the matrices present and monotone in positive semidefinite order by rank-one decomposition and Cauchy–Binet. Row independence under $`Q'`$ thus yields

```math
\mathbb E_{Q'}Z_t\ge(\prod_i\lambda_i)\mathcal Lp,\qquad
\sum_i\log\lambda_i\ge-CBL .
```

**Capacity estimate.** We show

```math
\log\mathrm{cap}(p)\ge
N\big(-a\log a+\gamma\log(\tau_0/\gamma)\big)
+a\sum_i\mathbb E_{Q_i}F_i-CBL.
```

Represent $`p(ax,y)=\det(V^*TV)`$. The rows of $`V`$ come in blocks with corresponding reference $`U`$ and scalar weights on the diagonal of $`T`$ as follows, padding $`D_i`$ as above:

```math
\begin{array}{ccc}
 V & U & T\\
\sqrt a\binom{A_i}{\sqrt{\rho/(4N)} I}&
\sqrt a\binom{D_i}{0}&x_i\\
m'_i&-ze_i^*&y_i\\
\sqrt\gamma I&\sqrt\gamma I&\tau_0/\gamma
\end{array}
```

Double stochasticity gives $`U^*U=I`$, with reference squared block norms $`a,\beta`$ for the first two types. For $`E=V-U`$ the preceding estimates and expansion of squared norms give

```math
\|E\|_F^2\le CB,\qquad
2\Re\mathop{\mathrm{tr}}\nolimits (U^*E)=a\sum_i\mathbb E_{Q_i}F_i+O(B).
```

The capacity infimum occurs at positive finite variables. Indeed put $`R=\tau_0+a\rho\sum_i x_i/(4N)`$. The determinant is at least $`\det(RI+M^*\mathrm{diag}(y)M)\ge c_*\prod_i(R+y_i)`$ by invertibility of $`M`$, with $`c_*>0`$ allowed to depend on the fixed matrices. After division by $`\prod_i y_i^\beta`$ and minimization in $`y`$, this lower bound is a positive constant times $`R^{(1-\beta)N}`$. This dominates $`\prod_i x_i^a`$ as $`\sum_i x_i\to\infty`$ since $`1-\beta>a`$. With bounded $`x`$, any variable tending to zero or any $`y_i`$ tending to infinity makes the quotient diverge.

At the minimum put $`J=(V^*TV)^{-1}`$. Logarithmic differentiation separately and in sum gives

```math
a=ax_i\mathop{\mathrm{tr}}\nolimits (JC_i),\qquad \tau_0\mathop{\mathrm{tr}}\nolimits J=N\gamma,
\qquad x_i\le4\tau_0/(\rho\gamma).
```

Also $`\|J\|\le1/\tau_0`$. These bounds are polynomial in $`N`$. For $`W_0=\tau_0I+a\sum_i x_i C_i`$, $`W_1=M^{-*}W_0M^{-1}`$, the row bounds and the least singular value of $`M`$ give $`\|W_1\|\le N^{O(1)}`$. Differentiation in $`y_i`$ gives

```math
\beta=y_i[(W_1+\mathrm{diag}(y))^{-1}]_{ii}
\ge y_i/((W_1)_{ii}+y_i).
```

Consequently all $`y_i`$ are polynomially bounded too.

For $`h>0`$ and complex numbers $`u,e`$ we have

```math
h|u+e|^2-(1+\log h)|u|^2\ge
2\Re(\bar u e)-C(1+\log_+h)|e|^2.
```

Indeed completing the square for $`h\ne1`$ leaves coefficient $`h-(h-1)^2/(h-1-\log h)`$, tending to zero at zero, to $`-1`$ at one and equal to $`1-\log h+o(1)`$ at infinity. The case $`h=1`$ is immediate. Rotate the columns of $`U,V,E`$ into an eigenbasis of $`J`$. Apply this inequality entrywise with $`h`$ the corresponding eigenvalue times its row weight in $`T`$. The positive log part is $`O(L)`$ by the polynomial bounds, so the total error is $`O(BL)`$. The sum of the first terms is $`\mathop{\mathrm{tr}}\nolimits (JV^*TV)=N`$, and the sum of the subtracted terms is

```math
N+\log\det J+a\sum_i\log x_i+\beta\sum_i\log y_i+
N\gamma\log(\tau_0/\gamma).
```

Since $`-\log\det J=\log p(ax,y)`$, the cross-term estimate and the rescaling $`x\mapsto ax`$ give precisely the capacity bound.

**Cancellation.** Combining coefficient and capacity inequalities, the deterministic contribution per row is

```math
-a+(1-\beta)\log(1-\beta)-a\log a+\gamma\log(\tau_0/\gamma^2)
=q-1+O_\tau(t)
```

since $`\gamma=t`$ and $`1-\beta`$ is bounded below. Hence

```math
\log\mathbb E_{Q'} Z_t\ge N(q-1)+a\sum_i\mathbb E_{Q_i}F_i-CBL .
```

Returning to $`Q`$ adds $`\sum_i\log Z_i'`$, canceling the linear sum by Jensen. The integral comparison proves $`\log\mathbb E_P Z_t^{-1}\le N(1-q)+CBL`$ after changing constants.

Finally $`\sum_i |X_{ii}|^2\le Nv`$. Each real projection of $`\sum_i X_{ii}`$ has log moment generating function bounded by $`CNv\lambda^2`$ by independence, centering and Hoeffding's lemma. Bounding the absolute value by the maximum of four signed sums of real and imaginary parts therefore gives $`\log\mathbb E e^{CBL}=O(NvL^2)`$. Averaging the conditional estimate proves the inverse bound and finishes the count.
