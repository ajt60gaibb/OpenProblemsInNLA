Reviewer: GPT 6.1 Sol
Verdict: correct.

The five specified transitions are valid. I found no counterexample or missing implication.
This verdict concerns the supplied proof, not novelty or the current literature.
The independent verdict and the sections below were written before reading the earlier review;
`independent-verdict.json` records the time and SHA-256 of that version.

The checked claim is for every finite order, complex positive definite A and B, t in [0,1],
and every unitarily invariant norm. The proof establishes the full catalog assertion, including
the two outer parameter intervals, and the stronger intermediate power-mean comparison.
Its positive semidefinite extension is correctly restricted to 0<t<1.
Status: checked written argument, with numerical evidence supporting the intermediate steps.
The computations alone are not a universal proof or a formal certificate.

Input: `MI-02.tex`, 414 lines, SHA-256
`059646ea0dc7808fc5bb19aaf78d6e4e79a33c15b5539a4d1dc6068044ebcbca`, at the path in the brief.
The catalog clone is at `a80a92e75fe1cc51c038c1cc9e572ef7860f09eb`;
its MI-02 README agrees byte for byte with that commit and has SHA-256
`5769cf6ddb8040cb2b868ad8c350103a94f91f14ed85ee0ccaff03a405f2b840`.
Everything was done locally. The proof, catalog, and earlier review were left unchanged.

## 1. Reduction, lines 127–145

For 0<r<1, substitute u=xv in the scalar integral to obtain

\[
\int_0^\infty u^{r-1}\frac{x}{u+x}\,du
=x^r\int_0^\infty\frac{v^{r-1}}{1+v}\,dv=x^r/c_r.
\]

At x=0 both sides are zero. Near zero the integrand is bounded by u^{r-1};
near infinity it is bounded by x u^{r-2}. Both are integrable in the stated range.
Diagonalization proves the matrix identity, including zero eigenvalues.

For 0<t<1/2 set q=1-t, r=t/q, P=A^q, Q=B^q, C=(P+Q)/2.
In the rational assertion replace P,Q,C by P/u,Q/u,C/u and multiply by u>0.
The resulting matrices are

\[
Y_u=\tfrac12[P(uI+P)^{-1}Q+Q(uI+Q)^{-1}P],\qquad
Z_u=C^2(uI+C)^{-1}.
\]

These expressions have the required order of factors: the inverses commute with their
own base matrix, and no commutation with the other input is used.
Integrating the matrices gives

\[
c_r\int_0^\infty u^{r-1}Y_u\,du
=\tfrac12(P^rQ+Q^rP)
=\tfrac12(A^tB^q+B^tA^q),
\quad
c_r\int_0^\infty u^{r-1}Z_u\,du=C^{1+r}.
\]

For the second identity multiply the power representation for C^r by C.
All matrix integrals converge in norm: the estimates above apply eigenvalue by eigenvalue,
and multiplication by a fixed finite matrix preserves integrability.

For each k, the triangle inequality for the Ky Fan norm on truncated integrals, followed
by norm convergence, gives

\[
\Big\|c_r\int u^{r-1}Y_u\,du\Big\|_{(k)}
\le c_r\int u^{r-1}\|Y_u\|_{(k)}\,du
\le c_r\int u^{r-1}\sum_{i=1}^k\frac{c_i^2}{u+c_i}\,du
=\sum_{i=1}^k c_i^{1+r}.
\]

Here c_i are the decreasing eigenvalues of C. The derivative
x(2u+x)/(u+x)^2 of x^2/(u+x) is nonnegative, so the same ordering works for every u.
This common order, rather than any general interchange of eigenvalues with integrals,
justifies the last equality. Also 1+r=(q+t)/q=1/q; consequently
C^{1+r}=((A^q+B^q)/2)^{1/q}, exactly the stated intermediate matrix.

For the operator convexity step, a positive definite Y satisfies

\[
\begin{pmatrix}Y&I\\I&Y^{-1}\end{pmatrix}
=\binom{Y^{1/2}}{Y^{-1/2}}
  (Y^{1/2}\ \ Y^{-1/2})\ge0.
\]

Averaging the blocks for Y_1,Y_2 and taking the Schur complement of
M=(Y_1+Y_2)/2 gives M^{-1} <= (Y_1^{-1}+Y_2^{-1})/2.
Apply this with Y_1=uI+P and Y_2=uI+Q. The identity
x^2/(u+x)=x-u+u^2/(u+x) then gives Z_u <= (P^2(uI+P)^{-1}+Q^2(uI+Q)^{-1})/2.
Integrating positive semidefinite differences yields
C^{1+r} <= (P^{1+r}+Q^{1+r})/2 = (A+B)/2.
The min-max principle implies the claimed eigenvalue and Ky Fan comparisons.

For fixed positive definite A,B, their powers, the power-mean expression, and singular
values depend continuously on t; thus t=1/2 follows by a limit from below.
Writing S_t=(A^tB^{1-t}+B^tA^{1-t})/2 gives S_t^*=S_{1-t}.
Singular values are unchanged by adjoints, and q=max(t,1-t) is unchanged by this replacement.
At t=0,1 both sides reduce to (A+B)/2. For 0<t<1, replacing A,B by A+epsilon I,B+epsilon I
and letting epsilon decrease to zero proves the positive semidefinite extension.
No continuity of x^0 at x=0 is invoked.

Numerical evidence: `check.py` checks the rescalings, power identities, rational convexity,
inverse blocks, adjoint identity, half-parameter limits, and positive semidefinite limits.
Weighted quadrature tests the power integral, its matrix version, the integrated triangle
inequality, and common-order integration separately (orders 1–3, r=0.15,0.5,0.85).
The integral identity residuals are at most 2.24e-15 after the documented scaling.
The 140-digit tests also check the rescaling and convexity for u from 1e-40 to 1e40.

## 2. Dilation and normalization, lines 147–179

U is a 2n-by-n matrix. Direct multiplication gives

\[
U^*U=(P+Q)/2=C,\quad
D=\tfrac12\begin{pmatrix}P&\sqrt P\sqrt Q\\\sqrt Q\sqrt P&Q\end{pmatrix},
\quad D+ZDZ=\begin{pmatrix}P&0\\0&Q\end{pmatrix}.
\]

The difference D-ZDZ has the two off-diagonal blocks shown in the proof.
Writing S=I+D+ZDZ, one obtains

\[
(D-ZDZ)U=\tfrac1{\sqrt2}\binom{\sqrt P\,Q}{\sqrt Q\,P},\qquad
U^*S^{-1}(D-ZDZ)U
=\tfrac12[f(P)Q+f(Q)P].
\]

This verifies the block identity without treating sqrt(P)sqrt(Q) as Hermitian.

Let r=rank U=rank C=rank D. The left polar factorization U=sqrt(D)V has
V a 2n-by-n partial isometry, with VV^*=Pi_range(D), V^*V=Pi_range(C).
The matrix X=sqrt(D)S^{-1}(D-ZDZ)sqrt(D) satisfies X=Pi_range(D) X Pi_range(D).
Therefore V^*XV is unitarily equivalent, on the r-dimensional initial space of V,
to X on its r-dimensional final space. All remaining blocks are zero.
It follows that the n-by-n matrix V^*XV and the 2n-by-2n matrix X have identical
nonzero singular values, with the required zero padding. This also covers r=0.
The positive matrices UU^* and U^*U have identical nonzero eigenvalues;
since d(0)=0 the same statement holds for d(D) and d(C).
Thus the reduction preserves every Ky Fan sum needed in the original dimension.

For the normalization, all functions of D commute. Specifically,

\[
L=\sqrt D H^{-1/2},\quad
L^2=\frac{D}{1+2D}=\frac{T}{1+T}=f(T),\quad
Hd(T)=\frac{D^2}{1+D}=d(D),\quad
\frac{I-T}{I+T}=\frac{I}{1+2D}=R.
\]

Since H+ZHZ=2S, Psi=sqrt(H)S^{-1}sqrt(H)-I and H-S=D-ZDZ.
It follows, keeping S^{-1} in its original position, that

\[
L\Psi LH=\sqrt D S^{-1}H\sqrt D-D
=\sqrt D S^{-1}(H-S)\sqrt D=X.
\]

There is no assumed commutation between S^{-1} and D. For the original positive definite
inputs r=n, but the argument correctly allows r<n for the stated rational inequality.

Numerical evidence: block identities, rectangular polar factors, initial/final projections,
support identities, singular-value padding, and d-spectrum padding are checked on 96 pairs,
including rank-deficient pairs. The normalized identities are checked on 54 D,Z systems,
with dilated order as large as 12. Common spectral square roots avoid inconsistent numerical
values on an exact kernel. The 140-digit check of X=LPsiLH has worst scaled residual 1.86e-127.

## 3. Sign symmetry and Lemma 3, lines 181–224

K=sqrt(H)ZH^{-1/2} is invertible and K^2=I. Write its polar decomposition K=V exp(-G).
Its inverse has polar decomposition
K^{-1}=V^*[V exp(G)V^*], whose bracket is positive definite.
Uniqueness, because K^{-1}=K, gives V=V^* and exp(-G)=V exp(G)V^*.
The Hermitian logarithm then gives VGV=-G. In particular V is a unitary involution,
and G has a spectrum symmetric about zero with multiplicities.

Direct multiplication gives KHK^*=H. Substituting the polar factors gives
VHV=exp(-G)H exp(-G); inversion gives VRV=exp(G)R exp(G).
Furthermore

\[
K^*K=H^{-1/2}ZHZH^{-1/2}=e^{-2G},\qquad
I+K^*K=H^{-1/2}(H+ZHZ)H^{-1/2}.
\]

Thus Psi=2(I+exp(-2G))^{-1}-I=tanh G, with the sign of G as printed.

For R_s=exp(sG)R exp(sG), differentiation gives dot(R_s)=GR_s+R_sG.
Differentiate the logarithm's resolvent integral using
dot((R_s+xI)^{-1})=-Q_x dot(R_s)Q_x. The compact s-interval keeps R_s uniformly
positive definite, and the differentiated integrand is uniformly O((1+x)^{-2}).
This justifies differentiation under the integral.

The identity R_s Q_x=I-xQ_x gives the following pointwise decomposition:

\[
Q_x(GR_s+R_sG)Q_x
=Q_xG+GQ_x-2xQ_xGQ_x
=(Q_x-xQ_x^2)G+G(Q_x-xQ_x^2)+x[Q_x,[Q_x,G]].
\]

In an eigenbasis of R_s, integral_0^infinity (Q_x-xQ_x^2) dx has eigenvalues
integral_0^infinity a/(a+x)^2 dx=1. Its contribution is exactly 2G.
The remainder is integrable: it is bounded near zero and decays at infinity.

For any Hermitian Q, in an eigenbasis of G,

\[
([Q,[Q,G]])_{ii}=2\sum_j(g_i-g_j)|Q_{ij}|^2.
\]

Multiplying by b(g_i), summing, and interchanging i,j in half the sum gives

\[
\operatorname{tr}b(G)[Q,[Q,G]]
=\sum_{i,j}(b(g_i)-b(g_j))(g_i-g_j)|Q_{ij}|^2\ge0.
\]

This is the positive sign needed in the proof. Monotonicity of b is sufficient here;
neither continuity nor differentiability of b is needed, because b(G) is fixed along the path.
After integration in s, the resulting lower bound is
tr b(G)(log R_1-log R) >= 2 tr b(G)G.
But log R_1=V(log R)V, and oddness gives Vb(G)V=-b(G).
Cyclicity makes the left side -2 tr b(G)log R, proving the printed Lemma 3.

Numerical evidence: both resolvent integrals are tested independently of finite differences;
the 2G term, double-commutator formula, trace sign, endpoint conjugacy, and integrated bound
are checked separately. The derivative integral residual is at most 6.74e-15,
the remainder residual at most 7.05e-15, and the finite-difference residual at most 1.81e-10.
High-precision polar/symmetry checks remain below 4.32e-123 in the stated scaled norms.

## 4. Lemma 5 and its trace inequality, lines 87–114 and 308–361

First check the auxiliary trace inequality rather than assuming it.
For positive definite D,E and p>=1 let
a=||D^{p/2}E^pD^{p/2}||_op and E'=a^{-1/p}E.
Then D^{p/2}(E')^pD^{p/2}<=I, so congruence gives (E')^p<=D^{-p}.
The power 1/p preserves positive order. For p>1 this follows from the integral in step 1:
X<=Y implies (uI+X)^{-1}>=(uI+Y)^{-1}, hence
X(uI+X)^{-1}<=Y(uI+Y)^{-1}; integrate against a positive measure.
For p=1 order preservation is immediate. Consequently E'<=D^{-1} and
||D^{1/2}ED^{1/2}||_op^p<=a.

Apply the same statement to each exterior power. Exterior powers preserve products,
adjoints, and positive powers; diagonalization shows that their largest eigenvalue is
the corresponding initial product. Therefore

\[
p\sum_{i=1}^k\log\lambda_i(D^{1/2}ED^{1/2})
\le\sum_{i=1}^k\log\lambda_i(D^{p/2}E^pD^{p/2})
\]

for every k. Applying the increasing convex exponential to this weak majorization
gives the trace power inequality. Its right side expands as

\[
\operatorname{tr}D^pE^p
=\sum_{i,j}|\langle u_i,v_j\rangle|^2 d_i^p e_j^p.
\]

Positive definite approximation handles zero eigenvalues for a single power.
One can then sum the nonnegative powers whenever all arguments lie in their convergence interval.
The same exterior-power/log-majorization argument also verifies the product Ky Fan bound
used in step 5; regularization removes zero singular values there.

For the specified phi, the rational part of phi' is 1+3v/(1-2v), with nonnegative coefficients.
The other part is 2 sqrt(v) sum_m 2^m S_m v^m, where
S_m=sum_{j=0}^m binom(1/2,j)8^{-j}. Since |binom(1/2,j)|<=1,
S_m >= 1-sum_{j>=1}8^{-j}=6/7>0.
Integrating yields powers v^{m+1} and v^{m+3/2}, all of exponent at least one,
with nonnegative coefficients. Both series converge uniformly on every [0,a], a<1/2.
This is exactly the class required by the trace inequality; fractional exponents are allowed.

For D=L^2 and E=max(|Psi|,theta I), ||D||_op<1/2 and ||E||_op<1.
Thus ||D||_op ||E||_op<1/2 for every fixed theta<1, including theta=0.
Both the sandwich spectrum and every product d_i e_j lie in a common closed interval
[0,a] with a<1/2. There is no application of the series at its singular endpoint.

With x_i eigenvalues of T and g_j eigenvalues of G, the overlaps p_ij are doubly stochastic.
Since L^2=f(T), the trace inequality bounds the raised trace difference by

\[
\sum_{i,j}p_{ij}\{\varphi(f(x_i)\max(\rho_j,\theta))
-\varphi(f(x_i)\max(x_i,\theta))\},\quad \rho_j=|\tanh g_j|.
\]

If rho_j<=theta, monotonicity of phi makes the braces nonpositive.
If rho_j>theta, max(x_i,theta)>=x_i, so the braces are at most F_rho_j(x_i).
There is no omitted contribution at rho_j=theta: it belongs to the first case.
For retained positive g_j, Lemma 4 gives
beta(rho_j)(2g_j+<v_j,log R v_j>); for retained negative g_j it gives
-beta(rho_j)<v_j,log R v_j>. These follow from
omega(rho_j)=2|g_j|, log R=-omega(T), and sum_i p_ij=1.

The printed b is odd and nondecreasing. On g>=0 its value is zero until the strict
cutoff, then beta(tanh g), an increasing nonnegative function; odd reflection is
nondecreasing on the negative half-axis as well. At the jump the stipulated value is zero
on both corresponding boundary points, which preserves monotonicity and oddness.
The retained positive eigenvalues pair, with equal multiplicity, with retained negative ones.
Each pair contributes 2 beta(rho)g to tr b(G)G, exactly the positive-eigenvalue term in the proof.
The logarithmic terms are tr b(G)log R. Lemma 3 makes their total nonpositive.
Thus Lemma 5 follows, including zero eigenvalues and equality at the cutoff.

Numerical evidence: the normalized power premise, congruence, root-order implication,
exterior products, trace powers at p=1,1.125,1.5,2,3.25, basis expansion, phi trace bound,
discarded cases, F substitution, sign-specific bounds, pairing, and raised trace comparison
are all tested separately. There are 432 raised trace/cutoff cases in binary64 and 48 at 140 digits.
The high-precision raised trace violation is at most 4.63e-140 (rounding at equality).
See the numerical qualifications below for discontinuous step functions.

## Scalar Lemma 4, lines 248–306: exact whole-range check

This section supplies a written sign analysis backed by exact SymPy identities in
`scalar-output.txt`, rather than inferring a universal bound from a mesh.

The inverse of d(x)=x^2/(1+x), x>=0, is
z(v)=(v+sqrt(v(v+4)))/2. Substitution gives
sqrt(d(x)(d(x)+4))=x(x+2)/(1+x), and hence phi'(d(x))=(1+x)/(1-x).
In particular phi is increasing. Also

\[
\varphi''(d(x))=\frac{2(1+x)^2}{x(x+2)(1-x)^2}>0\quad(0<x<1),
\]

and phi'(0)=1 by continuity, so phi is convex on its entire domain.
An independently useful primitive is

\[
\varphi(d(x))=-x-\tfrac32\log(1-x)-\tfrac12\log(1+x).
\]

Its derivative is phi'(d(x))d'(x), and it vanishes at zero.
This formula is used for numerical evaluation, not as an extra assumption.

For fixed s>=0, y -> y phi'(sy) is increasing wherever defined:
its derivative is phi'(sy)+sy phi''(sy)>=0 (use continuity at zero).
Since f increases, f(x)phi'(sf(x)) <= f(s)phi'(d(s))=s/(1-s)
when s>=x, with the reverse inequality when s<=x.
For either orientation of the integral from x to rho, this proves
F_rho(x)<=integral_x^rho beta(s)omega'(s) ds.
If x<=rho use beta(s)<=beta(rho) on the interval; if x>rho reverse the integral
and use beta(s)>=beta(rho). Both give the first scalar inequality.

For the second inequality, x=0 or rho=0 is immediate; when x>=rho, F_rho(x)<=0.
It remains to consider 0<x<rho<1. Put a=d(x), b=rho f(x) and
v=sqrt(b(b+4))/(1+b). Since the numerator of phi' increases and 1/(1-2s) is convex,
integration against its chord gives

\[
F_\rho(x)\le(b-a)(1+b)(1+v)\tfrac12[(1-2a)^{-1}+(1-2b)^{-1}].
\]

For fixed a this bound's factor (1+b)[(1-2a)^{-1}+(1-2b)^{-1}]/2 increases in b.
Use b<=x/(1+x), 1-2a=(1-x)(1+2x)/(1+x), and b-a=x(rho-x)/(1+x).
At b=x/(1+x) that factor equals (1+x)/(1-x) exactly. This proves the next displayed
bound F_rho(x)<=x(rho-x)(1+v)/(1-x), without reversing an inequality.

Now put u=x/rho. The remaining estimate is
v<=rho+(1-rho^2)u/(1-u). Its full case split is valid:

1. If rho<=2/3, then v<=2sqrt(b)<=2rho sqrt(u).
   The first inequality follows on squaring from
   4b-v^2=b^2(4b+7)/(1+b)^2>=0. If u<=1/4 the bound is <=rho.
   If u>1/4, use 2sqrt(u)<=1+u and
   rho(1-u)<=1/2<=1-rho^2. These give rho u<=(1-rho^2)u/(1-u), as required.
2. If rho>=2/3 and u>=1/(2+rho), the proposed right side is at least one:
   it equals one at that threshold and increases in u. Also v<=1 since b<1/2.
3. In the remaining case b<=rho^2/(2+2rho). The identity
   v^2=1-(1-2b)/(1+b)^2 has derivative 2(2-b)/(1+b)^3>0.
   Therefore v^2/rho^2 <= (rho^2+8rho+8)/(rho^2+2rho+2)^2 <=1.
   For the last inequality the denominator minus the numerator is
   P(rho)=rho^4+4rho^3+7rho^2-4. It is 40/81 at rho=2/3, and
   P'(rho)=2rho(2rho^2+6rho+7)>0. Thus v<=rho already suffices.

Multiplying the resulting v bound by rho-x>0 gives exactly
(rho-x)(1+v)<=rho(1+rho)(1-x). Consequently
F_rho(x)<=x rho(1+rho)<=beta(rho)omega(x).
The last step follows from omega(0)=0 and (omega(x)-2x)'=2x^2/(1-x^2)>=0.
These arguments cover all 0<=x,rho<1, including rho=2/3 and the u boundaries.

Numerical evidence: `scalar_check.py` performs 22,498 scalar checks at 90 digits,
including values within 1e-40 of zero and one and all the displayed intermediate bounds.
The maximum positive residual in the two F inequalities is 1.85e-51 at an equality
near the singular endpoint. The positive series is checked through 4,000 terms at each
of five arguments; at v=0.49 the truncation residual is 1.45e-37.
Independent quadrature agrees with the closed primitive to 5.90e-90.
The full-range conclusion follows from the exact identities and sign analysis above.

## 5. Positive parts, supporting lines, and Ky Fan sums, lines 363–413

Let lambda_i(W), lambda_i(A_theta), lambda_i(W_theta) be decreasing eigenvalues,
and apply increasing phi to each. From W_theta>=W,A_theta and the min-max principle,
the resulting numbers z_i dominate both w_i and a_i, respectively. For scalars z>=a,

\[
(w-m)_+\le(z-m)_+\le(a-m)_++z-a\quad\text{whenever }w\le z.
\]

Summing gives the first trace inequality at lines 375–377. This uses eigenvalue order;
it does not require phi to be operator monotone. Lemma 5 gives the next inequality.

To check the final equality, evaluate in the common eigenbasis of T and L^2.
If x>=theta, the arguments theta f(x) and d(x)=x f(x) both exceed or equal d(theta),
and the scalar contribution is
phi(theta f(x))-m + phi(d(x))-phi(theta f(x)) = phi(d(x))-m.
If x<=theta, both theta f(x) and d(x) are at most d(theta), the positive part vanishes,
and max(x,theta)=theta makes the remaining difference zero. Equality also holds at x=theta.

The map d is continuous and strictly increasing from [0,1) onto [0,1/2).
Its explicit inverse z(v) was given above. Phi is continuous and strictly increasing,
and the primitive shows phi(d(theta)) tends to infinity as theta tends to one.
Thus m=phi(d(theta)) covers every nonnegative cutoff.
Negative cutoffs need only the total trace inequality (theta=0), because phi(W),phi(W0)>=0.
Equivalently, the minimizing cutoff for each initial sum is its kth eigenvalue, which is
nonnegative and covered. Hence the positive-part criterion proves the stated weak majorization
of the eigenvalues of phi(W) and phi(W0). There is no gap in the cutoff coverage.

The positive-part criterion itself follows from
sum_i(u_i-a)_+=max_j(sum_{i<=j}u_i-ja) and
sum_{i<=k}u_i=min_a(ka+sum_i(u_i-a)_+); equality in the second formula holds at a=u_k.

In decreasing order, H and W0=d(T) have their eigenvalues paired by the same increasing
functions of D. Thus phi'(w_i^0)=h_i, including phi'(0)=1 when D has a kernel.
The scalar supporting line for convex phi gives

\[
h_i(w_i-w_i^0)\le\varphi(w_i)-\varphi(w_i^0).
\]

Because phi increases, the lists phi(w_i) and phi(w_i^0) are already decreasing.
Summing the supporting inequalities to k and using their weak majorization proves
sum_{i<=k}h_i w_i <= sum_{i<=k}h_i w_i^0.
Negative differences cause no reversal here; h_i is exactly the supporting derivative.

For M=LPsiL, congruence of -|Psi|<=Psi<=|Psi| gives -W<=M<=W.
Take orthonormal eigenvectors e_i of Hermitian M for its k largest absolute eigenvalues.
The appropriate signed inequality gives |mu_i|<=<e_i,W e_i>.
Sum and use the variational principle for the trace of a rank-k compression of W.
This proves s(M) weakly majorized by lambda(W), even when the eigenvalues of M have mixed signs.

The product bound gives ||MH||_(k)<=sum_{i<=k}h_i s_i(M).
For decreasing nonnegative h_i, write a_i=s_i(M)-w_i and S_j=sum_{i<=j}a_i<=0.
Then the exact summation-by-parts identity is

\[
\sum_{i=1}^k h_i a_i=h_k S_k+\sum_{j=1}^{k-1}(h_j-h_{j+1})S_j\le0.
\]

Combine this with the supporting-line bound. Finally h_i w_i^0 are the decreasing
eigenvalues of Hd(T)=d(D): both factors are nonnegative increasing functions of D,
so their product preserves that common order. The chain at lines 405–409 follows for every k.
By the dilation and integration above, it proves the theorem as stated.

For completeness, weak singular-value majorization gives every unitarily invariant norm:
the associated symmetric gauge norm has a dual invariant under signs and permutations.
For a nonnegative decreasing input one may maximize the dual pairing over nonnegative
decreasing dual vectors, by sign changes and rearrangement. The same summation-by-parts
identity makes each such pairing respect weak majorization. Taking the maximum and using
the singular value decomposition proves the norm conclusion.

Numerical evidence: each of the three positive-part transitions, cutoff inversion,
phi-majorization, derivative matching, individual supporting lines, every initial sum,
both Loewner bounds for M, its singular-value comparison, the product inequality,
the exact summation-by-parts identity, and the final common-order equality are tested separately.
At 140 digits, the worst positive-part equality residual is 7.01e-109 for very large inputs;
the phi-majorization violation is at most 1.18e-139. No failing Ky Fan sum was found.

## Numerical record and limitations

`check.py` uses seed 2026121502. Its 132 saved input cases include 96 A,B pairs of orders 1–6,
24 arbitrary D/involution systems, and 12 additional exterior-power/continuity inputs.
The pair families are random complex, near singular, repeated spectrum, commuting,
nearly equal, rank deficient, zero, and separated scales. Eleven t values include 0,1,
1e-8, 1-1e-8, 1/2, and 1/2 +/- 1e-8. Dilations reach order 12.
`inputs.json` stores round-trip real and imaginary floating-point entries.
The summary contains 101 check families and 20,783 checks; a check can compare several
eigenvalues or all initial sums at once. Raw output: `numerical-output.txt`.

There are four binary64 diagnostics above 1e-9: rescaling on a near kernel (3.83e-8),
the rational convexity difference on a near kernel (2.37e-7), cancellation in
C-uI+u^2(uI+C)^{-1} (4.11e-8), and derivative matching after square-root amplification
of a tiny spurious eigenvalue of W0 (3.03e-9). These are floating-point conditioning limits,
not failures of the exact statements; the written identities prove the relevant steps.
The corresponding 140-digit families have residuals below 1.09e-101 (rescaling/cancellation),
1.32e-141 (convexity), and 4.68e-109 (scalar spectral matching).
Floating matrices specified with zero eigenvalues are positive semidefinite up to rounding;
the high-precision inputs separately use the explicit positive congruences described next.

The initial raw output is retained as `numerical-output-initial.txt` and
`numerical-results-initial.json`. It illustrates a separate discontinuity hazard:
setting theta to a numerically computed member of a symmetric pair can retain only one
partner, because the computed |tanh(g)| values differ in their last digits. The resulting
computed b(G) is not odd and is outside Lemma 3's hypotheses. Apparent step-lemma violations
as large as 0.394 are therefore not counterexamples to Lemma 3 or the proof.
The final script records 110 unresolved cutoffs explicitly and omits only their
discontinuous b-pairing tests; it still tests their continuous raised-trace and positive-part
inequalities. It checks the b argument at the 322 separated cutoffs.

`high_precision.py` uses 140 decimal digits on 16 cases of orders 1,2,3,6, with dilations
up to order 12, and records 887 checks. Its input specification uses rational skew-Hermitian
Cayley matrices U=(I-S)(I+S)^{-1} and A=U diag(a_i)U^*, so positivity is specified mathematically.
The cases have smallest eigenvalue 1e-60, largest eigenvalue 1e25, repeated spectra, or exact kernels.
It includes t within 1e-30 of 0,1/2,1, and u in [1e-40,1e40].
Numerically unresolved exact kernel eigenvalues below 1e-115 are set to zero;
genuine specified positive input eigenvalues are above that threshold.
Inputs and precision are recorded in `high-precision-results.json`;
raw output is `high-precision-output.txt`.

The exact discontinuous boundary is checked separately with
H=diag(9,1), Z=[[0,1],[1,0]], G=diag(log 3,-log 3), R=diag(1/9,1).
Here |tanh G|=(4/5)I exactly. At theta=4/5 both partners are excluded by the strict cutoff;
just below it both are retained. Pairing and Lemma 3 hold with equality in both cases.
The script uses the exact rational value 4/5 for that boundary decision, avoiding an
eigensolver-dependent test of equality. This agrees with the written oddness argument.

`scalar_check.py` saves exact algebra in `scalar-output.txt` and `scalar-results.json`.
The script versions, all settings, and floating-point scaling conventions are recorded in the outputs.
None of these computations claims a supremum or replaces the written full-range arguments.

To reproduce, from this folder run each command with
`PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1` prefixed:

```
python3 check.py > numerical-output.txt 2>&1
python3 scalar_check.py > scalar-output.txt 2>&1
python3 high_precision.py > high-precision-output.txt 2>&1
```

## Comparison with the earlier review, read after the independent verdict

I then read `nla-blind-20261214-0656/MI-02/review.md`, its README, and `review-details.txt`.
The earlier source has the same SHA-256 as this audit's source.
Its verdict is "proved by the written argument," with no scope mismatch or needed repair.
There is no disagreement on the verdict or on any of the five targeted transitions.

The 37-line referee report is accompanied by substantial line-by-line derivations in
`review-details.txt`; it is not merely an unsupported short endorsement.
Those derivations independently reach the same block identity, support-space argument,
double-commutator sign, scalar case split, odd step weight, and supporting-line argument.

The earlier reviewer suggests explicitly choosing theta=lambda_k(T) at line 389.
That is a valid direct choice: m is then the kth eigenvalue of phi(W0), and
km+tr(phi(W0)-mI)_+ is its top-k sum, including ties and zeros.
My independent route instead verifies coverage of every nonnegative cutoff, with the
negative cutoffs reduced to the trace inequality. These are two valid explanations
of the existing text, not competing conclusions or a repair.

This audit adds recorded numerical checks of the individual intermediate statements,
high-precision tests, exact scalar algebra, the closed primitive for phi, and an explicit
diagnosis of numerical cutoff splitting. The earlier review does not report comparable
computational stress tests. Both reviews conclude that the theorem proves the full
catalog question and the stronger intermediate power-mean statement.

Completion check: `python3 tools/check_repo.py` was run and its full output is in `repo-check.txt`.
It exits 1 on rule violations elsewhere in the existing repository, with no finding in `mi02-check/`.
Those other files were left untouched. `validation.json` records environment versions, file hashes,
the preserved independent-report prefix, and the completed check runs.
