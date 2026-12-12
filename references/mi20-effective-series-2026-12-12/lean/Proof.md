# MI-20 · From finite matrix orders to an effective series

This note follows the Lean development of the dimension-independent Lee constant for complex matrices, $m\ge 2$ and $1<p<2$. It covers the reduction to positive pairs, the order estimate and the rational-tuple series. The links point to the definitions and proofs behind each step.

## 1. The constant and the two error estimates

For an $m$-tuple $A$ of complex $N\times N$ matrices, write

$$
 |A_i|=(A_i^*A_i)^{1/2},\qquad
 \|B\|_p=(\operatorname{tr}|B|^p)^{1/p},\qquad
 R_p(A)=\frac{\|\sum_i A_i\|_p}{\|\sum_i |A_i|\|_p}.
$$

Let $c_N$ be the supremum of $R_p$ in order $N$ and $C=C_p(m)=\sup_{N\ge1}c_N$. The [original domain](Lee/MI20.lean) requires $\sum_i|A_i|\ne0$. In finite sums we use $R_p(0)=0$. This convention agrees with division in Lean and does not change the supremum, since taking one nonzero summand gives ratio one. The traces here are unnormalized. Eigenvalue counts below use the stated divisors.

The two estimates in [Unrestricted.lean](Lee/Unrestricted.lean), `Lee.logarithmic` and `Lee.effective_series`, lead to [`Lee.solution`](Lee.lean). The first controls the effect of allowing larger matrices,

$$
 0\le C^p-c_N^p\le \frac{10^{12}m^2}{\log N}\qquad(N\ge2).
 \tag{1}
$$

The second controls one finite sum $T_j$ at each index $j\ge0$. Put $\varepsilon_j=2^{-j-2}$ and $N_j=\lceil\exp(10^{12}m^2/\varepsilon_j)\rceil+2$. The sum $T_j$, called `Lee.approximant`, uses a finite grid of tuples of order $N_j$ as specified in §10. The resulting enclosures and series are

$$
 \begin{aligned}
 0&\le C-T_j\le3\varepsilon_j,\\
 C&=T_0+\sum_{j=0}^\infty(T_{j+1}-T_j),\qquad
 \sum_{j=0}^\infty|T_{j+1}-T_j|<\infty .
 \end{aligned}
 \tag{2}
$$

The term uses only $m,p,j$. The prescribed orders make the formula expensive even at low accuracy. Its role is to give a finite expression with a uniform error bound.

For the main step in (1), start at [`Lee.Cert.traceExtension`](Lee/Unrestricted.lean). It combines four propositions defined in [Localize.lean](Lee/Localize.lean).

| Proposition | Mathematical role | Where to follow it |
|---|---|---|
| `ToBlock` | Convert a positive pair to a Hermitian block while preserving the numerator. | [`Lee.Fore.toBlock`](Lee/ForeOrbit.lean), §4 |
| `FromBlock` | Convert a block back at the same underlying order. | [`Lee.Cert.fromBlock`](Lee/BackOrbit.lean), §4 |
| `ThreeTraces` | Approximate three traces simultaneously with a cost proportional to order times radius to the power $p$. | [`threeTraces_of_pencil`](Lee/RateCore.lean), §§5–7 |
| `Bands` | Replace that cost by one proportional to a trace, allowing highly unequal spectral scales. | [`Lee.Cert.bands`](Lee/BandProof.lean), §8 |

An error per eigenvalue alone gives little information if the matrix has many very small eigenvalues. The decomposition in §8 bounds the total error in terms of the denominator of the original ratio.

## 2. Positive pairs and finite amplification

For Hermitian $Q$ put $Q_\pm=(|Q|\pm Q)/2$. For positive semidefinite $X,Y$, set $b=m-1$ and define

$$
 F(X,Y)=\operatorname{tr}(Y^{1/2}XY^{1/2})^{p/2},\qquad
 g(Q)=b^{1-p}\operatorname{tr}Q_+^p-\operatorname{tr}Q_-^p.
$$

A pair is feasible if $g(X-Y)\le0$. The [positive-pair reduction](Lee/PairResult.lean), `Lee.Pair.reduction`, reads

$$
 C^p=\sup_{\substack{X,Y\ge0,\ Y\ne0\\g(X-Y)\le0}}
       \frac{F(X,Y)}{\operatorname{tr}Y^p}
 \tag{3}
$$

over all finite orders. Several changes of order occur in this reduction. Their sizes matter when we use (3) quantitatively.

### The spectral inequality for a tuple

Write $A_i=U_iB_i$ with $U_i$ unitary and $B_i=|A_i|$. The [block rows](Lee/NeutralRows.lean) $V=[U_iB_i^{1/2}]_i$, $W=[B_i^{1/2}]_i$ give $X=V^*V$, $Y=W^*W$ of order $mN$. By the [row product identities](Lee/RowFidelity.lean),

$$
 F(X,Y)=\|VW^*\|_p^p=\|\textstyle\sum_i A_i\|_p^p,\qquad
 \operatorname{tr}Y^p=\|WW^*\|_p^p=\|\textstyle\sum_i B_i\|_p^p.
$$

The difference $Q=X-Y$ is *neutral* in the sense of [`IsNeutral`](Lee/Neutral.lean). There are mutually orthogonal projections $E_i$ with sum $I$ and $E_iQE_i=0$. Conversely, for any pair with neutral difference, [take](Lee/NeutralReverse.lean) $A_i=X^{1/2}E_iY^{1/2}$. Its modulus is $Y^{1/2}E_iY^{1/2}$, as is seen by squaring. This recovers the two traces.

To derive feasibility, take the spectral projection $P$ of $Q$ above $bt$ for $t\ge0$. Project onto the [span](Lee/SpanBound.lean) of $E_i\operatorname{ran}P$ for all $i$, and call that projection $R$. It contains $P$, has rank at most $m\operatorname{rank}P$, and commutes with the $E_i$. Hence $\operatorname{tr}QR=0$. Testing $-Q-tI$ against $R-P$ in the [variational formula for the positive trace](Lee/ProjectionMax.lean) yields

$$
 \operatorname{tr}(Q-btI)_+\le \operatorname{tr}(-Q-tI)_+ .
$$

[Integration](Lee/StopLoss.lean) against $t^{p-2}$ gives $g(Q)\le0$ by the scalar identity $\int_0^\infty t^{p-2}(x-t)_+\,dt=x_+^p/(p(p-1))$. This is the implication used by [`from_tuple`](Lee/Feasible.lean).

### Matching unequal lists of eigenvalues

The [model](Lee/Model.lean) records an order bound, the strictly positive spectra of $Q_+$ and $Q_-$ with multiplicities, and the two objective traces $u=F(X,Y)$ and $v=\operatorname{tr}Y^p$. We can [balance](Lee/Feasible.lean) a feasible pair by adjoining $(x,0)$ where $x^p=-b^{p-1}g(Q)$. This leaves $u,v$ unchanged and makes $g=0$.

Let $\mathcal A$ contain $b$ copies of $\lambda/b$ for each positive eigenvalue $\lambda$ of $Q$, and let $\mathcal B$ contain the absolute values of its negative eigenvalues. Each list now has the same sum of $p$th powers. If the lists agree, each group $(ba,-a,\ldots,-a)$ is the spectrum of the [zero-diagonal matrix](Lee/GroupBlock.lean) $a(\mathbf1\mathbf1^*-I)$, where $\mathbf1$ is the all-ones vector of length $m$. Direct sums, zero eigenvalues and unitary conjugation then give [neutrality](Lee/Matched.lean). If both lists are empty the difference is zero.

For nonempty lists, use $\otimes$ for the list of all pairwise products. The key [layer identity](Lee/TaperList.lean) is

$$
 R_i=\mathcal A^{\otimes i}\otimes\mathcal B^{\otimes(L-1-i)},\qquad
 \mathcal A\otimes R_i=\mathcal B\otimes R_{i+1}\quad(0\le i<L-1).
$$

For (3) alone, [`balanced_bound`](Lee/Amplify.lean) uses $j+1$ equal layers. Take $b$ copies of the entire chain so that every unmatched negative eigenvalue occurs in groups of $b$. Each such group of $-a$ can then be completed by one positive eigenvalue $ba$. For each unmatched positive eigenvalue $\lambda$ add $b$ copies of $-\lambda/b$. The [two unmatched end lists](Lee/Chain.lean) are supplied by scalar pairs. After cancellation the extra denominator is at most one layer, since $\operatorname{tr}Q_-^p\le v$. At a sufficiently large explicit order $M$ this gives $(j+1)u\le c_M^p(j+2)v$. By [`finite_loss`](Lee/PairResult.lean) and $c_M^p\le\sqrt m$, the quotient $u/v$ for $v>0$ is at most $C^p+\sqrt m/(j+1)$. Send $j$ to infinity for the reverse inequality in (3).

For (1) we use the sharper quadratic dependence on the number of layers in [`Lee.Taper.transfer`](Lee/Taper.lean).

Take $L\ge2$, $a_i=i(L-i)$ and $w_i=a_i^{2/p}$ for $0\le i\le L$. Let $P$ be the projection onto the positive spectral subspace of the balanced difference. For $0\le i<L$, conjugate both matrices by

$$
 D_i=\sqrt{w_{i+1}}P+\sqrt{w_i}(I-P)
$$

and tensor both with $\operatorname{diag}R_i$. The [spectral split](Lee/PieceSpec.lean) scales the positive list by $w_{i+1}$ and the negative list by $w_i$. The layer identity matches these lists in adjacent summands of the direct sum, and $w_0=w_L=0$ removes the two ends. All tensor factors multiply the objective traces by the same positive scalar. [Assembly](Lee/Assemble.lean) cancels that scalar and bounds the order by $Lq(bq)^{L-1}$ if the balanced pair has order at most $q$.

Reversing the layers exchanges adjacent weights. For weights $a,c$ and their reversal, the sum of the two [numerators](Lee/NumMix.lean) is at least $2((a+c)/2)^p u$ by the Schatten triangle inequality and convexity. The sum of the two [denominators](Lee/DenMix.lean) is at most $(a^p+c^p)v$. For the latter bound, split $Y$ into $Y^{1/2}PY^{1/2}$ and $Y^{1/2}(I-P)Y^{1/2}$ and use [trace supermodularity](Lee/Supermod.lean), which follows from operator monotonicity of the $(p-1)$st power. Convexity of $x^{2/p}$ gives the [summed bounds](Lee/WeightSum.lean) with numerator factor $\sum_{i<L}((a_i+a_{i+1})/2)^2$ and denominator factor $\sum_{i<L}a_i^2$.

The [polynomial sums](Lee/Bump.lean) give the denominator factor $(L^5-L)/30$ and the difference between the two factors $(L^3-L)/12$. The relative loss is $5/(2(L^2+1))\le4/L^2$. Thus a feasible pair of order at most $q-1$ with $v>0$ satisfies

$$
 (1-4/L^2)\frac uv\le c_M^p
 \qquad\text{for every } M\ge Lq(bq)^{L-1}.
 \tag{4}
$$

## 3. One scalar test for all small pairs

Fix $0<e<1$. The order calculation uses the [parameters](Lee/PencilSize.lean)

$$
 \begin{aligned}
 K&=9m,& \nu&=\frac{e}{K(1+2K)},&
 h&=\left\lceil\frac{200}{\sqrt\nu}\right\rceil,\\
 \tau&=2^{-4h}\nu/2,& H_0&=\left\lceil(10^8/\tau)^2\right\rceil,&
 s_{\ast}&=2(10^6H_0)^{1000000}.
 \end{aligned}
$$

The order bounds $s_{\ast}$ and $2s_{\ast}$ correspond to [`Lee.Cert.small`](Lee/CertDefs.lean) and `Lee.Cost.block`. Set

$$
 L=\left\lceil 2\sqrt{K/e}\right\rceil,\qquad
 q=2s_{\ast}+2,\qquad M=(L+1)q(bq)^L,\qquad t=c_M^p+e.
$$

By [`transfer_size` and `depth_loss`](Lee/TaperSize.lean), $M$ suffices for (4) and $4K/L^2\le e$. The [interpolation bound](Lee/EndpointGap.lean) gives $1\le c_M^p\le C^p\le\sqrt m$, so $1\le t\le K$.

For any pair of order at most $2s_{\ast}$ put $c=g(X-Y)$. Appending the scalar pair $(0,d^{1/p})$, where $d>0$ and $d\ge c$, gives a feasible pair with traces $u,v+d$. Its quotient $u/(v+d)$ is at most $K$ by (3). Apply (4) and absorb its loss into $e$ to obtain $u\le t(v+d)$. Since this holds for every $d>\max(c,0)$, [`sample_bound`](Lee/CertSmall.lean) gives $u\le t(v+\max(c,0))$. This argument includes $v=0$.

For pairs of order at most $s_{\ast}$ there is a single $r\in[0,t]$ such that

$$
 F(X,Y)\le t\operatorname{tr}Y^p+r\,g(X-Y).
 \tag{5}
$$

Indeed $c>0$ imposes a lower bound $(u-tv)/c$ on $r$ and $c<0$ imposes an upper bound. Combine two samples with $c_1>0>c_2$ by multiplying their three traces by $-c_2$ and $c_1$, respectively, then adding. This is possible by scaling both matrices by the $1/p$ power of the multiplier and taking a direct sum. The new order is at most $2s_{\ast}$, and the total $c$ is zero. The bound just proved shows that each lower endpoint is at most each upper endpoint. The individual bounds handle $0,t$ and $c=0$. This is [scalar duality](Lee/CertDual.lean) in [`small_tests`](Lee/Direction.lean).

For the [`TraceExtension`](Lee/Direction.lean) step, fix any $t,r$ with $1\le t\le K$ and $0\le r\le t$. Assuming (5) through order $s_{\ast}$, we seek the following inequality in every order

$$
 F(X,Y)\le t\operatorname{tr}Y^p+r\,g(Q)
 +\frac{e}{m+1}\left(\operatorname{tr}Y^p+\operatorname{tr}|Q|^p\right),
 \qquad Q=X-Y .
 \tag{6}
$$

Keeping $t,r$ fixed is crucial. A linear combination of traces can be added across many bands even if the signs of $g$ differ.

## 4. Transfer at fixed difference

For $Q=Q^*$ and $Z\ge0$ of order $N$ put

$$
 H(Q,Z)=\begin{pmatrix}Q&Z\\ Z&0\end{pmatrix},\qquad
 V(Q,Z)=\bigl(\operatorname{tr}Z^p,\operatorname{tr}H(Q,Z)_-^p,g(Q)\bigr),\qquad
 S(Q,Z)=\operatorname{tr}(|Q|+Z)^p .
$$

The [two transfers](Lee/Localize.lean) keep $Q$ and the first trace fixed. Each bounds the second trace of the output by that of the input. The order $N$ refers to $X,Y,Q,Z$. Only $H$ has order $2N$.

### From pairs to blocks

In [`Lee.Fore.toBlock`](Lee/ForeOrbit.lean), start with $X,Y>0$ and $Q=X-Y$. For $\alpha>0$ [minimize](Lee/ForeMin.lean)

$$
 \operatorname{tr}S_0^p+\alpha\|R-S_0-Q\|_2^2
$$

over $R,S_0\ge0$ subject to equality of the characteristic polynomials of $RS_0$ and $XY$. The cost bounds $S_0$ and $R-S_0-Q$, so the closed sublevels are compact. The fixed nonzero determinant gives invertibility. [Comparison with the input](Lee/ForePenalty.lean) yields

$$
 \operatorname{tr}S_0^p\le\operatorname{tr}Y^p,\qquad
 \|R-S_0-Q\|_{\mathrm{op}}\le\sqrt{\operatorname{tr}Y^p/\alpha}.
$$

With $G=I+sJ$ for real $s$ near zero and arbitrary complex $J$, the variation $(G^{-1}RG^{-*},G^*S_0G)$ conjugates the product. Write $D=(2\alpha/p)(R-S_0-Q)$. The [one-sided variation](Lee/ForeVar.lean) uses a supporting tangent at the displaced positive matrix and continuity of the $(p-1)$st power to give

$$
 \operatorname{Re}\operatorname{tr}((RD+DS_0-S_0^p)J)\le0 .
$$

Take $J$ to be the adjoint of the residual. Then $RD+DS_0=S_0^p$. [Subtract its adjoint](Lee/ForeSylvester.lean) to obtain $[D,R-S_0]=0$. Multiplying the equation on the left by $S_0$ and its adjoint on the right by $S_0$ gives $DRS_0=S_0RD$. At any unit eigenvector $v$ of $D$ its eigenvalue is $v^*S_0^pv/(v^*(R+S_0)v)>0$. Thus $B=D^{1/2}RS_0D^{-1/2}$ is Hermitian with positive spectrum. Set $Z=B^{1/2}$. The [block determinant identity](Lee/BlockDet.lean) yields

$$
 \det(zI-H(R-S_0,Z))=\det(z^2I-z(R-S_0)-B)
 =\det(zI-R)\det(zI+S_0).
$$

The spectrum of $B$ gives $\operatorname{tr}Z^p=F(X,Y)$ and the negative block spectrum gives second trace $\operatorname{tr}S_0^p$. Let $\alpha\to\infty$. The difference tends to $Q$, and the fixed numerator bounds $Z$. A [subsequence argument](Lee/ForeClosure.lean) gives a block for $Q$. For semidefinite inputs apply the result to $X+\epsilon I,Y+\epsilon I$ and use the same closure argument as $\epsilon\downarrow0$.

### From blocks to pairs

In [`Lee.Cert.fromBlock`](Lee/BackOrbit.lean) first assume $Z>0$. Minimize $\operatorname{tr}H(Q,Z)_-^p$ by moving $Q$ on its compact unitary orbit. Use $Q$ for the minimizer and write $H=H(Q,Z)$, $P=H_+$, $N_-=H_-$, $M_0=N_-^{p-1}$, $Eu=(u,0)$ and $D=E^*M_0E$. Varying $Q$ by conjugation with $\exp(sJ)$ gives $\operatorname{tr}D[J,Q]=0$ for every skew-Hermitian $J$. Taking $J=DQ-QD$ gives $[D,Q]=0$. [Orbit stationarity](Lee/BackStationary.lean) uses scalar tangents in two eigenbases to justify the variation.

Here is the key invertibility argument in [BackGraph.lean](Lee/BackGraph.lean). If $Du=0$, positivity gives $M_0Eu=0$. For $v=(0,Z^{-1}u)$ we have $Hv=Eu$, so $N_-Hv=N_-^{2-p}M_0Hv=0$. Since $N_-P=0$, this implies $N_-^2v=0$, hence $N_-v=0$. Now $v^*Pv=v^*Hv=0$, thus $Pv=0$ and $Eu=Hv=0$. This proves $D>0$.

Set $S_0=D^{1/2}$, $T=ES_0^{-1}$, $W=M_0T$, $Y=-T^*HM_0T\ge0$. The top block of $W$ is $S_0$, and $E^*(HW+WY)=0$ because $E^*=S_0T^*$. Also $P(HW+WY)=0$. Any column $w$ with zero top block and $Pw=0$ obeys $w^*N_-w=-w^*Hw=0$. Hence $Hw=0$, and $Z$ invertible forces $w=0$. We conclude $HW=-WY$.

Writing $W=\binom{S_0}{-R}$ gives $ZS_0=RY$ and $QS_0-ZR=-S_0Y$. Since $S_0$ commutes with $Q$, these imply

$$
 Z^2S_0=S_0(Q+Y)Y .
$$

Thus $Y$ is invertible and $X=Q+Y$ is positive definite because $Y^{1/2}XY^{1/2}$ is Hermitian with the positive spectrum of $Z^2$. The [same similarity](Lee/BackConvert.lean) identifies the block determinant with $\det(zI-X)\det(zI+Y)$. Therefore $F(X,Y)=\operatorname{tr}Z^p$ and $\operatorname{tr}Y^p$ is the minimized second trace. Conjugate both matrices back to restore the prescribed difference. For [singular $Z$](Lee/BackSingular.lean), replace it by $Z+\epsilon I$. The denominator bound controls $Y$ and then $X=Q+Y$, so a subsequential limit gives the claim.

## 5. A relative polynomial approximation on a bidisk

The purpose of §§5–6 is [`Lee.Cert.simultaneous`](Lee/Unrestricted.lean), whose statement is [`PencilTheorem`](Lee/RawPencil.lean). Write $F_A(t)$ for the fraction of eigenvalues strictly greater than $t$ in a Hermitian matrix $A$. For any integer $H\ge4$, let

$$
 s=\frac1{256H^2},\qquad r=1-4s,\qquad
 k=(100H)^4,\qquad n=Hk=10^8H^5,\qquad l=n-k.
$$

These parameters are local to the pencil argument. Given Hermitian contractions $A,B$ of any common positive order $N$, we seek one pair of Hermitian matrices $C,D$ of order at most $n$, with norms at most four, satisfying for all real $a,b,t$

$$
 F_{aA+bB}(t+\Delta)-2/H
 \le F_{aC+bD}(t)
 \le F_{aA+bB}(t-\Delta)+2/H,\qquad
 \Delta=(|a|+|b|)/H .
 \tag{7}
$$

The output matrices in the construction have order exactly $n$. The bound is independent of $N$. The same output must work for all directions because §7 chooses the direction as a function of the threshold.

### The determinant and its root

Set $T=-(A-iB)/4$ and

$$
 D_0(x,y)=\det\big((1+r^2xy)I+rxT+ryT^*\big).
$$

The [determinant expansion](Lee/BiCoeff.lean) gives degree at most $N$ in each variable and $D_0(x,y)=\overline{D_0(\bar y,\bar x)}$. For $|x|,|y|\le1+2s$, write $u=rx,v=ry$. Both have modulus less than one. At any unit vector the numerical value is $(1+cu)+v(u+\bar c)$ with $|c|\le1/2$. The [identity](Lee/BiBound.lean)

$$
 |1+cu|^2-|u+\bar c|^2=(1-|c|^2)(1-|u|^2)>0
$$

rules out a kernel vector. A single finite partition of the radial segments from the origin makes the ratios of consecutive determinant values lie in the slit plane, by compactness. Summing their principal logarithms gives a [holomorphic logarithm](Lee/BiRoot.lean) near the closed bidisk. Exponentiating $l/N$ times this logarithm gives $f(0,0)=1$ and $f^N=D_0^l$.

The target [`BidiskEstimate`](Lee/BiDef.lean) asks for a polynomial $G$ of degree at most $n$ in each variable with the same coefficient symmetry and

$$
 |G(x,y)-f(x,y)|<|f(x,y)|\qquad(|x|=|y|=1).
 \tag{8}
$$

The size of $f$ can vary sharply. Estimate (8) fixes the sign at each required phase even where $|f|$ is very small.

### The weighted estimate

[Weighted.md](Weighted.md) gives the differential calculations and measure estimates. Here we trace the statements used in [`bidisk_of_weighted`](Lee/WaResult.lean). Work on $U=S^3\times S^3$ with coordinates $z=(z_0,z_1)$, $w=(w_0,w_1)$ and the [product probability measure](Lee/WmDefs.lean) obtained by radial projection of two uniform four-balls. Write

$$
 L_1=z_1\partial_{\bar z_0}-z_0\partial_{\bar z_1},\qquad
 L_2=w_1\partial_{\bar w_0}-w_0\partial_{\bar w_1},\qquad
 B_i u=\overline{L_i\bar u}.
$$

Let $Q_t(u)=\int_U|u|^2e^{-t\psi}\,d\mu$ and $E_t(u)=\sum_iQ_t(L_i u)$. A smooth $u$ has weight $n$ if $u(az,bw)=a^nb^nu(z,w)$ for unit scalars $a,b$. For a smooth real $\psi$ of weight zero the [curvature requirement](Lee/WtDefs.lean) is

$$
 \operatorname{Re}\sum_{i,j}(L_jB_i\psi+n\delta_{ij})v_i\bar v_j\ge0
 \qquad(v\in\mathbb C^2).
$$

Under this condition, [`Lee.Phase.Wt.weighted`](Lee/WtProof.lean) gives, for any smooth $u$ of weight $n$ and $\epsilon>0$, a holomorphic polynomial $P$ homogeneous of degree $n$ in each pair with

$$
 Q_1(u-P)\le E_1(u)+\epsilon .
 \tag{9}
$$

Three steps explain why the prescribed degree is sufficient.

1. Rotation invariance gives [integration by parts](Lee/WtAdjoint.lean) with adjoint $L_{i,t}^*=-B_i+t(B_i\psi)$, the last term acting by multiplication. Put $A_t=\sum_iL_{i,t}^*L_i$. The derivative $L_i u$ has circle weight $n+2$ on factor $i$. The [commutator](Lee/WtComm.lean) acting on it is multiplication by $(n+2)\delta_{ij}+tL_jB_i\psi$. After two integrations by parts the remainder is a sum of squares. Curvature leaves $n+2-tn\ge2$ for $0\le t\le1$, giving [`bochner`](Lee/WtBochner.lean), $Q_t(A_tu)\ge2E_t(u)$.
2. At $t=0$, [Stone–Weierstrass and finite cyclic averages](Lee/WtDensity.lean) approximate equivariant functions by monomials of the required weights. On each monomial with conjugate degrees $m_1,m_2$, $A_0$ acts by the coefficient $\sum_i m_i(n+m_i+1)$ plus terms of lower total conjugate degree. [Induction](Lee/WtMon.lean) therefore decomposes each monomial as $A_0v+P$ on $U$. This gives [density at zero](Lee/WtBase.lean).
3. Boundedness of $B_i\psi$ on $U$ gives a uniform step size for which $Q_a((A_a-A_t)v)\le E_a(v)/32$. Using $L_iP=0$, orthogonality and the differential estimate, [`contract_step`](Lee/WtPerturb.lean) replaces a sufficiently close $A_av+P$ by $A_tv+P$ with squared residual at most $Q_a(u)/2$. Iterate on the residual. Comparability of the weights and a [finite subdivision](Lee/WtSteps.lean) give density at $1$. Write $u-P=A_1v+\rho$ with $Q_1(\rho)<\epsilon$. Expanding $Q_1(\rho)$, using $2\langle u,A_1v\rangle_1\le E_1(u)+E_1(v)$ for the real inner product and $Q_1(A_1v)\ge2E_1(v)$, proves (9).

### Converting squared error to a relative bound

In the chart $x=z_1/z_0$, $y=w_1/w_0$, put $D_h=(z_0w_0)^ND_0(x,y)$ and $F_h=(z_0w_0)^nf(x,y)$. The bidegree bound extends $D_h$ polynomially to the whole space. Use $F_h$ only over the bidisk where $f$ is defined. Define

$$
 e_j=(|z_0|^{2j}+|z_1|^{2j})(|w_0|^{2j}+|w_1|^{2j}),\qquad
 \psi=\frac lN\log(|D_h|^2+\eta e_N)+\log e_k .
$$

For $\eta>0$ the two logarithms have strictly positive arguments on $U$. They are logarithms of sums of squared moduli of homogeneous holomorphic polynomials. [Cauchy–Schwarz](Lee/WpCS.lean) gives the curvature inequality for each, and $l+k=n$ gives [`weight_valid`](Lee/WpWeight.lean).

Multiply $F_h$ by [smooth radial cutoffs](Lee/WcCutoff.lean) equal to one up to $1+s$ and zero from $1+2s$ in each variable, extending the cutoff product by zero wherever the formula is undefined. The result $u$ has weight $n$. Nonzero $L_i u$ occur only in the transition region and have modulus at most $(10/s)|F_h|$. There $e^\psi\ge(1+s)^{2k}|F_h|^2$. On $|x|,|y|\le1+1/k$ one can arrange $e^\psi\le1000|F_h|^2$ by taking $\eta$ small, using [compactness and nonvanishing](Lee/WaBounds.lean). Only this auxiliary choice depends on the minimum of the input polynomial. The degree bound does not.

In (9) take $\epsilon=(1+s)^{-2k}$. [The energy calculation](Lee/WaEnergy.lean) and [the numerical bound](Lee/WaNumeric.lean), using $2k\log(1+s)\ge ks=390625H^2$, yield

$$
 1000 Q_1(u-P)\le 1000\frac{2(10/s)^2+1}{(1+s)^{2k}}<(1/(64k))^8 .
$$

Let $G(x,y)=P(1,x,1,y)$ and $\rho=1/k\le s$. On the radius-$\rho$ bidisk about a unit-torus point $(a,b)$ the cutoffs are one and $|1-G/f|^2\le1000e^{-\psi}|u-P|^2$ in the chart. The [local submean estimate](Lee/WmResult.lean) gives

$$
 (\rho/64)^8|1-G(a,b)/f(a,b)|^2\le1000 Q_1(u-P).
$$

The factor comes from two [caps](Lee/WmMass.lean) of measure at least $(\rho/64)^4$ each. Rotating a cap with $|z_1/z_0|\le\rho/4$ and moving its center to $a$ gives chart coordinates $a(1+t)/(1-t)$ with $|t|\le\rho/4$. The two circle means dominate the center value, and invariance removes the rotations after integration. This proves [strict relative error](Lee/WaRelative.lean). Finally, [symmetrizing](Lee/BiSymm.lean) $G$ with $\overline{G(\bar y,\bar x)}$ preserves the strict bound by uniqueness of the normalized root.

## 6. From a single polynomial to all pencil directions

### Alternating signs and a root count

Take $a^2+b^2=1$, let $\lambda_j$ be the eigenvalues of $aA+bB$, and put $q=e^{i\theta}$ for $0\le\theta\le\pi$. Evaluate $G$ and $f$ at $x=(a+ib)/q$, $y=(a-ib)/q$. Define

$$
 \begin{aligned}
 \beta_j(\theta)&=\arg\big((1+r^2)\cos\theta-r\lambda_j/2
                          +i(1-r^2)\sin\theta\big),\\
 \Phi(\theta)&=k\theta+\frac lN\sum_j\beta_j(\theta),&
 f_{a,b}(\theta)&=\operatorname{Re}(q^nG(x,y)).
 \end{aligned}
$$

By [spectral factorization](Lee/BiCircle.lean) the $N$th powers of $q^nf(x,y)$ and $|f(x,y)|e^{i\Phi(\theta)}$ agree. At $\theta=0$ the determinant is positive along the radius from the origin, because its factors there are $1+(ru)^2-ru\lambda_j/2>0$ for $0\le u\le1$. The normalized root is positive there. [Uniqueness along an interval](Lee/BiSignsLift.lean) now identifies the two bases, since their quotient takes values in a finite set. Thus (8) gives [`torus_of_bidisk`](Lee/BiSigns.lean),

$$
 (-1)^j f_{a,b}(\theta)>0\quad\text{whenever}\quad \Phi(\theta)=j\pi .
$$

The [angle estimates](Lee/PhaseAngle.lean) make every $\beta_j$ continuous and nondecreasing from zero to $\pi$. Consequently $\Phi$ increases strictly from $0$ to $n\pi$. Between consecutive levels $j\pi$ and $(j+1)\pi$, choose a zero $\theta_j$ of $f_{a,b}$. These $n$ angles are distinct, and [`phaseCount`](Lee/PhaseCount.lean) gives

$$
 \left|\#\{j:\theta_j<\theta\}-\Phi(\theta)/\pi\right|\le1 .
$$

### One affine polynomial and its Hermitian realization

For $b\ne0$ use the chart $(t,1)=L(a,b)$, allowing $L$ of either sign. [PhasePoly.lean](Lee/PhasePoly.lean) constructs one polynomial $P(z,t)$ of degree at most $n$ in $z$ with

$$
 P(4L\cos\theta,t)=2(2L)^n f_{a,b}(\theta).
$$

For the two roots $x,y$ of $u^2-zu+4(1+t^2)=0$, symmetrize $x^nG(2(t+i)/x,2(t-i)/x)$ by adding the corresponding expression in $y$. For a monomial of bidegree $(c,d)$ with $c+d\le n$, use the power sum of degree $n-c-d$. If $h'=c+d-n>0$, the denominator $(xy)^{h'}$ cancels since $h'\le\min(c,d)$. The quadratic recurrence for the power sums gives a coefficient of $z^n$ independent of $t$. At $t=0$ the initial sign gives a nonzero polynomial with $n$ distinct roots, so that coefficient is nonzero. [Normalization](Lee/PhaseRoots.lean) yields a monic polynomial with simple real roots bounded by $4\sqrt{1+t^2}$ for each real $t$.

[`Lee.Cert.hermitianRepresentation`](Lee/HV.lean) supplies the exact realization needed for these polynomials. Its proof starts with the [companion matrix](Lee/HVCompanion.lean) $J(t)$ of the monic polynomial. If $V$ is the Vandermonde matrix at the roots, $VJ=\operatorname{diag}(\lambda_i)V$. The polynomial matrix $M_{ij}=\operatorname{tr}(J^{i+j})$ with indices starting at zero thus satisfies $M=V^*V>0$ and $MJ=J^*M$ on the real axis.

[Gram factorization](Lee/HVGram.lean) gives a polynomial matrix $S$ and scalar polynomial $g>0$ on the real axis with $S^*S=gM$ there. For $M=\left(\begin{smallmatrix}d&b\\b^*&D\end{smallmatrix}\right)$, factor $dD-b^*b$ inductively as $T^*T=h(dD-b^*b)$. Write $h=f^*f$ by [pairing conjugate roots](Lee/HVScalar.lean). Use $f(d,b)$ as the first row of $S$ and $(0,T)$ as the remaining rows, so $g=hd$.

Choose such a factor with the [fewest determinant zeros](Lee/HVStable.lean) in the upper half-plane, counted with multiplicity. A zero $w$ there would allow a constant unitary row change making one row vanish at $w$. [Multiplying this row](Lee/HVPeel.lean) by $(t-\bar w)/(t-w)$ preserves polynomial entries and the real-axis Gram matrix while removing one upper-half-plane zero. Hence $\det S$ has no such zeros and no real zeros by positivity.

Put $d_0=\det S$ and $L_0=SJ\operatorname{adj}(S)$. The quotient $L_0/d_0$ is Hermitian for real $t$, whence $d_0^*L_0=d_0L_0^*$ identically under coefficient conjugation and transpose. Coprimality of $d_0,d_0^*$ gives [entrywise divisibility](Lee/HVReflect.lean). The resulting polynomial matrix $K=SJS^{-1}$ has the specified characteristic polynomial. Its entry moduli on the real axis are bounded by $4\sqrt{1+t^2}$, so [every entry is affine](Lee/HVAffine.lean). Take $D=K(0)$ and $C=K(1)-K(0)$.

### Recovering the tails

For $b\ne0$, divide the eigenvalues of $tC+D$ by $L=1/b$ to [recover](Lee/PhaseRealize.lean) the complete list $4\cos\theta_j$ for $aC+bD$. The strict tail at $4\cos\theta$ thus differs from $\Phi(\theta)/(n\pi)$ by at most $1/n$. When $|4\cos\theta-\lambda_j|\ge1/H$, the real part inside the argument defining $\beta_j$ is

$$
 \frac r2(4\cos\theta-\lambda_j)+(1-r)^2\cos\theta .
$$

It has the sign of the difference and modulus at least $1/(4H)$, while the imaginary part is at most $1/(32H^2)$. Hence $\beta_j/\pi$ differs from $\mathbf1_{\lambda_j>4\cos\theta}$ by at most $1/(8H)$. For the other eigenvalues use $0\le\beta_j/\pi\le1$ and shift the threshold by $1/H$. The [total vertical error](Lee/PhaseTail.lean) is at most $1/n+k/n+1/(8H)\le2/H$.

[Rescale](Lee/PhaseScale.lean) using $\sqrt{a^2+b^2}\le|a|+|b|$. At $b=0$ a perturbation of the second coefficient together with the finite spectral gap above a strict threshold gives the same inequalities. The bound $\|tC+D\|_{\mathrm{op}}\le4\sqrt{1+t^2}$ gives $\|D\|_{\mathrm{op}}\le4$ at zero and $\|C\|_{\mathrm{op}}\le4$ by considering large positive $t$. [`Lee.Phase.pencil`](Lee/PhasePencil.lean) assembles (7).

## 7. Four spectral tails give three traces

Return to the parameters of §3. Given $Q,Z$ of positive order $N$ and radius $d>0$, meaning $\|Q\|_{\mathrm{op}},\|Z\|_{\mathrm{op}}\le d$, put $\sigma=\tau/10^8$. Thus $0<\sigma\le1/2$ and $H_0=\lceil\sigma^{-2}\rceil$. Apply (7) to $Q/d,Z^2/d^2$ and [scale the output](Lee/TailScale.lean) by $d,d^2$ to obtain $Q',B'$ of order $N'\le10^8 H_0^5\le s_{\ast}$. For $aQ+bZ^2$ and $aQ'+bB'$, the horizontal and vertical errors are at most $(|a|d+|b|d^2)\sigma^2$ and $2\sigma^2$, respectively.

The direction $(0,-1)$ shows that at most $2\sigma^2N'$ eigenvalues of $B'$ are below $-2d^2\sigma^2$. Set $Z'=(B'_+)^{1/2}$. The [tail bound for sums](Lee/TailClip.lean) applied to the correction $B'_-$ for both signs of $b$ gives the new errors

$$
 (|a|d+3|b|d^2)\sigma^2,\qquad 4\sigma^2 .
$$

This is [`approx_of_pencil`](Lee/TailBridge.lean). The output pair has radius at most $4d$.

For $M=Q,-Q,Z,-H(Q,Z)$ and the corresponding $M'$, denote by $T_M(t)$ the strict eigenvalue count divided by $N$ on the original side and $N'$ on the approximating side. **The divisor stays the same for the doubled block.** [TailCompare.lean](Lee/TailCompare.lean) proves in both directions that

$$
 T_M(t+12\sigma d)\le T_{M'}(t)+12\sigma\qquad(t\ge0).
$$

For $\pm Q$ use the two axial directions, and for $Z$ square the thresholds. For the block use [`tail_schur`](Lee/TailSchur.lean),

$$
 T_{-H(Q,Z)}(v)=T_{Z^2/v-Q}(v)\qquad(v>0).
$$

Choose the intermediate threshold $r_0=t+6\sigma d>0$, so $r_0+(d+3d^2/r_0)\sigma^2\le t+12\sigma d$. The pencil $Z^2/v-Q$ decreases with $v$. Using direction $(-1,1/r_0)$ transfers the bound through the intermediate threshold even at $t=0$.

All four tails vanish at $8d$ on both sides. [`posTrace_le_of_tail`](Lee/TailIntegral.lean) uses $\theta=12\sigma$ and integrates tail counts of the powered values $(\lambda-\theta d)_+^p$ and $(\lambda')_+^p$ over $[0,(8d)^p]$. The vertical error costs at most $64\theta d^p$. Undoing the horizontal shift costs at most $16\theta d^p$ per eigenvalue, hence $32\theta d^p$ after normalization. The resulting bound is at most $100\theta d^p=1200\sigma d^p$ in either direction. Since $g$ combines two power sums with coefficients of modulus at most one, [`close_of_pencils`](Lee/TailResult.lean) gives

$$
 \left\|V(Q,Z)-\frac{N}{N'}V(Q',Z')\right\|_\infty
 \le 2400\sigma Nd^p\le \tau Nd^p .
 \tag{10}
$$

This gives [`Lee.Cert.threeTraces`](Lee/Unrestricted.lean) with nonnegative multiplier $N/N'$. At order zero take the same input and multiplier one.

## 8. Spectral bands and relative error

Let $T=|Q|+Z$, $S=\operatorname{tr}T^p$. [Diagonalize](Lee/BandRotate.lean) $T=\operatorname{diag}(t_b)$, conjugating $Q,Z$ by the same unitary. We construct finitely many compressed pairs $(Q_i,Z_i)$ of orders $n_i$ and radii $d_i$ with

$$
 \left\|V(Q,Z)-\sum_i V(Q_i,Z_i)\right\|_\infty\le\frac{\nu}{2}S,
 \qquad
 \sum_i n_i d_i^p\le2^{4h} S .
 \tag{11}
$$

This is [`Lee.Cert.bands`](Lee/BandProof.lean). The two inequalities pay for separating the spectral scales and applying (10) to the resulting pairs.

### Overlapping weights

Assign a level $j$ to each $t_b>0$ by $2^j\le t_b<2^{j+1}$. Let $M_0=\lfloor h/2\rfloor$ and write $j=kM_0+r$ with $0\le r<M_0$. At coordinate $b$, put the [two weights](Lee/BandMask.lean) $\cos(\pi r/(2M_0))$ and $\sin(\pi r/(2M_0))$ at indices $k,k+1$, respectively, with other weights zero. Zero eigenvalues can be assigned arbitrary levels. Then $\sum_i\phi_i(b)^2=1$. Put

$$
 E_{bc}=1-\sum_i\phi_i(b)\phi_i(c),\qquad
 \delta=400/h^2,\qquad W_i=\operatorname{diag}\big(\phi_i(b)^{1/p}\big)_b .
$$

The correlation loss $E_{bc}$ is at most $10d^2/h^2$ at level distance $d$, including a crossing of consecutive windows. Using $d^4\le512\cdot2^d$ gives [the weighted inequality](Lee/BandMasks.lean)

$$
 E_{bc}^2t_c\le\delta^2 t_b\qquad(0<t_c\le t_b).
 \tag{12}
$$

### The loss of a positive trace

For $W,D\ge0$ and $s>1$, [`Lee.Cert.alt`](Lee/BandALT.lean) proves the Araki–Lieb–Thirring inequality $\operatorname{tr}(WDW)^s\le\operatorname{tr}W^{2s}D^s$. More explicitly, set $C=WDW$ and $D^{1/2}W=UC^{1/2}$ with $U$ unitary. Apply scalar three-lines interpolation to

$$
 \operatorname{tr}\big(C^{s-sz/2}U^*D^{sz/2}W^{sz}\big).
$$

Zero eigenvalues contribute zero throughout the strip. The value at $1/s$ is $\operatorname{tr}C^s$. The bounds on the two edges are $\operatorname{tr}C^s$ and $(\operatorname{tr}C^s+\operatorname{tr}W^{2s}D^s)/2$ by Hilbert–Schmidt estimates. This yields the stated inequality, including singular matrices.

For Hermitian $B$ put $U=B_+^{p-1}$. The [window inequalities](Lee/BandWindow.lean) are

$$
 0\le\operatorname{tr}B_+^p-\sum_i\operatorname{tr}(W_iBW_i)_+^p
 \le p\operatorname{tr}\big(U(E\circ B)\big),
 \tag{13}
$$

where $\circ$ denotes entrywise multiplication. For the left inequality replace $B$ by $B_+$ and apply the trace inequality at $s=p$, using $\sum_iW_i^{2p}=I$. For the right inequality use [trace duality](Lee/BandDual.lean),

$$
 \operatorname{tr}C_+^p\ge p\operatorname{tr}(CV)-(p-1)\operatorname{tr}V^{p/(p-1)}
 \qquad(V\ge0),
$$

with $C=W_iBW_i$, $V=W_i^{p-1}UW_i^{p-1}$. Apply the trace inequality at $s=p/(p-1)$ to the last terms. The remaining matrix is $B-\sum_i W_i^p B W_i^p=E\circ B$.

Suppose $-T\le B\le T$. For the diagonal matrix $R$ equal to $1/t_b$ at positive entries and one at zero entries, add the congruences of $T\mp B$ by $I\pm RB$. This gives $B(2R-RTR)B\le T$, so rows at zero levels vanish and $\sum_{c:t_c>0}|B_{bc}|^2/t_c\le t_b$. For $0<t_c\le t_b$, (12) gives

$$
 2|E_{bc}B_{bc}U_{cb}|\le\delta\left(
 t_b^{p-1}|B_{bc}|^2/t_c+t_b^{2-p}|U_{cb}|^2\right).
$$

[Summing in both orientations](Lee/BandSchur.lean) bounds the trace on the right of (13), before its factor $p$, by $\delta(S+\operatorname{tr}U^2T^{2-p})$. The second trace is at most $S$ by Hölder with exponents $p/(2p-2)$ and $p/(2-p)$ and $\operatorname{tr}B_+^p\le S$. Thus the [single-matrix loss](Lee/BandLocal.lean) is at most $4\delta S$.

Apply this to $Z,Q,-Q$, and to $-H(Q,Z)$ with [doubled scale](Lee/BandDoubled.lean) $2(T\oplus T)$ and the same weights on both copies. Its scale trace is $2^{p+1}S\le8S$. Each coordinate loss is thus bounded by $32\delta S\le(\nu/2)S$.

### Counting the retained coordinates

[Compress](Lee/BandCompress.lean) $W_iQW_i,W_iZW_i$ to the coordinates with $t_b>0$ and $\phi_i(b)\ne0$. All other rows and columns of the two weighted matrices vanish. Each support lies in at most $h$ consecutive levels, so its upper dyadic edge $d_i$ gives a radius with $t_b\le d_i\le2^h t_b$ there. A nonzero weight is at least $1/h$. Since $h^2\le2^{2h}$ and $p<2$,

$$
 d_i^p\le 2^{4h}\phi_i(b)^2 t_b^p .
$$

Sum over retained coordinates and then over $i$. The square partition of unity gives the second part of (11). [BandAssembly.lean](Lee/BandAssembly.lean) combines the two bounds, including the case $S=0$.

## 9. Extending the test and bounding the order

For $t,r$ as in (5), write $\ell(a,b,c)=a-tb-rc$. By the reverse transfer in §4 and $t\ge0$, (5) gives $\ell(V)\le0$ in every order up to $s_{\ast}$. Its coefficients have absolute sum at most $1+2K$. Apply (10) to each band from (11). The multiplier is nonnegative, so each approximating triple contributes a nonpositive value of $\ell$. Adding the two errors gives [`score_bound`](Lee/Localize.lean),

$$
 \ell(V(Q,Z))
 \le(1+2K)(\nu/2+2^{4h}\tau)S(Q,Z)
 =\frac eK S(Q,Z).
$$

The common multiplier $r$ in (5) lets us add these estimates without assembling all the approximants into one matrix.

Now start from $X,Y$ and use the forward transfer. It preserves the numerator and can only reduce the second trace. For the resulting $Z$, [`scale_control`](Lee/ScaleControl.lean) uses polar decomposition and the matrix arithmetic mean inequality to get

$$
 2\|Z\|_p=2\|X^{1/2}Y^{1/2}\|_p\le\|X\|_p+\|Y\|_p .
$$

Hence $\||Q|+Z\|_p\le\|Y\|_p+\tfrac32\|Q\|_p$. Scalar convexity yields $S(Q,Z)\le5(\operatorname{tr}Y^p+\operatorname{tr}|Q|^p)$. Since $5(m+1)\le K$, we obtain (6). This is [`extension_of_local`](Lee/FinalRate.lean), with the four inputs supplied in [`Lee.Cert.traceExtension`](Lee/Unrestricted.lean).

For a feasible pair, $-Q\le Y$ gives $\operatorname{tr}Q_-^p\le\operatorname{tr}Y^p$. Feasibility gives $\operatorname{tr}Q_+^p\le b^{p-1}\operatorname{tr}Q_-^p\le b\operatorname{tr}Q_-^p$. Consequently $\operatorname{tr}|Q|^p\le m\operatorname{tr}Y^p$ and $rg(Q)\le0$. Applying (6) with $t=c_M^p+e$ from §3 proves

$$
 C^p\le c_M^p+2e .
$$

In [`cost_bound`](Lee/Direction.lean) the last step uses normalized maximizers in arbitrary finite orders, `from_tuple`, and [`least_bound`](Lee/PairResult.lean).

The explicit [size estimates](Lee/SizeProduct.lean) give $h\le3601m/\sqrt e$, $L+1\le12\sqrt m/\sqrt e$ and, by [`block_log`](Lee/PencilSize.lean), $\log q\le9\cdot10^6h$. Thus

$$
 \log M\le (L+1)(1+b+\log q)\le5\cdot10^{11}m^{3/2}/e .
$$

For $\log N\le10^{12}m^{3/2}$, (1) follows from $C^p\le\sqrt m$. Otherwise take $e=5\cdot10^{11}m^{3/2}/\log N\in(0,1)$, giving $M\le N$. Zero padding gives $c_M\le c_N$ and $m^{3/2}\le m^2$ gives (1). See [`of_cost`](Lee/LogConclusion.lean) and [`Lee.logarithmic`](Lee/Unrestricted.lean).

## 10. A finite sum at each prescribed order

For $j\ge0$, use $\varepsilon_j=2^{-j-2}$. At any positive order $n$ take the [mesh and power](Lee/DirectBase.lean)

$$
 k=\left\lceil\frac{2mn^2(1+2m)}{\varepsilon_j}\right\rceil,\qquad
 D=\left\lceil\frac{6m^2n^2(k+1)}{\varepsilon_j}\right\rceil .
$$

Let $\mathcal G$ consist of all complex $m$-tuples of $n\times n$ matrices whose real and imaginary coordinates independently take values $(a-b)/(c+1)$ for integers $0\le a,b,c\le k$. The [grid](Lee/Dense.lean) counts each distinct tuple once. Set

$$
 V_{n,j}=\left(\frac1{|\mathcal G|}\sum_{A\in\mathcal G}R_p(A)^D\right)^{1/D},
 \qquad T_j=V_{N_j,j},\qquad
 N_j=\left\lceil \exp(10^{12}m^2/\varepsilon_j)\right\rceil+2 .
$$

The symbol $V_{n,j}$ here denotes a scalar power mean. The term $T_j$ is `Lee.Direct.term m (Lee.Direct.order m j) p j`. The matrices in the sum have rational real and imaginary entries. None of the auxiliary positive pairs, polynomial approximations or optimizing matrices needs to be found in order to specify this expression.

### Rounding and the power mean

[Fixed-order attainment](Lee/Attained.lean) and [normalization](Lee/Normalized.lean) give a maximizing tuple with denominator one. Every summand has Hilbert–Schmidt norm at most one by [`summand_hs`](Lee/DirectBase.lean) and $\|\cdot\|_2\le\|\cdot\|_p$. [Rounding](Lee/Round.lean) its real and imaginary coordinates to multiples of $1/k$ gives a tuple $B\in\mathcal G$ with $\|A_i-B_i\|_2\le2n/k$. Use $\|M\|_p\le n\|M\|_2$ and the [modulus estimate](Lee/Kato.lean) $\||A_i|-|B_i|\|_2\le2\|A_i-B_i\|_2$. With $\alpha=2mn^2/k$, the numerator changes by at most $\alpha$ and the denominator by at most $2\alpha$. Consequently

$$
 c_n\le R_p(B)(1+2\alpha)+\alpha\le R_p(B)+\varepsilon_j
$$

since $R_p(B)\le C\le m$. The first inequality remains valid if the rounded denominator vanishes, because its numerator then vanishes too. This is [`Lee.Direct.witness`](Lee/Direct.lean).

Take $n=N_j$. Since $1\le c_n\le C$, [`order_gap`](Lee/LogRate.lean) uses (1) to obtain $C-c_n\le C^p-c_n^p\le\varepsilon_j$. Thus the preceding witness has $C-R_p(B)\le2\varepsilon_j$. The grid cardinality is at most $(k+1)^{6mn^2}$ by counting its codes. The [power mean bound](Lee/PowerMean.lean) uses

$$
 |\mathcal G|^{-1/D}R_p(B)\le V_{n,j}\le C,\qquad
 R_p(B)-V_{n,j}\le \frac{m\log|\mathcal G|}{D}\le\varepsilon_j,
$$

where $1-\exp(-x)\le x$ for $x\ge0$. This accounts for all three errors in (2). In particular, [`effective_of_order`](Lee/DirectSeries.lean) uses the single rounded witness together with the order gap before applying the power mean.

### Identifying the least coefficient

The [effective approximant](Lee/Unrestricted.lean) is `Lee.approximant`. Its dyadic bound gives absolute convergence, since successive terms lie in the same interval of length $3\varepsilon_j$ ending at $C$. The partial sum with $j$ differences telescopes exactly to $T_j$. Hence [`Lee.truncation`](Lee.lean) gives

$$
 S_j=T_0+\sum_{i=0}^{j-1}(T_{i+1}-T_i),
 \qquad S_j\le C\le S_j+3\cdot2^{-j-2}.
$$

There is also a consecutive-order series using `Lee.U`, whose $j$th term is $V_{j+1,j}$. [`Lee.Direct.along`](Lee/DirectSeries.lean) uses monotonicity and convergence of $c_n$ together with the summable sampling errors from [`fixed_error`](Lee/Direct.lean). This gives absolute convergence and equality for the consecutive-order series independently of (1). In [Lee.lean](Lee.lean), `effectiveAnswer_eq` joins the two series through their common value `Lee.sharp`. The [least-coefficient result](Lee/Sharp.lean) and [identification of the original supremum](Lee/MI20.lean) then give both optimality clauses of `Lee.solution`. Any strictly smaller coefficient fails on a finite rational tuple by `Lee.refutation`.
