# The bidisk estimate in Lean

This note follows the proof of [Lee.Phase.bidisk](Lee/Unrestricted.lean). The essential estimate is [Lee.Phase.Wt.weighted](Lee/WtProof.lean). It uses derivatives on a compact product of spheres, polynomial approximation and finite iteration. All sums of squared norms below use ordinary, unnormalized sums over the two coordinates.

## 1. Statement

Let $H\ge4$ and $N\ge1$ be integers. Write
$$
s=\frac{1}{256H^2},\qquad k=(100H)^4,\qquad n=Hk,\qquad l=n-k.
$$
Assume that $D(x,y)$ is a polynomial of degree at most $N$ in each variable, $D(0,0)=1$, $D(x,y)=\overline{D(\bar y,\bar x)}$, and $D$ has no zero on the closed bidisk of radius $1+2s$. The normalized holomorphic branch $f$ with $f^N=D^l$ and $f(0,0)=1$ exists on a neighborhood of that bidisk by [BiRoot](Lee/BiRoot.lean).

The goal [BidiskEstimate](Lee/BiDef.lean) is to find $G$ of degree at most $n$ in each variable with the same coefficient symmetry as $D$, such that
$$
|G(x,y)/f(x,y)-1|<1\qquad(|x|=|y|=1).
$$
The strict inequality suffices to determine signs when the reference phase is a multiple of $\pi$.

## 2. A weighted approximation on two spheres

Let $U=S^3\times S^3\subset\mathbb C^2\times\mathbb C^2$, with coordinates $z=(z_0,z_1)$ and $w=(w_0,w_1)$. Write $Jz=(\bar z_1,-\bar z_0)$. Take any probability $\mu$ supported on $U$ and invariant under the rotations $z\mapsto z\cos t+aJz\sin t$ for every $|a|=1$, and the corresponding rotations of $w$.

Say $u$ has weight $n$ when $u(az,bw)=a^n b^n u(z,w)$ on $U$ for unit scalars $a,b$. Define
$$
L_1=z_1\partial_{\bar z_0}-z_0\partial_{\bar z_1},
\quad L_2=w_1\partial_{\bar w_0}-w_0\partial_{\bar w_1},
\quad B_i u=\overline{L_i\bar u}.
$$
These are tangential operators. Their action on smooth functions depends only on the restrictions to $U$, as proved in [WtDiff](Lee/WtDiff.lean). Assume a smooth real function $\psi$ of weight zero satisfies
$$
\operatorname{Re}\sum_{i,j=1}^2\big(L_jB_i\psi+n\delta_{ij}\big)v_i\bar v_j\ge0
\qquad(v\in\mathbb C^2)
$$
on $U$. Use the real part of the weighted inner product with density $\exp(-t\psi)$ and write
$$
Q_t(u)=\int_U |u|^2 e^{-t\psi}\,d\mu,\qquad E_t(u)=Q_t(L_1u)+Q_t(L_2u).
$$
Then for any smooth $u$ of weight $n$ and any $\epsilon>0$, there is a holomorphic polynomial $P$ homogeneous of degree $n$ in each pair with
$$
Q_1(u-P)\le E_1(u)+\epsilon.
$$

### The differential estimate

The derivative of the integral under each rotation vanishes. This gives $\int L_i h\,d\mu=0$ by combining $a=1$ and $a=\mathrm i$. By the product rule the adjoint of $L_i$ at parameter $t$ is $L_{i,t}^*=-B_i+t(B_i\psi)$ with the last term acting by multiplication. See [WtIBP](Lee/WtIBP.lean) and [WtAdjoint](Lee/WtAdjoint.lean).

Let $A_t=\sum_i L_{i,t}^*L_i$. If $u$ has weight $n$, $v_i=L_i u$ has circle weight $n+2$ on the $i$th factor. The [commutator calculation](Lee/WtComm.lean) gives
$$
[L_j,L_{i,t}^*]v_i=((n+2)\delta_{ij}+tL_jB_i\psi)v_i .
$$
Here $[L_i,-B_i]$ is the holomorphic Euler derivative minus its conjugate, so its value is obtained by differentiating the circle character. For $i\ne j$ one has $[L_j,-B_i]=0$ and $[L_i,L_j]=0$. The weighted commutator retains the multiplication term $t(L_j B_i\psi)$. Integrating by parts and commuting the two $L_i$ gives
$$
Q_t(A_t u)=\sum_{i,j} Q_t(L_jv_i)
+\sum_{i,j}\langle[L_j,L_{i,t}^*]v_i,v_j\rangle_t
\ge 2E_t(u)\qquad(0\le t\le1).
$$
In the last inequality, the curvature hypothesis leaves the scalar coefficient $n+2-tn\ge2$. This is [bochner](Lee/WtBochner.lean).

### The unweighted starting point

We will approximate arbitrary smooth $u$ of weight $n$ by $A_t v+P$, where $v$ is smooth of the same weight and $P$ is as above. At $t=0$ this follows from a polynomial identity. By Stone–Weierstrass one can approximate $u$ uniformly by polynomials in the coordinates and their conjugates. Average against the character $a^{-n}b^{-n}$ over two groups of roots of unity of sufficiently large orders. This preserves the approximation and retains precisely the weight-$n$ monomials. See [WtDensity](Lee/WtDensity.lean).

For such a monomial $h$ let $m_i$ denote the antiholomorphic degree in factor $i$. Its holomorphic degree there is $n+m_i$. On $U$ one has
$$
A_0 h=\sum_i m_i(n+m_i+1)h-
\sum_{j=0}^1(\partial_{z_j}\partial_{\bar z_j}+
\partial_{w_j}\partial_{\bar w_j})h .
$$
All monomials in the last sum have smaller total antiholomorphic degree. If $m_1+m_2>0$ the displayed coefficient of $h$ is positive, so induction gives the desired decomposition. At degree zero $h$ itself is an allowed $P$. The identity and induction are in [WtMon](Lee/WtMon.lean), and [dense_zero](Lee/WtBase.lean) combines them with approximation.

### Finite continuation

Pick $M>0$ bounding both $|B_i\psi|$ on $U$. If $|s'-t|M\le1/8$, then by [WtNorm](Lee/WtNorm.lean)
$$
Q_{s'}((A_{s'}-A_t)v)\le E_{s'}(v)/32.
$$
Suppose the range plus polynomials is dense at $s'\in[0,1]$. Choose $A_{s'}v+P$ with squared residual at most $Q_{s'}(u)/16$, taking both zero if $Q_{s'}(u)=0$. Since $L_iP=0$, the two terms are orthogonal. Thus
$$
2E_{s'}(v)\le Q_{s'}(A_{s'}v)
\le Q_{s'}(A_{s'}v+P)\le 2(1+1/16)Q_{s'}(u).
$$
The squared residual after replacing $A_{s'}$ by $A_t$ is at most $Q_{s'}(u)/2$, by the preceding two estimates and $|x+y|^2\le2(|x|^2+|y|^2)$. This is [contract_step](Lee/WtPerturb.lean). The new residual is smooth of weight $n$. After $j$ corrections its squared norm is at most $2^{-j}Q_{s'}(u)$. The ratio of the two weights is bounded on $U$, so this proves density at $t$. Subdivide $[0,1]$ into more than $8M$ equal pieces and repeat to reach $1$.

At $t=1$ write $r=u-P-A_1v$ with $Q_1(r)<\epsilon$. Orthogonality, integration by parts and the differential estimate give
$$
\begin{aligned}
Q_1(u-P)&=Q_1(r)+2\langle u,A_1 v\rangle_1-Q_1(A_1v)\\
&\le Q_1(r)+E_1(u)+E_1(v)-Q_1(A_1v)\\
&\le E_1(u)+\epsilon.
\end{aligned}
$$
This concludes [the weighted estimate](Lee/WtProof.lean).

## 3. Application to the bidisk

Choose $\mu$ now, before constructing $P$. Use the product of the radial projections of normalized four-ball measures. This is invariant under real orthogonal transformations on each sphere, including the rotations above and unitary changes of coordinates.

Write $x=z_1/z_0$, $y=w_1/w_0$ in the affine chart. The expression $D_h=(z_0w_0)^N D(x,y)$ extends polynomially across the missing hyperplanes by the degree bound. Put
$$
e_j=(|z_0|^{2j}+|z_1|^{2j})(|w_0|^{2j}+|w_1|^{2j}).
$$
Choose a small $\eta>0$. Use the weight
$$
\psi=\frac lN\log(|D_h|^2+\eta e_N)+\log e_k .
$$
Each logarithm is of a strictly positive sum of squared moduli of holomorphic homogeneous polynomials of common degree $d$ in each pair. The identity $L_jB_i h=-d\delta_{ij} h$ for each such polynomial and Cauchy–Schwarz give the curvature condition at $d$ for its logarithmic sum. Adding with the prescribed weights uses $l+k=n$. This is [weight_valid](Lee/WpWeight.lean).

Over the bidisk where $f$ is defined put $F=(z_0 w_0)^n f(x,y)$. Multiply $F$ by smooth radial cutoffs in $x,y$ that are one up to radius $1+s$ and zero beyond $1+2s$. Extend this cutoff product by zero to obtain a smooth function $u$ of weight $n$. Its nonzero $L_i$ derivatives have modulus at most $(10/s)|F|$ and occur only where at least one of $|x|,|y|$ exceeds $1+s$. See [WcCutoff](Lee/WcCutoff.lean). On this region $e^\psi\ge |F|^2(1+s)^{2k}$. Also $e^\psi\le1000 |F|^2$ where $|x|,|y|\le1+1/k$, choosing $\eta$ sufficiently small by nonvanishing and compactness. This is [weight_bounds](Lee/WaBounds.lean).

Apply the estimate with $\epsilon=(1+s)^{-2k}$ to obtain $P$ with
$$
1000\,Q_1(u-P)\le
1000\frac{2(10/s)^2+1}{(1+s)^{2k}}<(1/(64k))^8 .
$$
The last inequality follows by taking logarithms and using $2k\log(1+s)\ge ks=390625H^2$, as checked in [WaNumeric](Lee/WaNumeric.lean).

## 4. Recovering pointwise control

Let $\rho=1/k$, $G(x,y)=P(1,x,1,y)$ and $g=1000|u-P|^2e^{-\psi}$. At any $|a|=|b|=1$, on the polydisk of radii $\rho$ about $(a,b)$ the weight bound gives $|1-G/f|^2\le g$. We use [torus_bound](Lee/WmResult.lean) to obtain
$$
(\rho/64)^8 |1-G(a,b)/f(a,b)|^2\le\int g\,d\mu <(\rho/64)^8 .
$$
Here is the geometric argument. The cap $|z_1|\le(\rho/4)|z_0|$ has measure at least $(\rho/64)^4$ because its inverse image in the four-ball contains the product of disks of radii $\rho/64$ centered at $(1/2,0)$. For a point in the cap, rotate $z_1$ by a unit scalar $\alpha$ and then apply the unitary map $(z_0,z_1)\mapsto(z_0-z_1,a(z_0+z_1))/\sqrt2$. The new chart coordinate is $a(1+t)/(1-t)$ with $t=\alpha z_1/z_0$. This stays within distance $\rho$ of $a$. Use the corresponding map with $b$ in the second factor. Averaging over the two circles dominates the squared error at the center by the holomorphic submean inequality. Integrate over the two caps, enlarge to the entire product using nonnegativity, and use rotation invariance to obtain the displayed estimate.

Finally the normalized branch is invariant under reflection and interchange of the coordinates. Average $G$ with $\overline{G(\bar y,\bar x)}$ to impose the coefficient symmetry while preserving strict relative error below one. This completes [bidisk_of_weighted](Lee/WaResult.lean).
