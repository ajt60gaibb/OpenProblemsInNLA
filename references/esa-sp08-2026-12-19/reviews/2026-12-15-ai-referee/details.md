# Expanded SP-08 review derivations

Reviewer: **Codex (GPT 6.1 Sol)**. I did not write the draft.
This supplements [report.md](report.md), whose verdicts apply to the frozen hashes printed there.
The ten numbered sections follow the ten entries in the author's `review-guide.md`.
Source line references are to `../sp08-structural/`.
All arithmetic below is exact; decimal constants from the draft are written as fractions where useful.
The computations in `check_review.py` are additional checks, not premises of these derivations.

## 1. Endpoint reduction, rounding, and all equality cases in the initial reduction

Source: `all-orders.tex:37-184`. Throughout this section
`beta=1-a>0`, `gamma=1+a=2-beta`, and `c=3+a=4-beta=2+gamma`.

### 1.1 The block formula and nearest integers

For a block of size `k`, the normalized group indicators give the compression

\[
 \begin{pmatrix}ak&\sqrt{k(n-k)}\\\sqrt{k(n-k)}&n-k\end{pmatrix}.
\]

Its trace is `n-beta k`, and its determinant is
`(a-1)k(n-k)=-beta k(n-k)<0` for `1<=k<n`.
The other `n-2` eigenvalues are zero. The two displayed eigenvalues therefore have opposite signs,
are nonzero, and are the extremes of the full matrix. The squared spread is their discriminant:

\[
\begin{aligned}
 s(B_k)^2
 &=(n-\beta k)^2+4\beta k(n-k)\\
 &=n^2+2\beta nk-\beta c k^2\\
 &=\frac{4n^2}{c}-\beta c\left(k-\frac nc\right)^2.
\end{aligned}
\]

Here the last equality uses `4-c=beta`.
Since `2<=c<4`, `n/4<n/c<=n/2`. For `n>=2`, `n/c>1/2` and `n/c<=n-1`.
Thus no integer at most zero or at least `n` is a nearest integer; a nearest integer lies in `[1,n-1]`.
Minimizing the squared distance gives one size, or exactly two consecutive sizes at a half-integer.
The coefficient `beta c` is strictly positive, so there are no other maximizing block sizes.

### 1.2 Existence, endpoint signs, and exclusion of ties

For any real symmetric `C` and any unit vectors `x,y`,

\[
 x^TCx-y^TCy\le\lambda_{\max}(C)-\lambda_{\min}(C)=s(C).
\]

For a given `A`, choose extreme unit eigenvectors. Rounding each independent entry to maximize
this linear functional cannot decrease its value, so cannot decrease the spread.
There are finitely many endpoint matrices; their largest spread therefore equals the box supremum
and is attained. This proves existence without assuming compactness or an equality classification.

Now let `A` be any maximizer in the full box and let `E=xx^T-yy^T` for its extreme unit vectors.
The spread is positive by comparison with `B_1`, so `x` and `y` are orthogonal.
The coefficient of a diagonal entry in `tr(EC)` is `E_ii`; that of an independent off-diagonal
entry is `2E_ij`. A positive coefficient forces the upper endpoint and a negative one the lower.

Suppose `E_ij=0`. Choose a nonzero allowed change `D` supported on `(i,j),(j,i)`, or just `(i,i)`.
Then `tr(E(A+D))=s(A)`. Since `A` is maximal and each Rayleigh quotient has its usual bound,

\[
 s(A)=x^T(A+D)x-y^T(A+D)y\le s(A+D)\le s(A).
\]

Both individual Rayleigh bounds must be equalities: their nonnegative errors add to zero.
Thus `x,y` remain extreme eigenvectors of `A+D`. Subtracting their original equations shows
that they are eigenvectors of `D`. Their eigenvalues are equal because `x^TDx-y^TDy=0`.
For a diagonal change, the sole nonzero eigenvalue is simple. For an off-diagonal change of size `t`,
the nonzero eigenvalues are `t,-t`, each simple. Two orthogonal vectors cannot share any of these.
Consequently both are in `ker D`: both vanish on the affected indices.
If both vanish at `i`, every `E_ij` in row `i` vanishes. Applying the same argument to each pair
`(i,j)` forces both vectors to vanish at every `j`, contradicting unit norm.
There are therefore no ties, and every maximizer in the continuous box is an endpoint matrix.

### 1.3 The comparison allowance and opposite extreme signs

Put `A=J-beta H`, with symmetric binary `H`. Comparing with a nearest block gives

\[
 \Delta:=\frac{4n^2/c-s(A)^2}{\beta}
 \le c\operatorname{dist}(n/c,\mathbb Z)^2\le c/4.
\]

In particular

\[
 s(A)^2\ge\frac{4n^2}{c}-\frac{\beta c}{4}
 =n^2+\beta\left(\frac{n^2}{c}-\frac c4\right)>n^2,
\]

because `2n>c`. Also `||A||<=||A||_F<=n`, since all `n^2` entries have absolute value at most one.
If both extreme eigenvalues were nonnegative or both nonpositive, the spread would be at most `n`.
Thus the extremes have opposite signs. This also excludes `H=0` and `H=J`.

### 1.4 The symmetric interval `a=-1`

Here `A` is a sign matrix. If two rows with equal diagonal sign fail to agree up to sign,
multiply the entire matrix by their common diagonal sign and perform diagonal sign conjugation
to make their diagonal entries and mutual entry positive. Their remaining disagreement occurs in
a third column, since their entries in the first two columns already agree. Switching that third
coordinate gives a principal matrix

\[
 C_\pm=\begin{pmatrix}1&1&1\\1&1&-1\\1&-1&\pm1\end{pmatrix}.
\]

Their characteristic polynomials are
`(x-2)(x^2-x-2)` and `(x-2)(x^2+x-2)`, so the spectra are
`(2,2,-1)` and `(2,1,-2)`. Either way the second largest eigenvalue is at least one.
After reversing a possible global sign, the full matrix has either its second largest eigenvalue
at least one or its second smallest at most minus one. Some non-extreme eigenvalue has square at least one.
For extremes `u,v`,

\[
 (u-v)^2\le2(u^2+v^2)\le2(\operatorname{tr}A^2-1)=2n^2-2.
\]

But the block formula gives a spread square at least `2n^2-1` (distance at most `1/2`, with `beta c=4`).
This contradiction proves the row proportionality.
If every diagonal sign were the same, every row would be proportional and the rank would be one;
the spread would be at most `n`, already excluded. Both diagonal classes are therefore nonempty.
Within each class choose one representative and switch each row by its proportionality sign.
Column switching preserves row proportionalities, so all rows within each class then agree.
Symmetry makes each diagonal block constant, with its fixed diagonal sign, and the cross block constant.
Switching one entire class makes the cross block positive. The result is `B_k`.
Its size must be nearest to `n/2` by §1.1. Conversely every permitted permutation and sign conjugation
preserves the interval and the spread. This proves both directions of the asserted symmetric equality class.

### 1.5 The asymmetric cut argument and exhaustive initial split

For `a>-1`, `gamma>0` and `A=(gamma J+beta S)/2`, `S=J-2H`.
For a sign vector `d`, replace `S` by `diag(d)S diag(d)` and use the test vectors `diag(d)x,diag(d)y`.
The `S` contribution to the Rayleigh difference stays fixed. Maximality and `gamma>0` imply
`1^TE1>=d^TEd`. If `d` is negative precisely on a set `T`, subtraction is

\[
 1^TE1-d^TEd=4\sum_{i\in T,j\notin T}E_{ij}\ge0.
\]

In particular `r_i=sum_{j!=i}E_ij>=0`. If every `r_i=0`, the cut at `{i,j}` gives
`-2E_ij=r_i+r_j-2E_ij>=0`. Each row would consist of nonpositive off-diagonal terms summing to zero,
so all such terms would vanish, contrary to §1.2. Hence
`X^2-Y^2=1^TE1=sum_i r_i>0`, where `X=sum x_i`, `Y=sum y_i` and `tr E=0` was used.
Orient `x` so `X>|Y|`. The singleton inequality is
`Xx_i-Yy_i>=x_i^2-y_i^2`.
If `|x_i|>|y_i|` but `x_i<=0`, its left side is at most
`-X|x_i|+|Y||y_i|<0`, while its right side is positive, a contradiction.
Thus these unlooped vertices have `x_i>0`. Between any two of them,
`x_ix_j>|y_iy_j|`, so `E_ij>0` and there is no edge of `H`.
Every other vertex satisfies `|y_i|>|x_i|`, by the absence of diagonal ties.
If two such `y` coordinates have the same sign, `y_iy_j>|x_ix_j|` and `E_ij<0`.
If they have opposite signs, `E_ij=x_ix_j+|y_iy_j|>0`.
These vertices therefore form at most two looped cliques, with no edges between them.
Every nontrivial cut containing only edges of `H` has strictly negative cut sum and is forbidden.

The remaining initial splits are exhaustive: `a=-1` was treated above; for `a>-1`, order two has
`s(A)^2=(A_11-A_22)^2+4A_12^2`, whose maximum forces opposite diagonal endpoints and `A_12=1`
because `|a|<1`. For `n>=3` one has either `-1<a<=0` or `0<a<1`, the later two branches.
In either branch a graph already consisting of one clique and isolates gives the answer by §1.1;
otherwise it is legitimate to assume it fails that description and derive a strict contradiction.

## 2. The block identities, including their degenerate cases

Source: `all-orders.tex:185-278`. Here `a>-1`, so `gamma>0` and `0<beta<2`;
the symmetric interval was completed in §1.4. In normalized indicator coordinates, a kernel on positive masses
is its array multiplied on both sides by the square roots of those masses. Compression deletes only
zero eigenvalues for cells with identical rows. This explains each real-mass matrix used below.

### 2.1 Two cliques

Let their masses be `P>=B>0` and let `C=N-P-B>=0` be isolate mass.
The matrix `J/beta-H` is a positive rank-one update of `-diag(P,B,0)`.
Interlacing puts its three eigenvalues in the order `L>0,-m,-r`, with `0<=m<=B`.
If `P>B`, an eigenvector at `-B` would, by its `B` coordinate equation, be orthogonal to
the update vector; it would then lie in the original `-B` eigenspace, which has nonzero update overlap.
This is impossible. If `P=B`, that eigenspace has dimension two and exactly one orthogonal direction;
it gives the bottom eigenvalue, not the middle one. Thus `m<B` in both cases.
When `C>0`, the determinant is `PB C/beta>0`, so `m>0`.
The eigenvalue equation at `-m` gives

\[
 \beta=\frac P{P-m}+\frac B{B-m}-\frac C m.
\]

Writing `U=P-m`, `V=B-m`, using `P/U=1+m/U` and `B/V=1+m/V`, this is

\[
 C=\gamma m+\frac{m^2}{U}+\frac{m^2}{V},\qquad
 N=P+B+\gamma m+\frac{m^2}{U}+\frac{m^2}{V}.
\]

If `C=0`, the appended zero is the middle eigenvalue, `m=0`, and the same last identity is `N=P+B`.
In all cases `U>=V>0`. The trace gives `L-r=N/beta-q`, where `q=P+B-m=P+V`.
As `tr(J-beta H)^2=N^2-beta gamma(P^2+B^2)`,

\[
\begin{aligned}
 s^2&=2[N^2-\beta\gamma(P^2+B^2)-\beta^2m^2]-(N-\beta q)^2,\\
 \mathcal D&=\frac{4N^2/c-s^2}{\beta}
 =c(q-N/c)^2+2\gamma(P^2+B^2-q^2)+2\beta m^2.
\end{aligned}
\]

For the second displayed expression in the source, note that
`P^2+B^2-(P+V)^2=m^2-2UV` and
`cP-N=(c-1)U-V-m^2/U-m^2/V`.
Substitute them into the last line and expand around `P-N/c` to obtain

\[
 \mathcal D=c(P-N/c)^2+2m^2(1-V/U)+2(\beta-1)UV+\gamma V^2.
\]

Interchange `P,B` and `U,V`, and average these two expressions with weights
`U/(U+V)` and `V/(U+V)`. The `m^2` terms cancel. The `gamma` terms average to `gamma UV`,
so their combination with `2(beta-1)UV` is `beta UV`, since `beta+gamma=2`.
With `w=V/(U+V)` this proves

\[
 \mathcal D=c[(1-w)(P-N/c)^2+w(B-N/c)^2]+\beta UV. \tag{D2.1}
\]

This includes `P=B` (`w=1/2`) and `C=0` (`m=0`). If `B=0`, do not divide by `V`:
the separate two-group block calculation in §1.1 gives `D=c(P-N/c)^2`, with the source's convention `w=0`.
For two positive integer clique sizes and total integer `N=n`, each squared distance is at least
`dist(n/c,Z)^2`, and `beta UV>0`. Thus this case contradicts the allowance in §1.3.

### 2.2 A separate clique and a clique joined to an independent set

Use masses `B,P,v>0`, total `N=B+P+v`, and array

\[
 \begin{pmatrix}1&1&a\\1&a&1\\a&1&a\end{pmatrix}.
\]

Its determinant after compression is `-gamma beta^2 BPv<0` and it has a positive Rayleigh quotient
on the first coordinate. Thus it has two positive and one negative eigenvalue, denoted
`lambda>=beta m>0>-mu`. Its trace and sum of principal two-by-two minors are

\[
 t=B+a(P+v),\qquad e_2=-\beta B(P+v)+\beta\gamma v(B-P).
\]

Removing the middle eigenvalue leaves sum `t-beta m` and product
`e_2-beta m(t-beta m)`. Therefore

\[
 (\lambda+\mu)^2=t^2+2\beta tm-3\beta^2m^2-4e_2.
\]

Put `q=P+v`, so `t=N-beta q`, `B=N-q`. Then
`t^2+4beta Bq=4N^2/c-beta c(q-N/c)^2`. Substitution gives

\[
 \mathcal D=c(q-N/c)^2+4\gamma v(B-P)-2tm+3\beta m^2. \tag{D2.2}
\]

The second version follows from the exact expansion

\[
 2N+2t-2cP+(\beta-c)v=4(B-P):
\]

expand the weighted squares to get

\[
 \mathcal D=c[(1-\gamma)(P+v-N/c)^2+\gamma(P-N/c)^2]
 +\beta\gamma v^2+2t(\gamma v-m)+3\beta m^2. \tag{D2.3}
\]

These identities need no integer-mass assumption.

### 2.3 Why the nonpositive join comparison is strict

Now `-1<a<=0`, so `0<gamma<=1`. The first-and-last-group minor has polynomial
`g(z)=z^2-(B+av)z+a beta Bv`. The full polynomial is
`f(z)=z^3-tz^2+e_2 z+gamma beta^2 BPv`.
At `h_0=beta gamma v`, substitution and division by `h_0` give

\[
\begin{aligned}
 f(h_0)/h_0
 &=h_0^2-(B+av+aP)h_0-\beta B(P+v)+\beta\gamma v(B-P)+\beta BP\\
 &=g(h_0)-\beta\gamma^2Pv.
\end{aligned}
\]

The constant term of `g` is nonpositive, so its smaller root is nonpositive.
Its larger root is at least `beta m` by interlacing.
If `0<h_0<beta m`, then `g(h_0)<=0` but `f(h_0)>0`: its three factors have signs `+,-,-`.
The displayed evaluation instead makes `f(h_0)<0`. Hence `m<=gamma v`.

If `t>=0`, every non-square term in (D2.3) is nonnegative and `3beta m^2>0`.
The weights `1-gamma,gamma` are nonnegative and sum to one; for integer masses their two squares
each pay at least the rounding distance. If `t<0`, put `D=P+v-B`.
Since `B<-a(P+v)<=P+v`, `D>0`. Subtracting `c(B-N/c)^2` from (D2.2) gives

\[
\begin{aligned}
 \mathcal D-c(B-N/c)^2
 &=\gamma ND+4\gamma v(v-D)-2tm+3\beta m^2\\
 &=\gamma[(2v-D)^2+2BD]-2tm+3\beta m^2>0.
\end{aligned}
\]

The first equality uses `P+v+B=N` and `c-2=gamma`; the second uses `N-D=2B`.
Again the integer square pays the rounding distance. The two trace signs exhaust all possibilities,
and strictness is supplied by `m>0` in both. Boundary masses that are zero do not enter this case:
they reduce to one clique, two cliques, or an all-edge cut already separated elsewhere.

## 3. The two interlacing lists and the master inequality

Source: `negative-all.tex:1-144`. Here `1<=beta<2`, `0<gamma<=1`.
The notation in this section is the negative-branch notation of the source.

### 3.1 Coverage before introducing the lists

We are assuming that `H` is not one clique with isolates.
If `F` has no edge to a looped vertex, the graph has two nonempty cliques and isolates, excluded by (D2.1).
Indeed zero cliques would give `H=0`, and one would already be the excluded target form.
Otherwise consider whether there are two looped cliques and a vertex of `F` that distinguishes
two members of the same clique. If so, this is the mixed-incidence case.
If not, consider whether the rows on `F` differ. If so, this is the differing-row case.
If neither occurs, all `F` rows agree and each looped clique is uniformly adjacent to `F`.
There is at least one adjacent clique. If there were just one clique, any of its neighbors of `F`
would be universal, giving a forbidden all-edge singleton cut. With two cliques, adjacency to both
would give the forbidden all-edge cut from `F` to the looped vertices. Thus precisely one clique
is joined to `F`, and the other is separate, excluded by §2.3.
Finally, with one clique and identical `F` rows but mixed adjacency within that clique, a neighboring
clique vertex is still universal, giving the same forbidden cut. These observations exhaust the cases;
the two surviving alternatives are allowed to overlap and will be eliminated in order.

### 3.2 An elementary interlacing calculation

Let `x_1>=y_1>=x_2>=...>=y_{k-1}>=x_k`, and `r=sum x-sum y`.
Then

\[
 r=x_k+\sum_{i<k}(x_i-y_i)\ge x_k,
 \qquad r=x_1-\sum_{i<k}(y_i-x_{i+1})\le x_1.
\]

Replace `x_1,x_2` by `y_1` and `x'=x_1+x_2-y_1`.
Since `x_2<=x'<=x_1`, after setting `y_1` aside the remaining lists still interlace.
The decrease in the sum of squares is

\[
 x_1^2+x_2^2-y_1^2-(x')^2=2(x_1-y_1)(y_1-x_2)\ge0.
\]

For `P>=x_1`, the change in the product of the two factors is

\[
 (P-y_1)(P-x')-(P-x_1)(P-x_2)=(x_1-y_1)(y_1-x_2)\ge0.
\]

All other factors are nonnegative, so the full product also increases.
Repeat until the survivor is `r`. This proves

\[
 \sum x_i^2\ge r^2+\sum y_i^2,\qquad
 \prod(P-x_i)\le(P-r)\prod(P-y_i).
\]

### 3.3 Matching the two lists and the determinant

Let `p` be the Perron root of `H`, `l,-u` the extremes of `A/beta=J/beta-H`, both positive in magnitude.
Removing `p` leaves `n-1` eigenvalues of `H`; removing `u,-l` leaves `n-2` of `H-J/beta`.
Rank-one interlacing gives an alternating list starting and ending in the first list.
Inserting one zero in each preserves this property: above any threshold the two counts still differ
by zero or one in the same direction. Let the augmented lists be `h_1,...,h_n` and `s_1,...,s_{n-1}`,
with endpoints `h_1=b_+`, `h_n=-b_-`. The trace difference is

\[
 \sum h_i-\sum s_i
 =\operatorname{tr}H-p-[\operatorname{tr}(H-J/\beta)-u+l]
 =n/\beta-(l-u)-p=\delta.
\]

Apply §3.2 first with the `h` list longer: `-b_-<=delta<=b_+`.
Next remove its two endpoints, so the `s` list is longer. Its excess sum is
`d=b_+-b_--delta`, its shorter-list sum of squares is
`rho=tr H^2-p^2-b_+^2-b_-^2`, and its longer-list sum of squares is `tau=sum s_i^2`.
This proves

\[
 -b_-\le d\le b_+,\qquad \tau\ge d^2+\rho,
 \qquad \prod_i(p-s_i)\le(p-d)\prod_{i=2}^{n-1}(p-h_i).
\]

The factors are nonnegative because all eigenvalues of `H` have modulus at most `p`.
If `p=b_+`, the right side of the required secant inequality is zero; its left side is nonnegative
by `p>=u` and `d<=p`. If `p>b_+`, `p` is simple. In its orthonormal eigenbasis with first vector `w`,
the diagonal part of `pI-H+J/beta` has one zero. The determinant expansion of the rank-one update
can only use that zero coordinate. With `v=(1^Tw)^2`, it gives

\[
 (p-u)(p+l)\prod_i(p-s_i)=\frac v\beta\prod_i(p-h_i).
\]

Both products include the padding factor `p`. All `p-h_i` are strictly positive in this case.
Insert the preceding upper bound on the left product and cancel the positive interior product to get

\[
 \beta(p+l)(p-u)(p-d)\ge v(p-b_+)(p+b_-). \tag{D3.1}
\]

### 3.4 Trace and deficit algebra

Set `q=p+delta=n/beta-(l-u)`, `t=tr H^2-q^2`,
`L=(gamma t+beta tau)/2`, and `h=q-n/c`.
Since `delta>=-b_-` and `p>=b_-`, `q>=0`.
Binary entries give `tr(A/beta)^2=n^2/beta^2-gamma tr H^2/beta`.
Writing `z=l-u=n/beta-q`, we have `2lu=l^2+u^2-z^2`; hence

\[
\begin{aligned}
 \beta(p+l)(p-u)
 &=\beta p^2+\beta pz-\frac\beta2(l^2+u^2-z^2)\\
 &=\beta p^2+np-\beta pq+\frac{\gamma(q^2+t)+\beta\tau}{2}-nq+\frac\beta2q^2\\
 &=L+p^2+\gamma p\delta+\delta^2-n\delta.
\end{aligned}
\]

Similarly

\[
\begin{aligned}
 s(A)^2
 &=\beta^2[2(l^2+u^2)-z^2]\\
 &=n^2+2\beta nq-\beta c q^2-2\beta\gamma t-2\beta^2\tau,
\end{aligned}
\]

so

\[
 \Delta=c(q-n/c)^2+2\gamma t+2\beta\tau=ch^2+4L. \tag{D3.2}
\]

### 3.5 From the determinant inequality to the completed square

Define `D=(b_+-delta)(b_-+delta)` and
`W=(v-p)(p-b_+)(p+b_-)/p>=0`. The latter sign follows from
`v=w^TJw>=w^THw=p` and the nonnegative factors.
Direct expansion gives

\[
 (p-b_+)(p+b_-)=(p-\delta)(p-d)-D,
 \quad 2D=t+2p\delta-d^2-\rho.
\]

For the second identity use `b_+-b_-=d+delta` and
`tr H^2-p^2=(b_+-b_-)^2+2b_+b_-+rho`.
Substituting §3.4 in (D3.1), separating `v=p+(v-p)`, and then substituting `2D` yields

\[
\begin{aligned}
 (p-d)L
 &\ge(p-d)[n\delta-(1+\gamma)p\delta-\delta^2]-pD+pW\\
 &=(p-d)[(n-cq)\delta+(c-1)\delta^2]
       -pd\delta-\frac p2(t-d^2-\rho)+pW.
\end{aligned}
\]

Multiply by `gamma` and add `pL=p(gamma t+beta tau)/2` to cancel the terms in `t`.
Let

\[
 x=d/p,\quad M=1+\gamma-\gamma x\ge1,\quad
 \alpha=2\gamma(1-x)/M,\quad G=(1-x)(1+\gamma x)/M.
\]

Division by `pM>0` and insertion into (D3.2) gives

\[
 \Delta\ge ch^2-\frac{4c\gamma(1-x)}M h\delta
 +\frac4M\left[\frac\beta2\tau+\frac\gamma2(d^2+\rho)-\gamma d\delta
 +\gamma(1-x)(c-1)\delta^2+\gamma W\right].
\]

Now `(c-1)M-c gamma(1-x)=1+gamma x`. Completing the square in `h` therefore gives

\[
 \Delta\ge c(h-\alpha\delta)^2+\frac4M(B+\gamma W),\quad
 B=\frac\beta2\tau+\frac\gamma2(d^2+\rho)-\gamma d\delta+\gamma G\delta^2. \tag{D3.3}
\]

No division by `p-d` occurred, so a zero value there is harmless.

## 4. Small compressions, all remaining negative cases, and the necessary inequality

Source: `negative-all.tex:145-332`, together with its initial graph alternatives.

### 4.1 The two- and three-vertex tests

A loop and an unlooped neighbor give `[[1,1],[1,0]]` in `H`, with eigenvalues
`phi=(1+sqrt(5))/2` and `-1/phi`. Interlacing gives
`p>=phi>8/5`, `b_->=1/phi`, and `R=tr H^2-p^2>=1/phi^2=(3-sqrt(5))/2>3/8`.
The last rational inequality follows from `sqrt(5)<9/4`.
The two-by-two characteristic polynomial is `x^2-x-1`.
The bounds used below are `8/5<phi<13/8`: they follow respectively from
`5>(11/5)^2` and `5<(9/4)^2`, so require no decimal approximation.
If two rows on `F` differ, a distinguishing looped vertex gives

\[
 S_3=\begin{pmatrix}1&1&1\\1&1&-1\\1&-1&-1\end{pmatrix},
 \qquad\operatorname{spec}(S_3)=(2,1,-2).
\]

Its characteristic polynomial is `(x-2)(x-1)(x+2)`, obtained by expanding `det(xI-S_3)`.
Since `A/beta=S/2+gamma J/(2beta)`, adding the positive semidefinite term and compressing imply
`lambda_2(A/beta)>=1/2`. This eigenvalue is not an extreme for `n>=3`, so `tau>=1/4`.

### 4.2 Mixed incidence: why exactly two arrays suffice

Choose two vertices in one looped clique distinguished by an `F` vertex, then one vertex in
the other looped clique, and then that `F` vertex. The first two have their mutual edge and loops;
the third has a loop and no edge to the first two; the fourth has no loop and incidences `1,0`
to the first two. Its remaining incidence is the only undetermined binary entry `z=0` or `1`.
Thus precisely the two matrices in source lines 163-165 cover this local case.
Explicitly they are

\[
 H_z=\begin{pmatrix}1&1&0&1\\1&1&0&0\\0&0&1&z\\1&0&z&0\end{pmatrix},\quad z=0,1.
\]

The first three coordinates give eigenvalues `2,1,0`, so the full `H` has `p>=2`, `b_+>=1`.
Their polynomials are

\[
 Q_0(x)=(x-1)(x^3-2x^2-x+1),\qquad Q_1(x)=x^4-3x^3+4x-1.
\]

For an explicit determinant reduction, eliminate the first three coordinates of `xI-H_z`.
Their determinant is `(x-1)x(x-2)`, and the cross-vector adjugate term is
`(x-1)^2+z^2x(x-2)`. Thus
`det(xI-H_z)=x^2(x-1)(x-2)-(x-1)^2-z^2x(x-2)`, which expands to the two polynomials above.
Both determinants are negative and at least two eigenvalues are positive; consequently each has
three positive and one negative root. Two positive roots are at least one.
On `(0,1)` the polynomial is negative before the smallest positive root and positive afterwards.
Since

\[
 Q_0(11/20)=-819/160000<0,\quad Q_1(13/50)=-50989/6250000<0,
\]

the smallest positive roots exceed these tests. Their interlacing copies in the full graph contribute
to `rho` after the Perron, largest remaining positive and most negative roots are removed. Hence
`rho>(11/20)^2` for `z=0`, and `rho>(13/50)^2` for `z=1`.

### 4.3 The middle eigenvalues of the mixed compression

Write `g=gamma`, `beta=2-g`. Direct determinant expansion of `T=J_4/beta-H_z` gives

\[
\begin{aligned}
 P_0(x)&=\beta\det(xI-T)=D(x)+g(-x^4-3x^3-x^2+2x+1),\\
 P_1(x)&=D(x)+g(-x^4-3x^3+4x+1),\\
 D(x)&=2x^4+2x^3-3x^2-2x.
\end{aligned}
\]

One way to reproduce this expansion is
`beta det(xI-T)=beta det(xI+H_z)-1^T adj(xI+H_z)1`.
The two determinant polynomials are `Q_0(-x),Q_1(-x)` from §4.2, and their summed cofactors are
respectively `4x^3+5x^2-2x-2` and `4x^3+3x^2-6x-2`.
Subtracting these from `2Q_z(-x)` gives the common `D(x)`;
subtracting a further `gQ_z(-x)` gives the displayed `P_z`.
The determinant of `T` is `g/beta>0`.
On coordinates `1,2,4`, the vector `(-1,1,2)` is an eigenvector of `S/2` with eigenvalue one
and has nonzero sum, so its Rayleigh quotient for `T` is strictly greater than one.
Rank-one interlacing with `-H_z`, whose second smallest eigenvalue is at most minus one,
makes the bottom eigenvalue of `T` at most minus one. Thus `T` has two positive and two negative roots.
For `0<u<1` and `0<v<1`, the sign condition `P_z(u)>=0` bounds the positive middle root below by `u`,
and `P_z(-v)>=0` bounds the negative middle root above by `-v`: between the two middle roots
the quartic is positive, and between each middle root and its neighboring extreme it is negative.

Use `(u,v)=(2g/5,11/20)` for `z=0`, and
`(u,v)=(g(1+g)/2,1/2-g/5)` for `z=1`.
The positive test is at most one; at the endpoint one it is still strictly below the top extreme.
Substitution gives respectively

\[
\begin{array}{c|cc}
 &P_z(u)&P_z(-v)\\\hline
0&g(125+200g-20g^2-88g^3-16g^4)/625&(6842+819g)/160000\\
1&g^2(1-g)(g^6+3g^5+7g^4+13g^3+12g^2+16g+4)/16
 &(1250-3875g+3300g^2+1040g^3-48g^4-16g^5)/10000.
\end{array}
\]

For the first numerator, `125-20-88-16=1>0`; its other term is nonnegative.
For the last numerator, the quadratic has positive leading coefficient and discriminant `-1484375<0`,
and the remainder is `g^3(1040-48g-16g^2)>=976g^3>=0`.
All tests therefore have the required sign, including `g=1` where `P_1(u)=0`.
Interlacing with the full matrix gives `tau>=u^2+v^2`.

With `h_0=29/100` or `29/500`, the differences
`beta(u^2+v^2)+g h_0-c(1+g)/8` are

\[
 \frac{142-155g+78g^2-64g^3}{400},\qquad
 \frac{250-967g+655g^2+710g^3-250g^5}{1000}.
\]

The first numerator is at least `142-155g+14g^2`, decreasing on `[0,1]` and equal to one at one.
For the second numerator `F`,
`F''=1310+4260g-5000g^3>=570`: this last cubic is concave on `[0,1]`, so its minimum is at an endpoint.
The tangent to `F` at `9/20` is `(8215g+20537)/3200>0`; a convex function is above its tangent
(equivalently, integrate its increasing derivative). Therefore

\[
 \beta\tau+\gamma h_0>c(1+\gamma)/8. \tag{D4.1}
\]

### 4.4 Reduction to `delta>0`, `d/p<1/2`

If `delta<=0`, `0<=q<=p`, so `t=tr H^2-q^2>=R`.
For differing rows, (D3.2) gives
`Delta>=2gamma R+2beta tau>3gamma/4+beta/2=1+gamma/4>c/4`.
For mixed incidence `R>=b_+^2>=1`, and (D4.1) gives

\[
 \Delta\ge2\gamma+2\beta\tau
 >c(1+\gamma)/4+2\gamma(1-h_0)>c/4.
\]

Thus `delta>0` in both surviving cases. Also `delta<=b_+<=p`.
If `d/p>=1/2`, then `d-delta=2d-b_++b_->=b_-`.
Here `G>=0`: the list bounds give `-1<=x<=1`, hence `1-x>=0` and
`1+gamma x>=1-gamma>=0`, with positive denominator `M`.
Since `G>=0`, `tau>=d^2+rho`, `gamma<=1` and `delta>0`,

\[
 B\ge d^2-\gamma d\delta\ge d(d-\delta)\ge db_-\ge p b_-/2\ge1/2.
\]

But (D3.3) and `Delta<=c/4` require `B<=cM/16`.
In this range `M<=1+gamma/2`, so `cM/16<=(2+gamma)(1+gamma/2)/16<=9/32<1/2`.
This contradiction proves `d/p<1/2`.

### 4.5 The necessary inequality and exclusion of mixed incidence

For `0<=x=d/p<1/2`,

\[
 G-\tfrac12=\frac{(1-2x)(1-\gamma+\gamma x)}{2M}\ge0.
\]

For `x<0`, `G-x=(1-2x)/M>=1/2`, since
`2(1-2x)-M=1-gamma+(gamma-4)x>=0`.
If `d>=0`, inserting `G>=1/2` in `2B` gives
`2B>=beta tau+gamma[rho+(delta-d)^2]`.
If `d<0`, the difference between `2B` and `beta tau+gamma(rho+delta^2+d^2)` is at least
`-2gamma d delta+2gamma(d/p)delta^2=-2gamma d delta(1-delta/p)>=0`.
Write `d_+=max(d,0)`, `d_-=max(-d,0)`. In both cases maximality implies

\[
 \beta\tau+\gamma[\rho+(\delta-d_+)^2+d_-^2+2W]
 \le2(B+\gamma W)\le\frac{c(1+\gamma-\gamma d/p)}8. \tag{D4.2}
\]

Move `-c gamma d/(8p)` from right to left.
For any real `d`, `d_-^2+cd/(8p)>=-(c/(16p))^2`: for `d>=0` the left side is nonnegative,
and for `d<0` this is completion of the square.
In mixed incidence `p>=2`, so the subtracted square is at most `9/1024`.
Moreover
`(11/20)^2-9/1024>29/100` and `(13/50)^2-9/1024>29/500`.
The two positive differences here are exactly `19/5120` and `519/640000`.
Dropping the other nonnegative terms from the moved version of (D4.2) would give
`beta tau+gamma h_0<c(1+gamma)/8`, contrary to (D4.1).
Mixed incidence is thus excluded. The differing-row case must hold thereafter.

### 4.6 The stronger interlacing estimate

Now `b_+>=delta>0` and `b_->0`, so the padding zeros are not the removed ends.
Let the remaining eigenvalues of `-H` be `z_i`, and the middle eigenvalues of `A/beta` be `t_i`,
with `t_i>=z_i>=t_{i+1}`. Their squared sums are `rho,tau`, and their sum difference is `-d`.
Put `lambda=t_1>=1/2`, `a_i=z_i-t_{i+1}>=0`. Then `sum a_i=lambda+d`.
For `d>=0` this is positive, so the `z` list cannot be empty.
Interlacing also gives `z_{i+1}<=z_i-a_i`, hence
`z_i<=sqrt(rho)-sum_{j<i}a_j`. Consequently

\[
\begin{aligned}
 \tau-\rho
 &=\lambda^2+\sum_i(a_i^2-2z_i a_i)\\
 &\ge\lambda^2+\sum_i a_i^2
       -2\sqrt\rho\sum_i a_i+2\sum_{j<i}a_ja_i\\
 &=\lambda^2+(\lambda+d)^2-2\sqrt\rho(\lambda+d).
\end{aligned}
\]

Combine this with `tau>=d^2+rho`. When `sqrt(rho)<1/2`,
`(lambda+d)(lambda-sqrt(rho))` increases for `lambda>=1/2`;
when `sqrt(rho)>=1/2`, use just the other inequality. Thus

\[
 \tau+\rho\ge d^2+2\rho+2(1/2+d)(1/2-\sqrt\rho)_+.
\]

For `y=sqrt(rho)<=1/2`, the right side is
`d^2+1/2+d+2y^2-(1+2d)y`, minimized at `y=(1/2+d)/2` if `d<=1/2`, and at `y=1/2` otherwise.
For `y>=1/2` its minimum is also at `1/2`. Therefore

\[
 \tau+\rho\ge
 \begin{cases}3/8+d/2+d^2/2,&0\le d\le1/2,\\d^2+1/2,&d\ge1/2.\end{cases} \tag{D4.3}
\]

If `d>=1/2`, the left side of (D4.2) is at least
`beta tau+gamma rho=2(1-gamma)tau+gamma(tau+rho)>=1/2+gamma/4`.
Subtracting `c(1+gamma)/8` leaves `(1-gamma)(gamma+2)/8>=0`, while the actual right side
of (D4.2) is strictly smaller than this baseline because `gamma d>0`. Thus `d<1/2`.
If `d<0` and `delta>=9/10`, the moved left side minus its baseline is at least

\[
 \beta/4+\gamma[81/100-(15/128)^2]-c(1+\gamma)/8>0.
\]

This quadratic is concave in `gamma`. At zero it is `1/4`; at one it is
`31/100-225/16384>0`. Here `1/p<5/8` bounds the completed-square subtraction.
So the remaining negative-`d` case has `delta<9/10`.

### 4.7 Perron component a clique versus a nonclique

Choose a Perron vector supported on one connected component attaining `p`.
If that component is a clique, it has no incident `F` edge.
Some other looped clique must have `F` neighbors. Mixed incidence has already been excluded,
so each of its vertices has the same nonempty neighbor set in `F`. Its component is one clique
joined to an independent set and has exactly two nonzero eigenvalues, one positive and one negative.
All other vertices are isolated. Thus `rho=0` and `b_+-b_-=d+delta` is the integer size of that clique,
at least one. For `d<0` this gives `delta>1`, already excluded.
For `0<=d<1/2`, `delta>=1-d` and (D4.3) before minimization give

\[
 \tau+(\delta-d)^2\ge d^2+d+1/2+(1-2d)^2
 =5(d-3/10)^2+21/20\ge21/20.
\]

Hence the left side of (D4.2) is at least
`(1-gamma)/2+21gamma/20`, strictly larger than the baseline by
`(1-gamma)(gamma+2)/8+3gamma/10>0`.
This excludes a clique Perron component. A chosen component is either a clique or is not;
the sole remaining case is the nonclique treated next.

## 5. Nonclique Perron cost and the final negative inequalities

Source: `negative-all.tex:333-422`.

### 5.1 The ordered-pair argument

Let `w>=0` be a unit Perron vector on the chosen component and `v=(sum w_i)^2`.
Such a vector can be supported on a component attaining the full spectral radius, since `H` is block
diagonal across components. It is positive on that component: a zero coordinate adjacent to a positive
one contradicts `pw_i=sum_j H_ij w_j`, and connectedness propagates this to all its vertices.
Set `z_i=pw_i/sqrt(v)`. The eigenvector equation and binary nonnegative entries imply `0<=z_i<=1`.
Also

\[
 \sum z_i=p,\quad \sum z_i^2=p^2/v,\quad
 S:=\sum z_i(1-z_i)=p-p^2/v,
 \quad\sum_{H_{ij}=0}z_i z_j=p^2-p\sum z_i^2=pS.
\]

The pair sum is ordered and includes loops. It follows exactly that
`p(v-p)=(v/p)sum_{H_ij=0}z_i z_j`.
Suppose `p(v-p)<p/(p+2)`, equivalently `v<p+1/(p+2)`.
Since `p-p^2/v` increases with `v`,

\[
 S< p-\frac{p^2}{p+1/(p+2)}=\frac p{(p+1)^2}.
\]

On `[1/(p+1),p/(p+1)]`, `z(1-z)>=p/(p+1)^2`.
Thus every coordinate is strictly below the first endpoint or strictly above the second.
If all were small, `S>p sum z_i/(p+1)=p^2/(p+1)>p/(p+1)^2`, a contradiction.
So a large coordinate exists. Any missing ordered pair of large coordinates, including a missing loop,
would have weight greater than `p^2/(p+1)^2`, whereas the total missing weight `pS` is smaller.
All such pairs are edges. A small coordinate cannot neighbor a large one: the eigenvector equation
would imply `pz_small>=z_large>p/(p+1)`, contrary to `z_small<1/(p+1)`.
The large coordinates therefore form a whole looped clique component.
Their positivity puts them in the chosen component (all other coordinates of `w` are zero), contradicting
that component's being a nonclique. We have proved
`p(v-p)>=p/(p+2)>4/9`, the final inequality using `p>8/5`.

### 5.2 The estimate for `W`, with the `tau` term retained

Put `u=1/p<5/8`, `omega=4/9`. Nonnegativity of `(p-b_+)(p+b_-)` allows the preceding strict bound
to be weakened to

\[
 2\gamma W\ge2\gamma\omega[1-(d+\delta)u-b_+b_-u^2].
\]

Use `2b_+b_-=2p delta+t-rho-d^2-2d delta`, established in §3.5. The result is

\[
 2\gamma W\ge\gamma A_0-\gamma\omega u^2t+\gamma\omega u^2\rho,
 \quad A_0=2\omega[1-(d+2\delta)u]+\omega u^2(d^2+2d\delta).
\]

From (D3.2) and `Delta<=c/4`, `gamma t<=c/8-beta tau`.
Since `rho>=0`, `tau>=1/4`, this proves

\[
 2\gamma W\ge\gamma A_0+\omega u^2(\beta/4-c/8). \tag{D5.1}
\]

### 5.3 Negative `d`

This case has `delta<9/10`. In `A_0+cdu/8`, the terms involving `d` are

\[
 du[-2\omega+2\omega\delta u+c/8]+\omega u^2d^2\ge0.
\]

Indeed `2omega(1-delta u)>2(4/9)(1-(9/10)(5/8))=7/18>3/8>=c/8`,
so the bracket is negative and `d<0` makes the first term nonnegative.
Move the right side of (D4.2) to the left and use (D5.1). Dropping nonnegative `rho,d^2` and these
`d` terms gives a lower bound

\[
 \frac\beta4-\frac{c(1+\gamma)}8+2\gamma\omega
 +\omega u^2(\beta/4-c/8)+\gamma(\delta^2-4\omega u\delta).
\]

Complete the square `delta^2-4omega u delta=(delta-2omega u)^2-4omega^2u^2`.
The resulting bound is

\[
 E_-=\beta/4-c(1+\gamma)/8+2\gamma\omega
 +u^2[\omega(\beta/4-c/8)-4\gamma\omega^2].
\]

For fixed `u`, this is concave in `gamma` (its quadratic coefficient is `-1/8`).
At zero it is `1/4+omega u^2/4>0`. At one it is
`7/18-(137/162)u^2`, minimized on `[0,5/8]` at `5/8`, where it equals `607/10368>0`.
Concavity puts every intermediate value above the line between these positive endpoints.
This contradicts the required nonpositive left-minus-right difference.

### 5.4 Nonnegative `d`

Now `0<=d<1/2`. Use
`beta tau+gamma rho=2(1-gamma)tau+gamma(tau+rho)`, then (D4.3), `tau>=1/4`, and (D5.1).
The left-minus-right difference in (D4.2) is at least

\[
\begin{aligned}
 E_0={}&(1-\gamma)/2+
 \gamma[3/8+d/2+d^2/2+(\delta-d)^2+A_0]\\
 &+\omega u^2(\beta/4-c/8)-c(1+\gamma-\gamma du)/8.
\end{aligned}
\]

Its coefficient of `gamma^2` is `-(1-du)/8<0`, so it is concave at fixed `u,d,delta`.
At zero it is `1/4+omega u^2/4>0`.
At one, the difference quotient in `u` of `A_0+3du/8` between two values with midpoint `ubar` is

\[
 d(3/8-2\omega+2\omega\bar u d)-4\omega\delta(1-\bar u d)<0.
\]

The first bracket is at most `3/8-8/9+(8/9)(5/8)(1/2)<0`;
the second term is negative because `delta>0` and `ubar d<1`.
The remaining quadratic term at `gamma=1` is `-omega u^2/8`, also decreasing.
Hence `E_0` is minimized there at `u=5/8`. Direct square completion gives
first the expanded polynomial

\[
 E_0\big|_{\gamma=1,u=5/8}
 =\delta^2-\frac{119}{72}d\delta-\frac{10}{9}\delta
  +\frac{241}{144}d^2+\frac{103}{576}d+\frac{63}{128},
\]

and then

\[
 E_0\big|_{\gamma=1,u=5/8}
 =\left(\delta-\frac{119d+80}{144}\right)^2
 +\frac{20543d^2-15332d+3806}{20736}>0.
\]

The last numerator has leading coefficient `20543>0` and discriminant `-77676408<0`;
its minimum is positive by the quadratic formula or another square completion.
Concavity again gives positivity at every `0<gamma<=1`.
The signs `d<0` and `0<=d<1/2` exhaust what survived §4.6, so the nonpositive branch is complete.

## 6. Positive normalization, resolvents, and the exhaustive replacement split

Source: `positive-all.tex:1-234`. Reset the preceding local variables.
Now `0<a<1`, `0<beta<1`, `gamma=2-beta`, `c=4-beta`.

### 6.1 Normalization and all resolvent-domain bounds

Write the original bottom eigenvalue as `-beta r`, `r>0`, with ordinary unit vector `y`.
Let `i=sum y_+`, `j=sum y_-`, so `||y||_1=i+j`, `sum y=i-j`.
Discarding negative cross terms in `y^THy` and bounding same-sign entries by one gives

\[
 y^THy\le i^2+j^2=\frac{(i+j)^2+(i-j)^2}{2}.
\]

Consequently
`r=y^THy-(sum y)^2/beta <=||y||_1^2/2+(1/2-1/beta)(sum y)^2<=n/2`.
Give each vertex mass `h=1/r`. All eigenvalues of kernels on these equal masses are the original
matrix eigenvalues divided by `r`; thus `J/beta-H` has extremes `L,-1`, total mass `N=n/r>=2`,
and `s(A)/r=beta(L+1)>N`. Its top eigenvalue for `J-beta H` is at most `N` because its entries
are at most one and its top eigenvector is positive. Hence

\[
 \eta=1/L\ge\beta/N,\quad L>N/\beta-1,\quad
 \eta<\frac\beta{N-\beta}<1.
\]

Since `N/beta-1>N-1>=N/2`, `L>N/2`.
Also `eta(N-1)<beta(N-1)/(N-beta)<beta`, since `beta<1`.
For `n>=4`, the spread comparison gives
`beta(1+1/eta)>=N sqrt(4/c-beta c/(4n^2))`.
Both `beta^2(4-beta)` and `beta(4-beta)^2` increase on `[0,1]`, since their derivatives are
`beta(8-3beta)` and `(4-beta)(4-3beta)`, respectively. It follows that

\[
 \frac{\beta^2c}{4-\beta c^2/(4n^2)}
 \le\frac3{4-9/64}=\frac{192}{247}<\frac{64}{81}.
\]

The last gap is `256/20007>0`. Thus `2<=N<(8/9)(1+1/eta)`, giving `eta<4/5`.

### 6.2 Why the graphs are finite words

For a symmetric nonnegative matrix, replacing an eigenvector of largest absolute eigenvalue by its
absolute value gives a Rayleigh quotient at least that absolute eigenvalue. A top eigenvector can
therefore be chosen nonnegative. If entries are positive, the eigenvector equation makes every
coordinate strictly positive. Choose this `x>0` for the original positive matrix.
Multiplying the ordinary unit `x,y` by the same factor `sqrt(r)` makes them unit in the weighted space
and preserves all coefficient signs. Thus `H_ij=1` exactly when `y_i y_j>x_i x_j`.
There are no edges between different signs of `y` and zeros of `y` are isolated.
On one sign set order `t_i=|y_i|/x_i`. No product equals one, by the no-tie result.
If `t_min t_max>1`, every product with the largest ratio exceeds one, including its square;
that vertex is universal and looped. Otherwise `t_min t_max<1`, every product with the smallest ratio
is less than one, including its square; that vertex is isolated and unlooped.
Remove that vertex and repeat. Reversing the deletions gives a finite word in `I,U`.
Its last `U` is adjacent to all earlier vertices; all subsequent `I` vertices are isolated.
Thus the active part is one connected component with a looped universal vertex.
This includes a single clique; if the graph is empty, there is no active part.

### 6.3 The two functionals and positivity

For a kernel `D` of mass `T`,

\[
 Y(z)=1+z\langle1,(I-zD)^{-1}1\rangle,
 \quad F(z)=\frac{Y(z)-1-zT}{z^2}
 =\langle1,D(I-zD)^{-1}1\rangle.
\]

The equality follows from `(I-zD)^-1-I=zD(I-zD)^-1`.
Disjoint unions split the operator into blocks, so `F` adds, and an isolate gives zero.
A clique of mass `b` acts on constants by multiplication by `b`, so
`K_b=F(-eta)=b^2/(1+eta b)` and `G_b=F(1)=b^2/(1-b)` when `b<1`.

For any kernel with entries in `[0,1]`, a unit function's positive and negative integrals `i,j`
give a Rayleigh quotient at least `-2ij>=-(i+j)^2/2>=-N/2` by Cauchy-Schwarz.
Thus `LI+D` is positive definite for mass at most `N`, since `L>N/2`.
For the original `H`, its top-vector equation is
`(LI+H)x=<1,x>1/beta`, whence

\[
 g_H=(I+\eta H)^{-1}1=\frac{\beta Lx}{\langle1,x\rangle}>0,
 \quad\langle1,g_H\rangle=\beta L,
 \quad K_H=L(N-\beta L).
\]

The last identity follows by pairing `g_H=1-eta H g_H` with `1`.
For a graph of mass `T` with `eta T<1`, let `u=min g_D`, `v=max g_D`.
If `u<=0`, `v>0` (otherwise `1-eta Dg_D>=1` contradicts the solution).
The equation gives `u>=1-eta T v`, `v<=1-eta T u`, hence
`(1-eta^2T^2)u>=1-eta T>0`, impossible.
Thus `g_D>0`, and the equation now gives `g_D<=1`, then `g_D>=1-eta T`.
On a clique of any mass its constant value is `1/(1+eta T)`, so the same positivity holds there.

For `q=rad(D)<1`, the operator `I-D` is positive definite.
If `u=(I-D)^-1 1` has negative part `u_-` and positive part `u_+`,

\[
 0<\langle u_-,1\rangle
 =-\langle u_-,Du_+\rangle-\langle u_-,(I-D)u_-\rangle<0,
\]

contradiction. Hence `u>=0` and `u=1+Du>=1`.
For `D<=E` on the same weighted space, both with roots below one, the inverse identity gives

\[
 G_E-G_D
 =\langle1,[(I-E)^{-1}-(I-D)^{-1}]1\rangle
 =\langle u_E,(E-D)u_D\rangle\ge0.
\]

It is strict if an entry increases on positive masses, since both functions are at least one.
Splitting cells, with constant kernel entries, supplies a common space without changing either functional.

### 6.4 The exact remainder and all its estimates

Let `w>=0` be a unit Perron vector for a nonzero binary kernel `D`, root `q>0`.
Put `f=qw/<1,w>`. The equation `qw=Dw<=<1,w>1` gives `0<=f<=1`.
Also `Df=qf`, `<1,f>=q`, and
`<D1,f>=<1,Df>=q^2`. Binary entries give
`M=tr D^2=<1,D1>`, so the nonnegative function `D(1-f)` has integral `R=M-q^2>=0`.
Since `(I-zD)^-1 f=f/(1-zq)`, symmetry gives

\[
\begin{aligned}
 F(z)-q^2/(1-zq)
 &=\langle D1,(I-zD)^{-1}1\rangle
   -\langle Df,(I-zD)^{-1}1\rangle\\
 &=\langle D(1-f),(I-zD)^{-1}1\rangle.
\end{aligned}
\]

At `z=-eta`, this is at least `R min g_D` whenever that solution is positive.
At `z=1`, the solution `u_D>=1` and
`u_D=1+Du_D<=1+<1,u_D>1=(1+T+G)1`.
Therefore `0<=G-G_q<=R(1+T+G)`. For a whole component of the original graph,
the negative-resolvent solution is the restriction of `g_H>0`.

### 6.5 Positive-sum pressure and a valid bottom eigenvalue

Orient the bottom vector so `Y=<1,y>>=0`. Its signs are both nonempty because it is orthogonal
to `x>0`. If `Y>0`, multiply `y` by `beta/Y`. The two sign equations are
`H_P t=t+1`, `H_Q u=u-1`, with `t,u>0`, and `<1,t>-<1,u>=beta`.
A zero `y` coordinate would be isolated and its eigenvector equation would read `Y=0`, impossible.
If `Q` has nonzero Perron vector `w`, pairing gives
`q_Q<1`, since `(1-q_Q)<w,u>=<w,1>>0`. For the empty deficit this root is zero.
Put `B_0=<1,t>`. Then `t_i<=B_0-1`, so `B_0>1` and
`T_P>=B_0/(B_0-1)=p_0>1`. Moreover
`H_Pt=t+1>=p_0 t`; pairing with its nonnegative Perron vector proves `q_P>=p_0`.
Pointwise, the inequality follows from `1>=t_i/(B_0-1)` and
`p_0=1+1/(B_0-1)`.
The second equation gives `u=(I-H_Q)^-1 1`, so `<1,u>=T_Q+G_Q`.
Hence

\[
 N+\beta+G_Q=T_P+B_0
 \ge p_0+\frac{p_0}{p_0-1}=\frac{p_0^2}{p_0-1}\ge4.
\]

The last inequality is `(p_0-2)^2/(p_0-1)>=0`.
If `P` is a clique, its equation gives `B_0=T_P/(T_P-1)` and its actual mass `p=T_P=p_0`
satisfies `p^2/(p-1)=N+beta+G_Q`; keep this actual mass even if it exceeds two.
Otherwise choose the smaller root `1<p<=2` of that equation.
The function `p^2/(p-1)` decreases on `(1,2]`, because its derivative is `1-1/(p-1)^2<=0`.
Thus `p<=p_0` if `p_0<=2`, and trivially if `p_0>2`.
By §6.4 and increasing `K_q=q^2/(1+eta q)`, `K_P>=K_{q_P}>=K_p`.
The derivative of the clique cost is `q(2+eta q)/(1+eta q)^2>0` for `q>0`.

Define `0<=b<1` by `b^2/(1-b)=G_Q`; this is unique since its derivative is
`b(2-b)/(1-b)^2>0` and its range is `[0,infinity)`.
If `T_Q>=1`, `T_Q>=b` is immediate. If `T_Q<1`, entrywise comparison with its full clique gives
`G_Q<=G_{T_Q}`, hence again `T_Q>=b`.
There is room to replace `P` by the `p` clique, pad isolates, and put any graph with the same `G_Q`
and root below one on mass at most `N-p`.
For that replacement `Hhat`, `I-Hhat` is invertible: its clique root is `p>1`, all other roots are below one.
Writing `v=(I-Hhat)^-1 1`,

\[
 \langle1,v\rangle=N-\frac{p^2}{p-1}+G_Q=-\beta,
 \quad(J/\beta-\widehat H)v=-1-(v-1)=-v.
\]

There is exactly one eigenvalue of `-Hhat` below `-1`, all others are strictly above it.
Positive rank-one interlacing therefore puts every eigenvalue except possibly the bottom above `-1`.
The constructed eigenvalue is consequently the bottom.

### 6.6 Zero-sum case and exhaustive cost split

If `Y=0`, the restrictions of `|y|` to each sign set satisfy `H_P|y|=|y|`, `H_Q|y|=|y|`.
Pairing these strictly positive vectors with Perron vectors proves both roots are exactly one.
Each sign set has mass at least its root, so two cliques of mass one fit in total mass `N`.
Their difference of indicators is an eigenvector of `J/beta-Hhat` with eigenvalue `-1`;
the other eigenvalues are no smaller, since `-Hhat>=-I` and the update is positive semidefinite.
Set `p=b=1`. The exact remainder at `-eta`, not an inverse at one, proves both cost savings nonnegative.
These two sum signs exhaust the orientation `Y>=0`.

In the positive-sum case either `K_Q<K_b` or `K_Q>=K_b`, including equality in the latter.
The first case will use the join comparison (§§7-8); the latter uses two cliques (§§9-10).
The zero-sum case goes directly to two cliques. The join case will not use integrality of `p/h`.
If `G_Q=0`, the nonnegative-resolvent formula implies there are no edges on `Q`, so `b=0`,
`K_Q=K_b=0`: it is in the second, not the join, case.

### 6.7 Quantitative spread gain at the original `eta`

For any of the valid replacements with `K_H-K_Hhat=kappa>=0`, put
`g=(I+eta Hhat)^-1 1`. Every nonclique replacement component has mass at most `N-1`, because the
other clique has mass at least one. Thus `eta T<beta<1` on that component; clique solutions are positive
at any mass. §6.3 gives `0<g<=1` throughout. Consequently

\[
 \langle1,g\rangle=N-K_{\widehat H}/L=\beta L+\kappa/L,
 \quad(J/\beta-\widehat H)g=Lg+\frac{\kappa}{\beta L}1.
\]

Since `<1,g>>=<g,g>>0`, its Rayleigh quotient yields `Lhat>=L+kappa/(beta L)`.
Both graphs have bottom eigenvalue `-1`. Therefore

\[
 \beta[(\widehat L+1)^2-(L+1)^2]
 \ge2\beta(L+1)\frac\kappa{\beta L}=2(1+\eta)\kappa.
\]

With `D(D)=(4N^2/c-s(J-beta D)^2)/beta` and `d_*=dist(N/c,hZ)`, this proves

\[
 \mathcal D(\widehat H)+2(1+\eta)\kappa
 \le\mathcal D(H)=h^2\Delta\le c d_*^2\le ch^2/4. \tag{D6.1}
\]

Only maximality in the original integer-sized problem gave the last inequality;
no maximality over real masses is being assumed.

## 7. The finite word exchange, with both run orders

Source: `positive-all.tex:235-391`. In this section only, `a,b` are run boundaries, not the entry endpoint.
Assume `G>0`, root below one, `0<eta<1`, and `eta T<1`.

### 7.1 Run updates, domains, and induction

An isolated run of mass `t` adds `t` to `<1,(I-zD)^-1 1>`, so sends `Y` to `Y+zt`.
For a universal run let its solution value be `w_new`.
On the old coordinates the solution is multiplied by `1+zt w_new`.
The new-coordinate equation is
`w_new=(1+zt w_new)(1+z<1,w_old>)=(1+zt w_new)Y_old`,
so `w_new=Y_old/(1-ztY_old)` and `Y_new=Y_old/(1-ztY_old)`.
For the last equality, sum the old and new solutions explicitly:
`Y_new=1+z[(1+ztw_new)<1,w_old>+tw_new]=Y_old(1+ztw_new)=w_new`.
Thus a universal run sends `1/Y` to `1/Y-zt`.
At `z=1`, the Schur complement in `I-D` for its new constant coordinate is
`1-t-t<1,(I-D_old)^-1 1>=1-tY_old(1)`. Feasibility requires precisely its positivity.
An isolated run has no extra feasibility condition. At `z=-eta`, §6.3 gives
`1-eta T<=Y(-eta)=1-eta<1,g_D><=1`, so it is strictly positive.
Both updates increase with the incoming value: their derivatives are `1` and `1/(1-ztY)^2`.
Keeping the first three runs' mass and `G` keeps `Y(1)=1+T_0+G` fixed and preserves the feasible suffix.
Lowering their `K` lowers `Y(-eta)=1-eta T_0+eta^2 K`, and hence lowers the final cost through that suffix.

A word with at most two runs already has the required form. Any longer word has alternating
first three runs, either `IUI` or `UIU`, all with positive lengths. Replacing these by two decreases
the run count (possibly further when neighboring operations merge). Finite induction is enough.

### 7.2 Both two-run endpoints exist

From the updates, an `I(a)U(u)` with trailing isolates has

\[
 F(z)=\frac{u[u+2a+za(u+a)]}{1-zu-z^2ua},\qquad u(1+a)<1. \tag{D7.1}
\]

Indeed `Y=(1+za)/(1-zu(1+za))` before the trailing isolates; subtracting `1+z(a+u)`
and dividing by `z^2` gives that numerator. Trailing isolates add no `F`.
For the `UI` endpoint choose the unique clique size `b_0` with `G_{b_0}=G`.
If `T_0>=1`, `b_0<1<=T_0`; if `T_0<1`, adding all missing edges of the three-run graph
strictly increases `G`, so `G<G_{T_0}` and `b_0<T_0`.
For the `IU` endpoint let `a=T_0-u`. Equation (D7.1) at one is

\[
 G[1-(1+T_0)u+u^2]=u[T_0(2+T_0)-(1+T_0)u].
\]

The left minus right is an upward quadratic, with constant term `G>0`.
If `T_0<1`, its value at `u=T_0` is `G(1-T_0)-T_0^2<0`.
If `T_0>=1`, at `u=1` its left side is `G(1-T_0)<=0`, while its right side is positive.
The smaller root is therefore strictly between zero and `min(T_0,1)`.
Its right side is positive, since its bracket exceeds
`T_0(2+T_0)-(1+T_0)T_0=T_0>0`.
Thus its denominator `1-u(1+a)>0`, proving feasibility.
For fixed total mass increasing universal mass includes the previous graph entrywise (split cells as needed),
so `G` increases strictly wherever feasible.

Write the original triple as first two lengths `(a,u)`, with third length `T_0-a-u>0`.
Let `epsilon=1` for `IUI`, `epsilon=-1` for `UIU`.
Its two endpoints are `(0,u_0)` and `(b,v)` with `b+v=T_0`.
For `UIU`, the `UI` endpoint clique has mass `b>a`: the original triple strictly contains the
first clique, so its `G` strictly exceeds that clique's cost.
For `IUI`, if the `IU` endpoint had `v>=T_0-a`, its universal region would include the original
universal region and also some original trailing isolates, strictly increasing `G` or reaching the pole.
Therefore `v<T_0-a`, again `b>a`.

### 7.3 A subtraction formula and its sign, including the reciprocal

For any pair `(a,u),(b,v)` of the same type and same `G,T_0`, `0<=a<b`, put
`w=epsilon z`, `D_a=1/(1+wa)`, `L_a=D_a-wu`, and similarly `D_b,L_b`.
The update formulas give
`Y_a(z)^epsilon=1/L_a+w(T_0-a-u)`; swapping `I,U` inverts `Y` and replaces `z` by `-z`.
Feasibility and `eta T<1` make the denominators positive at both needed arguments.
More explicitly, for `epsilon=1`, the values of `L_a` are
`1/(1+a)-u>0` at `z=1` (the prefix Schur complement), and
`1/(1-eta a)+eta u>0` at `z=-eta`.
For `epsilon=-1`, they are `1/(1-a)+u>0` at `z=1` (the initial clique has `a<1`), and
`1/(1+eta a)-eta u>0` at `z=-eta`.
For the latter, `eta(a+u)<1` gives
`eta u(1+eta a)<(1-eta a)(1+eta a)=1-(eta a)^2<=1`.
The same four statements hold for `b,v`, including a zero initial length.
Put `r_0=(b+v-a-u)/(b-a)`. Since
`D_a-D_b=w(b-a)D_aD_b` and `v-u=(b-a)(r_0-1)`,

\[
\begin{aligned}
 L_aL_b(Y_b^\epsilon-Y_a^\epsilon)
 &=L_a-L_b+wL_aL_b(a+u-b-v)\\
 &=w(b-a)[(1-L_aL_b)r_0-(1-D_aD_b)].
\end{aligned}
\]

Define `1+H(w)=(1-L_aL_b)/(1-D_aD_b)`.
When `w>0`, `0<L_i<D_i<=1`; hence `1-L_aL_b>1-D_aD_b>0`.
When `w<0`, `L_i>D_i>=1`; hence both differences are negative and their ratio again exceeds one.
Thus `H(w)>0`. At `z=1` the left side vanishes, giving
`r_0=1/(1+H(epsilon))` in `(0,1)`, so `v<u`.
At the other argument, `w(1-L_aL_b)>0` in both sign cases. The sign of the difference of powers
is therefore the sign of `H(-epsilon eta)-H(epsilon)`.
For `epsilon=-1`, a difference of reciprocals has the opposite sign from the difference of values.
As `K` has the sign of the change in `Y(-eta)` at fixed mass, the cost change has sign
`epsilon[H(-epsilon eta)-H(epsilon)]`.

### 7.4 The full crossing numerator

Expansion of the definition yields

\[
 H(w)=\frac{u(1+wa)+v(1+wb)-wuv(1+wa)(1+wb)}{a+b+wab}.
\]

For an explicit subtraction, put `A=a+b`, `B=ab`, `C=ua+vb-uv`, `U=u+v`.
Its numerator is `U+Cw-uv A w^2-uv B w^3`.
For two arguments `w_1,w_2`, the cross-multiplied numerator of `H(w_2)-H(w_1)` is

\[
 (w_2-w_1)\{a^2u+b^2v-uv[A+A^2(w_1+w_2)
       +AB(w_1+w_2)^2+B^2w_1w_2(w_1+w_2)]\}.
\]

This follows by subtracting the constant, linear, quadratic and cubic terms separately;
the quadratic/cubic mixed terms combine to `-uv AB(w_1+w_2)^2`.
Take `w_1=epsilon`, `w_2=-epsilon eta`, `k=1-eta`.
Their sum is `epsilon k`, product `-eta`, and difference `-epsilon(1+eta)`.
The bracket multiplied by `epsilon(w_2-w_1)` is consequently `(1+eta)uvZ`, where

\[
 Z=(a+b)(1+\epsilon ka)(1+\epsilon kb)-\epsilon\eta k a^2b^2-a^2/v-b^2/u. \tag{D7.2}
\]

The common denominators are positive. For `epsilon=-1`, `a,b<1` because they are initial clique masses,
so `a+b-ab>0`; the other factor is `a+b+eta ab>0`.
For `epsilon=1`, `eta a,eta b<1`, so `a+b-eta ab=a+(1-eta a)b>0`;
the other factor is positive as well. Thus the cost change has exactly the sign of `Z`.

### 7.5 Choosing an endpoint in each exhaustive run case

If endpoint `(0,u_0)` has no greater cost, choose it. Otherwise the cost change from it to `(a,u)`
is negative. Formula (D7.2) with first boundary zero reduces to
`a(1+epsilon ka)-a^2/u_0<0`, hence `1/u_0>1/a+epsilon k`.

For `UIU`, `0<a<b<1`, and §7.3 gives `1/v>1/u>1/u_0>1/a-k`.
Therefore `a^2/v+b^2/u>(a^2+b^2)(1/a-k)`.
Subtracting the non-quartic positive part of (D7.2) gives

\[
 (a^2+b^2)(1/a-k)-(a+b)(1-ka)(1-kb)
 =(1-ka)[b(b-a)/a+kb(a+b)].
\]

Here `1-ka>eta`. The right side is greater than `eta k b(a+b)`, which is greater than
`eta k a^2b^2`, since `a+b>a^2b` for `0<a,b<1`. Thus `Z<0`, including its positive quartic term.
The strict coefficient bound is `1-ka-eta=k(1-a)>0`.

For `IUI`, put `C=1+ka`; `eta a<1`. The strict endpoint inequality gives `u_0<a/C`, so
`G=u_0^2/(1-u_0)<a^2/[C(1-eta a)]`.
From (D7.1), discarding the positive numerator term `u^2(1+a)` gives

\[
 \frac{ua(2+a)}{1-u(1+a)}<\frac{a^2}{C(1-\eta a)},
 \quad \frac au>(2+a)C(1-\eta a)+a(1+a)
 =C^2+C+a(1+a)(1-\eta C)>C^2.
\]

The last sign uses `1-eta C=k(1-eta a)>0`.
At `w=1`, `D_a=L_a+u`, `D_b=L_b+v`, so

\[
 \frac{u-v}{b-a}=\frac{D_aD_b-L_aL_b}{1-L_aL_b}>uv:
\]

after subtracting `uv` the numerator is `uL_b+vL_a+uvL_aL_b>0`.
Thus `1/v>1/u+b-a`. It follows that

\[
\begin{aligned}
 a^2/v+b^2/u-(a+b)C(1+kb)
 &>(a^2+b^2)C^2/a+a^2(b-a)-(a+b)C(1+kb)\\
 &=(b-a)[C(b/a-ka)+a^2]>0.
\end{aligned}
\]

The bracket is at least `C(1-ka)+a^2=1+(1-k^2)a^2>0`.
The remaining term in `Z` is negative, so again `Z<0`.
These are the only alternating three-run types, and the endpoint-cost comparison has exhausted both
inequality signs (equality chooses the first endpoint). The induction of §7.1 therefore proves the lemma.

## 8. The join branch, including its quantitative extension

Source: `positive-all.tex:392-640`. Return `a` to the entry endpoint, and use `B,v` for join masses.
Assume positive sum and `K_Q<K_b`, the first cost case of §6.6.

### 8.1 Obtaining the join and preserving a whole vertex

Remove trailing isolates from `Q`, leaving active mass `T`. It is nonempty, since `G=0` would give
`K_Q=K_b=0`. The word lemma applies: `T<=N-p<N-1`, hence `eta T<1`.
Its output cannot be a clique with isolates, whose cost would be exactly `K_b>K_Q`.
So it is `I(B)U(v)`, `B,v>0`, `B+v=T`, with the same `G` and cost at most `K_Q`.
The original component has a looped universal vertex of mass `h`. Keep only its incident edges
and loop. This gives `I(T-h)U(h)` entrywise below the original graph, so its `G` is no greater.
At fixed total mass the join `G` increases with `v`; therefore the replacement has `v>=h`.
The active original graph is not a clique, since a clique would have `K_Q=K_b`.
If `T<1`, strict comparison with the mass-`T` clique gives `T>b`; if `T>=1`, this follows from `b<1`.

### 8.2 The threshold and strict upper bound on `v`

Equation (D7.1) gives

\[
 G=\frac{v[B(2+B)+v(1+B)]}{1-v(1+B)},\quad
 K=\frac{v[B(2-\eta B)+v(1-\eta B)]}{1+\eta v(1-\eta B)}.
\]

For fixed `B>0`, the equation
`G[1-v(1+B)]=v[B(2+B)+v(1+B)]` has one positive root: the left minus right is strictly decreasing
for `v>=0`, positive at zero and negative at `1/(1+B)`. Thus it is feasible and unique.
With `C=1+(1-eta)B`, the crossing formula from clique `(0,b)` to join `(B,v)` is
`Z=B C-B^2/b`. Consequently `K<K_b` is equivalent to `b<B/C`.
The threshold `B/C` increases with `B`, since its derivative is `1/C^2>0`.
Exactly as in §7.5, compare `G<G_{B/C}=B^2/[C(1-eta B)]`, discard the positive `v^2(1+B)` term,
and multiply the positive denominators to get

\[
 v<B/D,\qquad D=(2+B)C(1-\eta B)+B(1+B). \tag{D8.1}
\]

Here `eta B<eta(N-p)<beta<1`.
For `B<=1`, `C>=1`, `1-eta B>=1-B`, so
`D>=(2+B)(1-B)+B(1+B)=2`.
For `B>=1`, `B(1+B)>=2` and the other term is positive. Thus `v<B/2` in all cases.
The following `B<=2/3` and `B>=2/3` arguments cover all positive `B`, with a harmless overlap.

### 8.3 Small independent mass: an exact deficit comparison

If `B<=2/3`, `h<=v<B/2<=1/3`, so `n=N/h>6` and §6.1 gives `eta<4/5`.
Write `s_1=p-1`, `d=p-N/c`, `K_*=(1+eta p)(K_H-K_p)`, and
`chi(z)=beta z^2+(beta p-N)z-p(N-p)`.
Because `K_H=L(N-beta L)` and `(1+p/L)K_p=p^2`,

\[
 \chi(L)=-K_H+p(\beta L-N+p)=-K_*.
\]

Also `chi(-1)=p^2-(p-1)(N+beta)=s_1G` by the pressure equation.
The discriminant of `chi` is
`(N-beta p)^2+4beta p(N-p)=4N^2/c-beta c d^2`.
Complete the square in this quadratic at `L` and `-1` and add:

\[
 2[\chi(L)+\chi(-1)]
 =\beta[(L+1)^2+(L-1+p-N/\beta)^2]
  -\frac{4N^2/c-\beta c d^2}{\beta}.
\]

Rearranging proves

\[
 \mathcal D(H)=cd^2+2(K_*-s_1G)+\beta(L-1+p-N/\beta)^2.
\]

Let `s_0=1/(1+sqrt(c))`; then `2+(c-1)s_0-1/s_0=0`.
The pressure equation gives `cd=2+(c-1)s_1-1/s_1+G`, hence

\[
 s_1-s_0=z(cd-G),\qquad z=\frac{s_1s_0}{1+(c-1)s_1s_0}>0.
\]

Furthermore `z<1/(c-1)<2/c`, since `c>2`. Therefore

\[
 cd^2-2(s_1-s_0)G=c(d-zG)^2+z(2-cz)G^2\ge0.
\]

The first-side cost saving is nonnegative, so `K_H-K_p>=K_Q>=K(B,v)`.
It follows without any upper bound on `p` that

\[
 \mathcal D(H)\ge2[(1+\eta p)K(B,v)-s_0G]. \tag{D8.2}
\]

### 8.4 Small independent mass: the ratio bound

The ratio `K/G` is

\[
 \frac{1-v(1+B)}{1+\eta v(1-\eta B)}
 \frac{B(2-\eta B)+v(1-\eta B)}{B(2+B)+v(1+B)}.
\]

Both factors are positive. The derivative of the first is
`-[(1+B)+eta(1-eta B)]/[1+eta v(1-eta B)]^2<0`.
The derivative numerator of the second is
`B[(1-eta B)(2+B)-(2-eta B)(1+B)]=-B^2(1+eta)<0`.
Thus the ratio decreases with `v`. Increase `v` to the unique value where the corresponding
clique size is `b_*=B/C<1`. This value exists by §8.2.
At this boundary the dropped quadratic term still makes `v_*<B/D<=B/2`, so total mass is
`B+v_*<3B/2<=1` and all crossing formulas remain in their domains.
At the boundary `K=K_{b_*}`, and

\[
 K_{b_*}/G_{b_*}=\frac{1-b_*}{1+\eta b_*}
 =\frac{1-\eta B}{1+B}.
\]

Hence the original ratio is at least that value.
Since `p>1` and `(1-eta B)/(1+B)` decreases with `B`,

\[
 (1+\eta p)K/G\ge\frac35(1+\eta)(1-2\eta/3)
 =3/5+\eta/5-2\eta^2/5\ge\min(3/5,63/125)>1/2.
\]

The quadratic is concave on `[0,4/5]`, so its minimum is at an endpoint.
Also `s_0<3/8` because `sqrt(c)>sqrt(3)>5/3`.
Finally `G>=v(2B+v)>5v^2`, using `B>2v`.
Equation (D8.2) therefore gives `D(H)>G/4>v^2>=h^2>ch^2/4`, contradicting (D6.1).

### 8.5 Existence and order of the extended join

Take `B>=2/3`. Construct the same-`G` join on all mass `N-p`, as in §7.2, with masses `B_f,v_f`.
If the initial join already fills that mass, no extension is necessary.
Otherwise `B_f>B`: if `B_f<=B`, its larger total mass would give `v_f>v`, and then adding the
extra universal mass and converting independent mass to universal mass strictly increases `G`.
To compare on a common mass space, first pad the original join with isolates to mass `N-p`.
This contradicts fixed `G`. The finite difference in §7.3 then gives `v_f<v`.
The clique threshold `B/C` increases, so every larger independent mass still has `K<K_b`
and satisfies (D8.1). Both independent masses are below `N-p`, ensuring `eta B_f<1`.

### 8.6 The full difference quotient

Use `(x,u)=(B,v)`, `(y,v')=(B_f,v_f)`, `x<y`, `v'<u`.
Set `k=1-eta`, `A_x=1+x`, `C_x=1+kx`,
`R_x=1+eta u(1-eta x)`, `X=1/u`, and similarly `A_y,C_y,R_y,Y=1/v'`.
Formula §7.3 at `w=-eta`, divided by `eta^2`, gives

\[
 K(y,v')-K(x,u)
 =\frac{(y-x)(x+y-\eta xy)}{R_xR_y}
 \frac{H(-\eta)-H(1)}{1+H(1)}.
\]

Here `L_x=R_x/(1-eta x)` and `L_y=R_y/(1-eta y)`; inserting these expressions in the
subtraction formula cancels those two `1-eta` factors.
By §7.4,

\[
 H(-\eta)-H(1)=\frac{(1+\eta)uv'Z}{(x+y-\eta xy)(x+y+xy)},
 \quad H(1)=\frac{uv'[A_xY+A_yX-A_xA_y]}{x+y+xy}.
\]

Also `u-v'=(y-x)H(1)/(1+H(1))`.
Divide the first identity by this last one and cancel the displayed common factors to obtain

\[
 \frac{K(x,u)-K(y,v')}{u-v'}
 =\frac{(1+\eta)(-Z)}{R_xR_y[A_xY+A_yX-A_xA_y]},
 \quad -Z=x^2Y+y^2X-(x+y)C_xC_y+\eta kx^2y^2. \tag{D8.3}
\]

The denominator bracket is positive, since `uA_x<1` gives `X>A_x` and hence `A_yX>A_xA_y`.

### 8.7 Bounds proving the squared-mass compensation

At each independent mass, (D8.1) gives `u<x/D`, where
`D=(2+x)C_x(1-eta x)+x(1+x)`.
Thus

\[
 u(1-\eta x)<\frac{x}{(2+x)+x(1+x)}<1/4,
\]

because division of `D` by `1-eta x` bounds it below by the denominator in this fraction,
and `x^2+2x+2-4x=(x-1)^2+1>0`.
Therefore `R_x,R_y<1+eta/4`.
Put `r_1=1+3eta/2`. Expansion gives
`(1+eta)^2-r_1(1+eta/4)^2=3eta^2(2-eta)/32>=0`, so
`(1+eta)^2/(R_xR_y)>=r_1`.

Next `D-C_x^2=C_x+xA_x k(1-eta x)`.
For explicit algebra, subtract `C_x^2+C_x` from `D`:
`(2+x)(1-eta x)-(C_x+1)=-eta xA_x`, so the difference is
`xA_x(1-eta C_x)=xA_x k(1-eta x)`.
For `x>=1`,
`r_1 x(D-C_x^2)/A_x>=r_1 xC_x/A_x>=r_1(1+k)/2>=1`;
the last difference from one is `(1-k)(1+3k)/4>=0`.
For `2/3<=x<=1`, use `x/(1+x)>=2/5`, `C_x>=1+2k/3`, `1-eta x>=k` to get

\[
 \frac{r_1x(D-C_x^2)}{A_x}
 \ge r_1[(2/5)(1+2k/3)+4k^2/9]
 =1+k/15+\frac{2k^2}{45}(16-15k)\ge1. \tag{D8.4}
\]

In `-Z=x^2(Y-X)+(x^2+y^2)X-(x+y)C_xC_y+eta kx^2y^2`, replace `X` in its positive coefficient
by `D/x`. On writing `q=y-x`, expansion of the remaining polynomial has coefficients

\[
 \begin{array}{c|c}
 q^0&2x(D-C_x^2)+\eta kx^4\\
 q^1&3+4kx+k^2x^2\\
 q^2&D/x-kC_x+\eta kx^2.
 \end{array}
\]

This expansion uses `y=x+q`, `C_y=C_x+kq`; it is an exact polynomial identity at `X=D/x`.
In particular its linear coefficient before simplification is
`2D-C_x^2-2xkC_x+2eta kx^3`.
Using the preceding formula for `D-C_x^2`, this is
`C_x^2+2C_x+2xk[A_x(1-eta x)-C_x]+2eta kx^3`.
The square bracket is `-eta x^2`, leaving `C_x^2+2C_x=3+4kx+k^2x^2` as printed.
The last coefficient is positive, since `D>C_x^2` makes it greater than `C_x/x`.
The middle coefficient is at least one. By (D8.4), and discarding nonnegative terms,

\[
 r_1(-Z)\ge r_1x^2(Y-X)+2A_x+(y-x)
 =r_1x^2(Y-X)+A_x+A_y.
\]

Moreover `A_x/X<A_xx/D<=r_1x^2(D-C_x^2)/D<r_1x^2`.
An explicit expansion shows

\[
 2(A_x+A_y)+(A_x/X)(Y-X)-(u+v')(A_xY+A_yX)
 =A_y(1-X/Y)\ge0.
\]

It follows that `2r_1(-Z)>=(u+v')(A_xY+A_yX)`.
Using the larger bracket `A_xY+A_yX` instead of the positive bracket in (D8.3), and then the
bound on `R_xR_y`, gives

\[
 \frac{K(x,u)-K(y,v')}{u-v'}\ge\frac{u+v'}{2(1+\eta)}.
\]

Multiplying by the positive `2(1+eta)(u-v')` proves the required finite compensation

\[
 2(1+\eta)[K(B,v)-K(B_f,v_f)]\ge v^2-v_f^2. \tag{D8.5}
\]

If there is no extension both sides are zero, the separate case in §8.5.

### 8.8 The full join's deficit

For the final join drop subscripts: `B+p+v=N`, `B>=2/3`, `p=1+s_1>1`.
The bottom eigenvalue of `J-beta Hhat` is `-beta`; the determinant is negative, so the other roots
are `lambda>=beta m>0`. The determinant and trace give

\[
 \lambda=t+\beta-\beta m,\quad t=B+a(p+v),\quad x=m/v=\gamma Bp/\lambda.
\]

Expanding (D2.2) around `p-av` yields

\[
 \mathcal D(\widehat H)=c(p-av-N/c)^2
 +\gamma(\beta-ca)v^2+2t(\gamma v-m)+3\beta m^2. \tag{D8.6}
\]

This follows by replacing `(p+v-N/c)` with `(p-av-N/c)+gamma v` and using
`t=B+a(p+v)`; the mixed term is absorbed into `2t gamma v` and `4gamma v(B-p)`.
Explicitly, old expression minus new expression is
`gamma v[2c(p-av-N/c)+c gamma v+4(B-p)-(beta-ca)v-2t]`.
Its bracket is `2gamma p+4B-2N-2t+2gamma v=0`, using `N=B+p+v`,
`t=B+a(p+v)`, `gamma=1+a`.
Let `A_0=1/s_1+a`. The pressure equation and join expression give

\[
 A_0=B+v+G=\frac{B+v(1+B)}{1-v(1+B)},
 \quad A_0-B=v(1+B)(1+A_0).
\]

Since `s_1A_0=1+as_1`,

\[
 \lambda-Bp=s_1(A_0-B)+av-\beta m
 =v(Z-\beta x),\quad Z=(1+B)(1+\gamma s_1)+a.
\]

A diagonal Rayleigh test gives `lambda>=B`, so `x<=gamma p`.
Also `Z-gamma p=B(1+gamma s_1)>0`. Thus `Z-beta x>=0`.
As `gamma v-m=gamma v(lambda-Bp)/lambda`,

\[
 2t(\gamma v-m)/v^2=2\gamma(t/\lambda)(Z-\beta x)
 \ge2\gamma u_0(Z-\beta x),\quad u_0=(2+3a)/5.
\]

Indeed `lambda<=t+beta` and `t>=2/3+a`, so `t/lambda>=t/(t+beta)>=u_0`.
Since `u_0<=1`,
`3beta x^2-2gamma u_0 beta x=3beta(x-gamma u_0/3)^2-beta gamma^2u_0^2/3>=-beta gamma^2/3`.
Also `Z>=B+gamma>=2/3+gamma`. Discard the square in (D8.6) to get

\[
 \mathcal D(\widehat H)/v^2
 \ge\gamma(\beta-ca)+2\gamma u_0(2/3+\gamma)-\beta\gamma^2/3
 =c/4+\frac{32a^3-40a^2+33a+75}{60}>c/4.
\]

The final numerator exceeds `75-40=35` for `0<a<1`.
For a reproducible expansion of that numerator, the four contributions to sixty times the margin are
`60(1-3a-5a^2-a^3)`, `8(10+31a+30a^2+9a^3)`,
`-20(1+a-a^2-a^3)`, and `-15(3+a)`.
Their constant, linear, quadratic and cubic sums are respectively `75,33,-40,32`.

### 8.9 Closing the join branch without assuming `v_f>=h`

The original first-side saving is nonnegative and `K_Q>=K(B,v)`.
Thus the full replacement saving is at least `K(B,v)-K(B_f,v_f)`.
Combining (D6.1), (D8.5) and §8.8 gives

\[
 \mathcal D(H)>cv_f^2/4+v^2-v_f^2
 \ge cv^2/4\ge ch^2/4.
\]

The middle inequality is `(1-c/4)(v^2-v_f^2)>=0`, since `c<4` and `v>=v_f`.
Only the initial `v>=h` was used; the final `v_f` can be smaller than a vertex mass.
This contradicts the allowance. It eliminates the entire strict cost case `K_Q<K_b`.

## 9. Two-clique comparison: restoring vertex counts and excluding a nonclique first component

Source: `positive-all.tex:641-869`. This is the complementary cost case from §6.6, including zero sum.

### 9.1 Initial cost bounds and the discrete nonclique patterns

Replace the two sides by cliques `p>=b>=0`, retaining bottom `-1` and total mass `N`.
The cost saving `kappa` is nonnegative by construction. In (D2.1), `U>=V>0` makes `w<=1/2`.
All its terms are nonnegative, so (D6.1) implies

\[
 |p-N/c|\le h/\sqrt2,\qquad(1+\eta)\kappa\le ch^2/8. \tag{D9.1}
\]

For the first inequality keep only `c(1-w)(p-N/c)^2>=c(p-N/c)^2/2`;
for the second keep only the saving term. For `b=0` use the one-clique convention, which is stronger.

Let `C` be an active component's unweighted adjacency matrix, Perron root `Q_*`.
For unit `u,v` and real `t`,
`||C-tuv^T||_F^2=tr C^2-2t u^TCv+t^2`.
Minimizing over `t` subtracts `(u^TCv)^2`; maximizing its magnitude gives the operator norm `Q_*`,
since `C` is symmetric and its Perron root is its spectral radius.
Thus the minimum rank-at-most-one error is `R_*=tr C^2-Q_*^2=R/h^2`.
For any principal submatrix, restricting an approximant keeps rank at most one and drops nonnegative
squared errors. Hence that submatrix's minimum error is a lower bound on `R_*`.

Here is an exhaustive pattern split. All looped vertices in a sign component form a clique.
If there is no unlooped vertex, the component is a clique. For a nonclique, there is at least one.
If at least two exist, those two and the looped universal vertex give a matrix with eigenvalues
`2,-1,0`, so `R_*>=1`. If precisely one exists and has both a neighbor and a nonneighbor in the clique,
these three vertices have squared Frobenius norm six and polynomial `f(x)=x^3-2x^2-x+1`.
Now `f(9/4)=1/64>0`, `f'(9/4)=83/16>0`, and `f''(x)=6x-4>0` for `x>=9/4`.
So no root is at least `9/4`, and `R_*>6-(9/4)^2=15/16`.
In the sole remaining nonclique pattern, the single unlooped vertex has neighbors (it is active)
and no nonneighbors in the clique; the graph is `J_m` with one missing loop.

Its two nonzero eigenvalues are `m-1+xi,-xi`, where
`xi^2=(m-1)(1-xi)`, `0<xi<1`, by the trace and determinant of its two-cell compression.
Thus `R_*=xi^2`. The function `xi^2/(1-xi)` has derivative `xi(2-xi)/(1-xi)^2>0`,
so `xi`, and therefore this error, increase with `m`.
For `m=3`, `xi=sqrt(3)-1` and `xi^2>8/15`, since
`sqrt(3)<26/15` (the squares differ by `1/225`).
For `m=4`, `xi=(sqrt(21)-3)/2` and `xi^2>5/8`, since
`sqrt(21)<55/12` (the squares differ by `1/144`).
Consequently every active nonclique on at least four vertices has `R_*>=5/8`;
every one on at least three has `R_*>1/2`.
On two vertices the only active nonclique is a loop and a pendant vertex; a singleton is either
isolated or a clique. Thus `m>=3` and this exceptional pair exhaust all active noncliques.
The universal-vertex lower bound repeatedly used below follows by keeping its loop and incident edges
and deleting all other entries. The compression is
`[[1,sqrt(m-1)],[sqrt(m-1),0]]`, whose polynomial is `x^2-x-(m-1)`.
Its positive root is `(1+sqrt(4m-3))/2`, equal to two at `m=3` and increasing with `m`.
Entrywise comparison with the original adjacency matrix preserves this lower bound: test its
nonnegative unit Perron vector in the larger matrix's Rayleigh quotient.

### 9.2 The exterior contribution, with units shown

Suppose the first component is a nonclique; in the zero-sum case choose either nonclique as first.
Let it have `m` active vertices, and `d=n-m>=1` outside vertices. The inequality is strict because
the bottom vector has both signs (§6.5). Put

\[
 P_*=p/h=pr,\quad Q_*=q/h=qr,\quad e=\eta h,\quad
 C(x)=x^2/(1+ex),\quad R_*=R/h^2.
\]

Then `Q_*>=P_*>=r`, `eta=er`, and
`beta/n<=e<beta/(n-beta r)` by §6.1. In particular
`e/(1+er)<=beta/n` and `e<2/n`, the latter using `r<=n/2`.
The exact remainder and the nonnegative second-side saving imply

\[
 \kappa/h^2\ge C(Q_*)-C(P_*)+gR_*,
\]

where `g` is the minimum of `g_H` on the first component.
The outside graph has root at most one, because it is the other sign side (root below one or equal
to one according to the sum case), together with isolates. Spectral expansion on its mass `dh` gives

\[
 \langle1,g_{outside}\rangle
 =\sum_j\frac{|\langle1,w_j\rangle|^2}{1+\eta\lambda_j}
 \ge\frac{dh}{1+\eta}.
\]

All denominators are positive by §6.3, and `lambda_j<=1`.
For a coordinate in the first component, positivity gives
`g_i=1-eta(Hg_H)_i>=1-eta integral_first g_H=1-beta+eta integral_outside g_H`.
Multiply by `1+eta` and insert the exterior bound:

\[
 (1+\eta)g\ge(1+\eta)(1-\beta)+ed
 \ge1-\beta+\beta d/n=1-\beta m/n. \tag{D9.2}
\]

Combining this with the first square of the two-clique identity and (D6.1), divided by `2h^2`, gives

\[
 (1-\beta m/n)R_*+(1+\eta)[C(Q_*)-C(P_*)]
 +\frac c4(P_*-n/c)^2\le c/8. \tag{D9.3}
\]

### 9.3 Moving the square to the Perron root

For `P_*<=x<y<=2n/3`, subtract the two fractions defining `C` to obtain

\[
 \frac{(1+\eta)[C(y)-C(x)]}{y^2-x^2}
 =\frac{1+er}{1+ey}\frac{1+exy/(x+y)}{1+ex}.
\]

The first factor is at least `1/(1+2beta/3)` since
`(1+ey)/(1+er)=1+e(y-r)/(1+er)<=1+beta y/n<=1+2beta/3`.
As `y>=x`, `xy/(x+y)>=x/2`; since `ex<4/3<2`, the second factor exceeds `2/3`:
`(1+ex/2)-(2/3)(1+ex)=(2-ex)/6>0`.
The next two comparisons are exact:

\[
 \frac{2/3}{1+2\beta/3}-(5/8-\beta/4)
 =\frac{(2\beta-1)^2}{8(2\beta+3)}\ge0,
 \quad 5/8-\beta/4\ge c/4-\frac n{2(x+y)},
\]

the last using `x+y<=4n/3`.
Multiplication by `y^2-x^2` therefore proves

\[
 (1+\eta)[C(y)-C(x)]
 \ge\frac c4[(y-n/c)^2-(x-n/c)^2].
\]

The undivided formula also holds at `x=y`.
By (D9.1), `P_*<=n/c+1/sqrt(2)<2n/3`, because `n>=3` and `n/c<=n/3`.
If `Q_*>=2n/3`, take `y=2n/3` and use increasing `C` in (D9.3).
It would imply `(2n/3-n/c)^2<=1/2`, whereas `2n/3-n/c>=n/3>=1`.
Hence `Q_*<2n/3`. For `Q_*>=n/c`, use `y=Q_*` to transfer the square.
For `Q_*<n/c`, simply discard the two nonnegative cost terms in (D9.3).
These alternatives give in both cases

\[
 (1-\beta m/n)R_*+\frac c4(Q_*-n/c)_+^2\le c/8. \tag{D9.4}
\]

If `R_*>=1/2`, its left side is at least
`(1-beta)/2+beta(d/n)R_*+(3beta/4)(Q_*-n/3)_+^2`,
since `1-beta m/n=1-beta+beta d/n`, `c>=3beta` and `n/c<=n/3`.
Subtract `(1-beta)/2` from the right side `c/8` and divide by `beta>0`:

\[
 (d/n)R_*+\frac34(Q_*-n/3)_+^2\le3/8. \tag{D9.5}
\]

### 9.4 All first components with `m>=3`: large error

Every row of an active unweighted graph has degree at least one.
The row sum of `C^2-C` at `i` is `sum_{j neighbor i}(deg(j)-1)`.
All summands are nonnegative, so it is at most `sum_all(deg(j)-1)=tr C^2-m`.
Pair `(C^2-C)1<=(tr C^2-m)1` with a nonnegative Perron vector to get
`Q_*^2-Q_*<=tr C^2-m`, or `R_*>=m-Q_*`.

If `R_*>=15/16`, (D9.5) first gives `alpha=d/n<=2/5`.
With `z=Q_*-n/3`, its left side is at least

\[
 \alpha(m-Q_*)+3z_+^2/4
 =d(2/3-\alpha)-\alpha z+3z_+^2/4
 \ge d(2/3-\alpha)-\alpha^2/3.
\]

For `z>=0` the last inequality is completion of `3(z-2alpha/3)^2/4`;
for `z<0` its discarded contribution `-alpha z` is positive.
If `d>=2`, this lower bound is at least
`2(2/3-2/5)-(2/5)^2/3=12/25>3/8`.
If `d=1`, `n>=4`, and it is at least `2/3-1/4-1/48=19/48>3/8`.
These two integer possibilities exhaust `d>=1` and both contradict (D9.5).

### 9.5 All first components with `m>=3`: the missing-loop graph

If the preceding large-error case fails, §9.1 forces the missing-loop pattern.
Here `Q_*=m-1+xi`, with `xi>=sqrt(3)-1>1/sqrt(2)`;
the last inequality follows from `sqrt(3)<7/4` after squaring.
Equation (D9.4) gives `(Q_*-n/c)_+<=1/sqrt(2)`, so `n/c>m-1`.
As `c>3` and `n,m` are integers, `n>=3m-2>=7`.
For a nonclique the chosen pressure mass is `p<=2` (or `p=1` at zero sum), and (D9.1) gives

\[
 r\ge P_*/2\ge(n/c-1/\sqrt2)/2
 >(n/4-1/\sqrt2)/2>1/2.
\]

At `n=7`, the last comparison is `3/4>1/sqrt(2)`; larger `n` strengthen it.
Let the common looped solution value be `g`, and the unlooped value be `v`.
Their equations are `g+e[(m-1)g+v]=1`, `v+e(m-1)g=1`.
Subtracting gives `g=(1-e)v`, so

\[
 g=\frac{1-e}{1+e(m-1)(1-e)},\qquad
 \frac1{(1+\eta)g}
 =1+\frac e{1+er}\left(m-r+\frac e{1-e}\right).
\]

Since `e<=1/(n-r)`, `e/(1-e)<=1/(n-r-1)`.
Also `r<=Q_*<m` and `n>=3m-2` make `n-r-1>=n-m-1>=3`.
The function `m-r+1/(n-r-1)` decreases in `r` on this range, since its derivative is
`-1+1/(n-r-1)^2<=-8/9`. Therefore

\[
 m-r+\frac e{1-e}
 \le m-1/2+1/(n-3/2)<m-3/10\le2n/5.
\]

Here `1/(n-3/2)<=2/11<1/5`, and
`2n/5-(m-3/10)>=(2m-5)/10>0`.
Together with `e/(1+er)<=beta/n`, this gives `(1+eta)g>=1/(1+2beta/5)`.
Since `R_*>8/15`,

\[
 (1+\eta)\kappa/h^2\ge(1+\eta)gR_*
 >\frac{8/15}{1+2\beta/5}>c/8.
\]

The last comparison follows from
`(4-beta)(1+2beta/5)=4+9/40-(2/5)(beta-3/4)^2<=169/40<64/15`.
This contradicts (D9.1). All `m>=3` nonclique first components have now been excluded.

### 9.6 Exceptional pair: zero sum and positive sum with empty second side

For the pair, `Q_*=phi`, `R_*=3-phi^2=2-phi>3/8`, since `phi<13/8`.
The latter follows from `sqrt(5)<9/4`.
In the zero-sum case both roots equal one in mass units, so `r=phi`.
The second active component has the same unweighted root. A component on at least three vertices
has root at least two, by the universal vertex and two others; a singleton has root one.
Thus it too must be an exceptional pair. Both savings, using (D9.2) for each side, give

\[
 (1+\eta)\kappa/h^2>2(1-2\beta/n)(3/8)
 \ge2(1-\beta/2)(3/8)>c/8,
\]

where `n>=4` and the last difference is `(1-beta)/4>0`.

For positive sum, the first root exceeds one, so `r<phi`.
The second root in vertex units is strictly below `r`, so it cannot have three active vertices
(root at least two), two active vertices (root at least `phi`), or two-loop clique (root two).
It is therefore empty or a singleton loop. If empty, the original unweighted graph's non-Perron
eigenvalues are nonpositive. In the notation of §3, `b_+=0`, so `0<=q<=phi`.
Its unweighted squared Frobenius norm is three, hence `t>=3-phi^2=2-phi>3/8`.
The deficit identity, valid algebraically for all `beta>0`, gives

\[
 \Delta\ge2(2-\beta)t>\tfrac34(2-\beta)>\frac{4-\beta}{4},
\]

because the last difference is `(1-beta)/2>0`. This contradicts the allowance.
The positive-sum singleton case is the only remaining exceptional case.

### 9.7 Exceptional pair with singleton: pressure and its smaller root

Here `1<r<phi`, since the singleton's root is `h<1`; `b=h`.
Writing the first component's equations in vertex coordinates gives
`t_loop+t_pendant=r(t_loop+1)`, `t_loop=r(t_pendant+1)`.
Solving yields

\[
 t_{loop}=\frac{r(r+1)}{1+r-r^2},\quad
 t_{pendant}=\frac{r^2}{1+r-r^2}.
\]

Its weighted mass is `2/r`, its weighted integral is `(2r+1)/(1+r-r^2)`, and the singleton has
`G=h^2/(1-h)=1/[r(r-1)]`.
Multiplying the pressure equation by `r` therefore gives

\[
 n+\beta r+\frac1{r-1}
 =\frac{P_*^2}{P_*-r}=\frac{2+3r}{1+r-r^2}. \tag{D9.6}
\]

Since `P_*<=phi`, (D9.1) implies
`n/c<=P_*+1/sqrt(2)<=phi+1/sqrt(2)<13/8+3/4=19/8`.
Also `r<phi<19/8`, so `n+beta r<(c+beta)19/8=19/2`.
The function
`F(r)=(2+3r)/(1+r-r^2)-1/(r-1)` has derivative
`(1+4r+3r^2)/(1+r-r^2)^2+1/(r-1)^2>0`.
Its value at `11/8` is `928/93>19/2`; thus (D9.6) forces `r<11/8`.
At `x=11/7`,

\[
 x^2(1+r-r^2)-(2+3r)(x-r)=(26r^2-12r-33)/49<0.
\]

The numerator increases for `r>1` and at `11/8` equals `-11/32`.
The left side is an upward quadratic in `x`; `P_*` is its smaller root, because the nonclique
replacement used the smaller pressure root. Its negativity at `11/7` proves `P_*<11/7`.

### 9.8 The extra saving and the singleton's rounding share

The exact cost difference quotient is

\[
 \frac{(1+\eta)[C(\phi)-C(P_*)]}{\phi^2-P_*^2}
 =\frac{1+er}{1+e\phi}\frac{1+e\phi P_*/(\phi+P_*)}{1+eP_*}.
\]

The first factor loses from one at most `beta(phi-r)/n`, since
`e/(1+ephi)<=e/(1+er)<=beta/n`.
The second loses at most `beta P_*/(2n)`: its loss is
`P_*^2/[(phi+P_*)(e^-1+P_*)]`, with `P_*<=phi` and
`e^-1+P_*>=e^-1+r>=n/beta`.
For numbers in `[0,1]`, `(1-u)(1-v)>=1-u-v`.
Since `phi-r+P_*/2<3phi/2-1<2`, the product is at least `1-2beta/n>0`.
Together with (D9.2) this proves

\[
 (1+\eta)\kappa/h^2\ge(1-2\beta/n)(R_*+\phi^2-P_*^2)
 =(1-2\beta/n)(3-P_*^2)>(1-2\beta/n)/2,
\]

using `3-(11/7)^2=26/49>1/2`.

Let `mu` be the middle magnitude in vertex units, so (D2.1)'s variables are
`U/h=P_*-mu`, `V/h=1-mu`. Its secular equation gives

\[
 n=P_*+1+\gamma\mu+\frac{\mu^2}{P_*-\mu}+\frac{\mu^2}{1-\mu}
 \ge P_*+\frac1{1-\mu}.
\]

After subtracting the right side, the difference is
`(gamma-1)mu+mu^2/(P_*-mu)=a mu+mu^2/(P_*-mu)>=0`.
Since `P_*>r>1`, `1/(1-mu)<=n-P_*<n-1`.
It follows that `UV/h^2>1/(n-1)^2` and

\[
 1/w=2+\frac{P_*-1}{1-\mu}
 <2+(P_*-1)(n-1)<n+1,
\]

where `P_*<11/7<2` was used.
The singleton square `(b-N/c)^2` is at least `d_*^2` because `b=h` is a grid point.
Keeping it in (D2.1), discarding the first square, and using (D6.1) would require

\[
 \frac{1-2\beta/n}{2}+\frac{\beta}{2(n-1)^2}
 <(1-w)c/8<\frac n{n+1}\frac{4-\beta}{8}. \tag{D9.7}
\]

The difference of the first and last expressions is affine in `beta`.
At zero it is `1/[2(n+1)]>0`. At one, multiply it by `8n(n+1)(n-1)^2` and set `X=n-3>=0`:

\[
 X^4+6X^3+5X^2-8X+4=X^4+6X^3+5(X-4/5)^2+4/5>0.
\]

So that difference is positive throughout `[0,1]`, contradicting (D9.7).
All possible nonclique first components have been eliminated.
The first component is therefore a clique; in the zero-sum case either side could have been chosen,
so both are cliques. Its actual mass `p` now has `p/h` integral, a fact not used in the join branch.

## 10. The remaining second component and every integer-size case

Source: `positive-all.tex:870-1063`. The first component is now an actual clique of mass `p`.

### 10.1 Exhaustive grid-size split and the strict location of `b`

If `b=0`, `G_Q=0`. As `(I-H_Q)^-1 1>=1`, a nonzero binary deficit would give
`G_Q=<1,H_Q(I-H_Q)^-1 1>>=tr H_Q^2>0`. Thus `Q` has no edges and the graph is already one clique
with isolates, the target form we had excluded by contradiction.
If `b>0` and `b/h` is integral, both squared distances in (D2.1) are at least `d_*^2`,
while `beta UV>0`; with nonnegative saving this contradicts (D6.1).
This includes the zero-sum case, where `p=b=1` and integrality of `p/h` makes both integral.
These are exhaustive until the remaining case: `0<b<1<p`, positive sum, and `b/h` nonintegral.
If `Q` were a clique its actual mass would be `b` by uniqueness of `G_b`, and would be integral in
vertex units. So its active part is a nonclique.

Write `k=p/h`, a positive integer, and `z=N/c` in the next paragraph only.
The first square `(p-z)^2` is at least `d_*^2`. From (D2.1) and (D6.1),

\[
 2(1+\eta)\kappa+\beta UV
 +c(1-w)[(p-z)^2-d_*^2]+cw[(b-z)^2-d_*^2]\le0.
\]

All terms except possibly the final bracket are nonnegative, and `beta UV>0`, so
`|b-z|<d_*`. In particular `d_*=0` is impossible and is already excluded here.
If `p<=z`, then `b<p<=z` would imply `|p-z|<|b-z|<d_*`, impossible for grid point `p`.
Thus `p>z`. Bound (D9.1) gives `p-z<=h/sqrt(2)<h`, so `p-h<z`.
Since `p-h` is another grid point, `d_*<=z-(p-h)`, and
`b>z-d_*>=p-h`. Consequently

\[
 k>n/c,\qquad (k-1)h<b<p=kh,\qquad p-b<h,\qquad b/p>1-1/k. \tag{D10.1}
\]

Keeping the first square at its grid lower bound and discarding the nonnegative second square
also gives the useful weaker bound

\[
 2(1+\eta)\kappa+\beta UV\le cw d_*^2. \tag{D10.2}
\]

### 10.2 The second Perron root and active vertex count

Let `m` be the active vertex count on `Q`, `T=mh`, `q` its Perron root in mass units,
`Q_*=q/h`, `M=tr D^2`, `R=M-q^2`, `R_*=R/h^2`.
The active nonclique has a loop and unlooped neighbor, a nonsingular two-by-two compression, so
`R>0` and `Q_*>=phi`. Its positive-resolvent remainder gives `G_b>=G_q`, and the clique function
is increasing on `[0,1)`, so `q<=b`. In fact `G_b-G_q>=R>0`, but the weak inequality suffices.
Thus

\[
 \phi\le Q_*\le b/h<r<k.
\]

Here `b<1` and `p>1` give the last two comparisons. Since `k` is integral, `k>=2`.
Removing isolates keeps `G`. If `T>=1`, `T>=b` is trivial; if `T<1`, comparison with the clique
of mass `T` gives it as in §6.5. Therefore `mh>=b>(k-1)h`, and integrality yields `m>=k`.

### 10.3 Pressure and the lower bound on `A_*`

Set `s=p-1>0`, `t=1-b>0` locally. Expand the pressure equation using
`p^2/(p-1)=2+s+1/s`, `b^2/(1-b)=1/t-2+t` to get

\[
 1/s-1/t=N+\beta-4-s+t,
 \quad 1-s/t=s[N-cp+(c-1)s+t].
\]

Since `N<cp`, `c-1<3`,
`1-s/t<s(3s+t)`.
Since `N>=c(p-h/sqrt(2))`, `h=(1+s)/k`, `c<4`, `c-1>2`,

\[
 s/t\le1+s[ch/\sqrt2-(c-1)s-t]
 <1+s[(2\sqrt2/k)(1+s)-2s]. \tag{D10.3}
\]

The characteristic polynomial of the two-clique comparison `J/beta-Hhat` is

\[
 f(z)=z(z+p)(z+b)
 -\frac{pz(z+b)+bz(z+p)+(N-p-b)(z+p)(z+b)}\beta.
\]

This is the diagonal determinant `z(z+p)(z+b)` minus the three rank-one diagonal-update contributions.
Its roots are `Lhat,-1,-m_0`, with `0<=m_0<b`. Put `U=p-m_0`, `V=b-m_0` as in (D2.1).
At `z=-p`, the polynomial expression is `-p^2(p-b)/beta`, while its root factorization is
`-(Lhat+p)(p-1)U`. At `z=-b` they are `b^2(p-b)/beta` and `(Lhat+b)(1-b)V`.
Thus

\[
 \beta(\widehat L+p)sU=p^2(p-b),\qquad
 \beta(\widehat L+b)tV=b^2(p-b).
\]

The matrix `J-beta Hhat` has Frobenius norm at most `N`, since the squared weighted entry sum is
at most `N^2`; hence `beta Lhat<=N`.
So `beta(Lhat+b)<=beta(Lhat+p)<=N+beta p<cp+beta p=4p`.
Using `p-b=s+t`, division by the positive factors gives

\[
 U/h>\frac k4(1+t/s),\qquad V/h>\frac k4(b/p)^2(1+s/t).
\]

Define `A_*=1/4+U(U+V)/h^2`. As
`(1+t/s)(1+s/t)=2+t/s+s/t>=4`, the last two inequalities imply

\[
 A_*>\frac14+\frac{k^2}{16}[(1+t/s)^2+4(b/p)^2]. \tag{D10.4}
\]

### 10.4 A small allowed saving, and the two bounds on `lambda`

Here `kappa=K_Q-K_b>=0` because the first clique is unchanged.
As `UV=w U(U+V)` and `c=4-beta`, (D10.2) and `d_*<=h/2` imply

\[
 2(1+\eta)\kappa\le wh^2(1-\beta A_*).
\]

Since `w>0`, its left side is nonnegative; therefore `beta A_*<=1`.
Using `w<=1/2`, `1+eta>=1` gives

\[
 0\le\kappa\le h^2(1-\beta A_*)/4. \tag{D10.5}
\]

On `Q`, `eta T<=eta(N-p)<beta`, so §6.4 gives `K_Q-K_q>=(1-beta)R`.
For `b>=q`, direct subtraction gives

\[
 K_b-K_q=\frac{(b-q)(b+q+\eta bq)}{(1+\eta b)(1+\eta q)}\le b^2-q^2:
\]

after multiplying the denominator, the difference of brackets is
`eta(b^2+bq+q^2)+eta^2bq(b+q)>=0`.
Put `lambda=(b^2-q^2)/R>=0`. Combining these facts with (D10.5) yields

\[
 (1-\lambda-\beta)R_*\le(1-\beta A_*)/4. \tag{D10.6}
\]

The exact remainder at one, on active mass `T`, also gives

\[
 \frac{(b-q)(b+q-bq)}{(1-b)(1-q)}=G_b-G_q
 \le R(1+T+G_b)=R\frac{1+(1-b)(T-b)}{1-b}.
\]

Multiply positive denominators and use `(b-q)(b+q)=lambda R`:

\[
 \lambda\le[1+(1-b)(T-b)](1-q)\frac{b+q}{b+q-bq}
 \le[1+(1-b)(T-b)](1-q^2). \tag{D10.7}
\]

For the second inequality, the fraction as a function of `b` has derivative
`q^2/(b+q-bq)^2>=0` and takes value `1+q` at one.

### 10.5 What suffices, with interpolation written algebraically

It is enough to prove

\[
 (1-\lambda)R_*>1/4,\qquad1-\lambda>1/A_*. \tag{D10.8}
\]

Indeed subtract the right side of (D10.6) from the left. Exact expansion gives

\[
 (1-\beta A_*)[(1-\lambda)R_*-1/4]
 +\beta A_*R_*(1-\lambda-1/A_*).
\]

The coefficients `1-beta A_*` and `beta A_*` are nonnegative and sum to one.
Both bracketed values are strictly positive under (D10.8), so this expression is positive,
contradicting (D10.6). This is an identity at the actual fixed values of `lambda,R_*,A_*`;
it does not assume that any of them stays constant as a family of matrices varies with `beta`.
The integer cases `k>=4`, `k=2`, and `k=3` exhaust `k>=2`.

### 10.6 Case `k>=4`: the pressure bounds

From `b/p>3/4`, with `b=1-t`, `p=1+s`, obtain `3s+4t<1`.
If `b<=17/20`, then `t>=3/20`, `s<2/15`, `s/t<8/9`, and `3s+t<1-3t<=11/20`.
The first bound in (D10.3) would give
`1/9<1-s/t<s(3s+t)<(2/15)(11/20)=11/150<1/9`, a contradiction.
So `b>17/20`.
Also `2sqrt(2)/k<=sqrt(2)/2<5/7`, so the second bound in (D10.3) gives

\[
 s/t<1+s(5/7-9s/7)
 =1+25/252-(9/7)(s-5/18)^2<10/9.
\]

Hence `t/s>9/10` and (D10.4), using `k^2/16>=1`, gives
`A_*>1/4+(19/10)^2+4(3/4)^2=611/100>6`.
Consequently `beta<1/6`. Moreover `b>(k-1)h>=3h`.
From (D10.6) in mass units,

\[
 (1-\beta)M\le(1-\beta)R+q^2
 \le b^2+\frac{h^2}{4}(1-\beta A_*)
 <b^2+\frac{h^2}{4}(1-6\beta)
 <\frac65(1-\beta)b^2.
\]

The last step uses `h^2<b^2/9`, the positive number `1-6beta`, and
`1+(1-6beta)/36<1+(1-6beta)/5=(6/5)(1-beta)`.
Dividing by `1-beta>0` proves `M<(6/5)b^2`.

### 10.7 Case `k>=4`: all three moment bounds

Let `T_i=<1,D^i1>`. In an orthonormal basis beginning with `1/sqrt(T)`, write
`D=[[a,v^T],[v,E]]`. Then `a=M/T`, `a^2+||v||^2=T_2/T`, and

\[
 M=a^2+2\|v\|^2+\|E\|_F^2
 \ge2T_2/T-(M/T)^2,
 \quad T_2\le M(T+M/T)/2.
\]

As `D1>=0` and `D<=J` entrywise,
`T_3=<D1,D(D1)><=<D1,J(D1)>=(<1,D1>)^2=M^2`.
Finally
`G-M=<1,D^2(I-D)^-1 1>`.
For every eigenvalue `x` of `D`, `|x|<=q<1`, so
`(1-q^2)/(1-x)<=1+x` because `1-q^2<=1-x^2`.
Multiplying by the nonnegative spectral weight times `x^2` and summing proves

\[
 (1-q^2)(G-M)\le T_2+T_3. \tag{D10.9}
\]

Since binary entries give `M<=T^2`, `sqrt(M)<=T`.
Also `T<=N-p<3p<4b` by `N<cp`, `c<4` and `b/p>3/4`.
The function `(T+M/T)/2` is increasing for `T>=sqrt(M)`, since its derivative is
`(1-M/T^2)/2>=0`. Therefore
`(T+M/T)/2<=(4b+M/(4b))/2<(43/20)b`.
If `q^2<=2/5`, (D10.9) would give

\[
 \frac1{1-b}=G/b^2
 \le\frac65+\frac53\left[\frac65\frac{43}{20}b+\frac{36}{25}b^2\right]
 =\frac65+2\left(\frac{43}{20}b+\frac65b^2\right).
\]

At `b=17/20`, left minus right is `233/3000>0`.
For `17/20<=b_1<b_2<1`, the left difference quotient is
`1/[(1-b_1)(1-b_2)]>=400/9`, while the right one is
`43/10+(12/5)(b_1+b_2)<=91/10<400/9`.
Thus the already positive difference increases, impossible. We have proved `q^2>2/5`.

### 10.8 Case `k>=4`: both Frobenius-error ranges

Because `T<4b`,
`1+(1-b)(T-b)<1+3b(1-b)<1+3(17/20)(3/20)=553/400<25/18`.
Here `b(1-b)` decreases for `b>1/2`, as can also be seen by subtraction.
Equation (D10.7) and `q^2>2/5` therefore imply `lambda<5/6`.
If `R_*>=3/2`, then `(1-lambda)R_*>(1/6)(3/2)=1/4`, and
`1-lambda>1/6>1/A_*`, proving (D10.8).
If `R_*<3/2`, use `lambda<1`, `R=h^2R_*`, `b>3h` to get

\[
 q^2=b^2-\lambda R>b^2-3h^2/2>5b^2/6
 >\tfrac56(17/20)^2>3/5.
\]

Thus `lambda<(25/18)(2/5)=5/9<3/5`, and `1-lambda>2/5`.
As `m>=k>=4`, §9.1 gives `R_*>=5/8`. Hence
`(1-lambda)R_*>(2/5)(5/8)=1/4`, and `1-lambda>2/5>1/6>1/A_*`.
The split at `R_*=3/2` includes equality in the first case and covers all possibilities.

### 10.9 A sharper bound for small components

When `T<=3q/2`, the first bound in (D10.7) gives `lambda<=1-q^2`.
To see this, cancel the positive factor `1-q` and multiply `b+q-bq`.
The required inequality is precisely `(T-b)(b+q)<=q^2`, after cancellation of `1-b>0`.
Since `b>=q`,

\[
 (T-q)2q-(T-b)(b+q)=(b-q)(b+2q-T)\ge0,
\]

and `(T-q)2q<=q^2` when `T<=3q/2`. This proves the sharper bound by explicit subtraction.

### 10.10 Case `k=2`

From §10.2, `r>phi>8/5` and `r<k=2`.
Thus `s=p-1=2/r-1<2/phi-1=2phi-3<1/4`, using `phi<13/8`.
Also `b/p>=q/p=Q_*/k>=phi/2>4/5`.
Equation (D10.3) gives
`s/t<1+s[sqrt(2)(1+s)-2s]<1+sqrt(2)s<1+sqrt(2)/4<3/2`.
So `t/s>2/3` and (D10.4) gives

\[
 A_*>1/4+(1/4)[(5/3)^2+4(4/5)^2]=713/450>31/20.
\]

Here `m>=2`, while three active vertices have Perron root at least two, contradicting `Q_*<2`.
Therefore `m=2`, the exceptional pair: `Q_*=phi`, `R_*=2-phi`.
Since `T/q=2/phi<3/2`, §10.9 gives `1-lambda>=q^2`.
As `r<2`, `q^2>phi^2/4>13/20>20/31`, using `phi>8/5` and `phi^2=phi+1`.
It follows that `1-lambda>20/31>1/A_*` and

\[
 (1-\lambda)R_*>\phi^2(2-\phi)/4=1/4.
\]

The last identity is `(phi+1)(2-phi)=1`, using `phi^2=phi+1`.
Thus (D10.8) holds in the entire `k=2` case.

### 10.11 Case `k=3`, with exactly three active vertices

In all `k=3` cases, `b/p>2/3` and
`s/t<1+s[(2sqrt(2)/3)(1+s)-2s]<1+s(1-s)<=5/4`.
The final inequality is `s(1-s)=1/4-(s-1/2)^2<=1/4`.
So `t/s>4/5`, and

\[
 A_*>1/4+(9/16)[(9/5)^2+4(2/3)^2]=1229/400>3.
\]

If `m=3`, the universal vertex gives `Q_*>=2`, so `T/q=3/Q_*<=3/2`.
Thus `1-lambda>=q^2>4/9`, since `r<3`. In particular this exceeds `1/3>1/A_*`.
For the missing-loop graph on three vertices, its positive and negative magnitudes have product two;
therefore `Q_*^2 R_*=4`, and `(1-lambda)R_*>=q^2R_*=4/r^2>4/9>1/4`.
All other nonclique three-vertex patterns have `R_*>=15/16` by the exhaustive pattern split in §9.1,
so their product is greater than `(4/9)(15/16)=5/12>1/4`.
These alternatives exhaust the three-vertex case, including any extra loops or edges allowed by the word.

### 10.12 Case `k=3`, with at least four active vertices

A looped universal vertex and `m-1` independent unlooped neighbors form an entrywise lower bound
on any active adjacency matrix of size `m`. Its two-cell compression has polynomial
`x^2-x-(m-1)`, so Perron monotonicity gives

\[
 Q_*\ge\frac{1+\sqrt{4m-3}}2.
\]

For `m>=4` this exceeds `23/10`, since `sqrt(13)>18/5`.
Since `Q_*<k=3`, the same bound implies `m<7`, hence `m<=6`.
Using `Q_*<r<3`,

\[
 q=Q_*/r>23/30,\quad
 T-b\le T-q=(m-Q_*)/r<(6-23/10)/(23/10)=37/23<5/3.
\]

Also `b>=q>23/30`, so `1-b<7/30`.
The second bound in (D10.7) therefore gives

\[
 \lambda<(1+(7/30)(5/3))(1-(23/30)^2)=371/648<3/5.
\]

Hence `1-lambda>2/5>1/3>1/A_*`; since `m>=4`, `R_*>=5/8` and
`(1-lambda)R_*>(2/5)(5/8)=1/4`.
This proves (D10.8) for all `m>=4`. As `m>=k=3`, these and §10.11 exhaust the `k=3` case.

### 10.13 Completion and why no equality class was lost

Every remaining integer `k>=2` satisfies (D10.8), contradicting (D10.6) by §10.5.
This eliminates the last nonclique second-component possibility.
The earlier `b=0` case was already the target graph, and the integral positive-`b` case was strictly
excluded. The join branch was separately excluded in §8 without assuming a grid first clique.
The graph and sum cases in §§6, 9 and 10 therefore leave exactly one looped clique and isolates
on the positive-entry branch. Sections 3-5 gave the same conclusion on the nonpositive asymmetric branch.
The exceptional interval endpoint and order-two cases were exhausted in §1.

Thus every full-box maximizer on `-1<a<1` is a simultaneous permutation of some `B_k`.
The spread bound `s>n` excludes empty and full clique, so `1<=k<n` and the rank is exactly two.
Formula §1.1 then forces the nearest integer size, with both consecutive sizes retained at a tie.
Conversely every listed block attains the displayed value. At `a=-1`, §1.4 supplies exactly the
additional diagonal sign conjugations and no others. Since §1.2 excluded all free interior entries
for every maximizer, classifying endpoint graphs also classifies the whole continuous box.

## Case-coverage index

Each row states alternatives whose union is the entire parent case. The referenced derivation explains
either how the branch closes or why the next split applies; an overlap at a boundary does not omit it.

| Parent | Exhaustive alternatives | Derivation |
| --- | --- | --- |
| Entry endpoint | `a=-1`; `-1<a<1` | §1.4; §1.5 |
| Asymmetric order | `n=2`; integer `n>=3` | §1.5 |
| Asymmetric endpoint | `-1<a<=0`; `0<a<1` | §§3-5; §§6-10 |
| Candidate graph | one clique and isolates; failure of that form | §1.5 and §10.13 |
| Two-clique masses | `B=0`; `B>0` | §2.1 |
| Two positive cliques | `P>B`; `P=B` | §2.1, strict middle-root bound |
| Isolate mass | zero; strictly positive | §2.1, `m=0` versus secular equation |
| Nonpositive join trace | `t>=0`; `t<0` | §2.3 |
| Negative-branch edges out of `F` | absent; present | §3.1 |
| Present edges out of `F` | mixed incidence with two cliques; absent mixed incidence | §3.1 |
| Absent mixed incidence | differing `F` rows; identical `F` rows | §3.1, uniform/cut argument |
| Perron multiplicity in list determinant | `p=b_+`; `p>b_+` | §3.3 |
| Mixed local incidence | `z=0`; `z=1` | §4.2 |
| Negative list excess | `delta<=0`; `delta>0` | §4.4 |
| Positive excess | `d/p>=1/2`; `d/p<1/2` | §4.4 |
| Necessary-inequality coefficient | `d>=0`; `d<0` | §4.5 |
| Mixed incidence after (D4.2) | present; absent | §4.5 closes present case |
| Nonnegative `d` interlacing minimization | `sqrt(rho)<=1/2`; `sqrt(rho)>=1/2` | §4.6 |
| Nonnegative `d` | `d>=1/2`; `0<=d<1/2` | §4.6 |
| Negative `d` | `delta>=9/10`; `delta<9/10` | §4.6 |
| Chosen Perron component | clique; nonclique | §4.7; §5 |
| Final nonclique negative branch | `d<0`; `0<=d<1/2` | §5.3; §5.4 |
| Positive-branch sign sum after orientation | zero; strictly positive | §§6.5-6.6 |
| Positive-sum first component | clique; nonclique | §6.5, actual mass versus smaller pressure root |
| Second positive-resolvent value | `G=0`; `G>0` | §6.6 |
| Positive-sum second cost | `K_Q<K_b`; `K_Q>=K_b` | §6.6, closed in §§8 and 9-10 |
| Word run count | at most two; at least three | §7.1 |
| First three positive runs | `IUI`; `UIU` | §§7.1, 7.5 |
| Triple total mass | `T_0<1`; `T_0>=1` | §7.2 |
| First endpoint cost | no greater; strictly greater | §7.5 |
| Join independent mass | `B<=2/3`; `B>=2/3` | §§8.3-8.4; §§8.5-8.9 |
| Join occupies available mass | already fills it; does not fill it | §8.5 and §8.7 |
| Extension coefficient range | `x>=1`; `2/3<=x<=1` | §8.7 |
| First component in two-clique case | already clique; nonclique | §9; then §10 |
| Active nonclique structure | at least two unlooped; exactly one | §9.1 |
| Exactly one active unlooped | mixed clique incidence; all clique neighbors | §9.1 |
| Active nonclique size | `m>=3`; exceptional `m=2` | §9.1 and §§9.4-9.8 |
| Square transfer | `Q_*>=2n/3`; `Q_*<2n/3` | §9.3 |
| Below cutoff | `Q_*>=n/c`; `Q_*<n/c` | §9.3 |
| First size at least three | `R_*>=15/16`; remaining missing-loop pattern | §§9.4-9.5 |
| Exterior integer count | `d=1`; `d>=2` | §9.4 |
| Exceptional first pair | zero sum; positive sum | §9.6 |
| Positive-sum exceptional second side | no active graph; singleton loop | §§9.6-9.8 |
| After first clique proved | `b=0`; positive integral `b/h`; nonintegral `b/h` | §10.1 |
| Nearest-grid distance | zero; strictly positive | §10.1 excludes zero in the remaining case |
| Remaining first clique count | `k=2`; `k=3`; `k>=4` | §§10.6-10.12 |
| `k>=4` error | `R_*>=3/2`; `R_*<3/2` | §10.8 |
| `k=3` active count | `m=3`; `m>=4` | §§10.11-10.12 |
| `k=3,m=3` pattern | missing loop; all other nonclique patterns | §10.11 |
| Final block size | unique nearest integer; two tied nearest integers | §§1.1, 10.13 |

## Filing and arithmetic support

The supplemental exact script [details_checks.py](details_checks.py) and raw output
[details_checks.out](details_checks.out) reproduce the rational substitutions and additional polynomial
identities quoted in this expansion. The earlier independent checks remain in
[check_review.py](check_review.py) and [check_review.out](check_review.out).
There is no unresolved derivation in these ten items and case splits. The verdicts in the report remain
**correct** for both the optimal value/existence statement and the classification statement.
