# IE-28 — Explicit node families with a positive nilpotent diagonal, at every stage count

**Target:** `linear-systems-and-elimination/IE-28` (van der Houwen–de Swart 1997; Čaklović–Lunet–Götschel–Ruprecht 2025).

**Outcome:** partial resolution. Two explicit one-parameter families of node sets are given at every stage count $`s`$, with closed-form positive diagonals and a short exact proof; both are machine-checked in Lean for all $`s`$ and all parameters. A third, local family (widely separated nodes) is proved on paper. Existence for arbitrary prescribed nodes with $`s\ge4`$ remains open.

## What was known, and what is new

| Statement | Status |
| --- | --- |
| $`s=2,3`$, all nodes | known (Holden, catalog partial result, 2026-09-13) |
| Scaled Laguerre nodes, every $`s`$; exactly the node sets admitting a *scalar* $`D`$ | known (Holden) |
| Sufficiently clustered nodes, every $`s`$ (neighbourhood depends on $`s`$) | known (Holden) |
| Six points and six boxes, $`4\le s\le7`$ | known (Holden) |
| **Family I: every $`s`$, every real $`a>0`$ (and every $`a<-s`$); $`D`$ affine in the nodes** (Theorem 1) | **new**; $`a\to\pm\infty`$ degenerates to the Laguerre case |
| **Family II: every $`s`$, every $`\gamma\in(0,1)`$; $`D`$ quadratic in the nodes, Eulerian-type node polynomial** (Theorem 2) | **new** |
| **Chain criterion** behind both (Lemma 1) | **new** |
| **Widely separated nodes, every $`s`$** (Proposition 3) | **new**, not formalized |
| Arbitrary nodes, $`s\ge4`$ | open |

Checked for overlap on 2026-11-30: the catalog entry, both Holden bundles, open pull requests, and a literature search for the conjecture and MIN-SR-S existence results. This is a bounded search.

## Statements

$`A_{ij}=\int_0^{c_i}\ell_j(t)\,dt`$ as in the catalog.

**Theorem 1 (Family I).** Let $`s\ge1`$ and $`a>0`$. The polynomial

```math
\sum_{k=0}^{s}(-1)^k\binom sk(k+a)^s\,y^k
```

has $`s`$ distinct roots $`y_i\in(0,1)`$. For the nodes $`c_i=1-y_i`$, which satisfy $`0<c_1<\cdots<c_s<1`$, the positive diagonal $`D=\operatorname{diag}\bigl((1-c_i)/a\bigr)`$ gives $`(I-D^{-1}A)^s=0`$.

If instead $`a<-s`$, the polynomial has $`s`$ distinct roots $`y_i\in(1,\infty)`$, and the nodes $`c_i=y_i-1>0`$ with $`D=\operatorname{diag}\bigl((1+c_i)/|a|\bigr)`$ have the same property (rescale to $`c_s\le1`$).

**Theorem 2 (Family II).** Let $`s\ge1`$ and $`0<\gamma<1`$. Define $`G_0=1`$ and

```math
G_{j+1}=(1-\gamma-t)\,G_j+t(1-t)\,G_j'.
```

Then $`G_s`$ has $`s`$ distinct roots $`0<c_1<\cdots<c_s<1`$, and for these nodes the positive diagonal $`D=\operatorname{diag}\bigl(c_i(1-c_i)/\gamma\bigr)`$ gives $`(I-D^{-1}A)^s=0`$.

**Proposition 3 (separated nodes).** For every $`s\ge2`$ there is $`\varepsilon_s>0`$ such that for $`0<\varepsilon<\varepsilon_s`$ the node set with $`c_s=1`$, $`c_k/c_{k+1}=\varepsilon\,k^2(k+1)(s-k)`$ $`(1\le k<s)`$ admits a positive diagonal $`D`$ with $`(I-D^{-1}A)^s=0`$.

## Proofs

### Lemma 1 (chain criterion)

Let $`c_1,\dots,c_s`$ be distinct and nonzero, $`d_i\ne0`$, $`\rho\ne0`$. Suppose there are polynomials $`e_0,\dots,e_s`$ with

1. $`\deg e_j\le s`$ and $`e_j(0)=0`$ for $`j<s`$;
2. $`d_i\,e_j'(c_i)=e_j(c_i)+\rho\,e_{j+1}(c_i)`$ for $`j<s`$ and all $`i`$;
3. $`e_s(c_i)=0`$ for all $`i`$, and $`e_{s-1}\ne0`$.

Then $`(I-D^{-1}A)^s=0`$ for $`D=\operatorname{diag}(d_i)`$.

*Proof.* Put $`v_j=(e_j(c_i))_i\in\mathbb R^s`$ and $`U=AD^{-1}`$. Since $`\deg e_j'<s`$, interpolation is exact, so $`A(e_j'(c_i))_i=(e_j(c_i)-e_j(0))_i=v_j`$. By (2), $`(e_j'(c_i))_i=D^{-1}(v_j+\rho v_{j+1})`$, hence $`U(v_j+\rho v_{j+1})=v_j`$. With $`N=I-U`$ this is $`Nv_j=\rho\,Uv_{j+1}`$, and since $`N`$ and $`U`$ commute,

```math
N^kv_j=\rho^k\,U^kv_{j+k}\qquad(j+k\le s).
```

As $`v_s=0`$, $`N^{s-j}v_j=0`$ for all $`j`$, and $`Uv_{s-1}=v_{s-1}`$. The vector $`v_{s-1}`$ is nonzero: otherwise $`e_{s-1}`$, of degree at most $`s`$, would vanish at the $`s+1`$ points $`0,c_1,\dots,c_s`$. If $`\sum_j\alpha_jv_j=0`$ with smallest nonzero index $`j`$, apply $`N^{s-1-j}`$: the terms with larger index vanish and $`\alpha_j\rho^{s-1-j}v_{s-1}=0`$, a contradiction. So $`v_0,\dots,v_{s-1}`$ is a basis, $`N^s=0`$, and $`I-D^{-1}A=D^{-1}ND`$. $`\square`$

### Lemma 2 (root counting)

Let $`A,B>0`$ and let $`f`$ be a polynomial with $`k`$ distinct zeros in $`(0,1)`$. Then $`g=\bigl(A(1-t)-Bt\bigr)f+t(1-t)f'`$ has $`k+1`$ distinct zeros in $`(0,1)`$.

*Proof.* $`\varphi(t)=t^A(1-t)^Bf(t)`$ is continuous on $`[0,1]`$, vanishes at $`0`$, at $`1`$ and at the $`k`$ zeros, and $`\varphi'(t)=t^{A-1}(1-t)^{B-1}g(t)`$ on $`(0,1)`$. Apply Rolle on the $`k+1`$ gaps. $`\square`$

### Proof of Theorem 1

Let $`E_0=t^s`$, $`E_{j+1}=(1-t)E_j'-aE_j`$. Writing $`E_j=t^{s-j}H_j`$ gives $`H_0=1`$ and

```math
H_{j+1}=\bigl((s-j)(1-t)-at\bigr)H_j+t(1-t)H_j'.
```

For $`a>0`$, Lemma 2 with $`A=s-j`$, $`B=a`$ shows inductively that $`H_j`$ has $`j`$ distinct zeros in $`(0,1)`$ for $`j\le s`$; take the nodes to be those of $`E_s=H_s`$. In $`y=1-t`$ the recursion acts on $`y^k`$ by multiplication by $`-(k+a)`$, so

```math
E_j=(-1)^j\sum_k(-1)^k\binom sk(k+a)^jy^k ,
```

which is the stated polynomial for $`j=s`$. Apply Lemma 1 with $`e_j=E_j`$, $`d(t)=(1-t)/a`$, $`\rho=1/a`$: $`\deg E_j\le s`$, $`E_j(0)=0`$ for $`j<s`$, $`d\,E_j'=E_j+\rho E_{j+1}`$ identically, and $`E_{s-1}(1)=(-a)^{s-1}\ne0`$.

For $`a<-s`$ use $`\varphi(y)=y^{a}E_j`$ on $`(1,\infty)`$: it vanishes at $`y=1`$ (for $`j<s`$), at the zeros of $`E_j`$ in $`(1,\infty)`$, and at $`\infty`$ because $`a+s<0`$; each Rolle gap contains a zero of $`y^{a-1}(yE_j'(y)+aE_j)`$, that is, of $`E_{j+1}`$. So $`E_s`$ has $`s`$ distinct zeros with $`t=1-y<0`$. Lemma 1 applies to these negative nodes with $`d=(1-t)/a<0`$. Replacing $`t`$ by $`-t`$ changes the signs of both $`A`$ and $`D`$. $`\square`$

### Proof of Theorem 2

Let $`F_0=t`$, $`F_{j+1}=t(1-t)F_j'-\gamma F_j`$. Then $`F_j=tG_j`$, and the recursion for $`G_j`$ is Lemma 2 with $`A=1-\gamma`$, $`B=\gamma`$, so $`G_s`$ has $`s`$ distinct zeros in $`(0,1)`$. Apply Lemma 1 with $`e_j=F_j`$, $`d(t)=t(1-t)/\gamma`$, $`\rho=1/\gamma`$: $`\deg F_j\le j+1`$, $`F_j(0)=0`$, $`dF_j'=F_j+\rho F_{j+1}`$, $`F_{s-1}(1)=(-\gamma)^{s-1}\ne0`$. (With $`x=t/(t-1)`$, $`F_j`$ is up to normalization $`\sum_k(k-\gamma)^jx^k`$, so the $`G_j`$ are shifted Eulerian polynomials; $`\gamma=1/2`$ is type $`B`$.) $`\square`$

In both cases $`I-D^{-1}A`$ is a single nilpotent Jordan block: $`N^{s-1}v_0=\rho^{s-1}v_{s-1}\ne0`$.

### Proof of Proposition 3

By the diagonal similarity of Holden's structural supplement, $`A^{-1}D`$ is similar to $`D^{1/2}BD^{1/2}`$, where $`B_{ii}=a_i:=1/c_i+\sum_{j\ne i}1/(c_i-c_j)`$ and $`B_{ij}=1/(c_i-c_j)`$. As $`\varepsilon\to0`$, $`c_ka_k\to k`$, so $`a_k>0`$ for small $`\varepsilon`$. Put $`d_k=(1+\sqrt\varepsilon\,y_k)/a_k`$. Then $`D^{1/2}BD^{1/2}-I=\sqrt\varepsilon\,(N_0(y)+O(\sqrt\varepsilon))`$ smoothly in $`(y,\sqrt\varepsilon)`$, where $`N_0(y)`$ is tridiagonal with diagonal $`y_k`$ and off-diagonal products $`-q_k`$,

```math
q_k=\lim_{\varepsilon\to0}\frac{1}{\varepsilon}\,\frac{d_kd_{k+1}}{(c_k-c_{k+1})^2}=\frac{k^2(k+1)(s-k)}{k(k+1)}=k(s-k);
```

entries at distance $`\ell\ge2`$ from the diagonal are $`O(\varepsilon^{\ell/2})`$. It remains to solve $`e_j(N_0(y))=0`$, $`1\le j\le s`$, with nonsingular Jacobian, and to apply the implicit function theorem.

*Solution.* In the $`s`$-dimensional irreducible representation of $`\mathfrak{sl}_2`$, $`N_0(y)`$ with $`y_k=s+1-2k`$ is, up to a diagonal similarity, the image of $`X=\begin{pmatrix}1&1\\-1&-1\end{pmatrix}`$, which is nilpotent.

*Jacobian.* $`\partial\operatorname{tr}(N_0^{k})/\partial y_i=k\,(N_0^{k-1})_{ii}`$, so the Jacobian is nonsingular iff the vectors $`\operatorname{diag}(N_0^k)`$, $`0\le k\le s-1`$, are independent. Under $`\mathrm{ad}`$, $`\operatorname{End}(V)=\bigoplus_{k=0}^{s-1}V_{2k}`$, diagonal matrices are the sum of the one-dimensional zero-weight spaces, and $`N_0^k`$ lies in $`V_{2k}`$ because it is an extremal vector for the Borel subalgebra containing $`X`$. Its diagonal is its zero-weight component, so it is enough that this component is nonzero. Identify $`V_{2k}`$ with harmonic polynomials of degree $`k`$ on $`\mathbb C^3`$: $`N_0^k`$ corresponds to $`(\mathbf a\cdot\mathbf x)^k`$ with $`\mathbf a`$ isotropic and nonzero third component, and after rescaling its average over rotations about the third axis is Laplace's integral for $`r^kP_k(x_3/r)\ne0`$. $`\square`$

## Structural finding (numerical, not claimed as a theorem)

In the separated limit with arbitrary ratios, the equations $`e_j(N_0(y))=0`$ are exactly the Givental–Kim relations of the quantum cohomology ring of the flag variety with parameters $`q_k>0`$. Perron–Frobenius positivity there singles out one real solution. This suggests a distinguished solution for *every* node set: with $`M=BD`$ and trailing blocks $`M_{(k)}`$ (rows and columns $`s-k+1,\dots,s`$), require that all coefficients of $`\det(zI+M_{(k)}-I)`$ be positive for $`1\le k<s`$. In double-precision experiments on random and highly graded node sets, multi-start Newton found exactly one positive solution with this property in each of the roughly 120, 60 and 12 cases tried for $`s=3,4,5`$, and slow continuation (100 paths in total, $`s=3,4,5`$; step limited to 0.04 in $`\log d`$) never lost it. A first run with coarse steps (limit 0.7) did report a lost sign pattern on 38 of 200 paths for $`s=3`$ and 30 of 100 for $`s=4`$; repeating the first 60 and 30 of those same targets with the small step gave no failure, so the coarse failures are attributed to branch jumping. The other coarse failures were not rerun one by one. A proof that this sign pattern cannot degenerate along a path of node sets would settle the conjecture. No such proof is claimed. The weaker requirements "no real zero $`z\ge0`$" and "constant terms positive" do not single out one solution in the same experiments, so they are not adequate substitutes.

## Exact verification

- `verify_ie28.py` (standard library, rational arithmetic only). It works in $`\mathbb Q[t]/(\pi)`$, so nodes are never approximated; root location is certified by Sturm sequences. It checks Families I and II for $`s\le8`$ and several rational parameters (the mirror branch of Family I for $`s\le6`$), nilpotency index exactly $`s`$, the closed form, and that the node sets are not rescalings of one another or of Laguerre nodes.
- `Proof.lean` (Lean 4.36.0 + Mathlib, no `sorry`, no `native_decide`, standard axioms only).

| Lean declaration | Content |
| --- | --- |
| `IE28.collocation` | $`A_{ij}=\int_0^{c_i}\ell_j`$, with Mathlib's Lagrange basis and interval integral |
| `IE28.chain_criterion` | Lemma 1 |
| `IE28.det_identity` | the catalog's equivalent form: $`(I-D^{-1}A)^s=0`$ implies $`\det((1-t)D+tA)=\det D`$ for every real $`t`$ |
| `IE28.roots_step` | Lemma 2 |
| `IE28.affine_family` | Theorem 1 for all $`s\ge1`$ and all real $`a>0`$: existence, ordering and positivity of the nodes, their explicit polynomial, positivity of $`D`$, and $`(I-D^{-1}A)^s=0`$ |
| `IE28.quadratic_family` | Theorem 2 for all $`s\ge1`$ and all $`\gamma\in(0,1)`$ |

The mirror branch $`a<-s`$ and Proposition 3 are proved above but not formalized.

Checker result (2026-12-01): `lean_check.py --require-compile Proof.lean` exited 0, axiom audit passed on 66 declarations (only `propext`, `Classical.choice`, `Quot.sound`). `verify_ie28.py`: all 375 exact checks passed.

## What remains open

Arbitrary prescribed nodes for $`s\ge4`$. Each family here has one shape parameter, against $`s-1`$ for general node sets.

## Disclosure

Prepared with substantial AI assistance (Claude). The Lean file is machine-checked; the informal text has not had external human peer review.
