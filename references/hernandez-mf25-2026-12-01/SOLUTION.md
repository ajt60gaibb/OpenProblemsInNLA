# MF-25, Conjecture 2: every budget, asymptotically sharp

**Claim.** In the real, same-degree Euclidean model of MF-25,

```math
\lim_{m\to\infty}\frac{d(m)}{m^2}=1 .
```

This proves **Conjecture 2** of MF-25. It does not decide Conjecture 1
($`d(m)=m^2-m`$ for $`m\ge4`$), and says nothing new at any fixed small budget.
MF-25 therefore stays **Partially resolved**.

The proof gives more than density and more than one degree: for every $`b<1`$ and all
large $`m`$, every real polynomial of degree at most $`bm^2`$ is evaluated **exactly**,
with real coefficients, by at most $`m`$ nonscalar products. Equivalently, the number of
nonscalar products that suffices for every real polynomial of degree at most $`n`$ is
$`(1+o(1))\sqrt n`$.

**Evidence.** The written proof follows below. Hernandez submitted
[Lean source](Proof.lean) for the model, both bounds and the limit, and
reported verification with Lean 4.36.0 and Mathlib 4.36.0 using standard
axioms. Independent informal review checked the written proof, and
[the exact-arithmetic script](verify_mf25.py) was replayed at ten pairs
of parameters. The work used AI assistance.
[Audit and reproduction](../../reviews/2026-12-01-hernandez-submissions.md#mf-25-asymptotic-degree).

## What was already known

- $`\lfloor (m+2)^2/4\rfloor\le d(m)\le m^2-1`$ for $`m>2`$ and $`d(m)\le m^2-2`$ for
  $`m\ge5`$, $`d(4)=12`$, $`d(5)=20`$, $`24\le d(6)\le32`$, $`d(7)\le47`$ (MF-25 README).
- Issue [#406](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406) (open, not merged)
  reports $`d(6)\in\{30,32\}`$. Issue
  [#408](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/408) concerns credit for
  degree 20 with five products. Both are fixed-budget statements and are independent of this note.
- Paterson and Stockmeyer (1973), §3.2, Theorem 5 and the calculation
  on pp. 65–66, give a preconditioned algorithm with
  $`\sqrt{2n}+\log_2 n+O(1)`$ nonscalar products for degree $`n`$.
  The scalar coefficients of their program are rational functions of the
  polynomial coefficients. Their Theorem 3 also uses the parameter count
  below in the model that permits nonscalar division.
  [Primary paper](https://doi.org/10.1137/0202007).

**New here:** the leading constant 1 for all budgets. A bounded web, arXiv, GitHub and
issue-tracker search on 2026-11-30 found no earlier proof. No priority claim is made.

## Upper bound

A direct parameter count suffices. Gate $`k=1,\dots,m`$ multiplies two linear combinations
of $`k+1`$ available polynomials, and the output is a linear combination of $`m+2`$. The
output coefficients are thus polynomials in

```math
\sum_{k=1}^{m}2(k+1)+(m+2)=m^2+4m+2
```

real parameters. If $`r+1>m^2+4m+2`$, the $`r+1`$ coefficients are algebraically dependent
over $`\mathbb R`$: some nonzero polynomial $`G`$ vanishes on every output coefficient vector,
hence on the closure. A nonzero $`G`$ cannot vanish wherever the leading coordinate is nonzero,
so degree $`r`$ is not covered. Hence

```math
d(m)+1\le m^2+4m+2 ,\qquad \limsup_{m\to\infty} d(m)/m^2\le1 .
```

(The sharper bounds quoted above are not needed.)

## Lower bound: the program

Fix integers $`r\ge0`$, $`q\ge1`$ and put

```math
a=q^2,\quad w=x^a,\quad K=r^2+r+1,\quad D=D_r=7\cdot2^r-3r-6,\quad n=a(Ka+D).
```

$`D_0=1`$ and $`D_{s+1}=2D_s+3(s+1)`$. Let $`\varepsilon\in\mathbb R`$, to be chosen.

**Stage 0.** Compute $`x^k`$ through $`k=a+N`$, then $`w^k`$
through $`k=N`$, where $`N=3r(r+1)+4r+1`$. This supplies all
powers $`x^h`$ with $`h\le r+1`$ even at $`q=1`$. Set $`b_k=x^k`$
for $`0\le k<a`$.

**Stages $`s=1,\dots,r`$.** For $`0\le i< a`$ form, with one product each,

```math
b_{sa+i}=L_{s,i}R_{s,i}-w^{3s},\qquad
\begin{aligned}
L_{s,i}&=w^{s}+\varepsilon\,b_{(s-1)a+i}+\sum_{k< sa}\alpha_{s,i,k}\,b_k,\\
R_{s,i}&=w^{2s}+x^i+\sum_{k< sa}\beta_{s,i,k}\,b_k .
\end{aligned}
```

**Output.** With $`y=w^{K}`$ and Horner's rule in $`y`$ and in $`w`$,

```math
F=y^a\Bigl(w^D+\sum_{j< D}w^j\sum_{k< a}\tau_{j,k}x^k\Bigr)
 +\sum_{i< a}y^i\Bigl(b_{ra+i}+\sum_{k<(r+1)a}\varphi_{i,k}\,b_k\Bigr)-P,
```

where $`P=\sum_{i< a}y^i\,b_{ra+i}`$ evaluated at $`\alpha=\beta=0`$. This $`P`$ is a fixed
polynomial. The parameters are $`\theta=(\alpha,\beta,\varphi,\tau)`$, and by construction

```math
F|_{\theta=0}=y^aw^D=x^{n}.
```

### Cost

Stage 0 uses $`a+2N`$ products, the stages use $`ra`$, and the two Horner passes use $`D+a`$.
The fixed polynomial $`P`$ is cheap. By induction on $`s`$ there is a polynomial
$`\mathbb B_s(w,z)`$, with $`\mathbb B_0=z`$ and
$`\mathbb B_{s}=(w^{s}+\varepsilon\mathbb B_{s-1})(w^{2s}+z)-w^{3s}`$, such that
$`b_{sa+i}|_{\theta=0}=\mathbb B_s(x^a,x^i)`$ for **all** $`i< a`$. Its degree is at most $`s+1`$ in
$`z`$ and at most $`3s(s+1)`$ in $`w`$. Writing $`\mathbb B_r=\sum_{h\le r+1}c_h(w)z^h`$,

```math
P=\sum_{h=0}^{r+1}c_h(w)\sum_{i< a}(y\,x^h)^i .
```

Each $`c_h(w)`$ is a free combination of powers already available. Each geometric sum has
$`a=q^2`$ terms and factors as $`\sum_{i< q}t^i\cdot\sum_{j< q}(t^q)^j`$ with $`t=yx^h`$. With the
products forming $`t`$ and multiplying by $`c_h`$, each $`h`$ costs $`3q+3`$. The total is

```math
\mathrm{cost}(r,q)=(r+2)q^2+(r+2)(3q+3)+2N+D_r .
```

### Degree

By induction $`\deg b_k\le D_s a`$ for $`k<(s+1)a`$ and **all** parameters: the two factors at
stage $`s+1`$ have degrees at most $`(D_s+s+1)a`$ and $`(D_s+2s+2)a`$. Hence the Horner sum and
$`P`$ have degree at most $`Ka(a-1)+D_ra< n`$, and the top block contributes
$`x^n`$ plus lower terms. So $`F`$ is **monic of degree exactly** $`n`$ for every $`\theta`$.

## Lower bound: the differential

Differentiate at $`\theta=0`$. Superscript 0 denotes base values. The only dependence of $`F`$ on
$`b_{sa+i}`$ at the base point is along the chain
$`b_{sa+i}\to b_{(s+1)a+i}\to\cdots\to b_{ra+i}`$, whose links carry the factors
$`\varepsilon R^0_{s+1,i},\dots,\varepsilon R^0_{r,i}`$. Put
$`M_{s,i}=\prod_{t=s+1}^{r}R^0_{t,i}`$, where $`R^0_{t,i}=w^{2t}+x^i`$. The partial derivatives are

```math
\begin{aligned}
\partial F/\partial\varphi_{i,k}&=y^i\,b_k^0 &&(k<(r+1)a),\\
\partial F/\partial\alpha_{s,i,k}&=\varepsilon^{r-s}\,y^iM_{s,i}R^0_{s,i}\,b_k^0
   =\varepsilon^{r-s}\,y^iM_{s-1,i}\,b_k^0 &&(k< sa),\\
\partial F/\partial\beta_{s,i,k}&=\varepsilon^{r-s}\,y^iM_{s,i}L^0_{s,i}\,b_k^0 &&(k< sa),\\
\partial F/\partial\tau_{j,k}&=y^aw^jx^k &&(j< D,\ k< a).
\end{aligned}
```

For $`\varepsilon\ne0`$ the factors $`\varepsilon^{r-s}`$ do not affect the span. Let
$`T_\varepsilon`$ be the span of these vectors with those factors removed.

**Lemma 1.** $`T_0`$ contains every polynomial of degree less than $`n`$.

*Proof.* At $`\varepsilon=0`$, induction gives
$`b^0_{sa+i}=w^{s}(w^{2s}+x^i)-w^{3s}=x^{sa+i}`$. Thus $`b^0_k=x^k`$ for all $`k`$, and
$`L^0_{s,i}=w^s`$. So $`T_0`$ contains $`y^iM_{s,i}x^k`$ for $`k<(s+1)a`$ and, when $`s\ge1`$,
$`y^iM_{s,i}x^{sa+k}`$ for $`k< sa`$. Together, for every $`i< a`$,

```math
y^iM_{s,i}\,x^k\in T_0\quad(0\le k<2sa,\ 1\le s\le r),\qquad
y^iM_{0,i}\,x^k\in T_0\quad(0\le k< a).
```

Since $`i< a`$, the polynomial $`M_{s,i}`$ is monic of degree
$`\omega_s=\sum_{t=s+1}^{r}2ta`$. If $`T_0`$ contains all polynomials of degree less than
$`\deg Q`$, with $`Q`$ monic, and all $`Qx^k`$ with $`k<\ell`$, then division by $`Q`$ shows that it
contains all polynomials of degree less than $`\deg Q+\ell`$. Apply this with $`Q=y^iM_{s,i}`$ for
$`s=r,r-1,\dots,1,0`$. The ranges abut because $`\omega_s+2sa=\omega_{s-1}`$, and the last one ends at
$`\omega_0+a=(r(r+1)+1)a=Ka`$ above $`iKa`$. Hence block $`i`$ extends the degree range from
$`iKa`$ to $`(i+1)Ka`$. After $`a`$ blocks the range is $`Ka^2`$, and the vectors
$`y^aw^jx^k`$ extend it to $`Ka^2+Da=n`$. ∎

**Lemma 2.** For some $`\varepsilon\neq0`$, the truncations of $`T_\varepsilon`$ to the coefficients
of degree less than $`n`$ fill $`\mathbb R^{n}`$.

*Proof.* By Lemma 1 there are fixed linear combinations of the spanning vectors that equal
$`1,x,\dots,x^{n-1}`$ at $`\varepsilon=0`$. Evaluate the same combinations at $`\varepsilon`$ and let
$`\Delta(\varepsilon)`$ be the determinant of their coefficients of degrees $`0,\dots,n-1`$. It is a
polynomial in $`\varepsilon`$ with $`\Delta(0)=1`$, so it is nonzero for small $`\varepsilon\ne0`$. ∎

## Lower bound: conclusion

Fix $`\varepsilon`$ from Lemma 2. The map from $`\theta`$ to the coefficients of $`F`$ of degrees
$`0,\dots,n-1`$ is polynomial, takes the value 0 at $`\theta=0`$, and has a surjective differential there. By the
inverse function theorem its image contains a neighborhood of 0. Since $`F`$ is always monic of
degree $`n`$, every monic real polynomial of degree $`n`$ sufficiently close to $`x^n`$ is an output.

Let $`p`$ have degree $`n`$ and leading coefficient $`l`$. The monic polynomials
$`l^{-1}s^{-n}p(sx)`$ tend to $`x^n`$ as $`s\to\infty`$, so one of them is an output. Substituting
$`x\mapsto s^{-1}x`$ in the program and scaling the output are free. Hence:

**Theorem.** Every real polynomial of degree exactly $`n=q^2((r^2+r+1)q^2+D_r)`$ is evaluated
exactly with at most $`\mathrm{cost}(r,q)`$ nonscalar products and real scalars. In particular

```math
d(m)\ge (r^2+r+1)\,q^4\qquad\text{whenever}\qquad \mathrm{cost}(r,q)\le m .
```

For fixed $`r`$, take the largest admissible $`q`$. Since $`\mathrm{cost}(r,q)=(r+2)q^2+O_r(q)`$,

```math
\liminf_{m\to\infty}\frac{d(m)}{m^2}\ge\frac{r^2+r+1}{(r+2)^2}=1-\frac{3}{r+2}+\frac{3}{(r+2)^2}.
```

Let $`r\to\infty`$. With the upper bound this proves the claim. ∎

**All smaller degrees.** If $`\deg p< n`$, then $`p+x^n`$ has degree $`n`$. Evaluate it and subtract
$`x^n`$, which costs $`4q+K+D_r+1`$ further products
($`x\to x^q\to w\to w^K\to w^{Kq}\to w^{Ka}`$, times $`w^D`$). The extra cost is $`O_r(q)`$. So for
every $`b<1`$ and all large $`m`$, every real polynomial of degree at most $`bm^2`$ is evaluated
exactly with $`m`$ products, and each degree up to $`bm^2`$ satisfies the MF-25 covering property.
Combined with the upper bound, the least number of products that suffices for all real
polynomials of degree at most $`n`$ is $`(1+o(1))\sqrt n`$.

**Rate (not formalized).** With $`r=\lfloor\tfrac12\log_2m\rfloor`$ one has $`2^r\le\sqrt m`$, and
the largest $`q`$ with $`\mathrm{cost}(r,q)\le m`$ satisfies
$`(r+2)^2q^4\ge m^2-O(m^{3/2}\sqrt{\log m})`$. Hence

```math
d(m)\ge m^2-(6+o(1))\,\frac{m^2}{\log_2 m} .
```

## Scope and limitations

- The gain is asymptotic. The guaranteed ratio from this construction is about $`0.465`$ at
  $`m=10^4`$ and $`0.833`$ at $`m=10^8`$ (exact integers printed by the script). It improves no
  entry of practical size, and no numerical stability is claimed.
- The inverse function theorem is used, so the parameters of a given polynomial are not given in
  closed form.
- The constants in the $`O_r`$ terms are not optimized. The factor $`2^r`$ in $`D_r`$, which is the source of the
  $`1/\log m`$ rate, comes from a crude degree bound.

## Formalization map

| Statement | Lean declaration in `MF25` |
| --- | --- |
| programs, $`\Pi^*_{2^m}`$, $`\Pi_r`$, coefficient closure, $`d(m)`$ | `Chain`, `Computable`, `PolyDeg`, `Covers`, `d` |
| $`d(m)`$ is a maximum for every $`m`$ | `d_isGreatest` |
| $`d(m)+1\le m^2+4m+2`$ | `covers_bound`, `d_upper` |
| cost of the program, $`P`$ included | `F_computable` |
| $`F`$ monic of degree $`n`$ for all parameters; $`F(0)=x^n`$ | `F_mem`, `F_zero` |
| differential | `HD_F`, `range_dF` |
| Lemma 1, Lemma 2 | `span_zero`, `span_open` |
| inverse function step, scaling step | `local_surj`, `computable_of_nhds` |
| Theorem (exact evaluation) | `computable_main`, `covers_main`, `d_lower` |
| all degrees at most $`bm^2`$ | `computable_all_degrees`, `covers_all_degrees` |
| **Conjecture 2** | `tendsto_d_div_sq` |
| $`(1+o(1))\sqrt n`$ products suffice; $`\sqrt n-2`$ are necessary | `sqrt_upper`, `sqrt_lower` |

Stage indices in Lean start at 0, so `R0 a s i` is $`R^0_{s+1,i}`$ and `Mon a r s i` is
$`M_{s,i}`$. `Covers m r` is literally
$`\{\text{coefficient vectors of }\Pi_r\}\subseteq \overline{\{\text{coefficient vectors of }\Pi^*_{2^m}\cap\Pi_r\}}`$ in
`EuclideanSpace ℝ (Fin (r+1))`.

## Reproduction

```bash
python3 references/hernandez-mf25-2026-12-01/verify_mf25.py
```

See the [shared Lean reproduction instructions](../../reviews/2026-12-01-hernandez-submissions.md#lean-source-and-reproduction).
The script needs only the standard library. At ten pairs $`(r,q)`$ it runs the program over
$`\mathbb Q`$, counts every nonscalar product, checks that the base value is exactly $`x^n`$, that
random parameters (for $`n\le700`$) give a monic output of degree $`n`$, and that the differential has rank $`n`$
(modulo a prime, which implies rank $`n`$ over $`\mathbb Q`$). It compares the derivative formula
with the program itself by exact interpolation when $`n\le120`$.

**Pinned Lean project (added by the author after the review).** From this directory, with Elan:

```bash
lake exe cache get
lake build Proof CheckAxioms
```

`lean-toolchain` and `lake-manifest.json` pin Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `CheckAxioms.lean` audits all 330 declarations compiled from `Proof.lean` and fails the build on any axiom other than `propext`, `Classical.choice`, and `Quot.sound`. The author's run on macOS (arm64) passed; this is author-reported and is not an independent replay.

## References

- E. Jarlebring and G. Lorentzon, *The Polynomial Set Associated with a Fixed Number of
  Matrix-Matrix Multiplications*, SIAM J. Appl. Algebra Geom. 10(3), 549–581 (2026).
  [DOI](https://doi.org/10.1137/25M1779036).
- M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*, SIAM J. Comput. 2(1), 60–66 (1973).
  [DOI](https://doi.org/10.1137/0202007).
