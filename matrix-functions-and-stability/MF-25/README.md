# MF-25 — Maximum degree of real polynomials with a multiplication budget

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Rating rationale:** Sharp real same-degree density is unresolved even at six products. A uniform degree boundary would require new methods and benchmark low-cost matrix-function approximations.  
**Status:** Partially resolved  
**Last checked:** 2026-12-29

## Problem statement


For a nonnegative integer $`r`$, let $`\Pi_r`$ be the set of real polynomials
of degree exactly $`r`$. For a nonnegative integer $`m`$, let
$`\Pi_{2^m}^*`$ be the real polynomials computable from $`1,x`$ by a
straight-line program with at most $`m`$ nonscalar multiplications.
Each multiplication forms the product of two previously available
polynomials, while arbitrary real linear combinations are free.
This is the same arithmetic model as in [MF-01](../MF-01/README.md)
and [MF-14](../MF-14/README.md), except that MF-14 uses complex
coefficients and fixes the multiplication budget to seven.
Substituting a square matrix $`X`$ for $`x`$ gives an evaluation
scheme valid for matrices of arbitrary size.

Identify each polynomial of degree at most $`r`$ with its monomial
coefficient vector in $`\mathbb R^{r+1}`$. The bar denotes Euclidean closure
in this coefficient space. Define

```math
d(m)=\max\left\{
r\in\mathbb N:\Pi_r\subseteq
\overline{\Pi_{2^m}^*\cap\Pi_r}
\right\}.
```

The inclusion at degree $`r`$ means that for every $`p\in\Pi_r`$ and every
$`\varepsilon>0`$ there exists a $`q\in\Pi_{2^m}^*\cap\Pi_r`$ whose
coefficient vector is within Euclidean distance $`\varepsilon`$ of that
of $`p`$. Thus every real polynomial of degree $`d(m)`$ can be
approximated arbitrarily closely in its coefficients by polynomials of
the same degree that admit evaluation with at most $`m`$ nonscalar
multiplications.

The classical Paterson--Stockmeyer algorithm provides a constructive
lower bound, while the dimension formula
$`\dim(\Pi_{2^m}^*)=m^2`$ for $`m>2`$
(Jarlebring and Lorentzon, Theorem 4.2) provides an upper bound.
Together, these give

```math
\left\lfloor\frac{(m+2)^2}{4}\right\rfloor
\leq d(m)\leq m^2-1,\qquad m>2.
```

For positive integers $`a,b`$ with $`a+b=m+2`$, the Paterson--Stockmeyer
scheme evaluates any polynomial of degree $`ab`$ using $`a-1`$ products
to compute powers through $`x^a`$ and $`b-1`$ products in Horner evaluation
in $`x^a`$. The leading block is scalar. Taking balanced $`a,b`$ gives
the lower bound. For the upper bound, the degree-$`r`$ coefficient space
has dimension $`r+1`$ and its nonzero-leading-coefficient locus is Zariski
dense in it. The general problem is to determine $`d(m)`$.


**Conjecture 1.** For every integer $`m\geq 4`$,

```math
d(m)=m^2-m.
```

Even if Conjecture 1 does not hold, the following weaker asymptotic statement may still be true.

**Conjecture 2.**

```math
\lim_{m\to\infty}\frac{d(m)}{m^2}=1.
```


## Lean-verified obstruction to Conjecture 1 — 20 December 2026

Ashhad Khan's [Theorem 1.1](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/mf25.pdf) disproves Conjecture 1: for every $`m\ge19`$, $`d(m)\le m(m-1)-1`$. In particular, $`d(19)\le341`$, not $`342`$. The obstruction applies to all output degrees $`r\ge m(m-1)`$, so no monotonicity in the covered degree is needed.

The [pinned Lean statements](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/logs/statements.txt) start from the span of $`1,x`$, permit at most $`m`$ product extensions with free linear combinations, and take real Euclidean closure of the exact-degree output set. This matches the catalog model, including cancellations and higher-degree intermediates. The declarations `MF25.equation`, `MF25.upper`, and `MF25.conjecture_false` state the obstruction, upper bound, and negative answer. The [author's axiom report](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/logs/axioms.txt) lists only standard Lean axioms for these declarations. [Reproduction instructions and build records](https://github.com/akhan343/Mathematics/tree/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation#run-the-checks) pin Lean 4.37.0-rc1, Mathlib, and Tau Ceti. The submission discloses substantial AI assistance. An independent Linux replay on 20 December 2026 built `+MF25.Main` at the pinned revision and repeated the transitive axiom checks for all three declarations, confirming only `propext`, `Classical.choice`, and `Quot.sound`. That replay did not include the separate directionwise integer certificate.

The same manuscript's Theorem 1.2 gives an exact six-product segment through $`x^{32}`$ in each fixed coefficient direction, with direction-dependent length and a separate exact integer certificate. That does not imply density throughout the degree-32 stratum. The entry remains **Partially resolved**: Conjecture 2 holds as recorded below, while exact $`d(m)`$ and the alternative $`d(6)\in\{30,32\}`$ remain open. [Issue #467](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/467).

## Asymptotic deficit and obstruction from ten products - 24 December 2026

Minrui Xu and Zemao Wang's [*Structural Competition in Computation*](https://doi.org/10.5281/zenodo.25578336), v1, Theorems 5.2 and 5.5, gives two results in the real same-degree Euclidean model.

- $`m^2-d(m)\sim m^2/\log_2 m`$, sharpening Hernandez's limit $`d(m)/m^2\to1`$. [Lean theorem `real_limit`](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/SharpLimits/Main.lean#L31-L51).
- For $`m\ge10`$, same-degree outputs are nowhere dense at every $`r\ge m(m-1)`$. Hence $`d(m)\le m(m-1)-1`$, extending Khan's threshold of nineteen. [Lean bound](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/Main.lean) · [Closure theorem](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/Closure.lean#L23-L35).

The authors' Lean 4.37.1 replays use only the standard axioms. [Audit for the deficit](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/SharpLimits/AUDIT.json) · [Audit for the obstruction](https://github.com/nuodeng33/open-math-lean-studies/blob/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph/KhanSieve/AUDIT.json) · [Submission #475](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/475).

## Density bounds at six through eight products and chart B parity — 28 December 2026

Minrui Xu and Zemao Wang's [*Structural Competition in Computation*, second edition](https://doi.org/10.5281/zenodo.25709230), §6.5, gives the classification in terms of gaps in the real, exact-degree program image. The accompanying Lean 4.37.1 proof discharges the coverage and exclusion hypotheses and establishes

```math
d(6)\in\{30,32\},\qquad d(7)\in\{42,44\},\qquad d(8)\in\{55,56\}.
```

The live alternatives are determined by real same-degree density at degrees 32, 44, and 56, respectively. All three density questions remain open. The authors' replay and axiom logs report kernel acceptance and only the three standard axioms for the unconditional declaration. [Pinned Lean theorem](https://github.com/nuodeng33/open-math-lean-studies/blob/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/Lean/ActualClassification.lean#L50-L55) · [Verification records](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/Evidence/Classification).

Theorem 3.9 (p. 63) proves that the generic complex degree of the original ordered degree-32 chart B map on 33 parameters is even. The number of ordered real preimages of an ordinary real target is also even. This parity permits zero real preimages, so it leaves the exact-degree density question for the full six-product image open. [Pinned parity theorems](https://github.com/nuodeng33/open-math-lean-studies/blob/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/OrderedConclusion/Lean/OrderedDegreeEven.lean#L11-L22) · [Authors' build and kernel replay record](https://github.com/nuodeng33/open-math-lean-studies/tree/842df5cff43432a86a1e0f46f400ace4af3f8989/MonographV2/OrderedConclusionReceipts).

## Lean-verified finite formula for the degree function — 2026-12-29

Ashhad Khan gives an exact arithmetic algorithm for $`d(m)`$ for
every budget $`m`$. For $`B=m^2+1`$, write $`h_{m,r}=1`$ if the
integer sign tests detect an open set omitted by the real exact-degree
program image and $`h_{m,r}=0`$ otherwise. The verified formula is

```math
d(m)=\sum_{t=1}^{B}\left(1-\prod_{r=t}^{B} h_{m,r}\right).
```

The theorem `MF25.QE.sumFormula_eq_d` uses the forward-span program
model and Euclidean coefficient closure. The output set imposes its
degree constraint before closure. The product allows gaps between
covered degrees. The executable formula gives an algorithmic answer.
The source leaves the small-budget density choices at six through
eight products and a simpler degree law open, as recorded above.
[Model](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/lean/MF25/Model.lean) ·
[Executable coverage test](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/sharp/Transfer/Compact.lean) ·
[Finite formula and theorem](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/sharp/Transfer/Sum.lean).

The catalog reviewed the pinned source, local kernel replay and
standard-axiom report for Lean 4.37.0-rc1, Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Tau Ceti
`e0e414ce57522ba17560057ad0d7f2edab91bf0c`. The paper documents the
source pins and the full `./check.sh` reproduction.
[Project and instructions](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/sharp/README.md) ·
[Replay](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/sharp/logs/replay.txt) · [Axioms](https://github.com/akhan343/Mathematics/blob/18f470f30e98ae602e01a375821e7ad83bc3c0da/polynomial-evaluation/sharp/logs/axioms.txt).

## Why it matters

Matrix products typically dominate the cost of evaluating a polynomial
of a large dense matrix. The conjecture would identify the greatest
degree at which any real polynomial approximant, for example one used
to approximate the matrix exponential, can be perturbed arbitrarily
little in its coefficients and evaluated within a prescribed product
budget.

## Related problems

[MF-01](../MF-01/README.md) studies optimal approximation of the sign
function under a fixed multiplication budget. In contrast, the present
problem concerns the maximum polynomial degree achievable with a given
number of multiplications.

[MF-14](../MF-14/README.md) concerns polynomial evaluation with seven
matrix multiplications. Webb (2026) established that the maximum degree
in the complex, ambient Zariski-closure model is 47. If the real
same-degree outputs are Euclidean dense at degree $`r`$, the complex
ambient Zariski closure contains the entire complex coefficient subspace
through degree $`r`$. Indeed, any polynomial equation vanishing on the
outputs also vanishes on the real degree-$`r`$ locus, and therefore on that
complex subspace. This gives

```math
d(7)\leq47.
```

The same-degree result above sharpens this estimate to $`d(7)\in\{42,44\}`$.
MF-25 requires all higher coefficients to vanish in every approximating
output.

See also [Webb's degree-47 proof](../../references/webb-mf14-degree47-2026-09-17/proof.pdf).

## References and status evidence

E. Jarlebring and G. Lorentzon, *The Polynomial Set Associated with a Fixed
Number of Matrix-Matrix Multiplications*, SIAM Journal on Applied Algebra
and Geometry 10(3), 549–581 (2026).
[DOI: 10.1137/25M1779036](https://doi.org/10.1137/25M1779036).

M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar
Multiplications Necessary to Evaluate Polynomials*, SIAM Journal on
Computing 2(1), 60–66 (1973).
[DOI: 10.1137/0202007](https://doi.org/10.1137/0202007).

**Rigorous results.** Theorem 4.2 of Jarlebring and Lorentzon proves
the dimension formula $`\dim(\Pi_{2^m}^*)=m^2`$ for $`m>2`$.
Section 5.1 gives an exact four-product construction with real
coefficients for every real polynomial of degree 12. If a four-product
output has degree above 12, both factors in its last product must use
the third product, whose degree is either eight or at most six. Thus
both factors must have degree eight, giving degree 16. The dimension
bound excludes density in degree 16 and gives $`d(4)=12`$ here.
The [MF-14 follow-up](../MF-14/README.md#related-result--other-multiplication-budgets-7-december-2026)
gives degree 14 for the different complex full-coefficient closure.

### Five products cover degree 20 exactly

Sastre, Ibáñez, Alonso, and Defez gave an earlier five-product
construction for degree 20 and demonstrated a real evaluation scheme.
[Published construction, §4](https://wseas.com/journals/mathematics/2025/b385106-036%282025%29.pdf) ·
[Coefficient file](https://personales.upv.es/jorsasma/Software/coeffspol_m20.txt).

**Partial result (AI-derived).** Every real degree-20 polynomial has an
exact five-product evaluation, and no higher degree has real same-degree
density with five products. Thus $`d(5)=20`$.

**Five-product construction.** Let $`V=\mathop{\mathrm{span}}\nolimits\{1,x,x^2,x^4\}`$,
which is available after two products. A third product suffices to obtain
any monic degree-8 polynomial $`Q`$ with zero $`x^7`$ coefficient. To see
this, multiply $`x^4+u x^2+v x`$ by $`x^4+\tilde u x^2+\tilde v x`$.
The coefficients at degrees 6, 5, and 3 are $`u+\tilde u`$,
$`v+\tilde v`$, and $`u\tilde v+\tilde u v`$. Choose $`u,\tilde u`$
with the required sum and $`u\ne\tilde u`$, then solve the two linear
equations for $`v,\tilde v`$. Free additions from $`V`$ adjust all
remaining coefficients.

It suffices to construct the evaluation for monic degree-20 polynomials
$`p`$ with zero $`x^{19}`$ coefficient in a neighborhood of $`x^{20}`$.
Every centered monic $`p`$ can be brought into this neighborhood by
$`p(x)\mapsto s^{-20}p(sx)`$ for sufficiently large real $`s`$. Leading
coefficient normalization, translation to remove $`x^{19}`$, and the
inverse affine substitutions and scalar multiplications are free.

Choose $`B=x^4+x^2+x+w\in V`$ so that the coefficient of $`x^{-1}`$ in
the formal Laurent series $`S=\sqrt{p/B}`$ at infinity vanishes. Use the
square root with leading term $`x^8`$. With $`t=1/x`$ the desired
coefficient is the coefficient of $`t^9`$ in

```math
\sqrt{t^{20}p(1/t)}\,(1+t^2+t^3+w t^4)^{-1/2}.
```

Both factors have zero linear term, so a term with $`w^2`$, which first
occurs at degree 8, cannot contribute at degree 9. The desired coefficient
is therefore affine in $`w`$. At $`p=x^{20}`$ the
binomial expansion gives $`25/32-15w/8`$. The affine coefficient stays
nonzero for $`p`$ close to $`x^{20}`$, so the chosen $`w`$ depends
continuously on $`p`$ and equals $`5/12`$ at the base polynomial.

Let $`Q_0`$ be the strictly positive-degree part of $`S`$ and set

```math
j=\frac{[x^3]\bigl(p\bmod B\bigr)}{[x^3]\bigl(Q_0\bmod B\bigr)},\qquad
p-jQ_0=BT+R_0,\quad \deg R_0<4.
```

Here $`\bmod B`$ denotes the polynomial remainder. The denominator is
$`15/4`$ at $`p=x^{20}`$ and remains nonzero near it. By construction,
$`R_0\in V`$. Write $`q_i=[x^i]Q_0`$ and $`L_i=[x^i]\bigl(Q_0^2-T\bigr)`$.
Dividing $`jQ_0`$ by $`B`$ contributes only up to degree 4 to the
quotient. Since the $`x^7`$ and $`x^{-1}`$ coefficients of $`S`$ are
zero, comparison with $`S^2=p/B`$ gives $`L_i=0`$ for $`i\ge9`$ and
$`L_7=0`$.

Seek $`Q=Q_0+c`$ and $`D=\sqrt K\,x^4+d_2x^2+d_1x`$ with $`K>0`$
such that $`Q^2-D^2-T\in V`$. Take $`c=(K-L_8)/2`$ to match degree 8.
For $`i=3,5,6`$ put $`z_i=L_i+(K-L_8)q_i`$. Degrees 6 and 5 then
match if $`d_2=z_6/(2\sqrt K)`$ and $`d_1=z_5/(2\sqrt K)`$. Degree 3
matches exactly when

```math
F(K)=2Kz_3-z_6z_5=0.
```

At $`p=x^{20}`$, expansion and polynomial division give

```math
\begin{aligned}
Q_0&=x^8-\tfrac12 x^6-\tfrac12 x^5+\tfrac16 x^4+\tfrac34 x^3
       +\tfrac38 x^2-\tfrac58 x,\
j&=-\tfrac{2707}{1620},\\
(L_8,L_6,L_5,L_3)&=(\tfrac{95}{48},-\tfrac{43}{12},-\tfrac{25}{8},\tfrac{779}{96}),\\
F(K)&=\tfrac54 K^2+\tfrac{523}{48}K-\tfrac{17015}{3072}.
\end{aligned}
```

The leading coefficient of $`F`$ is positive and its constant coefficient
is negative. These strict signs persist near $`x^{20}`$, ensuring a
positive real root. With this root, the unmatched coefficients of
$`Q^2-D^2-T`$ can occur only at degrees $`0,1,2,4`$, all in $`V`$.
Compute $`Q`$ in the first three products as above. The fourth product
$`(Q+D)(Q-D)`$, followed by a free adjustment in $`V`$, gives $`T`$.
The fifth product gives $`BT`$, and $`p=BT+jQ+(R_0-jc)`$ follows by
free additions. All operations use real scalars.

**Degree exclusions.**

The available polynomials after each multiplication form a linear span with
a basis of distinct pivot degrees. A nonzero linear combination has degree
equal to the largest pivot degree with a nonzero coefficient. Adding a new
product increases the maximum degree only if the sum of its factor degrees
exceeds the old maximum. Such an increase adds that sum as a new pivot.

An output of degree above 20 requires the fourth-product span to have
maximum degree at least 11. Hence the third-product span has maximum
degree at least 6. After two products the pivot list is contained in either
$`(0,1,2,3)`$ or $`(0,1,2,4)`$. The only sums of two available degrees
that are at least 6 are 6 and 8, so these are the only relevant maxima
after the third product. If the third maximum is 6, all the other pivots
are at most 4. Only $`6+6=12`$ can reach 11 on the fourth product, and
only $`12+12=24`$ can then exceed 20. If the third maximum is 8, all the
other pivots are again at most 4. The fourth maximum can be 12 or 16,
and the fifth product can exceed 20 only at degree 24 or 32. These
exhaust the possible output degrees above 20.

Let $`X_m`$ be the complex Zariski closure of the polynomials computable
with at most $`m`$ products from $`1,x`$. It is irreducible because the product and output
coefficients in the straight-line parametrization range over an affine
space and the map to the output coefficients is polynomial. Redundant
gates allow outputs using fewer products in this parametrization.
Theorem 4.2 gives $`\dim X_m=m^2`$. Since repeated squaring attains
$`x^{2^m}`$, intersecting with the hyperplane of zero $`x^{2^m}`$
coefficient gives a proper closed subset of dimension at most $`m^2-1`$.
For $`m=5`$, this section contains every degree-24 output and has
dimension at most 24, below the degree-24 coefficient-space dimension
of 25. Thus its equations exclude real Euclidean density there. Degree
32 is excluded by $`\dim X_5=25<33`$.

The same hyperplane argument strengthens the general upper bound to
$`d(m)\le m^2-2`$ for $`m\ge 5`$. The dimension bound already excludes
degrees $`r\ge m^2`$, and the degree-$`(m^2-1)`$ coefficient space has
dimension $`m^2`$ and lies in the hyperplane since $`m^2-1<2^m`$.

### Six-product bounds

**Partial result (AI-derived).** In the real, same-degree model above,
$`24\le d(6)\le 32`$. Xu's result below narrows this to $`d(6)\in\{30,32\}`$.

**Exact degree-24 coverage.** Start with a centered monic degree-24
polynomial $`p`$ near $`x^{24}`$. Let $`q_*`$ be its polynomial quotient
by $`x^4`$ and let $`Q_*(x)=Q_0(q_*)(x)`$ denote the degree-8 polynomial
$`Q_0`$ produced from $`q_*`$ by the Laurent construction above. The
coefficient $`[x^3]Q_*`$ equals $`3/4`$ at $`p=x^{24}`$ and remains
nonzero nearby. Choose $`h=[x^3]p/[x^3]Q_*`$ and divide

```math
p-hQ_*=x^4q+R,\qquad \deg R<4.
```

The choice of $`h`$ gives $`\deg R\le2`$. The polynomial $`q`$ is
centered and monic, and it is near $`x^{20}`$ since $`h`$ tends to zero
as $`p`$ tends to $`x^{24}`$. Also $`q-q_*`$ has degree at most 4. In
the five-product construction, the coefficient of $`x^{-1}`$ determining
$`w`$ depends only on the coefficients of the input at degrees 11 through
20. The positive-degree part $`Q_0`$ of the square root likewise depends
only on these coefficients once $`w`$ is fixed. Thus $`Q_0(q)=Q_*`$.
The five-product program for $`q`$ makes $`x^4`$ and $`Q_*=Q-c`$
available. The sixth product forms $`x^4q`$, and free additions yield
$`p`$. Normalization, translation and scaling extend this local
construction to every real degree-24 polynomial as at degree 20.

**Degree exclusions.**

Start with $`V=\mathrm{span}\{1,x\}`$. One product augments $`V`$
by $`fg`$ with $`f,g\in V`$. Work over the complex numbers for the
dimension bound. Choose a degree-echelon basis with monic elements of
distinct degrees $`0=s_0< s_1=1< \cdots< s_\ell`$. If the two factors
have degrees $`s_i,s_j`$, with $`1\le i\le j`$, we can make them monic
and remove their constant terms without changing the augmented span:
the changes to the product, apart from an overall nonzero factor,
belong to $`V`$. The normalized factors therefore have at most
$`i+j-2`$ free coefficients in this basis. A gate that leaves
$`V`$ unchanged may be omitted.

Set $`z=s_i+s_j`$. If $`z`$ is not already a pivot degree, then it is the
new pivot. Otherwise reduce against the old basis: either the product
is redundant or the new pivot is an unused degree below $`z`$. Each
choice of pivots defines a chart on which the updated echelon basis is
a rational function of the old parameters and the new factor
coefficients. Requiring degrees to drop only restricts the parameter
domain. The first nonredundant product adds $`x^2`$ with no parameters.
The second adds either degree 3, giving the full space through
degree 3 with no parameters, or degree 4, represented modulo the old
span by $`x^4+c x^3`$ with at most one parameter.

The [standalone Python checker](../../references/mf25-six-product-bound/check_degree_bounds.py)
starts with pivots $`(0,1)`$ and bound 0. For each nonconstant pivot
pair it inserts the new sum, or tries every unused lower degree if
the sum is already present. It adds the parameter cost above and
keeps the maximum over paths to each pivot list. The computation
uses only integers and does not assume the candidate drops occur.

After at most five products, the maximum possible degree is 32 by
degree doubling. Thus an output of degree 33, 34, or 35 needs a sixth
product whose factor degrees sum to the target; its leading term
cannot be canceled by the earlier span. In the cases below, the
second bound includes the last product and up to eight output
coefficients.

- Degree 33: pivots $`(0,1,2,4,8,16,17)`$, factors of degrees
  16 and 17, parameter bound 15 before the last product and 32 after
  including the output; or pivots $`(0,1,2,4,8,16,32)`$, factors
  of degrees 1 and 32, bounds 19 and 32.
- Degree 34: pivots $`(0,1,2,4,8,9,17)`$ or
  $`(0,1,2,4,8,16,17)`$, factors both of degree 17, bounds 15
  and 33; pivots $`(0,1,2,4,8,16,18)`$, factors of degrees 16
  and 18, bounds 16 and 33; or pivots $`(0,1,2,4,8,16,32)`$,
  factors of degrees 2 and 32, bounds 19 and 33.
- Degree 35: no pair.

At degrees 33 and 34, the upper bounds 32 and 33 are strictly below
the full coefficient dimensions 34 and 35. The Zariski closure
of the finite union of rational images is therefore proper. A
nonzero polynomial vanishing on it cannot vanish on all of the real
exact-degree locus, so continuity rules out real density.
Degree 35 is impossible outright. At every degree
$`r\ge 36`$, the ambient dimension bound of 36 from Jarlebring and
Lorentzon's Theorem 4.2 is strictly less than $`r+1`$. Together
these give $`d(6)\le 32`$.

### Exact costs in degrees 30 and 31 — 7 December 2026

Minrui Xu's [version 2 preprint](https://doi.org/10.5281/zenodo.24690891)
proves that every real polynomial of degree exactly 30 needs six
products and every real polynomial of degree exactly 31 needs seven.
Together with the exclusion of same-degree density above degree 32,
the pinned Lean theorem gives $`d(6)\in\{30,32\}`$. The remaining
alternative is decided by real same-degree Euclidean density at degree
32, which is open.

The exact arithmetic for the degree-30 chart was independently replayed.
The [external Lean build and axiom log](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/46467245569/job/142038477100)
cover both cost theorems and the dichotomy at the pinned revision.
The separate [Palomar verification receipt](https://github.com/nuodeng33/polynomial-cost-independent-verification/actions/runs/47177329753/artifacts/15766065678)
compares the degree-30 cost theorem. Xu's ambient Euclidean and real
Zariski closure results address different sets. [Statement and verification index](https://github.com/nuodeng33/open-math-lean-studies/blob/c02acdeff5b1dcde59788b02de752d340f4bae10/MF25-V2-REVIEW.md) ·
[Issue #406](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406).

### Numerical evidence at six products

Jarlebring and Lorentzon obtained a real evaluation scheme for a degree-30
polynomial using an iteratively regularized Newton method, with a
combinatorial analysis of zero patterns in the evaluation schemes (§5,
Conjecture 5.2). This earlier numerical study supported the conjectured
degree and left Euclidean density and optimality unresolved. The experiments and evaluation schemes
are in the [accompanying software repository](https://github.com/GustafLorentzon/polynomial-set-paper).

Earlier five-product work includes the numerical schemes in Jarlebring and
Lorentzon's §5, Conjecture 5.1, and the degree-20 construction in Sastre
et al.'s §4, where a real scheme is demonstrated for a particular polynomial.

**Relation to the published conjectures.** The conjecture above
generalizes the small-budget observations in Jarlebring and Lorentzon,
which states separate conjectures for five, six, and seven products.
It also uses a different notion of closure: Section 2.2 specifies
Zariski closure, and (5.1) takes the closure of the full output set
before testing coverage at a given degree. Here the approximating
outputs must have exactly the target degree and converge in real
Euclidean coefficient space.

## Audit — 2026-11-27

Checked the published SIAGA article's model and closure convention,
Theorem 4.2, the constructions and conjectures in §5, and the concluding
discussion. Also checked the local MF-14 resolution, §4 of Sastre et al.'s
degree-20 construction, and §6 of Alonso et al.'s preprint on stable
evaluation. A targeted search by the SIAGA title and by the five-,
six-, and seven-product degree claims located related constructions and
the complex MF-14 result.

This bounded check located no proof or counterexample for the stated
all-budget real, same-degree Euclidean conjecture.

[Sastre et al., §4](https://wseas.com/journals/mathematics/2025/b385106-036%282025%29.pdf) ·
[Alonso et al., §6](https://arxiv.org/html/2603.23143#S6).

## Further partial result — 2026-12-01 (Conjecture 2 resolved)

**Partial result by Danilo Hernandez** with disclosed AI assistance.
The written argument passed independent informal review and the finite
exact-arithmetic checks were replayed. Hernandez also supplied Lean source
and reported a successful build and standard-axiom audit.
[Audit and reproduction](../../reviews/2026-12-01-hernandez-submissions.md#mf-25-asymptotic-degree).

In the real, same-degree model above, **Conjecture 2 holds**:

```math
\lim_{m\to\infty}\frac{d(m)}{m^2}=1.
```

For integers $`r\ge0`$ and $`q\ge1`$ let $`D_r=7\cdot2^r-3r-6`$. Every real polynomial of degree $`q^2((r^2+r+1)q^2+D_r)`$ admits an exact real straight-line evaluation using at most

```math
(r+2)q^2+(r+2)(3q+3)+2(3r^2+7r+1)+D_r
```

nonscalar multiplications. Letting $`q\to\infty`$ and then $`r\to\infty`$ yields $`\liminf_{m\to\infty} d(m)/m^2\ge1`$, while a parameter count yields $`d(m)+1\le m^2+4m+2`$. Consequently, for every fixed $`b< 1`$ and all sufficiently large $`m`$, every real polynomial of degree at most $`bm^2`$ is evaluated **exactly** with $`m`$ nonscalar products, so $`(1+o(1))\sqrt n`$ nonscalar products suffice in degree $`n`$. Paterson and Stockmeyer's preconditioned construction uses
$`\sqrt{2n}+\log_2 n+O(1)`$ nonscalar products and gives rational
coefficient preprocessing. The new leading product count is an
existence result through the real inverse function theorem.
The proof also gives $`d(m)\ge m^2-(6+o(1))m^2/\log_2 m`$.
[Paterson–Stockmeyer, §3.2, Theorem 5](https://doi.org/10.1137/0202007).

At the time of this result Conjecture 1 remained open; see the
20 December 2026 obstruction above. This asymptotic result is in the
full real same-degree model.

[Written proof](../../references/hernandez-mf25-2026-12-01/SOLUTION.md) ·
[Submitted Lean source](../../references/hernandez-mf25-2026-12-01/Proof.lean) ·
[Exact-arithmetic check script](../../references/hernandez-mf25-2026-12-01/verify_mf25.py).
