# Independent audit of the AC-06 and AC-10 submission

Codex, 26 December 2026 · [PR #422](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/422) at [`e135cdbd`](https://github.com/snima/OpenProblemsInNLA/commit/e135cdbd91f5f3d3951258e88bd619c92b8cbd53)
· [Nima Sahraneshinsamani's companion at `d810319`](https://github.com/snima/ac06-ac10-explicit-lower-bounds/tree/d810319abd073e375a5c7ce047107398d9abbbea)

**Verdict.** The results stated in the reviewed catalog entries pass this
informal AI audit. Both deterministic asymptotic problems remain open.
For the ninth secant of the $`5\times5\times5`$ Segre the audit establishes
vanishing through degree 15, hence initial degree **at least 16**.
**Vanishing in degree 16 remains conditional.** The archived summary
contains counts and no rank witnesses. This review did not recompute the
147 degree-12 blocks or certify the even-degree extension.

The author disclosed AI assistance. This review covers the catalog claims
and records where the supporting computations differ from the companion's
presentation. It supplies neither external human peer review nor a Lean proof.

## AC-06

### Transfer from the finite calculations

I checked the polarization, score bound, branching and three-orbit formula
in [the Segre manuscript, §§2–5](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/d810319abd073e375a5c7ce047107398d9abbbea/ac06-segre5-initial-degree-paper/ac06-segre-initial-degree.tex).
A repeated pure pair projects to equations two degrees lower on the preceding
secant. On a diagonal invariant, summing these projectors gives the content
score $`s`$. For the last pair projector $`P`$ and diagonal Reynolds
average $`R`$, one has $`RPv=(s/\binom d2)v`$. The pair stabilizer gives
orbit sizes $`1,2(d-2),\binom{d-2}{2}`$, so the compressed Gram kernel
is a necessary condition. A spurious kernel can enlarge the upper space,
but discarding such a kernel without testing it could lose equations.

For the score cutoff, the sum on a triple has eigenvalues at most $`3/2`$
away from the independently symmetric subspace. In the square of the
pair sum, the diagonal and overlapping terms thus contribute at most
$`ds/2`$ per unit vector killed by the triple tests. The disjoint terms
contribute at most $`bs`$ when the lower scores are at most $`b`$.
The cutoff uses the maximum over **all** admissible lower sources. These
inequalities are applied in characteristic zero.

A nonzero equation in a sector would yield a rational one by linear
algebra. Scale its coordinates to be integral at the test prime with at
least one unit. The Young axial distances, averaging denominators and
nonzero score factors are units for the primes used here. Specifically
$`0<4s\le 4\binom d2`$ for positive scores, with $`d\le 16`$.
Horizontal two-strip inclusions have disjoint tableau-prefix supports
and a unit coordinate in each fibre. Extracting the lower components
therefore preserves integrality. Their reductions lie in the computed
upper spaces by induction. At positive score the reduced pair projection
cannot vanish by the identity for $`RP`$. Testing its Gram kernel,
averaging back and imposing the required collisions thus retains every
possible reduction. At score zero the full invariant space is included
separately. This argument avoids any assumption that modular nullity
equals rational nullity.

I replayed the author's code with assertions enabled at 65521 and 32749,
including the direct Reynolds comparison at degree 8 for 65521. I also
wrote [a separate implementation](segre.py) at 10009 using beta sets for
characters, content words, the dual seminormal matrices, sparse contractions
and FLINT nullspaces. It imports no companion code. The three runs agree.

| Degree | Positive-score blocks | Retained unordered triples | Sum of dimensions |
| --- | ---: | ---: | ---: |
| 8 | 7 | 4 | 4 |
| 10 | 35 | 0 | 0 |
| 7 | 35 | 19 | 19 |
| 9 | 66 | 10 | **13** |
| 11 | 38 | 0 | 0 |

**Correction to the manuscript table.** The degree-9 row should read
10 (13). Eight triples have dimension one, one has dimension two and one
has dimension three. I counted the vectors in the author's returned
spaces at both primes and checked that every triple feeds the next stage.
All 38 degree-11 blocks are invertible, including the largest of order 25.
The table error does not affect the conclusion.

The zero-score enumeration gives no invariant sectors in degrees 8–16.
The first calculation gives $`I_{10}(\sigma_7)=0`$ and then
$`I_{12}(\sigma_8)=I_{14}(\sigma_9)=0`$. The second eliminates the
triple-vanishing space at degree 11 on $`\sigma_7`$, hence at degrees
13 and 15 on $`\sigma_8,\sigma_9`$. The third pure directional
derivatives in these last two cases land in the zero spaces at degrees
10 and 12, respectively. Thus the triple condition is automatic there.
Multiplication by linear forms covers lower degrees. The square-format
corollary also follows by inserting the content bound
$`c(\lambda)\ge d(d/n-n)/2`$ and iterating pair descent.

### Finite tensors and scope

For [the barriers report, §§2–3](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/d810319abd073e375a5c7ce047107398d9abbbea/ac06-ac10-barriers-and-certificates/ac06-ac10-barriers.tex)
the Terracini Jacobians had ranks 1776 and 1792 at both 1000003 and
65521. These meet the affine upper bounds $`\min(37r,1792)`$ for
$`r=48,49`$. Hence the 49th secant fills the ambient space. The
Cauchy-7 central Koszul matrix has rank at least 559 by reduction at
either prime. A pure term contributes at most $`\binom63=20`$, so
the complex border rank lies between 28 and 49. No numerical fit is used.

On the order-five Kronecker–Koszul test I obtained ranks
24, 69, 132, 210, 300, 399 and 480 at 65521 for two through eight
summands, and 500 on each asymmetric example. I used the constructors
in `ac06_kronecker_koszul_explorer.py` because `ac06_true_rank_vs_coloring.py`
imports an absent module. The samples through seven agree with the
proposed expression. At eight the expression would be 504, above the
500-row limit. The catalog makes no extrapolation and does not infer
an upper bound from samples. The separate order-six test gave 450,
exceeding $`9\cdot8\cdot6=432`$.
[Kronecker–Koszul rank bound, Corollary 3.5](https://arxiv.org/pdf/2602.12762#page=6)

In the commuting arc, $`W_1=I`$ makes the common kernel exactly $`U`$
for nonzero parameter. Products $`W_iW_j`$ vanish for $`i,j>1`$.
For first slice $`I_n`$ the diagonal compression has $`PQ=I_n`$, so
$`I-QP`$ has rank $`k`$ at size $`n+k`$. Inserting the defect gives
two terms of rank at most $`k`$ in the commutator and the minor bound
persists by closure. The catalog describes the other constructions as
topics of the report. It does not adopt every claim or figure in it.

### Tangency checks

The supplied short-block programs test only selected sizes. The following
argument explains the extension, with extra matrices in [tangency.py](tangency.py).
All stated full ranks refer to the smaller dimension. For fixed dimensions,
each desired maximal minor is a polynomial in the factors of a sum of pure
tensors. Separate witnesses suffice for simultaneous attainability over
the integers, since a finite product of nonzero polynomials is nonzero.

For the short orientation use a direct sum in the two long factors.
Blocks of sizes 3 and 4 on seven slices give every ordered block pair
full row rank for shifts 0–2. Sizes 4 and 5 on eight slices give all
shifts 0–3. Each block uses at most three times its size in pure terms.
Padding the exterior factor splits a shift into copies of the lower
shifts by the number of padded indices. This covers the growing ranges
in the report and the short shifts 0–2 at seven slices and size 16.
Complementing exterior indices transposes the matrix up to signs and
permutations, giving shifts 3–5 at seven slices.

For a long orientation write the dimensions as $`(n,q,n)`$. Up to
sign and permutations the transpose of the tangency map is successive
exterior multiplication by the tensor, first contracting the last dual
factor and then the middle one. It suffices to make each step injective
separately. The following tests use 10009.

* Split the first and last spaces together into blocks of sizes 8–12,
  possible for every $`n\ge16`$. For output exterior multidegree
  $`(k_i)`$ of total $`s+1\le4`$, terms coming from last-space block
  $`i`$ have input exterior degree $`k_i-1`$ there. Assign the active
  blocks disjoint middle subspaces of sizes $`2k_i-1`$. Their sum is at
  most seven. The checked single-block maps in dimensions
  $`(d,2k_i-1,d)`$ are injective using $`2d`$ terms. Other exterior
  factors pass through unchanged. The assignment may depend on the
  multidegree because the minors are nonzero on the same block parameter
  space.
* For the second step at $`q=7`$, the maps on dimensions $`(9,8,7)`$
  contracting the last factor are injective at shifts 0–4 using 16
  terms. Pad the exterior and output spaces. For $`q\le n`$ in the
  growing ranges, first use middle dimension $`n`$ and split the two
  non-exterior spaces together into blocks of sizes 5 and 6. These
  sizes generate every $`n\ge20`$. The tests on $`(9,d,d)`$ use $`3d`$
  terms and shifts 0–4. Pad the exterior space and restrict the input
  to dimension $`q`$.

This gives the claimed shifts 1–3 in the growing ranges and the selected
long shifts at $`7\times16\times16`$ without relying on a claimed large
dense computation. The separate $`7\times8\times8`$ test at shift 3
gave rank 3136 at both companion primes and at 10009. No conclusion is
drawn for untested intermediate long shifts.

## AC-10

### Fourier exponents

Here is the argument behind the exponents in §4 of the barriers report.
For a fixed group $`H`$ of order $`h>1`$ let $`d_\rho`$ be its
irreducible dimensions and define

```math
\theta_H=\sum_\rho \frac{d_\rho^2}{h}\log_h d_\rho.
```

For $`N=h^k`$, the two changes of basis are Kronecker powers of fixed
Fourier matrices, up to permutations. In the regular representation
a block of size $`D=\prod_i d_{\rho_i}`$ occurs $`D`$ times. Thus a
uniformly sampled coordinate sees independent Plancherel weights
$`d_\rho^2/h`$. For fixed $`\epsilon>0`$ the blocks with
$`D>N^{\theta_H+\epsilon}`$ occupy only $`O(N^{1-c})`$ coordinates
for some $`c>0`$, by the bounded-variable exponential tail bound. Put
these blocks in the low-rank part. Each remaining row and column has
at most $`N^{\theta_H+\epsilon}`$ nonzeros. For class functions the
blocks are scalar and this bound improves to one.

[Kivva's row-column rigidity bound, §§1 and 4](https://arxiv.org/pdf/2103.05631)
decomposes each Fourier factor into a matrix of rank $`O(N^{1-\gamma})`$
and an error with at most $`N^\epsilon`$ nonzeros per row and column.
In the product, terms with a low-rank factor cost sublinear rank with
a fixed power saving. The all-sparse term has at most
$`N^{1+\theta_H+3\epsilon}`$ entries in its support. The field may
be a fixed splitting field. Projecting its entries linearly to
$`\mathbb Q`$ while fixing 1 preserves the rational input and cannot grow
support. Expanding each rank-one term in a field basis costs at most
the extension degree in rank. The resulting rank is eventually below
$`\lfloor N/\log\log N\rfloor`$. Letting the fixed slack shrink gives
the claimed obstruction. Dimensions $`1,1,2`$ give
$`(2/3)\log_6 2`$ and $`1,1,1,1,2`$ give $`1/6`$.

For an abelian subgroup of index $`N^{o(1)}`$, use right cosets.
Each pair gives an abelian group matrix since the entry at
$`ax_i,bx_j`$ depends on $`x_i^{-1}a^{-1}bx_j`$. Bounded exponent
bounds the cyclic factor sizes and the splitting field degree uniformly.
The same sparse estimate with diagonal Fourier blocks applies to each
pair. Summing over $`N^{o(1)}`$ pairs preserves a power saving in rank
and permits arbitrarily small fixed slack in the support exponent.

### Exact rigidity

Each rank-one match graph for distinct primes is a forest by unique
factorization applied around an alternating cycle. Conversely a spanning
tree admits a rational factorization by propagation. This proves
$`(n-1)^2`$ edits. The companion's rank-one search reproduced the
reported values at orders 4 and 5.

At order 4 I replayed the three-entry Gröbner search and separately
checked the rational completions by exact rank. Each named matrix has
at least 15 nonsingular order-three minors and two edits can hit at most
14. Thus the four witnesses of cost three are optimal. For
`Circulant_sq_4` every three-edit support leaves an intact nonsingular
minor or contradicts the values forced by minors with a single unknown.
The Schur complement gives the upper bound of four.

The companion's default shell script does not run the order-six group
matrix enumeration. [rigidity.py](rigidity.py) uses lexicographic order
on permutations and weights $`2,3,5,7,11,13`$ on $`g^{-1}h`$.

* For rank two, none of 94,143,280 nine-entry supports hits every
  nonsingular order-three minor.
* For rank three, 108,720 of 1,947,792 six-entry supports hit every
  nonsingular order-four minor. Single-unknown equations contradict
  one another on 108,000 of those. The other 720 supports are
  permutation patterns, with 150 orbits under simultaneous left
  multiplication. In every orbit the coefficient rows of the
  order-four minors span the constant polynomial 1 over the rationals,
  tested by adjoining that row and comparing exact ranks. This
  excludes a simultaneous zero.
* Smaller supports can be padded. Completing a nonsingular pivot block
  by its Schur complement costs at most $`(6-r)^2`$ edits. The bounds
  are therefore $`10\le R(2)\le16`$ and $`7\le R(3)\le9`$.

## Reproduction

The independent scripts run from this directory with assertions enabled.
I used Python 3.13, NumPy 2.5.5, SciPy 1.18.1 and python-flint 0.9.0.
The companion calculations also used SymPy 1.14.0 and a C++17 compiler.

```sh
python3 segre.py
python3 tangency.py
python3 rigidity.py
```

For the submitted calculations use the [pinned checkout](https://github.com/snima/ac06-ac10-explicit-lower-bounds/tree/d810319abd073e375a5c7ce047107398d9abbbea)
and run the following from its root. The last command in the loop only
checks transfer assumptions.

```sh
set -e
python3 ac10_rigidity_explorer.py
python3 inspect_4x4_and_n6.py
python3 ac06_verify_cauchy7_bounds.py
python3 ac06_tangency_saturation_verify.py
python3 ac06_tangency_s3_verify.py
python3 ac06_tangency_q7_s3_long.py
cd ac06-segre5-initial-degree-paper/scripts
python3 verify_ac06_secant_degree.py
python3 verify_ac06_degree14.py --cross-check
python3 verify_ac06_degree14.py --prime 32749
for p in 65521 32749
do
    python3 verify_ac06_degree15.py --compiled --prime "$p"
    python3 verify_ac06_degree16.py --audit-only --prime "$p"
done
```
