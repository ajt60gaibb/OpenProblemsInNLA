Existence and optimal value: correct.
Classification of all maximizers: correct.

# Independent review of the all-order SP-08 draft

Reviewer: **Codex (GPT 6.1 Sol)**, 15 December 2026. I took no part in writing this draft.
This was a solo, local review: no network, outside contact, other agents, or author computation scripts.
I read all three TeX sources before consulting `review-guide.md`, then checked all ten items in that guide.
I have not edited the author's directory.

## Claim, assumptions and evidence status

For every integer `n >= 2` and real `-1 <= a < 1`, all entries of the real symmetric matrix,
including diagonal entries, range independently over `[a,1]`. Under precisely these assumptions,
the proof establishes that the maximum squared spread is

\[
\frac{4n^2}{3+a}-(1-a)(3+a)\operatorname{dist}\!\left(\frac n{3+a},\mathbb Z\right)^2.
\]

The matrix `J - (1-a)zz^T`, with `z` indicating a nearest-integer-sized principal block, attains it
and has rank exactly two. At a rounding tie both sizes attain it.
Separately, the proof establishes that these are **all** maximizers up to simultaneous permutation
when `-1 < a < 1`; at `a = -1` diagonal sign conjugation is also allowed and suffices.

**Status under `evidence.md`: proved by the written argument, independently checked here by Codex (GPT 6.1 Sol).**
This status concerns the mathematical argument in the hashed sources and this review, not a Lean proof.
The supporting floating-point computations below have status **numerical evidence**, not proof certificates.

## Files read and frozen identity

All four SHA-256 digests match the review brief:

```text
all-orders.tex
391e01e9242d89a67fabf8d850a8874c2eba158d07ef3698c3f89224b08302cd
negative-all.tex
625286a7053107b7e2d705c4dc0838194f3ca00ad113be49ec1934b558437ca9
positive-all.tex
6b1aa145824c4249a1ccfec35fc18b1ee2948d0a128fa3577663c888db9bae0a
all-orders.pdf
873615506e097f99f30bbb182d18b920a2a4d1e97aa81f5f4defc56225d431b7
```

Paths above are relative to `../sp08-structural/`. I read `all-orders.tex:1-282`,
`negative-all.tex:1-422`, and `positive-all.tex:1-1063`, without skipping any mathematical lines.
I also read `sources/question.txt`, the structural README, the review brief, and then the review guide.
The PDF has 24 pages. I rendered every page, inspected the page overview, and inspected complete pages
5, 14, 15, 17, 23 and 24 at larger scale to check the central formulas against their source.
Mathematical checking used the TeX, so small text in the page overview was not the basis of a proof verdict.

## Issues, most serious first

**None identified.** I found no error, gap, or exposition defect requiring a local fix.
In particular, I found no unproved nonstandard fact on which the mathematical conclusion depends.
The expanded derivations in [details.md](details.md) cover all ten guide items and include a case-coverage
index. No step in that expansion remains unjustified, so neither verdict changes.
The audit summary below is an index to that written work; numerical agreement is supporting evidence only.

## Line-by-line audit record

The expanded derivations and exhaustive case coverage are in [details.md](details.md).

### `all-orders.tex`

- **1-90: statement, range, rank and rounding.** The two-indicator compression has trace `n-beta k`
  and determinant `-beta k(n-k)`. Completing its discriminant gives (1).
  A nearest integer can be chosen strictly between zero and `n`, also at `n=2`.
  The negative determinant proves rank exactly two, not just rank at most two.
  The theorem states both existence and the stronger classification explicitly.
- **93-104: existence and the sign rule.** Fixing extreme unit eigenvectors and rounding entries to
  maximize their Rayleigh difference establishes existence by a finite maximum. For any maximizer,
  the same linear functional is a global support functional, including the factor two on a symmetric
  off-diagonal coordinate. Its sign therefore forces the asserted endpoint whenever nonzero.
- **106-116: no zero coefficients.** If a coefficient vanished, an allowed nonzero coordinate change
  would preserve the Rayleigh difference at the global maximum. Both Rayleigh bounds must then be
  equalities separately. The two original orthogonal vectors are eigenvectors of the change with
  the same eigenvalue. The change has simple nonzero eigenvalues, both for a diagonal change and
  for a symmetric off-diagonal change, so that common eigenvalue must be zero. Both vectors vanish
  on the affected coordinates. Repeating across the resulting zero row forces every coordinate
  to vanish. This applies to a maximizer in the full box, not merely to endpoint maximizers.
- **118-126: comparison allowance and signs of the extremes.** Formula (2) is valid at rounding ties.
  The displayed lower bound is strictly greater than `n^2` because `2n > c`.
  The norm bound follows from the Frobenius norm bound `||A|| <= n`. Consequently both extreme
  eigenvalues cannot have the same sign. No continuous relaxation has discarded the rounding loss.
- **128-149: symmetric interval and its equality class.** I checked both signs of the displayed
  three-by-three matrix: the eigenvalues are `(2,2,-1)` and `(2,1,-2)`.
  Interlacing forces an omitted eigenvalue of modulus at least one, also after global sign reversal.
  Thus the upper bound `2n^2-2` contradicts the block lower bound `2n^2-1`.
  The row proportionality and within-class switching leave constant diagonal blocks of opposite
  signs and constant cross entries; switching one class makes the cross entries positive.
  The resulting matrix is a block `B_k`. The two nearest sizes for odd `n` are retained.
- **151-178: asymmetric interval, small order and graph shape.** The direct `n=2` formula is correct.
  For `n>=3`, switching the sign matrix while switching both test vectors gives the stated cut
  inequality, because `gamma>0`. Singleton and pair cuts prove the total cut functional is positive.
  Since `X>|Y|`, a vertex with `|x_i|>|y_i|` must have `x_i>0` by the singleton inequality.
  This proves the independent unlooped set and at most two looped cliques, with no edges between
  opposite bottom-vector signs. An all-edge nontrivial cut would have a strictly negative sum.
- **180-197: contradiction framework and weighted compressions.** The cases `H=0,J` have spread
  at most `n`. Congruence by square roots of masses is the appropriate orthonormal compression;
  adding zero eigenvalues is handled consistently. The needed nonnegative Perron vector and its
  positivity for a positive matrix are justified in the text.
- **199-233: two-clique identity.** Rank-one interlacing gives `0<=m<B`, including equal clique sizes
  and absent isolates. In particular `U,V` are positive. The secular equation, trace identity,
  two displayed deficit expressions and the weighted average give (3) with the stated weight.
  I independently verified these algebraic identities symbolically. With integer clique sizes
  both squared distances pay the rounding allowance and `beta UV` is strictly positive.
  When the second clique is absent the separate one-clique convention is correct.
- **235-278: clique plus join.** The characteristic coefficients, the determinant sign and both
  versions of Holden's identity check. For nonpositive `a`, the evaluation at `h_0` proves
  `m<=gamma v`: a hypothetical smaller `h_0` lies below the small positive root of the cubic
  and between the roots of the two-by-two minor, giving contradictory signs.
  If the trace is nonnegative, the two weights in (4) are nonnegative; if it is negative,
  `P+v-B>0` and the alternative displayed deficit applies. The positive term `3 beta m^2`
  makes both comparisons strict. This is a derivation in the draft, not an appeal to Holden.

### `negative-all.tex`

- **1-17: coverage of graph alternatives.** If there are no edges out of `F`, the preceding
  two-clique identity applies. Uniform adjacency with such edges either gives the preceding join
  comparison or an all-edge cut. With one looped clique and identical `F` rows, a looped neighbor
  of `F` is universal, which is likewise forbidden. Every other possibility has the stated mixed
  incidence with two cliques, or differing rows on `F`. They need not be disjoint alternatives.
- **18-93: two interlacing lists.** Removing the Perron root and the two extremes leaves lists
  whose lengths differ by one. Padding each by zero preserves their interlacing and trace difference.
  The elementary two-entry replacement preserves the sum, lowers the sum of squares and increases
  the product of nonnegative factors. Applying it in the two directions gives the bounds on
  `delta,d`, (5), and the product estimate. When `p=b_+`, (6) is trivial by nonnegativity.
  Otherwise `p` is simple and all cancelled factors are positive. The determinant evaluation
  includes the common extra padding factor `p`; no factor is silently lost.
- **95-143: product, deficit and master inequality.** I redid the trace/Frobenius elimination,
  the identity involving `D`, multiplication by `gamma`, cancellation of the `t` terms and
  completion of the square. Symbolic checking confirms the resulting coefficient `G` and (9).
  The denominator `pM` is positive even when `p-d` vanishes; that latter quantity is not divided out.
- **145-180: small compressions.** The loop-neighbor compression gives the golden-ratio bounds.
  Distinguishing two unlooped rows gives eigenvalues `(2,1,-2)` for the signed compression,
  hence `tau>=1/4`. The two four-vertex arrays cover both possible adjacencies to the other
  clique. I checked their characteristic polynomials, inertia, root locations and the exact
  rational tests at `.55` and `.26` used to bound `rho`.
- **182-235: quantitative mixed-incidence bound.** The characteristic polynomials, their four
  substituted values and both final margin polynomials agree exactly with independent algebra.
  The test eigenvector gives a top root strictly greater than one; rank-one interlacing gives
  a bottom root at most minus one. Thus the polynomial sign tests bound the two middle roots
  in the intended directions. At `gamma=1` the zero value of the `z=1` positive-root test is
  allowed: the test only requires a nonnegative value. The subsequent margin remains strict.
  The convex-polynomial tangent and the elementary endpoint estimates prove (12).
- **237-269: necessary inequality and exclusion of mixed incidence.** For `delta<=0`, the deficit
  identity and the compression bounds give a strict contradiction. For `d/p>=1/2`, the lower
  bound `B>=d b_->=1/2` exceeds the permitted `cM/16`. For smaller `d/p`, the estimates on `G`
  prove both inequalities in (13). In the negative-`d` case they use `delta<=p`, as required.
  Completing the square in `d_-` subtracts at most `9/1024`; both quoted `rho` bounds still
  exceed their respective `h_0` values. This excludes the mixed-incidence alternative.
- **271-314: stronger interlacing loss.** With the padding removed, `b_+>0` and `b_->0`, so both
  actual end eigenvalues exist. For `d>=0` the interior list cannot be empty, since the sum of
  its nonnegative gaps is `lambda+d>0`. The cumulative-gap inequality gives the displayed
  lower bound for `tau-rho`. Minimizing over `sqrt(rho)` gives precisely (14), including
  `d=1/2`. Interpolation in `gamma` then excludes `d>=1/2` and excludes `d<0, delta>=.9`.
- **316-331: a clique Perron component.** The other looped clique has identical nonempty
  neighborhoods in `F`, since mixed incidence is already excluded. Its component is a clique
  joined to an independent set, so it has only two nonzero eigenvalues and `rho=0`.
  Their difference in the indicated order is its integer clique size. This gives
  `delta+d>=1` and the explicit lower bound `21/20`; both signs of `d` are excluded.
- **333-362: nonclique cost.** I checked the normalization, the missing **ordered** pair sum,
  and every direction of the small/large coordinate inequalities. Under the supposed failure,
  all large coordinates form a looped clique and have no neighbor with a small coordinate.
  A large coordinate exists, so this would be the chosen Perron component, contradicting its
  being a nonclique. This proves the stated bound without a classification theorem or search.
- **364-422: final inequalities.** Keeping the `beta tau` term gives exactly the sign and
  constant of (15). For negative `d`, its coefficient is nonnegative after moving the right
  side of (13), and square completion leaves the displayed positive expression.
  For nonnegative `d`, the lower bound `E_0` is concave in `gamma`. At `gamma=1` it decreases
  with `u_0`, and the endpoint square completion is exact. The remaining quadratic has
  negative discriminant and positive leading coefficient. At `gamma=0` both required bounds
  are positive. Holding the other quantities fixed in this interpolation is legitimate.

### `positive-all.tex`

- **1-47: normalization and resolvent domain.** The same-sign part of `y^T H y` gives `r<=n/2`.
  Scaling every mass by `1/r` gives bottom eigenvalue `-1` for `J/beta-H`, total mass `N>=2`,
  and one-vertex mass `h=1/r`. All four inequalities in (16) follow, with their strict signs.
  The additional `eta<4/5` estimate is only used where `n>=4` is available.
- **49-102: sign words and inverses.** Positive entries give a strictly positive top eigenvector.
  Ordering the ratios proves the stated finite threshold word directly, loops included.
  A nonempty active part has a universal vertex and is connected. The lower spectral bound
  `-N/2` makes the negative resolvents regular. Both the formula for `g_H` and its positivity
  follow from the original top eigenvector. The separate `eta T<1` argument proves positivity
  for comparison components and the bounds `1-eta T<=g_D<=1`.
- **104-142: comparison gain.** The replacement graph retains bottom eigenvalue `-1`.
  Positivity and `g<=1` give the stated Rayleigh gain at the **original** `L`.
  Squaring the spread gives (18) with coefficient `2(1+eta)`. The identities
  `D(H)=h^2 Delta` and `d_*=h dist(n/c,Z)` keep the discrete allowance intact.
  The positive-resolvent monotonicity follows from the inverse identity and nonnegative solutions;
  splitting cells puts the comparison on a common space when necessary.
- **144-166: exact Perron remainder.** The function `f` satisfies `0<=f<=1`, `Df=qf`, and
  `<1,f>=q`. The vector `D(1-f)` is nonnegative and integrates to `R` because entries are binary.
  Applying the resolvent proves (19); its upper and lower bounds prove (20).
  I also checked the identity by independent linear solves on weighted graphs.
- **168-216: replacements and the zero-sum branch.** Pairing the bottom-vector equations with
  Perron vectors gives the strict root bound below one on `Q` and the lower pressure on `P`.
  In the nonclique case the smaller pressure root satisfies `p<=p_0<=q`; for a clique its actual
  size is retained even when it exceeds two. The pressure equation puts a bottom eigenvalue
  exactly at `-1`; interlacing rules out any lower one. In the zero-sum case both roots are one,
  and the two unit cliques give bottom eigenvalue `-1` without using an inverse at the pole.
- **218-234: coverage.** The split `K_Q<K_b` versus `K_Q>=K_b` is exhaustive.
  The former case is excluded without assuming integrality of the comparison clique; the latter
  case proves that integrality before using it. Thus the two branches are not circular.
- **235-310: finite word lemma, feasibility and endpoint replacements.** I checked both run
  updates and the Schur complement test. Keeping total mass and `Y(1)` preserves feasibility
  of the suffix; decreasing `Y(-eta)` preserves the desired cost comparison through that suffix.
  Both two-run endpoints exist also when total mass is at least one. The smaller quadratic root
  lies in the feasible range and gives positive remaining run length. The new first boundary
  is larger in the comparison that needs it.
- **312-351: finite difference.** I independently expanded the subtraction and the formula for
  `H(w)` for both choices of `epsilon`. Feasibility makes the denominators positive.
  The sign change from the reciprocal for `epsilon=-1` is essential and is correctly included.
  The crossing numerator is exactly `(1+eta)uvZ`; symbolic algebra checks both orders.
- **353-391: choosing an endpoint.** If the first replacement is more costly, the strict inequality
  for `1/u_0` has the direction printed. For `UIU`, `0<a<b<1` makes the displayed bound exceed
  the remaining positive quartic term. For `IUI`, `eta a<1`, the pressure comparison gives
  `a/u>C^2`, and the fixed-`G` difference gives `1/v>1/u+b-a`. Substitution in the last identity
  makes `Z<0`. Each exchange reduces the finite run count; no limiting argument is required.
- **394-442: initial join and its size.** Deleting edges except those incident to one original
  universal vertex proves `v>=h`. This bound is asserted only for the initial join, correctly.
  The fixed-`B` quadratic, clique-crossing threshold, and strict `v<B/D<=B/2` bound all check.
- **444-500: small independent mass.** The two evaluations of `chi` and the deficit decomposition
  are correct. The pressure difference expresses `s_1-s_0` as `z(cd-G)` with `0<z<2/c`,
  so square completion gives (27) even if the actual first clique exceeds mass two.
  The ratio comparison extends to the equal-cost boundary at fixed `B`; it stays feasible and
  has total mass at most one. The exact endpoint constants at `eta=0,4/5`, followed by
  `G>5v^2`, give a deficit strictly larger than the allowed allowance.
- **502-584: extending a larger independent mass.** I redid the finite difference with all
  factors retained and checked the denominator sign in (29). The bounds on `R_x,R_y` and
  the coefficient bound at `x>=2/3` hold on the full stated domain. Expansion in `y-x`
  gives exactly the three coefficients printed. The last coefficient is positive.
  The concluding comparison with `(u+v')(A_xY+A_yX)` proves the full gain
  `v^2-v_f^2`, rather than merely proving that cost decreases.
- **586-640: full join and closure of that branch.** The characteristic signs give the two
  positive roots and bottom `-beta`. The pressure equation gives the identity for `A_0-B`
  and then for `lambda-Bp`. In particular `Z-beta x>=0`.
  The bound `t>=2/3+a` proves the printed `u_0` estimate; completing the quadratic in `x`
  gives the final cubic margin, which is positive throughout `0<a<1`.
  Combining it with the extension gain only needs the **original** `v>=h`; it never assumes
  `v_f>=h`. Since `c/4<1`, the last combination indeed pays the full rounding allowance.
- **643-680: two-clique cost and discrete nonclique loss.** Equation (31) follows from the
  nonnegative terms in (3) and (18). The rank-one Frobenius approximation argument is given,
  so the compression lower bounds do not require an external approximation theorem.
  Two unlooped vertices give the star compression; a single mixed unlooped vertex gives the
  stated cubic; the sole remaining active pattern is one missing loop. The latter exact
  eigenvalues give all stated rational bounds, including `R_*>=5/8` for `m>=4`.
- **682-740: exterior contribution and vertex cost.** On the outside graph all roots are at
  most one. Spectral expansion gives its integral lower bound `dh/(1+eta)`.
  Using that integral in `g_H=1-eta H g_H` yields (33), with `ed`, not an incorrectly scaled
  vertex count. The cost comparison gives (34). The displayed difference quotient correctly
  transfers the square from `P_*` to `Q_*`; `n>=3` justifies the `2n/3` cutoff.
  To obtain (36), write the first term as `(1-beta)R_*+beta(d/n)R_*` and use `R_*>=1/2`.
- **742-789: exclusion of larger first components.** The row-sum proof gives `R_*>=m-Q_*`.
  The quadratic minimum and `d/n<=2/5` exclude `R_*>=15/16` for both `d=1` and `d>=2`.
  A remaining missing-loop graph has `n/c>m-1`, hence the integer bound `n>=3m-2>=7`.
  Its explicit `g`, the estimate `r>1/2`, and the decreasing function of `r` in the displayed
  reciprocal bound give `(1+eta)g>=1/(1+2beta/5)`. The strict `R_*>8/15` then contradicts (31).
- **791-809: exceptional pair, zero sum or empty other side.** In the zero-sum case equal
  Perron roots force both active components to be pairs of this form; their combined costs
  contradict (31). For positive sum the other active component can only be empty or a singleton.
  In the empty case the earlier list and deficit identities apply for every `beta>0`, as stated,
  and give a strict contradiction on `0<beta<1`.
- **811-868: exceptional pair with singleton.** Solving its two equations gives (37).
  Monotonicity bounds `r<11/8`; evaluating the quadratic at `11/7` then gives `P_*<11/7`.
  Both losses in the clique-cost difference are bounded in the stated directions.
  The extra singleton square must be retained: it gives the factor `1-w` on the right of
  the last comparison. The bounds on `mu` and `w` are correct, and the last integer polynomial
  is positive for all `n>=3`. Thus a nonclique first component has been excluded in every order.
- **870-938: remaining second component and rounding.** A zero or integral second comparison
  size is excluded directly by (3). Otherwise the first clique is integral and lies above `N/c`,
  while `b` lies strictly inside the nearest-grid-point distance. This gives
  `(k-1)h<b<p=kh` and `k>=2`. The Perron remainder gives `q<=b`.
  The pressure inequalities for `s/t`, the characteristic evaluations at `-p,-b`, and the
  consequent lower bounds on `U,V,A_*` all check. Division only uses strictly positive quantities.
  Equations (39) and (40) follow with the intended directions.
- **939-971: remainder bound and final interpolation.** Both bounds on `lambda` follow from
  (20), and the fraction in (42) increases to `1+q`. The last expression is exactly the convex
  combination displayed. All other quantities can be fixed in this algebraic interpolation;
  the proof does not pretend that they stay fixed in a family of extremizing matrices.
- **973-1025: `k>=4`.** The pressure bounds imply `b>17/20`, `A_*>6`, and `beta<1/6`.
  The estimate `M<(6/5)b^2` then feeds the three moment inequalities, each of which I checked
  from the supplied argument. If `q^2<=2/5`, the scalar comparison already fails at `17/20`
  by exactly `233/3000` and its difference increases thereafter. The resulting bounds on
  `lambda`, with the split at `R_*=3/2`, prove both strict inequalities in (43).
- **1027-1063: `k=2,3`, completion and equality.** For `T<=3q/2`, the sharper first bound in
  (42) gives `lambda<=1-q^2`. When `k=2` the component is exactly the exceptional pair and
  `phi^2(2-phi)=1` gives the strict quarter bound. For `k=3,m=3`, both the missing-loop pattern
  and the other three-vertex patterns pay the required cost. For `k=3,m>=4`, the universal
  vertex forces `m<=6`, and the printed rational estimates give `lambda<3/5`.
  All contradictions are strict, so no additional equality case survives. The final block
  formula retains both nearest integers at a tie.

## Facts used: standard versus proved in the draft

The standard inputs are the spectral theorem and Rayleigh/min-max principle for real symmetric
matrices; interlacing for principal/compressed matrices and rank-one updates; Cauchy-Schwarz;
elementary determinant/characteristic-polynomial identities; the Schur complement criterion for
positive definiteness; and elementary real polynomial, quadratic and convexity arguments.
The needed Perron-vector facts are also derived in the draft or follow immediately from their
eigenvector equation. Weighted coordinates are finite-dimensional orthonormal changes of basis.

The nonstandard ingredients are **proved in the draft**: the no-tie argument, two block deficit
identities, interlacing-list product comparison and master inequality, nonclique Perron cost,
exact resolvent remainder, finite word exchange, quantitative join extension, and final discrete
cost estimates. I checked those proofs rather than importing them from the named earlier authors.
There is no mathematical step here that I must label merely *reported* from those earlier works.
I have not checked historical attribution or novelty.

## Independent computations and limitations

The script [check_review.py](check_review.py) and its complete raw output
[check_review.out](check_review.out) are beside this report. No author script was imported or run.
The script prints software versions, source digests, seed `20261215`, sampling settings in its code,
and full-precision inputs for the worst recorded margins. All random computations use that seed.

- **36 exact symbolic identities**: compressed characteristic polynomials, substituted rational
  root tests, the mixed-incidence margins, both block identities, the negative product/master
  identities and final square completion, both exchange signs, extension coefficients, the
  positive full-join polynomial, exceptional-pair algebra, and the final interpolation identity.
- Continuous scalar sampling, including boundary values, tests the quoted mixed-incidence,
  final nonpositive, full-join, difference-quotient and exceptional-order inequalities.
  The coefficient bound attains zero at `beta=1/2`, as allowed; the strictly required margins stay positive.
- **8,000 weighted threshold words**, evaluated using direct linear solves, compare both possible
  two-run replacements to the original cost at fixed `G,T`. The largest apparent violation is
  `3.3306690738754696e-16`, at an equality case, consistent with floating-point rounding.
- **20,000 feasible join extensions** test the full squared-mass compensation and the independently
  evaluated difference quotient. The smallest extension margin is `4.797781244707603e-9`;
  the largest absolute quotient discrepancy is about `5.17e-10`.
- **4,000 weighted two-clique instances**, including tied clique sizes and absent isolates,
  check (3) against eigenvalues. The largest absolute discrepancy is about `2.65e-11`.
- **5,949 admissible arbitrary binary graphs** from 6,000 generated instances check the nonpositive
  list/master inequalities against full spectra. The most negative residual is about `-1.82e-12`,
  at numerical equality. The largest deficit identity discrepancy is about `2.42e-12`.
- **4,000 additional weighted threshold graphs** check the exact Perron remainder by linear solves
  and all three moment bounds. Largest remainder discrepancy: about `3.43e-12`.
  Negative moment residuals have magnitude below `7e-14` and occur at equality.
- Exhaustive endpoint enumeration in orders **2 through 5**, using the listed endpoint parameters
  and all admissible rounding-tie parameters for those orders, checks **304,704 matrix/parameter
  pairs**. The maximum spread discrepancy is `3.552713678800501e-15`.
  Every maximizing endpoint matrix belongs to the stated equality class, including sign conjugations
  at `a=-1`. Enumeration is a check of the conclusion, not an ingredient of the all-order proof.

I did **not** run Lean, an independent proof kernel, interval arithmetic, an exact certificate checker,
or exhaustive matrix enumeration above order five. I did not check the older drafts, source papers,
earlier finite-order certificates, authorship history, or originality of the argument.
Floating-point sampling does not establish any universal inequality; the written audit above is the
basis for both verdicts. No mathematical portion of the requested three-source review remains unread.

## Expanded filing

[details.md](details.md) writes out the endpoint and sign-switch arguments, both block identities,
the interlacing calculations, each small-compression inequality, both finite word exchanges,
the join extension and its squared-mass compensation, the exterior contribution, exceptional pair,
moment estimates, and every integer-size case. Each of its ten sections corresponds to one entry
in `review-guide.md`; its final table indexes the exhaustive splits.

The supplemental exact computations are [details_checks.py](details_checks.py) and
[details_checks.out](details_checks.out). They include the general crossing numerator, characteristic
cofactors, missing-loop reciprocal, scalar margins, and six additional zero-residual identities.
The model identification throughout this review is **Codex (GPT 6.1 Sol)**, as recorded in the session log.
No mathematical issue was added, both verdicts remain **correct**, and the review is filed and paused
at the user's request. The author's files remain unchanged.
