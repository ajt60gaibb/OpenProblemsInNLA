# December 28, 2026 submission review

These six submissions are by Zer0codestuff and disclose AI assistance.
The three-channel SP-07 construction is credited to @legallydav1dpro.
This is an independent informal AI-agent review. The replays below ran
the pinned contributor checkers against the pinned expected reports.
The numerical checks certify finite inequalities or test examples. The
general conclusions also rely on the written arguments identified below.

## NM-01

The reduction preserves the catalog's rational input and the original
Gillis SSC promise for both answers, without giving the solver the
factors. The regular simplex of contact points certifies the optimum.
Rational cap inequalities exclude the fallback corners and produce the
strict $`3/2`$ determinant gap. Valiant–Vazirani isolation gives the
stated conditional complexity consequences. The exact decision question
allows randomization, so the relevant open separation is
$`\mathrm{NP}\not\subseteq\mathrm{BPP}`$.

Replay used `python3 -I verify.py` and matched `verified.json`, including
28,849 rational checks. The checker tests parts of the construction.
Polynomial size, promised feasibility, optimality and the isolation
argument are established in the written proof. [Issue #495](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/495) ·
[Pinned proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/5e047239cd71ddb288682a35a68b9132ac245418/results/sufficiently-scattered-minimum-volume-nmf-randomized-hardness/README.md).

## MI-09

The Bellman lower bound comes from finite weighted paths approaching
the root. The upper bound uses a certificate on rank-one spectral
components of the block-positive representation, so it applies to
noncommuting inputs. The strictness argument covers every fixed
finite dimension. The all-exponent bounds use Schatten duality and a
positive block majorant. The zero first-order slope at $`p=1`$ and the
order $`1/p`$ approach to $`\sqrt2`$ at infinity are endpoint results
for the dimension-free constant.

Replay used `python3 -I verify.py` and matched `verified.txt` with
876,916 checks. It covers the exact rational witnesses, the Bellman
contraction and root enclosure, and the two certificate inequalities
using outward-rounded intervals. [Issue #496](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/496) ·
[Pinned proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/9929dd0ccd7d6649b06f9643e2be91cad081a611/results/mi09-exact-frobenius-constant-and-all-schatten-bounds/PROOF.md).

## TR-30

The catalog asks for the exact dimension as a function of the format,
target border subrank, and field. Sections 1 and 6 settle that target.
In §1 the graph-closure curve gives a degree bound on poles of the
restriction matrices. Valuation-diagonal reduction gives the bounded
weight arrays and a finite list of jet equations. Conversely a feasible
jet gives a degeneration to the unit tensor. In §6 a generic affine
slice meets a constructible stratum precisely up to its dimension. The
effective Nullstellensatz bound makes membership of the constant
polynomial a finite column-span test. The gcd criterion computes the
two ranks in each characteristic. These steps give the exact dimension
for arbitrary inputs, so the catalog records Solved. The computation
can be prohibitively large. A simpler general formula and the question
of characteristic dependence remain follow-ups.

For the shorter formula when all mode sizes equal the target rank,
the tangent and parabolic dimension argument reduces the upper bound
to a count of words in coordinate flags. Cyclic permutations of each
alphabet give the required lower count of nonpositive words. The
preferred-position construction attains it. Replay used
`python3 -I verify.py` and matched `verified.txt`, including 13
determinant-gcd cases for equal triples. These check specialized
formulas. The general determinant formula follows from the written
argument in §§1 and 6. [Issue #497](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/497) ·
[Pinned proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/d75f12f6a5dbddd8dfe0f0b1db0b28bbf8af6a00/results/tr30-border-subrank-loci-flags-and-finite-jets/PROOF.md).

## MI-11

The random-base condition permits padding each marginal to $`1/5`$.
Hölder's inequality and injectivity of restriction to a base reduce
absolute monomial dominance to the exponent-five capacity inequality.
The latter uses a block-removal induction, star permanents and a prefix
sum comparison, with analytic estimates at the two ends of the row-sum
range. The $`A_4`$ example concerns absolute monomial dominance.

Replay used `python3 -I verify.py` and matched `verified.txt` with
411 checks, including the 162 rational-interval cells, the transition
to both analytic regimes and the $`A_4`$ example.
[Issue #498](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/498) ·
[Pinned proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/bc7600011ff3e59875895e78ed6d543e51a46dff/results/mi11-lieb-permanental-dominance-all-degree-small-base/PROOF.md).

## PF-01

Column complementation gives the rank-`n` matrix
$`D_{I,K}=r-|I\cap K|`$. The rank-reduction argument preserves the
strict separator for every $`K`$, yielding a family of distinct strict
sign patterns of real quadrics. The real maxima of the product divided
by a positive definite quadric to the appropriate power give zeros of
the projective logarithmic form. Its nonzero boundary residues and the
top Chern class give the counting bound. The sphere lower bound first
uses semialgebraic selection and then injectivity of the range map
into a union of Grassmannians, so arbitrary original factor maps are
allowed.

Replay used `python3 -I verify.py` and matched `verified.txt` with
71,319 exact checks, including the finite exclusions and the
integer comparisons in the asymptotic bounds.
[Issue #499](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/499) ·
[Pinned proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/32ed4de96355c976b0e57d47ffaf5c9753976392/results/pf01-subset-intersection-psd-rank-reduction-and-sphere-barrier/PROOF.md).

## SP-07

For the upper bound the radial filter vanishes on every long pair,
forcing singularity if no short perfect matching exists. The
transported angular derivative constrains the first Fourier modes.
The potential certificate and the dynamic tail bound keep every
filtered unit column away from zero. The four-channel construction
forces a pair by label count and passes from frozen symbols to finite
unitaries by approximation and localization. The three-channel
construction uses a separate Cayley-transform path and polar
normalization of a finite matrix.

The unitary-flow manifest passed. Under Python 3.13 with
`python-flint==0.9.0`, `flow.py`, `strip.py` and `dynamic.py`
matched all three published reports. The checks cover 768 Bernstein
matrices, 818,741 speed nodes, and the two dynamic-program bounds.
The three-channel manifest also passed and `check.py 3` and `size.py`
matched its two reports. Lean coverage for this entry applies to the
earlier $`1.48999`$ upper bound. [Issue #500](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/500) ·
[Pinned unitary-flow proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/01fc48335b3bfbe038620d225d416595ef19f3ea/results/normal-spectral-matching-unitary-flow/FLOW.md) · [Four-channel proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/01fc48335b3bfbe038620d225d416595ef19f3ea/results/normal-spectral-matching-unitary-flow/STRIP.md) ·
[Three-channel proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/01fc48335b3bfbe038620d225d416595ef19f3ea/results/normal-spectral-matching-three-channel/PROOF.md).
