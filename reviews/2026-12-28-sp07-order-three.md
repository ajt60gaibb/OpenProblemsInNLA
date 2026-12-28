# SP-07 order-three proof review — 28 December 2026

Levario Ramirez's Theorem 1 settles the restriction of SP-07 to
complex normal $`3\times3`$ matrices with the Euclidean operator norm
and bottleneck matching counted with multiplicity. The result answers
Tang's Question 2 and was independently reviewed against the submitted
LaTeX source. The submission discloses AI assistance. This review is
an informal proof audit and an exact SymPy replay.
[Issue #502](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/502) ·
[Preprint](https://www.alphaxiv.org/abs/2612.normal-matrices-spectral-variation-constant) ·
[Tang, §3](https://arxiv.org/html/2609.09177v2#S3).

## Argument checked

- **Theorem 2, real orthogonal minimizer.** The argument treats each
  possible multiplicity of the largest singular value at a complex
  minimizer. With multiplicity two, a diagonal phase change aligns the
  left and right small singular vectors by conjugation. The descent
  direction then forces a second kernel vector of the antisymmetric
  part, which makes that part zero in dimension three. With multiplicity
  three, a fixed stationary density matrix would have to be supported
  on the pulled-back kernels for every diagonal phase change. If none
  of the three off-diagonal coefficients vanishes, separate choices of
  phases force each coordinate of its range to vanish. With multiplicity
  one, the stationarity conditions in both eigenbases give a common
  reducing plane for generic spectra. The two-dimensional matching
  bound then yields a real permutation attaining the minimum. The
  orbit minima are continuous, which extends the argument to all spectra.
- **Lemma 4 and Proposition 5.** Hall's theorem gives four squared
  distances at least one after normalization. The $`2\times2`$
  compression gives the determinant bound by the form $`N`$. Its
  kernel has a generator with mixed signs. The two certificates apply
  on the same side of the positive cone and give strict negativity of
  $`N(e)`$ for nonzero feasible $`e`$ with $`\omega\cdot e\le0`$, and a
  positive discriminant for the compressed characteristic polynomial.
  At the maximum feasible $`\varepsilon`$, the discriminant keeps the
  constraint on its decreasing branch and the feasible excess has
  $`\omega\cdot e<0`$. Indefiniteness excludes both coordinates in
  either indicated pair. The flat direction can remove an additional
  positive coordinate while preserving feasibility. The coordinate
  $`e_{21}`$ stays positive because reaching $`\omega\cdot e=0`$
  would contradict the strict inequality from Lemma 4.
- **Final inequality and sharpness.** Increasing $`P`$ to $`1-q`$
  increases the upper estimate in the inequality labeled `L` in the source. The denominator remains
  positive along this segment because $`c-yz`$ decreases to the
  positive value $`(c-y)(1+y)`$ at its endpoint, with $`y`$ evaluated
  there. The cubic has positive endpoint values and negative
  discriminant except at $`c=3/4`$. The exceptional factorization and
  the sign for $`\varepsilon>1/28`$ exclude a larger ratio there as
  well. Finally the six matchings and the characteristic polynomial
  of the Gram matrix give $`d_\infty^2=28/13`$ and
  $`\|A-B\|_2^2=27/13`$ for Krause's pair.
  [Krause's example in Bhatia, §33](https://epubs.siam.org/doi/10.1137/1.9780898719079.ch9).

## Reproduction

The [issue attachment](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/502#issuecomment-8162231423)
contains the source and verifier. The zip SHA-256 is
`e37fc5f144b4c7ed41a26324a861a88eb79798f7d4bf588db2ffd2a0545f78ef`.
Running `python -I verify_sharp.py` under Python 3.13.14 with
SymPy 1.14.0 produced 22 `PASS` lines and `ALL PASS`. These checks
cover the distance identities, the two certificates, the cubic
discriminant and the equality example. The reductions that connect
those checks are reviewed above.
