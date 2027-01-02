# TR-21 mathematical target

The [reviewed statement specification][spec] gives the quantifiers and
normalizations of the original problem. The mathematical definitions in
[Definitions.lean](NLA/TR21/Definitions.lean) reproduce the
[reviewed Lean boundary][boundary].

For each natural order `r ≥ 3`, `Target` requires constants
`0 < c ≤ C` chosen before the rectangular dimensions `n j ≥ 2` and the
common entry law `μ`. The entries are real and have the finite product law
of `μ`, with finite first absolute moment and mean zero. `InjectiveNorm`
is the supremum of the absolute full contraction over real Euclidean unit
vectors in each mode. `FiberScale` takes the maximum over fibres in each
mode, integrates, and then takes the maximum over modes.

The two required inequalities are non-strict. `ManuscriptQuantitativeBound`
sets the lower coefficient to one. Zero and heavy-tailed integrable laws
are included.

All constants are symbolic and exact. With largest dimension $N$,
the dyadic depth is $L=\lceil\log_4 N\rceil+1$ and the net factor is
$(1-1/\sqrt{2})^{-r}$. For entries normalised by $b>0$, the scale grid
is $2^a$ for $0\le a<L$, since $\log_4 N=\log_2\sqrt N$.
The proof treats $b=0$ separately.

For real $R>0$, Theorem 2 uses the pattern weight $16^{-H_k}$ and
the threshold parameter
$H_k\log 16+3rN16^{-m_k}+(R+5)\log(2N)$.
The simultaneous event has probability strictly greater than $1-N^{-R}$.
Theorem 1 restores $b$, then takes $R=r+1$ and bounds the exceptional
contribution by $bN^{r/2}N^{-R}\le b$ using Cauchy–Schwarz.

[spec]: https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/180fd01d6c379a3d02ccc62af1d038779c65d01b/docs/lean/statements/TR-21/NUMERICAL_TARGETS.md
[boundary]: https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/180fd01d6c379a3d02ccc62af1d038779c65d01b/lean-statements/NLA/Statements/TR21.lean
