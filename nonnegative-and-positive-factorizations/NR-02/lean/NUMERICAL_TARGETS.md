# NR-02 statement boundary

The sole exported theorem is `NLA.NR02.counterexample_exists`. The answer is
negative. The theorem exhibits two positive-dimensional full-dimensional
polytopes with strictly subadditive real nonnegative rank of their full
slack-matrix stack.

`ORIGINAL.md` copies the canonical page at repository commit
`4816643ab21fe8ceb17cc235d819975f68a594a9`. Its SHA-256 is
`e8879cfb14577d73697dc00a1bcf100113cb0bd69e805f72e40ccf030f8a91e0`.
The complete informal proof is `../solution.md` at the same commit, with
SHA-256 `c60346688658f677550fd1e25b48eff328f7cd6017249d84e262278f9aaefac5`.
[Minhao Liu's Theorem 1 and Sections 2–5](https://arxiv.org/html/2611.33631v1)
give the original counterexample and the wedge transfer. The catalog's
AI-assisted proof note replaces Liu's quantitative estimate with a limiting
argument. The proof may use either argument provided it verifies the full
target. The exact rational computations in [Lluis Eriksson's companion
artifact](https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/versions/v1/)
cover selected finite claims.

## Domains and inequality

- The ambient dimensions `d` and `e` are positive natural numbers. A
  presentation is a finite list of inequalities `A x ≤ b` with real
  coefficients in the corresponding real coordinate space. Nonempty
  interior gives full dimension. Compactness gives boundedness and the
  closed halfspace description gives a polytope.
- Irredundancy requires a point satisfying all other inequalities and
  violating the omitted inequality for each row. For a full-dimensional
  polytope these rows describe its facets, each exactly once. A vertex
  enumeration is injective and its range equals the Mathlib set of all
  extreme points of the polytope.
- Each slack is `b i - ∑ j, A i j * x j`. Nonnegative rank is the least
  natural number `r` admitting a real `W * H` of inner dimension `r` with
  every entry of `W` and `H` nonnegative. The feasible ranks are nonempty
  for nonnegative matrices, as the identity gives a factorization.
- The two row blocks of `stack S T` are indexed by the sum type. Its columns
  are all ordered pairs of vertex indices. Both rows before and after
  stacking are included and the two input slack matrices use all their
  respective facets. The strict inequality compares the rank of that
  stack with the sum of the individual ranks.

## Route from the matrix example to the target

Liu's graph construction has 24 edge rows and 39 generating columns. Its
nonnegative ranks are 14 for one factor and 27 for the stacked square for
all sufficiently large positive parameters in the catalog's limiting
proof. The 24 rows are distinct facet coordinates of the 11-dimensional
convex hull of the columns. Passing to the true vertices preserves the
ranks, since the other generating columns are convex combinations of
vertex columns. Wedging over every omitted facet retains the 24 rows and
adds two endpoint rows per omitted facet, with an exact increase of two
in rank at each step. The same construction adds four per omitted facet
in the stacked square. Thus the resulting full slack matrix has ranks
`14 + 2*k` and `27 + 4*k`, whose strict gap is one. Liu's chosen instance
has parameter `10^6`, `k = 13`, dimension 24, 50 facets, 150 vertices, and
ranks 40 and 79. The existential counterexample theorem does not impose
those particular dimensions, counts or exact rank values.
