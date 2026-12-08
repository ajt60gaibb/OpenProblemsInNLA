# TR-28 exact statement boundary

The [original entry](ORIGINAL.md#problem-statement) is retained byte for
byte from the published catalog. The [Lean target](NLA/TR28/Target.lean)
uses every integer alphabet size `n ≥ 2` and every positive integer
multiplicity tuple `d : Fin n → ℕ`. The total `k = ∑ a, d a` is the
number of original modes. A single coefficient is one exactly when the
word contains every symbol with its specified multiplicity.

In the N-th grouped power, the basis of each of the k modes is indexed by
words of length N over the same n symbols. A coefficient is the product
of the N original Dicke coefficients obtained by reading the columns.
Each mode independently receives an arbitrary complex matrix with one
row per desired output label and one column per local word. Multiplying
these matrix entries and summing against the original coefficients is
the coordinate formula for the tensor product of the unrestricted
linear maps. The target coefficient is the sum of the q unit diagonal
terms, each with coefficient one.

For every positive N the target asserts the existence and maximality of
the actual natural subrank through `IsGreatest`. This makes explicit the
maximum required by the original definition. The root sequence uses
powers `m + 1`, with the reciprocal exponent in the real numbers, so it
runs through all positive exponents. The asserted limit is `2 ^ H`,
where H uses the ordinary base-two logarithm of the proportions
`d a / k`.

The target quantifies neither coordinate-only nor symmetric restriction
maps. The project selects only `NLA.TR28.target`, with the full original
quantifiers and the exact value of the limit.

The mathematical source is Zhu, Liu, Zou and Nie's Theorem 1.1.
[Pinned written proof and finite Lean core](https://github.com/erenup/dicke-tensor-subrank/tree/e344c05618a8a76941fc6dc166b22ed54384f6cf).
