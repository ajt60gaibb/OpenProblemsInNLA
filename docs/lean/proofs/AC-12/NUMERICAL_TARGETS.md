# AC-12 statement correspondence

The retained question asks whether, at every positive order, each sign matrix
has the same permanent as a sign matrix whose entries strictly below the
diagonal equal +1. The sign condition includes every entry, and the strict
index comparison leaves the diagonal free to take either sign. Integer
coefficients suffice because all entries and all sums of permutation
products are integers. Mathlib's permanent pairs each column with one row.
The inverse permutation turns this into the row-to-column convention in
the original statement.

The Challenge.lean theorem negates this full universal proposition. The
published counterexample has order eleven and permanent 2,029,568. Its
negative-entry pattern is a 4 by 4 block with a one on each diagonal and
cyclic successor position, together with a 7 by 7 identity block. A full
proof must compute the permanent of this sign witness and exclude that
same value for every triangular-pattern sign matrix at order eleven.
[Original manuscript, Theorem 1.1](https://hexagonmath.org/2611.00424v1).
