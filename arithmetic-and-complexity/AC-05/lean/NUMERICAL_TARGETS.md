# AC-05 theorem boundary

Use the complex coefficient tensor `Tensor ℂ I I I` for a finite coordinate
index type `I` with positive cardinality. Any such index type is equivalent
to `Fin (Fintype.card I)`. Each flattening has rows indexed by the selected
mode and columns by the ordered pair of the other two modes. Conciseness
requires all three row ranks to equal `Fintype.card I`.

Tightness means that three independent invertible complex coordinate changes
yield coefficients whose nonzero support has zero sum under three injective
integer labels, one for each mode. The identity changes suffice for the
counterexample.

The sequence uses exact tensor rank over `ℂ` (the least number of pure
summands) on corresponding-factor grouped tensor powers. Its exponent is the
reciprocal of the positive power (the term at zero does not change the
limit). The canonical conjecture says the sequence tends to the common
factor dimension for every positive-dimensional concise tight tensor. The
export is its negation.

The square multiplication tensor of side two has three factor dimensions
four. Select one nonzero entry of each row of each flattening to give a
right inverse. In cyclic coordinates `(i,j)`, `(j,k)`, `(k,i)`, the integer
labels are `i+2*j`, `-2*j+4*k`, and `-4*k-i`. They are injective on each pair
and sum to zero on every supported triple. Its exact grouped-power limit
is `2^(9/4)`, which is strictly above four. The latter limit comes from the
pinned upstream rank-limit and square exponent theorems.
