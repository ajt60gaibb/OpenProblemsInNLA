# Missing intermediate inferences E

These are all the places where I needed to supply a mathematical inference beyond the explicit argument.
They are small exposition omissions, not counterexamples or unresolved proof gaps.

## E1: Common stabilizer in Section 3, C17

The text identifies the intersection of the two block-group tangent spaces without displaying its equation.
Write their elements as `diag(J_i)` and `R diag(K_j) R`, with the scalar entries of R tensored by the identity.
Equality implies `diag(J_i) R = R diag(K_j)`, hence `R_ij J_i = R_ij K_j` for every i,j.
Every scalar `R_ij` is nonzero, so every J_i and K_j is the same skew-Hermitian matrix H.
The intersection is therefore exactly `I_3 tensor H`, of real dimension m².
At m=1 this also proves the claimed scalar intersection and the five-dimensional gauge space.

## E2: Applicability of the short-relation test in Section 8, C22

For an alleged extra edge with offset `2 <= d < 3k`, each label occurs at most k times in either segment.
Moving the proposed target alpha or beta label to the left changes one coefficient by one.
Thus every coefficient has absolute value at most `k+1 <= 4k`, so the earlier relation lemma applies.
For an alpha target, it makes the three beta counts equal; for a beta target, the three alpha counts equal.
The respective segment has length d or d-1, so the equal counts cannot all be zero.
A proper cyclic segment meeting all three constant runs contains a complete intervening run of length k.
Equal positive counts are consequently at least k each, requiring length at least 3k, a contradiction.

## E3: Why gcd losses cannot be compensated in Section 8, C23

Take disjoint disks around every distinct root of the whole family at the chosen base point.
Root-multiset continuity preserves each polynomial's multiplicity count in each disk, including a zero count.
Constant distinct-root count means each occupied disk contains just one root of that polynomial nearby:
each occupied disk already contributes at least one, so splitting in any disk would increase the total.
If two polynomials occupy one disk with multiplicities a and b, its gcd contribution is at most min(a,b),
the contribution at the base point. A disk occupied by only one cannot acquire a shared root at all.
Thus no disk can increase a pairwise gcd degree locally. Separation in a previously shared disk would lower
the total gcd degree, contradicting the fixed Sylvester rank. Shared-root incidence therefore persists.
Reality follows because a lone root in a conjugation-invariant disk at a real root cannot have a distinct
conjugate there. Nonreal disks stay off the real axis locally; ordering then follows from noncollision.

The advertised finite substitutions, table calculations and fourth-power expansion are F, not additional E.
Routine consequences explicitly indicated in the text, including Young absorption and finite-dimensional
subsequence extraction, were verified as V rather than reclassified as omissions.
