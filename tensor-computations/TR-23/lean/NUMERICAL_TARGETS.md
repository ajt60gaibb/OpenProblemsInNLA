# TR-23 exact statement boundary

The [original problem](ORIGINAL.md#problem-statement) quantifies over
all algebraically closed fields, allowed formats and nonnegative
thresholds. A single reducible sublevel in an allowed format disproves
that assertion. [Target.lean](NLA/TR23/Target.lean) uses the exact
complex counterexample of Zhu, Chen and Nie, in the ordered format
`(3,3,3,2)` with real threshold `62^(1/3)`.

A coordinate chooses one basis index in each of the four independent
modes. A rank bound means a sum of that many products of four arbitrary
complex-valued vectors. The minimum rank is required to be attained
for each tensor power. Each grouped mode of the N-th power has its
complete word basis of length N. Its coefficient is the product of
the N original coefficients. No two different original modes are
merged. The root sequence uses `m+1`, so it runs through exactly the
positive powers. Convergence is asserted for every input tensor,
including the zero tensor. The sublevel itself uses those actual
limits and includes equality at the threshold.

The two pieces of the cover are the intersections of the entire
sublevel with two ambient complex polynomial zero loci. Both
intersections must be proper subsets of the whole sublevel. Their
union must equal it. This is the failure of irreducibility asked
for by the original problem. There is no restriction to a slice
or a family of candidate tensors.

The source is Theorem 1.1 of the pinned paper, whose Sections 3–5
give the asymptotic witness, open neighbourhood and relatively
closed cover, respectively.
[Source paper and Lean finite certificate](https://github.com/erenup/asymptotic-rank-sublevels/tree/5e35de12ef4addb8ea26486e365de00146efdfce).
