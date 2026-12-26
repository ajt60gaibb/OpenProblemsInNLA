# IV-05 Lean proof checkpoint

`IV05.exact_hull_of_certificates` proves that (2n) rational primal and
dual certificates produce the exact hull in the catalog's
`NLA.Statements.IV05.ExactHull`. That predicate includes both the bound on
every real solution and attainment of each endpoint. The proof uses the
catalog's original interval promise. The lower and upper witnesses may
differ at every coordinate.

For each endpoint, the LP uses nonnegative vectors `u` and `v`. The
equality constraint is `P * u - Q * v = b`, and the cost is the sum of
the entries of `Q * v`. Here `P`, `Q`, and `b` select entries directly
from the rational input endpoints. Matrix inversion appears in the
correctness proof. The LP construction uses the supplied coefficients.

`IV05.lp_input_feasible_iff` checks that the four row blocks of the
inequality-form LP encode exactly the balance and nonnegativity
constraints. `IV05.lp_input_objective_eq` checks the sign and the
coefficients of the maximization objective. Together they connect
the endpoint programs to the input form of rational LP solvers.

The proof extends the earlier
[IV-05 endpoint lemmas](../../../../reviews/2026-12-25-solved-lean-batch/IV05.lean)
and follows the interval argument of [Matthew J. Colbrook's written resolution](../../../../references/colbrook-intervals-2026-09-11/manuscripts/IV-05.tex).
The new steps verify weak duality for the stated LP and interpret its
certificates in the canonical interval model.

The original target also requires one binary tape machine to construct
all LPs, solve them, and serialize the resulting rationals within a
uniform polynomial number of steps. That machine proof is pending.

## Reproduction

From `lean-statements`, run `lake build NLA.Proofs.IV05.Certificates`.
The proof was checked on macOS arm64 with Lean 4.33.1,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and
LeanCert `621a43d7cf21f87872392a01e874f2f1dbddc926`.
The [26 December 2026 replay](kernel-2026-12-26.log) checked the final
theorem with only `propext`, `Classical.choice`, and `Quot.sound`.
