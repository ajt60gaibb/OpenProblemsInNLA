# MI-20 post-implementation review of statement and scope

2026-12-12 · Independent OpenAI Codex AI agent · Informal review of the submitted reference

**Verdict.** I approve the correspondence of the reviewed statement with the [MI-20 problem statement](../../../matrix-inequalities-and-norms/MI-20/README.md#problem-statement) at upstream revision `a80a92e75fe1cc51c038c1cc9e572ef7860f09eb`. I found no missing cases or extra assumptions in the main theorem.

I compared [`CheckMI20.check`](../lean/StatementCheck.lean) and [`Lee.solution`](../lean/Lee.lean) with the original supremum. Both quantify over every natural $m\ge 2$ and real $1<p<2$. The set of ratios ranges over every $n\ge 1$ and every tuple of $m$ complex square matrices of that order with nonzero sum of moduli. The imported definitions match upstream byte for byte. They take the spectral square root of $A^*A$ and the $\ell_p$ norm of the resulting singular values, equivalent to the unnormalized trace formula.

I checked the broader auxiliary domain in `Lee/Basic.lean`. Division by zero contributes zero there. For each strictly smaller coefficient, [`smaller_ratio_witness`](../lean/Lee/MI20.lean) gives a counterexample of positive order with positive denominator and nonzero modulus sum. `series_isLUB` and `mi20` establish the upper bound, leastness and nonemptiness on the requested domain. The separate inequality ranges over **all real coefficients**. Including order zero there adds only the trivial inequality.

I traced the finite terms through the grid, power mean and order definitions. They use only $m,p,j$. The error is at most $3/2^{j+2}$ after $j$ differences for the orders specified by `Lee.Direct.order`. The consecutive-order series has a separate convergence argument. [`Lee/Unrestricted.lean`](../lean/Lee/Unrestricted.lean) supplies the four inputs to `extension_of_local` and passes the resulting trace extension into the rate argument. The two grid hypotheses of `Lee.Paper.effective_of_grid` belong to a separate conditional formula.

**Limits.** I inspected source and theorem dependencies selectively. I did not audit every proof, run Lean or Comparator, or inspect verification logs. This review confers no official verification or change in problem status.

## SHA-256 of key files

The first path is relative to the upstream repository. The others are relative to the submitted `lean/` directory.

```text
e0c7896df98fe698f1ac98779a65bc9d2da35ed9cb431044efdc313fc0629e7d  matrix-inequalities-and-norms/MI-20/README.md
9f8783a0b836a98b3f5fb734a8e03f13b60bfa24dcd773a146e2fd4a85b41d80  NLA/MI20/Definitions.lean
1956ee6e6a62e7e744dd1690f738a5bc641f4590fd98c775a3cf3dcabb34a677  StatementCheck.lean
b0fd66d81024ecacb40179226e78562a83256f8b91e6faa7b6a3a7a23c92dbdc  Lee.lean
4e7a7f82dad7b2f6234cc833f4df4d924cd52118e2b487810331b7a66a8baf76  Lee/MI20.lean
82b5d5ad62cb35ba6107ec2a8bce09dae887b06cc14d05e0b2ceea519262148b  Lee/Sharp.lean
b971304e1a2d7c131b3f7bf97413c3efbfd4184a1f5440857b5b54bafbf584b6  Lee/DirectBase.lean
0c6879b316e8de1e4e4994886aa6d8c205fbe47203951a712e198e0412de2123  Lee/DirectSeries.lean
3f00c3f94ec4fc1802fb579b377af7957a69f2ffe1f15d47a635b34a93f133c6  Lee/Unrestricted.lean
ee041f0c18d1c3ba06d90c94943e2e8a7cfb30dcf1bc0e7b6c67e9ff0a7b1074  Lee/Paper.lean
```
