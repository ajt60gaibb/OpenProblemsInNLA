# MI-20 post-implementation review of the proof

2026-12-12 · Independent OpenAI Codex AI agent · Informal review of the submitted reference

**Verdict.** I approve the proof path I inspected for the [MI-20 question](../../../matrix-inequalities-and-norms/MI-20/README.md#problem-statement) at upstream revision `a80a92e75fe1cc51c038c1cc9e572ef7860f09eb`. I found no unresolved hypothesis or material discrepancy in the main result.

**Order bound.** I traced [`Cert.order_rate`](../lean/Lee/Direction.lean) back through the positive-pair reduction. `Pair.from_tuple` supplies feasible pairs. `Taper.transfer` loses at most $4/L^2$ in relative terms, with $L=\lceil 2\sqrt{9m/e}\rceil$. I checked the two extra dimensions for payment and balancing, and the doubling in `Cert.dual` for obtaining one common multiplier.

[`Cert.traceExtension`](../lean/Lee/Unrestricted.lean) supplies all four inputs to `extension_of_local`. I followed the forward and reverse transfers through regularization for singular inputs, the spectral band budgets, and the three-trace comparison. The weighted estimate and Hermitian realization feed a single pencil valid in every direction. The trace error uses one common scale. Feasibility limits the resulting loss to another $e$.

For $0<e<1$, the resulting power gap is at most $2e$ at order $M$ with $\log M\le 5\cdot10^{11}m^{3/2}/e$. I checked [both branches](../lean/Lee/LogConclusion.lean). Interpolation covers $\log N\le 10^{12}m^{3/2}$. Above that threshold, taking $e=5\cdot10^{11}m^{3/2}/\log N$ gives $M\le N$. Padding and $m^{3/2}\le m^2$ give the claimed bound for every $N\ge2$.

**Finite sums.** For $\varepsilon=2^{-j-2}$, the prescribed order costs at most $\varepsilon$ since $1\le c_N\le C$ implies $C-c_N\le C^p-c_N^p$. [Rounding](../lean/Lee/Direct.lean) costs at most $2mn^2(1+2m)/k\le\varepsilon$, including a separate zero-denominator case. The distinct grid has at most $(k+1)^{6mn^2}$ tuples, so the [power mean](../lean/Lee/PowerMean.lean) costs at most $m\log|G|/D\le\varepsilon$. This proves the $3\varepsilon$ enclosure even at $j=0$. The one-sided geometric errors control absolute increments without assuming monotonicity. [`Lee.solution`](../lean/Lee.lean) uses no optimizer in its terms and neither grid hypothesis of `Paper.effective_of_grid`.

**Evidence and limits.** I compared all 216 Lean sources byte for byte with the supplied package. In both `verify.log` and `recheck.audit.log`, all 100 names from `Audit.lean` had exactly `propext`, `Classical.choice` and `Quot.sound`. I also inspected `replay.log`. I sampled supporting proofs and did not rerun Lean, kernel replay or Comparator. The orders make evaluation impractical. This assessment confers no official verification or change in problem status.

## SHA-256 of key files under `lean/`

```text
b0fd66d81024ecacb40179226e78562a83256f8b91e6faa7b6a3a7a23c92dbdc  Lee.lean
3f00c3f94ec4fc1802fb579b377af7957a69f2ffe1f15d47a635b34a93f133c6  Lee/Unrestricted.lean
54db1c002f879dd9ed8911b89fa56d578e942301e28018321fafb50e257a2ea4  Lee/Direction.lean
bd998417f97e977c4abdfe93ffa2f0df07d6028e89987bf933e2936dadd2ae57  Lee/LogConclusion.lean
0822637556ac515d4e1b8746f32459cd60a313e69e464150dd066de6a189b51d  Lee/LogRate.lean
a73c4489f3fa2cdfcb61560b0fdd22ff492a8a6804b0e28c29fb73aa32f7f6c4  Lee/Direct.lean
a77092bd321018bdaac412250bbc3278256c104e02c5957c5081b0b70b4b226d  Lee/PowerMean.lean
d8d6a5f630604ae0c39cd5701615516d013f11c1b6081b10dbda98a55a84e1ab  Audit.lean
```
