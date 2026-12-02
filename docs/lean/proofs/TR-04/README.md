# TR-04 Lean proof and verification evidence

The complete result proves that one fixed finite arithmetic and full-SVD program works for every tensor order at least three, every permitted mode size and rank, and every legal full-SVD response trace. It reads its answer from dense output memory. The charged work is bounded by `1000000 * Size ^ 5`. The answer satisfies the rank bounds and improves strictly on `(order - 1)` times the optimal squared error whenever that error is positive. It equals the input when the optimal error is zero. [Exact target](../../../tensor-computations/TR-04/lean/NLA/Statements/TR04.lean) · [Full solution](../../../tensor-computations/TR-04/lean/FullSolution.lean).

The canonical project matches all 205 input hashes in the final GitHub Actions receipt. That run checked synthetic merge `5c58fa518732636edcb21c377f8014fa00f34480` with proof head `09cd782576559502787fb536bc1427bf64b7b3e4`. Comparator compared the separate `FullChallenge` and `FullSolution` modules for the full theorem `NLA.TR04.target` and two elementary counting lemmas. The default Lean kernel and LeanCert kernel audit accepted the proof with `propext`, `Classical.choice`, and `Quot.sound`. Both counting lemmas have empty axiom sets. The full solution imports the old counting proofs, and the original scaffold remains at its historical path. [Linux job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/40408919808/job/121875088207) · [Machine-readable result](previous-linux/result.json) · [Kernel trust log](previous-linux/leancert-proof-trust.log).

The retained original artifact contains Comparator, kernel, rejection, and isolation logs. Independent historical audits checked the exact proof and the binding between the project, the executed merge, and its original output. This integration reuses that reviewed project and links its development archive at the sealed revision. Matthew J. Colbrook supplied the mathematical proof. The formalization and nonauthor reviews are by OpenAI Codex agents. [Original artifact](previous-linux/original-GitHub-artifact12692842329.zip) · [Independent source acceptance](previous-linux/independent-source-acceptance.json) · [Independent Linux acceptance](previous-linux/independent-linux-acceptance.json) · [Final seal](previous-linux/final-acceptance-seal.json) · [Archived development and preservation records](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/e7fadd2197de71772f569de202dca4a9a7e9b422/docs/lean/proofs/TR-04).

A fresh local Lean 4.33.1 build of `FullSolution`, `Identity`, and `Check` succeeded on 1 December 2026. It rebuilt the project against the existing cache after checking all ten dependency revisions against the manifest. The formal proof and frozen-statement identity both passed kernel trust. Linux Comparator evidence comes from the source-bound run above.

To replay the Linux project, use the unprivileged Ubuntu environment in the [repository workflow](../../../.github/workflows/lean-verification.yml). Run the pinned harness from the repository root.

```sh
tools/lean/bootstrap.sh /tmp/nla-lean-tools
tools/lean/verify.sh tensor-computations/TR-04/lean /tmp/nla-lean-tools
```
