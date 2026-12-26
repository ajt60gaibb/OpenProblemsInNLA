# AC-04 isolated Linux verification

The AC-04 proof package at [PR head `9775f82523a6ef3ca70e90615a375457a6a86a96`](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/9775f82523a6ef3ca70e90615a375457a6a86a96/arithmetic-and-complexity/AC-04/lean) passed two pull-request workflow jobs on 2 December 2026. Both ran on GitHub's synthetic merge `6d86cc92d821263da89630149ea3e322b22e7f15`. The promotion review matched all 625 recorded SHA-256 hashes and the entire project file list to the pinned PR head.

- [Run 46780319344, AC-04 job 143154616395](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/46780319344/job/143154616395) · [Result and input hashes](run-46780319344/result.json) · [Original artifact 15568260481](artifact-15568260481.zip).
- [Run 46780320320, AC-04 job 143155067256](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/46780320320/job/143155067256) · [Result and input hashes](run-46780320320/result.json) · [Original artifact 15569672259](artifact-15569672259.zip).

The downloaded ZIP digests matched GitHub's reported SHA-256 digests. The two isolated jobs used the dedicated `ac04` profile. Both accepted Comparator statement matching and default-kernel replay. Their LeanCert logs report only `propext`, `Classical.choice` and `Quot.sound` for `AlgebraicComplexity.Examples.canonicalSmallCW_limit_gt_three` and `AlgebraicComplexity.Examples.canonicalSmallCW_no_limit_three`. The kernel regression, negative native-trust, negative sorry and sandbox controls behaved as required. [Receipt comparison and artifact digests](acceptance.json) · [First transitive axiom log](run-46780319344/leancert-proof-trust.log) · [Second transitive axiom log](run-46780320320/leancert-proof-trust.log).

The 4 December promotion updated the project's descriptive `formalization.yaml` fields after comparing the receipts with the source. All 624 other project files retain their recorded digests. The pinned revision preserves the original manifest and the receipts record its hash. [Independent exact-target review](../../../../../arithmetic-and-complexity/AC-04/lean/reviews/STATEMENT-AND-SOURCE-REVIEWS.md) · [Local kernel check](../LOCAL-KERNEL-REPLAY.md).

## Reproduction

From the repository root on the supported Linux environment, run the dedicated profile.

```sh
python3 tools/lean/harness.py bootstrap /tmp/nla-lean-tools --profile ac04
python3 tools/lean/harness.py verify arithmetic-and-complexity/AC-04/lean /tmp/nla-lean-tools --profile ac04
```

The December promotion replay checked the retained records and source hashes. The two linked GitHub jobs performed the Linux execution.
