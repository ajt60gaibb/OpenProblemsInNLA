# AC-05 isolated Linux proof receipt

On 2 December 2026 UTC, the [dedicated AC-05 verification job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/46780321385/job/143150200194) on PR #417 checked a fresh copy of the proof project as an unprivileged user under restricted Linux. Its `lean-AC-05` artifact has ID `15564798381` and GitHub records ZIP SHA-256 `5d338874dd4437c1cfcac6d4928141f77dab155db2710e4bd70f5a7f9043281b`.

The job checked merge checkout `d90de48d71c05e76c08ff874422999505c3eed6e` from PR head [`05df4f859294f16a617b54ca8ba5c8255c36d57a`](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/05df4f859294f16a617b54ca8ba5c8255c36d57a/arithmetic-and-complexity/AC-05/lean). All 608 project paths and their SHA-256 digests in the receipt match that head. The catalog promotion changes the manifest's status fields. The [verified manifest](linux/verified-formalization.yaml) retains the exact input bytes. All other recorded project inputs match the promoted project.

Comparator checked the type of `NLA.AC05.not_originalConjecture` against the challenge and exported the solution. Lean's default kernel accepted the solution. LeanCert's kernel-trust assertion passed for that theorem with exactly `propext`, `Classical.choice` and `Quot.sound`. The artifact retains the sandbox and negative controls, as well as the original verification logs. The profile `ac05` pins Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and LeanCert `7f91b6eb3567437f6cfac03ed279706603ee22f4`.

| Retained file | SHA-256 |
| --- | --- |
| [result.json](linux/result.json) | `cac4cdeb8a02cce57acabfb90521ddc904637f553702b00bd7d84f4f55cdfc65` |
| [comparator.log](linux/comparator.log) | `c166921d50e95874a2f3116c4d4cb6c778214d1dfcd09e5c1d596a95b9c03f14` |
| [leancert-build.log](linux/leancert-build.log) | `3b910a509f9266ad8952e8b7c53579994807ed373045234f4020fc88b7308d75` |
| [leancert-proof-trust.log](linux/leancert-proof-trust.log) | `1865e6a080036df81cdd3e2fd9e1f013ca7d4837421e78db854a5f855d468d41` |
| [sandbox.log](linux/sandbox.log) | `c6aeba0d194442ebbab7c281c4faddd1c8ad9696816779d570be55f702dbc85a` |
| [kernel-controls.log](linux/kernel-controls.log) | `4446e423f08a993ce721a755fe40588a6439127a5f5222f7f1c94edc7272f8f0` |
| [comparator-controls.log](linux/comparator-controls.log) | `76065bdeedaafc8ca6170d42cccc0c714ce45a36e93046564848da9cd635463c` |

For the exact semantic comparison and proof-source review, see the [independent statement and source reviews](../../../../arithmetic-and-complexity/AC-05/lean/reviews/STATEMENT-AND-SOURCE-REVIEWS.md). For replay commands, see the [Lean project](../../../../arithmetic-and-complexity/AC-05/lean/README.md#reproduction).
