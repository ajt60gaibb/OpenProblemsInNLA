# SP-13 isolated Linux verification on 7 December 2026

The SP-13 verification job ran at the pull request merge checkout `84b5195e006ad38eb952d4b99595848e5b7de16a`. The
[full proof source](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/73523695ea177025f8ba0e820d104f22dc977a47/eigenvalues-and-inverse-problems/SP-13/lean)
and all 31 project inputs match the [original result](result.json)
byte for byte. The original result has SHA-256
`ec73bef980da892f11c3e00c8026d382fa88d44ae8d880478fa118c7f7a1f957`.
[GitHub Actions run 47922664645](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47922664645) · [SP-13 job 146992268277](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47922664645/job/146992268277) · [Original Actions artifact](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47922664645/artifacts/16107530703).

The [Comparator log](comparator.log) records both the comparison of
`NLA.Proofs.SP13.target` with its frozen Challenge and successful replay
of the solution in Lean's default kernel. The [LeanCert proof trust log](leancert-proof-trust.log)
reports kernel trust and only `propext`, `Classical.choice` and `Quot.sound`.
The [sandbox](sandbox.log), [user isolation](user-service.log),
[Comparator controls](comparator-controls.log) and [kernel controls](kernel-controls.log)
passed. The [placeholder](negative-sorry.log) and [native bypass](negative-native.log)
controls produced their expected rejections.
