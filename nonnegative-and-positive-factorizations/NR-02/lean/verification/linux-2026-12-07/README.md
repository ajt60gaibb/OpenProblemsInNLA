# NR-02 isolated Linux verification

The verifier checked the pull-request merge checkout
`9f4cab3a6d66e276f80e8fd35a2821afb8e3bc7d`. All 45 inputs in the
[receipt](result.json) match proof commit
`5cd55879b4f69036d652e0f323d9c16386723b13`. The receipt SHA-256 is
`2fc3da97d1bbc1f961db630ac7037d7589349aae865e598031f4cc2193ab9be4`.
[GitHub Actions run](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47954839755) ·
[NR-02 verification job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47954839755/job/147103168484) ·
[Original artifact](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47954839755/artifacts/16121097872).

[Comparator](comparator.log) compared `NLA.NR02.counterexample_exists`
with the frozen Challenge and replayed it in the default Lean kernel.
The separate [LeanCert audit](leancert-proof-trust.log) reports only
`propext`, `Classical.choice`, and `Quot.sound`. The [Comparator controls](comparator-controls.log),
[kernel controls](kernel-controls.log), [sandbox](sandbox.log), and
[user isolation](user-service.log) passed. The [placeholder](negative-sorry.log)
and [native bypass](negative-native.log) controls were rejected as expected.
