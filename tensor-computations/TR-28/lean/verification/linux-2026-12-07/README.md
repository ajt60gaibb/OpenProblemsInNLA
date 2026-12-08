# TR-28 isolated Linux verification

The exact commit `5381208da4453e1de8ae6f49c71f5fa7cd49e05d` passed the
isolated Linux verifier. The [receipt](result.json) records all 52 input
hashes, which were matched to the commit. Its SHA-256 is
`91e516217637f6f5c3395088ce24f9256757328170bbc35dba44992bfab7bf88`.
[GitHub Actions run](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47951560494) ·
[TR-28 verification job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47951560494/job/147095325920) ·
[Original artifact](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47951560494/artifacts/16119038833).

[Comparator](comparator.log) compared `NLA.TR28.target` with the frozen
Challenge and replayed it in the default Lean kernel. The separate
[LeanCert audit](leancert-proof-trust.log) reports exactly `propext`,
`Classical.choice`, and `Quot.sound`. The [Comparator controls](comparator-controls.log),
[kernel controls](kernel-controls.log), [sandbox](sandbox.log), and
[user isolation](user-service.log) passed. The [placeholder](negative-sorry.log)
and [native bypass](negative-native.log) controls were rejected as expected.
