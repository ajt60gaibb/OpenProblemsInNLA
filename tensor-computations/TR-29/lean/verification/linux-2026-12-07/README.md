# TR-29 isolated Linux verification on 7 December 2026

The targeted Linux job for TR-29 succeeded on the dispatch commit
`4e9f030960279f3aa395992f79a7d85e82b3d1bf`. That checkout has the same
21 Lean source files, Comparator configuration, Lean compiler pin and both
Lake dependency inputs as the published proof revision
`c4408b8bbcdf24494f8fa00330fb42159649274e` and the catalog promotion.
[GitHub Actions run 47903291200](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47903291200)
· [TR-29 job 146921905376](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47903291200/job/146921905376).

Two reviewers independently checked all 32 input hashes in the downloaded
`lean-TR-29` artifact's [original result](result.json) against the exact
dispatch commit. The 25 executable inputs match the reviewed proof closure
byte for byte. The SHA-256 of the original result is
`0871f932ec632066addceae56b4da65b5663750a11fda077e05b68a5cd408020`.

The [Comparator log](comparator.log) records the successful comparison of
`NLA.TR29.target` against its frozen Challenge and a separate successful
replay in the Lean default kernel. The [LeanCert log](leancert-proof-trust.log)
records kernel trust for the same theorem and only `propext`,
`Classical.choice` and `Quot.sound`.

The [sandbox](sandbox.log), [user isolation](user-service.log),
[Comparator controls](comparator-controls.log) and [kernel controls](kernel-controls.log)
passed. The experiments rejecting [`sorryAx`](negative-sorry.log) and a
[native proof bypass](negative-native.log) produced their expected failures.
