# TR-23 isolated Linux verification

The [GitHub Actions verification job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47960229898/job/147120628257)
passed on 8 December 2026 (UTC). Its proof head was
`8e085fed05fb13220a70138b6dc0f4cd1dc516e4` and the actual PR test
merge was `6e5e43d2890799abce806529b7aa64c2177c0f4f`.
All 81 project input hashes in the [verification receipt](result.json)
match the original proof tree. The logs are from the
[lean-TR-23 artifact](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47960229898/artifacts/16123627931).

[Comparator](comparator.log) accepted `NLA.TR23.counterexample` with
Lean 4.33.1. The [kernel trust audit](leancert-proof-trust.log) lists
`propext`, `Classical.choice`, and `Quot.sound`. The
[Comparator](comparator-controls.log) and [kernel](kernel-controls.log)
controls passed. The same job rejected [sorry](negative-sorry.log) and
[native execution axioms](negative-native.log). The
[sandbox](sandbox.log) and [user service](user-service.log) receipts
record the isolation checks.
