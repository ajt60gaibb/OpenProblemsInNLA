# Local TR-23 kernel controls

Lean 4.33.1 and the pinned Mathlib and LeanCert dependencies compiled the
exact Solution. The positive kernel check accepted
`NLA.TR23.counterexample` with `propext`, `Classical.choice`, and
`Quot.sound`. The negative control rejected the checked-in Challenge
specifically for its intentional `sorryAx`.

- [Source and configuration hashes](FINAL-INPUTS-SHA256.txt)
- [Positive Solution control](AuditSolution.lean.log)
- [Negative Challenge control](AuditChallenge.lean.log)

These are local compiler controls. The fresh source replay and isolated
Linux Comparator have separate evidence.
