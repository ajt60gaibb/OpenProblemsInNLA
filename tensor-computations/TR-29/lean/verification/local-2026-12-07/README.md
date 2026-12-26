# TR-29 local kernel replay on 7 December 2026

The author ran [the reproduction script](../../reproduce.py) on the exact
proof candidate `c4408b8bbcdf24494f8fa00330fb42159649274e` using official
Lean 4.33.1 on macOS arm64 and read-only pinned dependency caches. The
replay used fresh project objects. It compiled 21 source modules and checked
the Git revisions and tracked cleanliness of all ten dependencies.

The [result](result.json) records 27 input hashes, all checked against the
exact candidate. Its SHA-256 is
`6f478715ca9c7e661bfd4b04ae6a1da988e0c99246cc2b4d57c7512517c7a295`.
The [Solution log](AuditSolution.lean.log) reports the standard three
axioms after a successful LeanCert kernel-trust assertion for
`NLA.TR29.target`. The [Challenge log](AuditChallenge.lean.log) records
the expected rejection of the same theorem name with its reference
placeholder, specifically `sorryAx`.

This replay records local kernel evidence. Isolated Linux Comparator and
raw-kernel verification will have their own receipt.
