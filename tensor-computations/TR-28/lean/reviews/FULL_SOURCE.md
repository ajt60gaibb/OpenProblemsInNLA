# TR-28 independent full-source reviews

The statement-first records are in [STATEMENT_BOUNDARY.md](STATEMENT_BOUNDARY.md).
Two independent Codex AI agents approved the final proof source at revision
`5381208da4453e1de8ae6f49c71f5fa7cd49e05d`.

- `/root/tr28_referee` checked fidelity, proof correctness and corpus
  attribution across the full closure. All 42 inputs in the fresh local
  replay matched the reviewed Git blobs. The reviewer read the positive
  LeanCert log and the negative placeholder control.
- `/root/frames` checked modular-rank transfer, the analytic lower bound
  and its integration with the final target, and confirmed the reused MIT
  files and notice. This reviewer recompiled the selected integration
  modules against the exact proof objects in a separate environment and
  checked the exported target with LeanCert.

`/root/spectral` independently reviewed the finite collision and isolation
modules that this agent did not implement. The agent had authored or
contributed to the modular-rank bridge and the analytic limit modules.

The reviewers checked that `Solution.lean` proves `NLA.TR28.target` with
arbitrary independent complex maps, every positive multiplicity tuple, the
actual greatest finite subrank, and the limit for all positive powers.
`Solution.lean` has SHA-256
`d614d7d3b7f585e5159b7316bf895beedbe2993dc4089d284feecb3cf7f0587e`.

- The arbitrary-map upper bound uses a cover of the nonzero power tensor
  coefficients by cheap local words. Contracting in the annihilators of
  the corresponding map columns gives an upper bound via the dimension
  inequality for the ordinary complex diagonal. The input maps are not
  constrained to coordinate restrictions.
- The two-mode branch forces two letters with multiplicities one and uses
  a literal two-label diagonal restriction. The power and limit modules
  extend the lower rate by supermultiplicativity and identify the full
  base-two entropy limit using the matching upper bound.
- The finite lower bound counts balanced words on the first edge and all
  distinct support edges sharing any original mode on the second. The
  quotient span is nonzero. Its fiber count is controlled by the centered
  Dicke support's entropy and permutation symmetry. The modular cutoff
  preserves a rational lower bound on the rank uniformly in the power;
  the omitted last row is determined by the zero-sum relation. The
  pair intersection bound and subtraction of ordered collisions produce
  a coordinate matching with no extra edges in the full support. This
  supplies actual maps for the same `CanRestrict` relation. `FiniteLower.lean`
  has SHA-256 `53e4b46f37e2b9a0d78e86c7708a183ac0823f87b7aab663bd0f4c252c647a01`.
- At sufficiently large prime moduli, the average-free set occupies the
  requisite logarithmic fraction of the field. A prime in the proved
  logarithmic window, a balanced-type polynomial loss, and a decaying
  collision error yield arbitrarily close lower rates. The final
  normalization removes only the strictly positive factor `p^N`.

The copy of `Target.lean` matches the hash in the statement review. The
reviewers compared all six upstream Lean sources under `TR28/` and their
MIT notice byte for byte with pinned revision `e344c05618a8a76941fc6dc166b22ed54384f6cf`.
The implementation retains the written theorem's authors and attributes
its finite-field method.
