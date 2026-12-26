# SP-13 independent proof and dependency review

The coordinating Codex agent and a second Codex agent independently
reviewed the proof at candidate commit
`73523695ea177025f8ba0e820d104f22dc977a47` on 7 December 2026. Both
approved the mathematical scope and the full proof source. These source
reviews are separate from the local compiler replay and isolated Linux checks.

The review traced the exact theorem through the following steps.

- Unitary Schur triangularization records characteristic roots with algebraic
  multiplicities. The summed imaginary parts of its diagonal entries are
  bounded by the original perturbation trace norm.
- The accretive determinant inequality gives a finite logarithmic count bound
  for the triangular conjugate of every positive semidefinite matrix at
  every positive threshold.
- The real and imaginary Hermitian parts each split into a difference of
  two positive semidefinite matrices with total trace equal to the frozen
  nuclear norm. A common subspace bounds the real quadratic form difference
  and has codimension controlled by those four trace costs.
- Shifted spectral counting bounds the mean distance between the clipped
  real spectral lists. Uniform continuity and boundedness then transfer
  every original continuous compactly supported complex test to the
  perturbed Schur spectrum, with the same symbol integral.

The proof file has SHA-256
`9e3ef31ab399efa7d47423eba3cb6df22d9d3fde8c8c8b6540e2ec0afe334b5d`.
The reviewers verified the copied MI-20 `Definitions.lean` and
`Proof.lean` directly against commit
`b023863703319bf93ecd60eb9b7604950b6a9624`. Their SHA-256 digests are
`9f8783a0b836a98b3f5fb734a8e03f13b60bfa24dcd773a146e2fd4a85b41d80`
and
`6116901e43922ea7c49025bfccdc1536c4b2dec709a63d687c5659c73951c414`.
Only `TraceSplit.lean` imports that project, using its matrix modulus,
trace formula and unitary polar decomposition. The package preserves
the Apache license, original copyright notices and the pinned statement
sources. [Source and license notices](../NOTICE.md) ·
[Statement review](STATEMENT_BOUNDARY.md) ·
[Local kernel replay](../verification/local-2026-12-07/result.json).
