# AC-12 Lean proof checkpoint

The project records the original permanent-realization conjecture, and two
independent AI-agent reviewers approved its Lean statement. The mathematical
counterexample and enumeration are due to OpenBMB, with Weiming Zhang as
depositor. [Published manuscript](https://hexagonmath.org/2611.00424v1) ·
[Original problem](ORIGINAL.md) · [Statement reviews](reviews/BOUNDARY-2026-12-07.md).

Lean proves the general Ryser formula, evaluates the permanent of the exact
order-eleven witness, and verifies normalization of the last row. It proves
the first-row cofactor decomposition, including grouping of identical
all-ones columns, and the equivalence between the bitset checker and signed
cofactor sums. The final implication, NLA.AC12.refute_of_profiles, proves the
original negation from an exact terminal check and coverage of every
normalized completion that could hit the target absolute permanent.

The published C++ enumeration reproduced 34,099 terminal profiles with the
same SHA-256 as the catalog's earlier independent audit. Lean's kernel
checked the terminal exclusion on all profiles in 134 batches, after exact
division by 128.

The suffix modules now prove the binomially weighted factorial pruning bound
and its applicability to the original triangular sign matrices. They prove
the exact row-extension recurrence, the zero values for invalid coordinates,
the effect of relabeling active columns, and the relation between terminal
profile entries and first-row cofactors. In particular, a suffix discarded by
the strict pruning inequality cannot belong to a completed matrix attaining
the target magnitude.

Lean also checks the initial profile for a normalized bottom row, matches
the reverse column indexing used in the enumeration to the row-extension
formula, and proves the weighted tail bound used to prune partial choices of
row signs. The coverage theorem proves that every target-hitting matrix
appears at every layer of a replay whose tables contain the initial profile
and are closed under every unpruned row extension.

The terminal layer reads the exact first-row cofactors of the original matrix.
Both transition coverage and the terminal test can use stored representatives
up to a permutation of the active columns. The executable bitmask recurrence
and pruning bound agree with the corresponding mathematical operations for
every bounded mask. The Lean kernel checked all 2,492 extensions from the
normalized initial row through the fifth suffix layer. It proved that
every putative triangular matrix attaining the target has its size-five
suffix state represented among the 697 checked entries. The December 26
replay below extends this proof through layer six.

`NLA.AC12.refute_of_checkedReplay` proves the original negative answer from
a successful check of the concrete replay data. The terminal checker sorts
the eleven cofactor magnitudes, checks exact divisibility by 128, and checks
the claimed entry of the already verified profile list.

The affine row-update formula also gives a kernel-checked bound for a
partially specified row. A branch can be discarded when that bound is below
the target for every completion of its remaining signs.
The sign-tree checker proves that each successful tree covers all row
assignments, with each leaf either bounding the remaining choices or
verifying a full extension against the next table.
`NLA.AC12.refute_of_checkedTreeReplay` uses the executable bitmask version
of that bound with coefficients precomputed per parent. It uses the same
terminal cofactor check. The kernel checked the
first actual transition layer with its bits assigned in reverse order,
along with positive and negative controls for the two kinds of leaves.

The indexed replay stores rows as signed 24-bit coordinates in radix-encoded
integers and uses balanced lookup trees for representatives. Each successful
parent proof compares the actual retained extension with its indexed entry.
The final extension can check the eleven cofactor magnitudes directly against
the verified profile list. `NLA.AC12.refute_of_indexed_replay` proves the
original negative answer given all indexed transition and exclusion proofs.
The terminal sample proves coverage of all 1,024 sign assignments for one
recorded size-nine parent and verifies the exclusion of its single retained
profile. The sample also rejects an absent successor and a nondivisible
cofactor with the same truncated quotient as the supplied profile.

## 26 December 2026 replay

A fresh replay on macOS arm64 matched the published SHA-256
`9d4f210e19a5e0fbe3dd5475c17eddc4ed9680e4eb1d32cb5b37f021fae5fb8b`.
Lean excluded the target for all 34,099 terminal cofactor profiles in 134
kernel-checked batches. The original terminal sample and its rejection
controls also passed.

The new `shiftedValue_eq_packedValue` theorem checks a reader that extracts
coordinates with a bit shift and a mask. The `sparseDenseUpdate_sound`
theorem proves that comparisons for infeasible masks can be omitted when
the stored profile is zero there. Both use only the standard Lean axioms.

The indexed replay checks every transition from the normalized initial row
through suffix layer six. Its largest step checks 44,608 sign transitions
from the 697 size-five parents, yielding 12,335 size-six representatives.
The coverage theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

Two further samples use the shifted reader and recorded states from the
enumeration. `MiddleLayerSample.lean` checks coverage of all 128 sign
assignments for one size-six parent. `AdditionalTerminalSample.lean` checks
all 1,024 sign assignments for a different size-nine parent. The full
coverage certificates for layers seven through ten are still pending.
AC-12 remains **Solved**.

[Enumeration replay](verification/local-2026-12-26/enumeration.log) ·
[Terminal exclusions](verification/local-2026-12-26/exclusion.log) ·
[Original sample and controls](verification/local-2026-12-26/terminal-sample.log) ·
[Sparse comparison check](verification/local-2026-12-26/sparse-agreement.log) ·
[Additional samples](verification/local-2026-12-26/additional-samples.log) ·
[Indexed replay through layer six](verification/local-2026-12-26/indexed-through6.log)

## Reproduce

From this directory, run `lake exe cache get` and `lake build NLA`.
The project pins Lean 4.33.1, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474
and LeanCert at 621a43d7cf21f87872392a01e874f2f1dbddc926. The proof build
is separate from the reviewed `Challenge.lean`, which uses a placeholder
for the original target. The [Linux checkpoint workflow](../../../../.github/workflows/ac12-checkpoint.yml)
builds the support proofs and runs the indexed replay through layer three
and the terminal sample with its rejection controls.

Run the C++17 listing from Appendix A with arguments 11 and 2029568, as
described in the [catalog audit](../../../../arithmetic-and-complexity/AC-12/solution.md). Pass its profile output
to verification/replay_profiles.py within the built Lean environment.
The script checks the exact file hash, then generates and runs the bounded
kernel checks. The outputs below are local macOS checks with the pinned
Lean toolchain.

Run `lake env python3 verification/replay_early_layers.py` after building
`NLA.AC12.DenseCertificate` to check the initial layers with the same kernel.
Build `NLA.AC12.IndexedTerminal`, then use the following command to check
the joint proof through layer six. The full replay can take several hours.

```sh
lake env python3 verification/replay_indexed_early.py --through 6
```

The generated `IndexedThrough6.lean` has SHA-256
`b03b7517861019814a49da3e899650cc1a23432a8cef7cfbd83b6bdf6e97d6d9`.
To retain the source without replaying it, add `--generate-only --output DIR`.
Run `lake env lean verification/IndexedTerminalSample.lean` for the terminal
sample and its controls. To check the two additional
samples, build `NLA.AC12.SparseAgreement` and run

```sh
lake env lean verification/MiddleLayerSample.lean
lake env lean verification/AdditionalTerminalSample.lean
```

The generated through-five Lean source has SHA-256 `68696b22fe4edc25f148988a80318b6a2f5c23d2ea6d84b7e396ab3c10c945be`.

- [C++ enumeration replay](verification/local-2026-12-07/enumeration.log)
- [Lean kernel checks of the profile batches](verification/local-2026-12-07/terminal.log)
- [Transitive axiom checks for the proof modules](verification/local-2026-12-07/axioms.log)
- [Kernel trust and transitive axioms for the suffix modules](verification/local-2026-12-07/suffix-axioms.log)
- [Kernel trust and transitive axioms for the physical indexing and tail bound](verification/local-2026-12-07/triangular-axioms.log)
- [Kernel trust and transitive axioms for the replay and bitmask recurrence](verification/local-2026-12-07/dense-replay-axioms.log)
- [Kernel replay of the initial layers](verification/local-2026-12-07/early-replay.log)
- [Terminal and whole-replay checker kernel audit](verification/local-2026-12-07/dense-terminal-axioms.log)
- [Sign-tree replay and control checks](verification/local-2026-12-07/tree-replay-axioms.log)
- [Indexed replay through layer five](verification/local-2026-12-07/indexed-through5.log)
- [Indexed terminal sample and controls](verification/local-2026-12-07/indexed-terminal-sample.log)

The cofactor expansion adapts the construction used by Mathlib's determinant
expansion to the unsigned permanent.
