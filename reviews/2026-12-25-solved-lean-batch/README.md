# Solved-problem Lean verification batch

TR-23, MI-16, MF-04 and MF-10 have complete checked resolutions in this
batch. MI-16 uses a finite algebraic prescription based on cylindrical
algebraic decomposition. MF-04 and MF-10 are approved replacements
with distinct targets settled by Zecheng Li's joint spectral radius
construction. The other rows record supporting work.

| Entry | Checked scope | Remaining obligation |
| --- | --- | --- |
| [TR-23](../../tensor-computations/TR-23/README.md#lean-proof-and-verification-evidence) | Exact full counterexample, with a fresh source build, transitive axiom check and compiled-solution replay | Full target verified |
| [MI-16](../../matrix-inequalities-and-norms/MI-16/README.md#lean-proof-and-verification-evidence) | Exact permanent maximum computed for every prescribed spectrum, with a source build and an exported-proof kernel replay | Full target verified |
| [MF-04](../../matrix-functions-and-stability/MF-04/README.md#lean-proof-and-verification-evidence) | Exact counterexample to finiteness for nonnegative rational families, with a fresh kernel replay | Full target verified |
| [MF-10](../../matrix-functions-and-stability/MF-10/README.md#lean-proof-and-verification-evidence) | Exact counterexample to rational-input algebraicity, with a fresh kernel replay | Full target verified |
| [AC-12](AC12.lean) | Inclusion-exclusion formula for the permanent, normalization of the last row, the exact signed witness with permanent 2,029,568, first-column expansion, and the terminal signed-sum equivalence | Prove in Lean that no order-eleven triangular-pattern sign matrix attains the witness value. The terminal cofactor profiles require a completeness proof for the pruned enumeration. |
| [AV-01](AV01.lean) | Uniqueness in each closed orthant under finiteness, the finite upper bound of 2^n, and occupancy of every orthant at the maximum | Prove the polytope criterion and build the rational LP decision procedure in the catalog's binary-time model. |
| [IV-05](IV05.lean) | LP feasibility and attainment under the inverse-M interval promise, with complementarity and exact coordinate endpoint bounds for the full real interval | Verify rational LP execution, encoding, and endpoint computations in the requested polynomial binary machine model. |

The three supporting files were run with Lean 4.35.0-rc4 against mathlib
`1f414401f69059aa7eead47b53ee40bd38455eeb`. The complete dependency revisions
are in the [pinned Lake manifest](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/f12e980c1fd85628549db6f8c2ff60e0f7a36424/scholz-conjecture/lean/lake-manifest.json).
The [replay log](supporting-replay.log) records the transitive axiom checks.

Run the following with the pinned toolchain from the directory containing
that project's Lake manifest. Replace the path with the directory
containing these three files.

```
lake exe cache get Mathlib
lake env lean -Ddebug.skipKernelTC=false -DwarningAsError=true /path/to/AC12.lean
lake env lean -Ddebug.skipKernelTC=false -DwarningAsError=true /path/to/AV01.lean
lake env lean -Ddebug.skipKernelTC=false -DwarningAsError=true /path/to/IV05.lean
```

The mathematical sources are OpenBMB's
[AC-12 counterexample](https://hexagonmath.org/2611.00424v1) and Matthew J.
Colbrook's [AV-01 proof](../../references/colbrook-intervals-2026-09-11/manuscripts/AV-01.pdf)
and [IV-05 proof](../../references/colbrook-intervals-2026-09-11/manuscripts/IV-05.pdf).
The supporting Lean arguments were authored with Codex.
