# TR-23 independent proof and attribution review

OpenAI Codex, 25 December 2026, in an AI review session separate from the proof
implementation. Verdict for the pinned implementation: approve.

## Scope and checks

- All 81 input hashes in the existing [Linux Comparator receipt](../lean/verification/linux-2026-12-08/result.json)
  match the proof package at [the reviewed revision](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/4c27ada36a9d310382b8ee36a3dc558ab44a8962/tensor-computations/TR-23/lean).
  The archived job reports kernel verification and rejects proof holes and
  native-execution axioms in its controls. The promotion updates the project
  README and formalization metadata. The proof source, dependencies and
  Comparator inputs are byte-identical to the archived ones.
- The fresh local replay used the release build of Lean 4.33.1 on Apple silicon
  and the recorded Mathlib cache. It rebuilt the proof project, printed the
  target's transitive axioms, and replayed the compiled Solution module with
  `leanchecker`. The dependency list is exactly `propext`,
  `Classical.choice` and `Quot.sound`.
- `NLA.TR23.Target` defines the exact grouped four-mode powers, the limit of
  rank roots, and the full complex sublevel in format (3,3,3,2). Its strict
  relative inclusions and cover give a counterexample to the original universal
  question. The conclusion requires existence of the root limit for every
  tensor in that format, so the cover does not discard points with an undefined
  limit.
- The rank-limit argument proves the least attained rank and convergence.
  `PowerMinor` supplies the necessary rank implications for every sublevel
  member. `AlgebraicCover` then gives the two proper relatively closed pieces.
  `Solution` obtains the first witness's actual four-mode rank bound through
  `TargetBridge` from the Fourier exchange and coordinate matching. It uses the
  explicit second witness for the other strict inclusion.
- The original mathematical counterexample and finite exchange are credited to
  Wenqi Zhu, Qiyuan Chen and Ping Nie. The retained MIT license and
  [source-provenance record](../lean/reviews/SOURCE_PROVENANCE.md) identify the
  copied files and the four tactic-name substitutions for Lean 4.33.1. The
  imported TR-28 components retain their authorship and license.

The local replay used Lean's kernel. The isolated Linux Comparator evidence
comes from the linked archived run. This review does not constitute human peer
review. The counterexample discharges the universal question through its
complex order-four instance. The separate order-three question is open.
