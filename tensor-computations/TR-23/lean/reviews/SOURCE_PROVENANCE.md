# TR-23 source provenance

The mathematical counterexample and the finite exchange are from Wenqi
Zhu, Qiyuan Chen and Ping Nie's Theorem 1.1. The pinned paper has SHA-256
`be5bb7d6f6344415bb7fa5d359726f2b51bbd2aa6f971d99255285e15b4c17e3`.
The project retains the authors' finite Lean geometry, Fourier exchange
and ten-term Coppersmith–Winograd coefficient proofs under their
upstream MIT notice.
[Pinned upstream revision](https://github.com/erenup/asymptotic-rank-sublevels/tree/5e35de12ef4addb8ea26486e365de00146efdfce).
[Retained license](../TR23/LICENSE).

Every copied TR-23 Lean source matches the pinned version byte for byte
except `TR23/ExchangePermutation.lean`. Two uses each of `ite_eq_left`
and `ite_eq_right` become `if_pos` and `if_neg`, respectively, for the
catalog's pinned Lean 4.33.1. The theorem statements, data and identities
are identical.

The C18 proof reuses four unchanged modules under [NLA/TR28/](../NLA/TR28)
and five unchanged MIT modules under [TR28/](../TR28). Those nine
sources match catalog commit
`a80a92e75fe1cc51c038c1cc9e572ef7860f09eb`. The MIT modules come from
Zhu, Liu, Zou and Nie's pinned Dicke tensor companion repository. The
TR-28 and TR-23 projects each compile with their own local sources and
pinned dependencies.
[TR-28 catalog proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/tensor-computations/TR-28/lean).
[TR-28 upstream license](../TR28/LICENSE).

The new Lean proof development and local checks used OpenAI Codex.
The auxiliary matching, batching argument, and original-boundary
reviews are documented in the proof and review files.
