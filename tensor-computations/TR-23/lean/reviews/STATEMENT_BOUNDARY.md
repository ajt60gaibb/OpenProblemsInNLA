# TR-23 independent statement reviews

Two independent OpenAI Codex reviewers approved the frozen statement
in `1c25771b3dc7b171f09072019bf3ad8a0d3856ae` before the new proof
bodies were written. Both checked the published original independently,
then checked the formal boundary against Theorem 1.1 and Section 5 of
the authors' pinned paper. The second reviewer also rebuilt the exact
Target and Challenge with Lean 4.33.1.

| Input | SHA-256 |
| --- | --- |
| `ORIGINAL.md` | `a51c680bd3a0efd01de8e651b123c51488facc22e6288898f4af1f99f929a0cc` |
| `NUMERICAL_TARGETS.md` | `202ff75405e82ea55b7d6c42379cc0f69a46c9de8d3e0a2e802e7493e907e87e` |
| `Target.lean` | `1f277125b1616226249a7e667d70902ac0ad89f0c49ab3858750e18832380f9d` |
| `Challenge.lean` | `91e1b57c1f27747e01deb83d60c23bd04a2a9585641e711a07c482a7a2f6b1ed` |
| `comparator.json` | `26bf00e24e8def230b62cfdb5668b32ed22508304392dac679940cd6942be88f` |
| Primary PDF | `be5bb7d6f6344415bb7fa5d359726f2b51bbd2aa6f971d99255285e15b4c17e3` |

The reviewers approved the actual least complex rank in each of the four
ordered modes, the full word basis for each grouped mode of every positive
power, and existence of the root limit for all tensors, including zero.
Both confirmed that the real cutoff and the two proper relatively
Zariski-closed pieces cover the entire sublevel in the original ambient
space. This supplies an admissible counterexample to the universal
irreducibility assertion.
[Source theorem](https://github.com/erenup/asymptotic-rank-sublevels/blob/5e35de12ef4addb8ea26486e365de00146efdfce/paper/main.pdf).
