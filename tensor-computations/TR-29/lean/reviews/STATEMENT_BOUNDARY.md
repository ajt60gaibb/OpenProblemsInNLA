# TR-29 independent statement checks

Two independent AI-agent statement-only reviews on 7 December 2026 approved
the exact frozen original, coordinate Target and Challenge boundary. The
reviews followed development of the proof and evaluated the statement on
its own. The coordinate model had already been committed in `2e2374e43`
before the exact matching lower bound was implemented.

| Frozen input | SHA-256 |
| --- | --- |
| `ORIGINAL.md` | `126c3fa4b7726b76dbc028689ce5b7f59911aa148c2ee8a02b69e65f934be555` |
| `NLA/TR29/Target.lean` | `204013142140fe19453dcecda57f07692235d41817ec9f3e936de40310593752` |
| `Challenge.lean` | `a7e3dfde757eb9aa455cdc68c8e82626b34453d38eec672172282a4fe635339b` |
| `comparator.json` | `a93055a8567b8042cce291f2e268544a9e6840a49c4006fafecac0f9be89bce5` |

The frozen statement treats every complex vector independently for each
term and fixed block, while enforcing equality across all ordered basis
coordinates. Its lower-bound quantifier covers every decomposition of
every length. The proof export has the exact Challenge type.
