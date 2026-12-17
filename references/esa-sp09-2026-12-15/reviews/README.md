# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument; this folder is the
answer. Each report gives its verdict first, then what was read with its SHA-256, who read it, what was checked and
how, and what was not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Reader test 1](2026-12-15-reader-1.md), 12-15 | first revision (`f59be8ac…`) | correct; 11 derivations requested, all written out |
| [Reader test 2](2026-12-15-reader-2.md), 12-15 | second revision (`035f3ab0…`) | correct; 3 inferences requested, all written out |
| [Reader test 3](2026-12-15-reader-3.md), 12-15 | third revision (`fb3aad12…`) | correct; nothing requested; changes C1–C24 and the Context paragraph checked |

Each test was a fresh GPT 6.1 Sol reader working from a frozen copy, with no part in writing the text. No human has
reviewed any revision.

Since reader test 3 the paper has changed only in its AI disclosure and model names, after the Comparator run; the
mathematics is unchanged ([disclosure-amendment.json](disclosure-amendment.json)).

The audited revisions are kept byte for byte in `revisions/reader-{1,2,3}/`, each with a `manifest.json` giving the
SHA-256 of every file the reader received: TeX, PDF, bibliography, style, figure, change list and certificate. These
copies keep the disclosure each reader saw.

Supporting files: the readers' detailed findings and checks (`2026-12-15-reader-2-*.md`,
`2026-12-15-reader-3-checks.md`, `reader-1-details-*.md`), reader 1's arithmetic scripts (`reader-1-*.py`), and the
map from each requested derivation to its change in `paper/changes.md` ([repairs.md](repairs.md)).
