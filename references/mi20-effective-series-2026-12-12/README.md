# Sharp Lee constants for matrix sums in the subquadratic range

**Marcio Díaz** · [Space Research AI](https://spaceresearch.ai) · 12 December 2026

[Preprint](MI20-Whitepaper.pdf) · [LaTeX source](manuscript/MI20.tex) · [MI-20](../../matrix-inequalities-and-norms/MI-20/README.md#problem-statement) · [Lean statement](lean/StatementCheck.lean) · [Verification](verification/README.md)

## Result

Theorem 1 gives a series of finite sums for the least coefficient in the Schatten norm inequality for every integer $`m\ge 2`$ and real $`1< p<2`$ over all finite complex square matrices. The main step controls the error caused by limiting the matrix order. Write $`c_N`$ for the optimum at order $`N`$. For $`N\ge2`$,

```math
0\le C_p(m)^p-c_N^p\le \frac{10^{12}m^2}{\log N}.
```

Section 1.1 specifies $`T_j`$ using only $`m,p,j`$. The series is absolutely convergent and the partial sum with $`j`$ differences is exactly $`T_j`$.

```math
C_p(m)=T_0+\sum_{j=0}^{\infty}(T_{j+1}-T_j),
\qquad 0\le C_p(m)-T_j\le 3\cdot2^{-j-2}.
```

The explicit order bound makes the error guarantee possible, at a very high computational cost. This approach leaves the special spectral formulas and extremizer questions in [PR 401](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/401) separate.

## Review guide

1. Compare [the transcription](lean/StatementCheck.lean) with the original problem and §1.1. It defines the supremum, the grid and the series directly using the original matrix operations. The proof of `CheckMI20.check` applies `Lee.solution`.
2. Inspect [the main declarations](lean/Lee.lean) and [the order bound](lean/Lee/Unrestricted.lean). The four local arguments are supplied in `Lee.Cert.traceExtension`. The separate conditional symmetric-grid formula in `Lee/Paper.lean` is outside this proof.
3. Follow [the mathematical guide](lean/Proof.md) and [the weighted approximation argument](lean/Weighted.md) for links between steps and modules. Appendix A of the preprint gives the verification commands.
4. See [the dated build and axiom records](verification/README.md) and the independent post-implementation AI reviews of [statement fidelity](reviews/statement.md), [proof dependencies](reviews/proof.md) and [reuse and attribution](reviews/reuse.md).

## Reproduction and credits

The [pinned proof source](https://github.com/spaceresearchai/OpenProblemsInNLA/tree/d35024e4b65b46294749c8af1295e0869a22bb18/references/mi20-effective-series-2026-12-12/lean) is a standalone Lean 4.36.0 project. The [existing catalog project](../../matrix-inequalities-and-norms/MI-20/lean/README.md) retains its own version and verification history. The new project includes the earlier definitions and interpolation development by Marcio Diaz (Space AI) with its [license](lean/LICENSE) and source credits. Its proof scripts have been adapted for Mathlib v4.36.0. See [project notes](lean/README.md) for the exact scope.

The preprint and new Lean development were prepared with OpenAI Codex assistance. The reviews are informal AI assessments. The submission is offered for independent evaluation and requests no change to the catalog status.

To typeset the preprint, run `tectonic MI20.tex` in [manuscript](manuscript/). The vector figures are included. The optional [figure generator](manuscript/figures.py) uses Python 3 and ReportLab.
