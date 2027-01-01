# Where the error goes

**Nima Sahraneshinsamani** · 1 January 2027 · Research manuscript

[Read the paper](article.pdf) · [LaTeX source](article.tex) · [Download the interactive surface](surface.html)

A quadratic can fit three distinct values of the inverse square exactly. What happens when there are four nodes and two almost coincide? Open the downloaded HTML file locally, select **Paper example**, then **Set x = y**. The first page of the paper shows the same surface. No network connection is needed.

## Three claims for review

| Target | Where to read | What to check |
|---|---|---|
| MF-38 | Theorem 1, pp. 2–5. Corollary 4, p. 12 | Degree-k transfer keeps both boundary terms. The comparator uses the full k-dimensional Krylov sequence, including cases of deficient dimension. |
| IE-47 | Theorem 2, pp. 6–7 | The solve is coercive before global orthogonality has been established. The outer Householder correction is identity. |
| RA-25 | Theorem 3, pp. 8–10 | The final correction uses frozen data and a fresh batch. The alternative path bound permits reusing a single batch. |

These are proposed paper proofs. They have not received independent review or Lean verification. The original targets are from [OpenProblemsInNLA](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/522f1c6e97f8c60788e293e93635dd418167b17a). See page 13 for the comparison with the earlier public notes by magna2645 in [issue 561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) and [issue 564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564). This work makes no claim of priority for the original affirmative answers.

## Reproduce the checks

Use Python 3 with NumPy, SciPy, SymPy and Matplotlib. The recorded run used versions 2.5.1, 1.18.0, 1.13.1 and 3.11.0 respectively. From this directory run

```sh
bash reproduce.sh
python3 figures.py
pdflatex -halt-on-error article.tex
pdflatex -halt-on-error article.tex
```

The first command regenerates the text logs in [results](results). Figure generation uses Lato. The PDF uses TeX Live with the Palatino and Helvetica packages. The vector figures are included, so rebuilding the paper alone does not require Python. Floating-point logs may vary by platform.

* [MF-38](checks/MF-38) includes rational checks of transfer, cofactor identities and common-root interpolation, plus binary32 trials with rational final evaluation. Eight runs broke down. They are explicitly marked in the log.
* [IE-47](checks/IE-47) includes exact block extraction tests and empirical QR diagnostics. Library QR and triangular kernels need not round identically to the operations analyzed in Theorem 2.
* [RA-25](checks/RA-25) includes path and parity checks and numerical estimators. In the layer experiment the correction uses the layer neighborhoods and exploratory widths. The depth-free example returns both the coarse and refined estimates. The single-collection diagnostic reads the first output only. These scripts illustrate the proof and do not benchmark query-optimal performance.

A successful run checks selected cases. The quantifiers and error models appear in the paper.
