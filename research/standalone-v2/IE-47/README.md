# Orthogonality of BMGS-LTS with Householder panel factorizations

Nima Sahraneshinsamani · Version 2

[IE-47 manuscript](IE-47.pdf) · [LaTeX source](IE-47.tex) · [Interactive illustration](geometry.html) · [Earlier collection](https://github.com/snima/OpenProblemsInNLA/tree/f0083cdd21200b7ef3742fa86ecd36f1ac995b56/research/where-the-error-goes)

Theorem 1 specifies the implementation and the bound. Section 3 describes the panel kernel. Section 5 compares panel widths on paired inputs.

Download the directory and open `geometry.html` locally in a browser. The spatial view illustrates a low-dimensional example. The printed figures and proofs can be read independently.

Section 6 separates scalar arithmetic at four precisions from library tests. The interactive ellipse compares the lower bound with the actual minimum gain.

## Reproduction

Run `bash reproduce.sh` from this directory. The script runs [case checks](checks/), regenerates the [CSV data](data/) with [experiment.py](experiment.py) and [extra.py](extra.py), draws the [figures](figures/) with [figures.py](figures.py) and builds the paper twice for cross-references. It replaces the local generated files. The checks and numerical experiments do not establish the theorem. No independent review or formal verification is asserted.

The build uses Python 3.12, NumPy, SciPy, SymPy, mpmath, Matplotlib, Lato and pdfLaTeX with the Palatino and TeX Gyre Heros packages. Numerical results may vary with the platform and library versions.
