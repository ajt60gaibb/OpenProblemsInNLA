# Sparse matrix recovery from dense Gaussian probes on irregular masks

Nima Sahraneshinsamani · Version 2

[RA-25 manuscript](RA-25.pdf) · [LaTeX source](RA-25.tex) · [Interactive illustration](geometry.html) · [Earlier collection](https://github.com/snima/OpenProblemsInNLA/tree/f0083cdd21200b7ef3742fa86ecd36f1ac995b56/research/where-the-error-goes)

Theorem 1 gives two probe budgets. Sections 3 and 5 separate fresh randomness from reuse. Section 6 studies two noise patterns on one tree.

Download the directory and open `geometry.html` locally in a browser. The spatial view illustrates a low-dimensional example. The printed figures and proofs can be read independently.

Section 7 tests terminal errors along merged and separate chains. The supplement includes a four-stage path diagram. The chain order has at most two later neighbors, even in the forest control.

## Reproduction

Run `bash reproduce.sh` from this directory. The script runs [case checks](checks/), regenerates the [CSV data](data/) with [experiment.py](experiment.py) and [extra.py](extra.py), draws the [figures](figures/) with [figures.py](figures.py) and builds the paper twice for cross-references. It replaces the local generated files. The checks and numerical experiments do not establish the theorem. No independent review or formal verification is asserted.

The build uses Python 3.12, NumPy, SciPy, SymPy, mpmath, Matplotlib, Lato and pdfLaTeX with the Palatino and TeX Gyre Heros packages. Numerical results may vary with the platform and library versions.
