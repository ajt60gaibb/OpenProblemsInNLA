# Finite-precision Lanczos approximation of inverse powers on the full Krylov space

Nima Sahraneshinsamani · Version 2

[MF-38 manuscript](MF-38.pdf) · [LaTeX source](MF-38.tex) · [Interactive illustration](surface.html) · [Earlier collection](https://github.com/snima/OpenProblemsInNLA/tree/f0083cdd21200b7ef3742fa86ecd36f1ac995b56/research/where-the-error-goes)

Theorem 1 compares with the full Krylov space. Section 4 retains the two boundary terms. Section 7 compares the computed error and the optimum as eigenvalues coalesce.

Download the directory and open `surface.html` locally in a browser. The spatial view illustrates a low-dimensional example. The printed figures and proofs can be read independently.

Section 8 distinguishes errors normal and tangential to the Krylov space. The new data include the exact-fit control and the interactive surface links to a moving slice and a binary-gap control.

## Reproduction

Run `bash reproduce.sh` from this directory. The script runs [case checks](checks/), regenerates the [CSV data](data/) with [experiment.py](experiment.py) and [extra.py](extra.py), draws the [figures](figures/) with [figures.py](figures.py) and builds the paper twice for cross-references. It replaces the local generated files. The checks and numerical experiments do not establish the theorem. No independent review or formal verification is asserted.

The build uses Python 3.12, NumPy, SciPy, SymPy, mpmath, Matplotlib, Lato and pdfLaTeX with the Palatino and TeX Gyre Heros packages. Numerical results may vary with the platform and library versions.
