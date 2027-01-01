# FR-14 — Isolated circulant complex Hadamards outside the root-of-unity classes

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix designs  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A construction must certify isolation against all unitary phase deformations and also rule out equivalence to any finite phase alphabet. This would identify rigid Fourier-diagonalizable designs in every large dimension.

## Problem statement

For each $`n>6`$, does some circulant $`H`$ with unimodular entries and $`HH^*=nI`$ lie in an isolated equivalence class of complex Hadamards containing no matrix of roots of unity? Equivalence allows row and column phases and permutations.

## Relevance

This asks whether the Fourier-diagonalizable class always contains solutions rigid under arbitrary small Hadamard deformations.

## References and status check

Bruzda (2022), Conjecture 2 and Eq. (5.16). [*Block-Circulant Complex Hadamard Matrices*](https://arxiv.org/abs/2204.11727).

**Editorial formulation.** The author reports numerical experiments through order 64. Numerical isolation and a finite catalogue do not yield an all-order construction.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Rigidity of Björck matrices in prime order

The proposed prime-order result for $`p>5`$ uses G. Björck’s sequences (1990, *Recent Advances in Fourier Analysis and Its Applications*, pp. 131–140, see also [Zhou, §3](https://arxiv.org/pdf/2608.06335#page=7)). With $`\chi`$ the quadratic character extended by zero, $`\delta`$ the origin indicator and $`g=\sum_j\chi(j)e^{2\pi i j/p}`$, take

```math
h_j=\begin{cases}
c+(1-c)\delta_j+i\sqrt{1-c^2}\chi(j),\quad c=(1+g)^{-1},&p\equiv1\pmod4,\\
(1-g(\chi(j)+\delta_j))/(1-g),&p\equiv3\pmod4.
\end{cases}
```

For $`H_{ij}=h_{j-i}`$, a phase-invariant cross ratio is $`1/(h_jh_{-j})`$. In the first case with $`\chi(j)=1`$, a root-of-unity ratio would make $`2c`$ an algebraic integer, impossible since its field norm is $`4/(1-p)`$. In the second case the ratio plus its reciprocal is the noninteger rational $`-2+4/(1+p)`$. This excludes equivalence to a matrix of roots of unity.

The main rigidity test allows arbitrary entry phase variations $`X`$, including noncirculant ones. For $`F_{rk}=e^{2\pi i rk/p}`$ and $`b=Fh`$, Fourier decomposition into modes $`X_{i,i+k}=e^{2\pi i si/p}x_k`$ turns linearized row orthogonality into

```math
(E-D_sR_s)y=0,\quad E=F\mathrm{diag}(h^2)F^{-1},\quad y=F(\bar h x),
\quad D_s(r)=b_rb_{r+s}/p,\quad R_sy(r)=y(-r-s).
```

The note proposes nullity one for $`s=0`$ and two otherwise. Its key reduction uses $`C_{rj}=\chi(r-j)`$ and $`m=(p-1)/2`$. Modulo $`p`$, $`C`$ kills monomials below degree $`m`$ and sends $`r^j`$ to $`(-1)^{m+1}\binom jm r^{j-m}`$ for $`m\le j\le2m`$, by finite-field power summation. For $`p\equiv1`$ the argument separates reflection parities and tests injectivity by evaluation at zero. For $`p\equiv3`$ it reduces the Schur complement on odd functions after division by $`g`$. The proposed nullities leave precisely the $`2p-1`$ row and column phases, so the inverse function theorem would yield isolation after fixing those phases. The rank estimates concern prime orders only.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-14 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
