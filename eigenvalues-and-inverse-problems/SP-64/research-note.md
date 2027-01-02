# SP-64 — Nonresonance for a circular potential

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For the Dirichlet tridiagonal with diagonal $`V(j/N)=-i\exp(3\pi i j/(2N))`$ and two constant neighboring diagonals $`\alpha>0`$, can distinct admissible switching histories in the sense of Shapiro, Definition 10.1 and Theorem 10.6, have equal action costs throughout any nonempty open energy set? Prove exclusion for all $`\alpha`$ or construct a persistent tie.

**Source.** Shapiro (2026), Corollary 10.16 and §11. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

## Proposed solution

The action costs of distinct admissible histories cannot agree on an open set, for any $`\alpha>0`$. We use [Shapiro, Definitions 10.1 and 10.3, Lemma 10.5 and Theorem 10.6](https://arxiv.org/html/2611.09301v2#S10). The argument concerns the nonresonance hypothesis alone.

**Differentiating the action.** Write $`\beta=3\pi/2`$, $`V(z)=-i e^{i\beta z}`$ and $`w_\pm=E\mp2\alpha`$. If two costs agree on an open chart, shrink it to a disk avoiding the exceptional curves of §10.1, the real axis and the finitely many branch values used below. Let $`x_1,\ldots,x_m`$ in increasing order be the crossings of $`V([0,1])`$ with the interior of the horizontal segment $`S=[w_+,w_-]`$. Set $`x_0=0`$, $`x_{m+1}=1`$.

Take the continuous momentum $`2\alpha\cos p=E-V`$ along the interval. On $`I_j=(x_j,x_{j+1})`$ choose $`\epsilon_j\in\{1,-1\}`$ so $`e^{i\epsilon_jp}`$ is the dominant or recessive root according to the letter $`D`$ or $`R`$ of the history $`H`$. There are no consecutive $`R`$ letters. The sign changes precisely at $`DD`$ pairs. At such a crossing $`k`$ lift the segment from $`V(x_k)`$ to the chosen admissible end $`w_t`$ by the local inverse of $`V`$. Denote this path by $`\Gamma_{k,t}`$, its endpoint by $`x_{k,t}`$ and the final momentum by $`p_{k,t}\in\pi\mathbb Z`$. Admissibility means that the path meets the real axis only at its start.

By equation (10.1) and Lemma 10.5, the function

```math
\Phi_H=i\sum_j\epsilon_j\int_{I_j}p\,dz
+2i\sum_{k:\,DD}\epsilon_{k-1}
\left(\int_{\Gamma_{k,t}}p\,dz-p_{k,t}x_{k,t}\right)
```

is holomorphic and has real part $`\sum_j\int_{I_j}|\mathop{\mathrm{Im}}\nolimits p|\,dx-2c(H)`$. Equal costs throughout the disk thus give equal derivatives. The moving crossing terms in differentiation cancel between the two sums. The moving endpoint term cancels against the subtracted term since $`p_{k,t}`$ is locally constant. The remaining derivative is integrable at each simple turning point, as is also seen by using a square root coordinate there.

Put $`v=V(z)`$. On a selected sheet write $`\zeta=e^{i\epsilon_jp}`$ and $`Y=\alpha(\zeta-\zeta^{-1})`$. Then

```math
v=E-\alpha(\zeta+\zeta^{-1}),\qquad
\partial_E\log\zeta=1/Y\quad(v\ \text{fixed}).
```

Let $`\gamma_H`$ follow the circular arc on the chosen sheets, inserting at each $`DD`$ a trip to the chosen end of $`S`$ and back on the opposite sheet. The two legs contribute equally since $`Y`$ changes sign. As $`dz=dv/(i\beta v)`$,

```math
i\beta\Phi_H'(E)=\int_{\gamma_H}\omega,\qquad
\omega=\frac{dv}{vY}=\frac{d\zeta}{\alpha\zeta^2-E\zeta+\alpha}.
```

**Recovering the endpoint sheets.** Choose $`\Delta^2=E^2-4\alpha^2`$ locally, put $`r_\pm=(E\pm\Delta)/(2\alpha)`$ and let $`R(\zeta)=(\zeta-r_+)/(\zeta-r_-)`$. Since $`\Delta\omega=d\log R`$, equal derivatives imply equality of

```math
Q_H=R(\zeta_{\rm end})/R(\zeta_{\rm start}).
```

Both factors are finite and nonzero because the endpoints $`v=-i,-1`$ are nonzero. If only one sheet differs this contradicts injectivity of $`R`$. If both differ, $`R(1/\zeta)=r_+^2/R(\zeta)`$ gives $`Q_H^2=1`$. Continue this locally constant algebraic expression around $`E=-i+2\alpha`$ alone. This simple branch value of the starting root is distinct from the end branch values $`-1\pm2\alpha`$ and from $`\pm2\alpha`$. Only the starting root changes sheet, again contradicting injectivity. This continuation uses only the endpoint expression, so the history need not stay admissible along the loop.

**Distinguishing the remaining paths.** We now know both endpoint letters. There are at most two crossings. On either continuous sheet above the interior of $`S`$,

```math
J=\int_{w_+}^{w_-}\omega
=\frac1{\pm i}\int_{-2\alpha}^{2\alpha}
\frac{du}{(E+u)\sqrt{4\alpha^2-u^2}}\ne0,
```

because $`\mathop{\mathrm{Im}}\nolimits(1/(E+u))`$ has constant strict sign. With no crossing the history is fixed. At one crossing the only possible ambiguity is a $`DD`$ with different choices of end, giving integrals differing by $`\pm2J`$.

With two crossings the arc meets the upper half-circle first at the right point $`a`$ and then at the left point $`b`$, with horizontal order $`w_+,b,a,w_-`$. The inverse has imaginary part $`-\log|v|/\beta`$. Hence a switch passing through the other intersection is inadmissible. Only the right end is possible at $`a`$ and the left end at $`b`$. The only distinct words left with the same endpoint letters are $`DDD`$ and $`DRD`$.

Use the middle sheet of $`DRD`$ for the following integrals. The middle arc and the outgoing leg at $`b`$ in $`DDD`$ use the opposite sheet. Subtracting the integral for $`DRD`$ from that for $`DDD`$ gives

```math
2\left(\int_a^{w_-}\omega-\int_{a\to b\ {\rm along\ the\ arc}}\omega
-\int_b^{w_+}\omega\right).
```

The circular cap between the arc and chord contains neither zero nor a branch point. Replacing the arc by the chord gives $`2J\ne0`$, a final contradiction.
