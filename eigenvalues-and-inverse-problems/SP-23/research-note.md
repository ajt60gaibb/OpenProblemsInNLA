# SP-23 — Wishart perturbations of a definite pencil

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For Hermitian $`A,B`$ of norm at most one with Crawford number $`\gamma=\min_{\|x\|=1}|x^*(A+iB)x|>0`$, assume the closest numerical-range point lies in the first quadrant. Do independent normalized complex Wishart perturbations of scale $`\delta`$ to both coefficients yield, with high probability, separated generalized eigenvalues in disjoint pseudospectral components at a tolerance polynomial in $`\delta\gamma/n`$?

**Source.** Demmel, Dumitriu & Schneider (2025), §3 before Remark 3.14, §6 item 1. [*Structured Divide-and-Conquer for the Definite Generalized Eigenvalue Problem*](https://arxiv.org/abs/2505.21917).

## Proposed solution

Yes for independent square standard complex Gaussian matrices $`G_1,G_2`$ with unit entry variance. Add $`\delta G_jG_j^*/n`$ to the two coefficients and denote the results by $`\widehat A,\widehat B`$. Assume $`0<\delta<1`$.

**Interval counts.** For any fixed real angle $`\theta`$ put $`D=\widehat A\cos\theta-\widehat B\sin\theta`$. If $`N`$ counts eigenvalues of $`D`$ in an interval $`I`$ and $`L=\sqrt2 n/\delta`$, then

```math
\mathbb E N\le nL|I|,\qquad
\mathbb E N(N-1)\le n(n-1)L^2|I|^2 .
```

Use the Gaussian matrix whose coefficient has larger modulus. Condition on the other matrix, all rows except row $`i`$, and the projection of that row onto the others. Its residual squared norm is an independent mean-one exponential since the complement has complex dimension one. Only the $`ii`$ entry of $`D`$ varies, with conditional density at most $`L`$.

For a fixed Hermitian $`B_0`$, the integral over all real $`t`$ of the $`ii`$ entry of the spectral projector of $`B_0+t e_i e_i^*`$ on $`I`$ is at most $`|I|`$. Indeed the diagonal resolvent at $`z`$ in the upper half-plane is $`(t-a(z))^{-1}`$ with $`\Im a(z)>0`$ by the Schur complement. Its imaginary part integrates to $`\pi`$ in $`t`$. Integrate over a slightly enlarged interval in $`\Re z`$, let $`\Im z`$ decrease to zero using Fatou's lemma, and shrink the enlargement. Summing the conditional bounds proves the first estimate, also for any principal submatrix using its size in the prefactor. By interlacing, $`N-1`$ is at most the count for the minor deleting $`i`$. Multiply this inequality by the $`ii`$ entry of the spectral projector and sum over $`i`$. Each minor is fixed under its corresponding conditioning, so another use of the first estimate proves the second.

**Separation.** Write the closest numerical-range point as $`\gamma(u+iv)`$ with $`u,v\ge0`$ and $`u^2+v^2=1`$. The supporting line and positivity of the perturbations give $`H=u\widehat A+v\widehat B\succeq\gamma I`$. Congruence by $`H^{-1/2}`$ yields commuting Hermitian matrices, with joint diagonal pairs $`(a_i,b_i)`$ of length at least one.

Given $`0<\eta<1/4`$, take

```math
M=1+2n/\eta,\qquad \kappa=\eta\delta/(2n^2),\qquad
h=\frac{\eta\delta^2\gamma^2}{1024n^4M^4}.
```

Except with probability $`2\eta`$ both coefficient norms are at most $`M`$ and the least singular value of $`\widehat B`$ exceeds $`\kappa`$. Use Markov on the two normalized Wishart traces of combined expectation $`2n`$ and the first interval bound at $`\theta=\pi/2`$ with density bound $`n/\delta`$.

On this event the eigenangles $`\arctan(a_i/b_i)`$ modulo $`\pi`$ are defined. If two have distance at most $`h`$, a point of a fixed mesh of at most $`5/h`$ angles lies within $`2h`$ of both. At this point two of the diagonal combinations $`a_i\cos\theta-b_i\sin\theta`$ have modulus at most $`2h\sqrt2 M/\gamma`$. Undoing the congruence multiplies the corresponding singular-value upper bound by at most $`\|H\|\le\sqrt2 M`$. Thus $`D`$ has two eigenvalues of modulus at most $`4M^2h/\gamma`$. The unconditional second interval bound summed over the mesh gives failure probability at most $`320n^4 M^4h/(\delta^2\gamma^2)\le\eta`$.

The eigenvalues $`\lambda_i=a_i/b_i`$ therefore have pairwise chordal distance at least $`2h/\pi`$. Moreover for complex $`z`$,

```math
\frac{\sigma_{\min}(\widehat A-z\widehat B)}{\sqrt{1+|z|^2}}
\ge \gamma\min_i\frac{|z-\lambda_i|}{\sqrt{1+|z|^2}\sqrt{1+|\lambda_i|^2}} .
```

Perturbations of either coefficient of norm at most $`\varepsilon=\min(\kappa/2,\gamma h/16)`$ can thus place roots only in disjoint chordal balls of radii $`\sqrt2\varepsilon/\gamma`$. Scaling any perturbation continuously from zero preserves invertibility of the second coefficient. Each ball retains one root, which connects continuously to its original eigenvalue. This argument also applies to Hermitian perturbations only. Taking $`\eta=1/(10n)`$ gives high probability and a tolerance bounded below by a constant times $`(\delta\gamma/n)^{14}`$.
