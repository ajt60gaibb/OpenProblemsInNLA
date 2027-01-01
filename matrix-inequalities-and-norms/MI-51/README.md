# MI-51 — Optimal commuting dilation of a pair

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The two dilations must use a common embedding even for highly noncommuting inputs. A matching extremal pair would calibrate simultaneous normal representations of contractions.

## Problem statement

What is the smallest $`c`$ such that every pair of complex contraction matrices $`A,B`$ can be represented as $`A=cV^*UV`$ and $`B=cV^*WV`$ for an isometry $`V`$ into a larger Hilbert space and commuting unitaries $`U,W`$?

## Relevance

This constant quantifies how much scaling is needed to represent two arbitrary operators in a common spectral model.

## References and status check

Gerhold et al. (2020), Problem 1.1, pair case. [*Dilations of unitary tuples*](https://arxiv.org/abs/2006.01869).

A December preprint [arXiv 2612.30405](https://arxiv.org/abs/2612.30405) gives the upper bound $`\pi/2`$ and reports a lower bound above 1.5438. Optimality of its averaging method leaves the universal constant open.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A strict improvement on the half-angle bound

The note proposes to sharpen the upper bound to $`\frac{\pi}{2}(1-1859/361836)`$. By [Dhang and Mukherjee, Proposition 2.13](https://arxiv.org/pdf/2612.30405), after maximizing over the two contractions the dual objective is $`T=\|X\|_1+\|Y\|_1`$ with trace norms, subject to $`\mathrm{tr}H=1`$ and $`H\succeq\mathrm{Re}(u(X+zY))`$ for all unit phases $`u,z`$. For fixed $`z`$ set $`C=X+zY`$. Matrix Fejér–Riesz factorization gives $`C=PQ^*`$ and $`PP^*+QQ^*=2H`$.

Write $`X=U|X|`$, $`Y=V|Y|`$ with unitary polar factors, $`D=U^*V`$, $`E=VU^*`$ and $`W=U f(zD)`$ with $`f(e^{it})=e^{it/2}`$ on $`-\pi< t<\pi`$. Averaging over the circle gives a quantitative form of the half-angle estimate,

```math
d=1-2T/\pi=\frac12\int\|P-WQ\|_F^2.
```

The integrand equals $`1-\mathrm{Re}\,\mathrm{tr}(CW^*)`$ after including the factor $`1/2`$, independent of factor choice. Hence any strict improvement reduces to a positive lower bound for this mean defect.

The proposed refinement uses Fourier modes through order two of $`WC^*+C^*W`$ and the intertwining identity $`WD=EW`$. With $`F=D+E`$, $`y=\mathrm{tr}((F^*F+FF^*)H)/2`$, the key estimate to check is

```math
4(1-d)+2y\le60\theta d+4\sqrt{d(a+cy)},\quad
a=450(1-\theta)^2,\quad c=76+450\theta
```

for $`0\le\theta\le1`$. If this holds, applying $`2\sqrt{d(a+cy)}\le cd+a/c+y`$ gives $`d\ge(2-a/c)/(78+480\theta)`$. Setting $`\theta=4/9`$ yields the stated improvement. The Fourier estimate requires independent review, and the sharp value remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-51 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
