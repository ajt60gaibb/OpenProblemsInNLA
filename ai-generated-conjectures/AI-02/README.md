# AI-02 — How large can a Lyapunov determinant be?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

For $`\dot x=-Ax+Bu`$, the infinite-horizon unit-energy reachable ellipsoid has volume proportional to $`\sqrt{\det X}`$. Specifying its total squared axis length still allows it to be almost flat. The question asks whether mixing modes across actuators can buy more volume. A positive answer would replace a continuous optimization over $`nr`$ variables by sorting the modes and cycling through the inputs. It would also quantify the volume lost when $`r+1`$ decay rates nearly coincide. Physical restrictions on actuator locations would be an additional constraint.

## Proposed problem

Let $`0< a_1<\cdots< a_n`$, $`A=\mathop{\mathrm{diag}}\nolimits(a_1,\dots,a_n)`$, and $`1\le r\le n`$. For real $`B`$ of size $`n\times r`$, let $`X`$ solve $`AX+XA=BB^T`$.

**Conjecture.** The maximum is given by

```math
\max_{B:\,\mathop{\mathrm{tr}}\nolimits X=n}\det X =
\prod_{\substack{1\le i< j\le n\\r\mid(j-i)}}\left(\frac{a_j-a_i}{a_j+a_i}\right)^2 .
```

Setting row $`i`$ of $`B`$ to $`\sqrt{2a_i}\,e_{1+((i-1)\bmod r)}^T`$ attains the product. Can unrestricted directions do better with three inputs and six modes?

## Why cycling gives the proposed value

Write $`B_{i,:}=\sqrt{2a_i}\,d_i u_i^T`$ with $`d_i\ge0`$ and unit vectors $`u_i\in\mathbb R^r`$. The controllability Gramian satisfies

```math
H_{ij}=\frac{2\sqrt{a_i a_j}}{a_i+a_j},\qquad
X_{ij}=d_i d_j H_{ij}\langle u_i,u_j\rangle,\qquad
\sum_i d_i^2=n.
```

The determinant picks up a factor $`\prod_i d_i^2\le1`$, so we can take every $`d_i=1`$. With seven modes and three inputs, cycling assigns modes $`1,4,7`$ to the first input, $`2,5`$ to the second and $`3,6`$ to the third. Grouping the modes by input makes $`X`$ block diagonal. Cauchy's determinant identity on each block gives exactly the five within-group factors in this case. In general the same calculation gives the proposed product, with an empty product equal to one.

## Evidence and a first test

Six optimization starts on each of 300 spectra of orders 5 through 30 produced no improvement exceeding $`10^{-8}`$ in log determinant. The tests included geometric progressions, random logarithmic gaps and clusters. In every case the best of three unrestricted random starts came within $`10^{-6}`$ of the prediction.

For three inputs and six modes, varying any two groups of directions in their common coordinate plane reduces to the two-input problem. A counterexample would have to do more, for instance by coordinating changes across all three inputs.

**Supporting argument.** [The cyclic assignment, special cases and local optimality](cycling.md).

## Related work

See [Penzl](https://doi.org/10.1016/S0167-6911%2800%2900010-4) and [Townsend and Wilber, §4.1](https://doi.org/10.1016/j.laa.2018.02.025).

<!-- navigation -->
[← AI-01](../AI-01/README.md) · [All AI-generated conjectures](../README.md) · [AI-03 →](../AI-03/README.md)
<!-- /navigation -->
