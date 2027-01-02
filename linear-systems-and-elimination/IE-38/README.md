# IE-38 — Can long weights be amortized in weighted regression?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A single long weight can enter every normal-equation coefficient. An exact algorithm that avoids this replication would improve the arithmetic of weighted regression and repeated reweighting.

## Problem statement

For full-column-rank integer $`A`$ with $`n`$ columns and $`O(n)`$ rows, positive diagonal integer $`W`$, and integer $`g`$, solve $`A^TWAx=g`$ exactly in $`\widetilde O(n^\omega(b_A+b_W/n+b_g/n))`$ bit operations, or rule out this bound. Here $`b`$ denotes the maximum bit length per entry of the indicated input.

## Relevance

A positive answer would let interior-point solvers reuse a short input matrix even when the weights have grown very long.

## References and status check

Ghadiri, Peng & Vempala (2023), §6, weighted regression question. [*The Bit Complexity of Efficient Continuous Optimization*](https://arxiv.org/abs/2304.02124).

**Editorial formulation.** The shifted-number approach already amortizes the cost of the right-hand side. Forming the weighted matrix explicitly spreads the weight precision across the system. The question is stated here for comparable dimensions.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## An obstruction from explicit rational output

The requested bound fails if exact output requires explicit binary numerators, even allowing a common denominator. In the setting of [Ghadiri, Peng and Vempala, §6](https://arxiv.org/abs/2304.02124v1), put $`M=2^{n^2}n!`$, $`p_i=1+iM`$ for $`1\le i\le n`$, $`P=\prod_i p_i`$, and $`D=P+\sum_i P/p_i`$. The $`p_i`$ are pairwise coprime since any common divisor divides $`(i-j)M`$, is prime to $`M`$, and $`|i-j|`$ divides $`M`$. Take

```math
A=\begin{pmatrix}I_n\\ \mathbf1^T\end{pmatrix},\qquad
W=\mathrm{diag}(p_1,\ldots,p_n,1),\qquad g=\mathbf1.
```

The equations $`p_ix_i+\sum_jx_j=1`$ yield $`x_i=(P/p_i)/D`$. Since $`D\equiv P/p_i\bmod p_i`$, we have $`\gcd(D,P)=1`$. Each numerator already in lowest terms needs more than $`(n-1)n^2`$ bits. Writing all numerators therefore costs $`\Omega(n^4)`$ bits, exceeding $`\widetilde O(n^{\omega+1})`$ for $`\omega<3`$ since $`b_W=\Theta(n^2)`$ and $`b_A,b_g=O(1)`$. The same instance has a short factored description, so compressed output requires a separate analysis.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-38 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
