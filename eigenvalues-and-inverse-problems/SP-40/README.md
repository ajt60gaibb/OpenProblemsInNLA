# SP-40 — Closure of generalized locally Toeplitz sequences under direct sums

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** The scalar spatial sampling convention changes with the block boundaries. Checking exactly how it interacts with closure would justify symbolic assembly rules for a finite number of GLT pieces.

## Problem statement

Given fixed $`k`$ scalar one-level generalized locally Toeplitz sequences $`A_{j,n}`$ of order $`n`$ with symbols $`a_j`$, is the ordered block diagonal sum of order $`kn`$ again scalar GLT, and what is its symbol in terms of $`a_1,\ldots,a_k`$?

## Relevance

Direct sums represent independently discretized subdomains. A symbol rule would allow their spectral distributions to be tracked within the same algebra.

## References and status check

Garoni (2026), closing question on p. 21, equal-size formulation. [*Tensor product of GLT sequences*](https://arxiv.org/abs/2603.00083).

**Editorial formulation.** The paper handles Kronecker products and cites a partial result for pure Toeplitz blocks. The unpermuted scalar direct sum is a different operation.

Check a possible direct argument before admission. On $`(j-1)/k< x\le j/k`$ use the candidate symbol $`a_j(kx-j+1,\theta)`$. Diagonal samplers obey this change of variables. For banded Toeplitz generators one can mask a full section on both sides by the interval projections, with at most bounded-rank boundary changes. The remaining check is that approximating-class closure carries this block embedding to arbitrary GLT sequences of the indicated sizes.

The closure step requires review before this question can be counted as open.

## Direct sums in the given order

The proposed closure argument uses the GLT generators and approximating classes in [Serra-Capizzano, Section 2.8, GLT 2–4](https://arxiv.org/abs/2509.19544). Let $`E_j`$ insert an $`n\times n`$ matrix into the $`j`$th diagonal block of a zero matrix of order $`kn`$ and put $`P_j=E_j(I_n)`$. This map preserves sums, products and adjoints. In fact $`E_j(T_n(f))=P_jT_{kn}(f)P_j`$ exactly, since taking a consecutive principal section preserves every Toeplitz diagonal. For sampling matrices the new function is zero off the interval $`I_j=((j-1)/k,j/k]`$ and equals $`a(kx-j+1)`$ on it.

If an approximant differs from the original by a term of rank at most $`cn`$ and another of norm at most $`\eta`$, its embedding has relative rank error at most $`c/k`$ and the same norm bound. The exceptional measure for convergence of the embedded symbols also scales by $`1/k`$. Consequently the generator approximants pass to the limit, yielding the ordered direct sum symbol $`a_j(kx-j+1,\theta)`$ on $`I_j`$. If an all-sizes sequence is required, take a GLT representative of this symbol. On sizes $`kn`$ its difference from the direct sum is zero-distributed by comparison with the same approximants. Extending this difference by zero elsewhere preserves zero distribution.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-40 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
