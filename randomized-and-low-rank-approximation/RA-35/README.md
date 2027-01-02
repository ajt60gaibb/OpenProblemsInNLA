# RA-35 — Can nearly dependent product probes expose the spectral norm?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Nearly dependent probes allow subtraction to reveal directions poorly correlated with each individual probe. Handling this effect would show when separable test vectors suffice for high-order tensor operators.

## Problem statement

For a real symmetric matrix $`A`$ of order $`q^q`$, suppose each adaptive query returns $`A(v_1\otimes\cdots\otimes v_q)`$ for arbitrary $`v_i\in\mathbb R^q`$. Must a randomized algorithm that estimates $`\|A\|_2`$ within a factor two with probability $`2/3`$ on every input make $`2^{\Omega(q)}`$ queries in the worst case, even without a bound on the condition number of the assembled queries?

## Relevance

Product probes are inexpensive to specify, but may fail to reveal a large spectral outlier.

## References and status check

Meyer, Swartworth & Woodruff (2025), Thm. 6 and §6. [*Understanding the Kronecker Matrix-Vector Complexity of Linear Algebra*](https://arxiv.org/abs/2502.08029).

**Editorial formulation.** The exponential lower bound assumes suitably conditioned probes. The September 2026 notes for [RA-11](../../randomized-and-low-rank-approximation/RA-11/README.md) report a counterexample to auxiliary Conjecture 23 and address PSD trace estimation. Here the local dimension $`q`$ and the constant-factor norm estimate specify a separate case of the conditioning question.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

With $`N=q^q`$, the proposed lower bound is $`\Omega(\sqrt N/(q^2\log(2N)))`$ adaptive product queries. Counting sign patterns gives a uniform bound on how much of a random sign vector can lie in any possible query span, even if the probes are arbitrarily ill-conditioned. The argument then compares transcript likelihoods for symmetric Gaussian noise with and without a rank-one signal.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
