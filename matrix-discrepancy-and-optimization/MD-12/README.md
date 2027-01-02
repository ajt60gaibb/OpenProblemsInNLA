# MD-12 — The sharp condition threshold for orthogonal synchronization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix optimization  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The second-order conditions couple many block tangent spaces. A sharp bound would turn a spectral condition estimate into a guarantee for low-rank optimization on products of orthogonal groups.

## Problem statement

Let $`p\ge d+2`$, $`d\ge2`$, and $`L\succeq0`$ be real of size $`nd`$ with kernel spanned by the columns of a stack $`Z`$ of $`n`$ orthogonal $`d\times d`$ blocks. If $`\lambda_{\max}(L)/\lambda_{d+1}(L)<2p/(d+1)`$ with eigenvalues in increasing order, must every second-order critical point of $`\min\mathop{\mathrm{tr}}\nolimits(S^TLS)`$ over stacks of blocks $`S_i\in\mathbb R^{d\times p}`$ with $`S_iS_i^T=I_d`$ satisfy $`SS^T=ZZ^T`$?

## Relevance

A positive answer calibrates the factor width needed to prevent false local solutions using only the spectrum of the dual slack.

## References and status check

Ling (2026), Conjecture 2.11 and (1.3). [*Improved Global Landscape Guarantees for Low-rank Factorization in Synchronization*](https://arxiv.org/abs/2601.20292).

The paper proves a smaller sufficient threshold. A twisted configuration at equality precludes raising the proposed strict bound. The scalar-block threshold is known.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed counterexample to Ling’s threshold takes $`d=128`$, $`p=130`$ and a stack of blocks with a small nonzero mean. It places the positive spectrum in $`[1,651/323]`$, with the upper endpoint $`1/41667`$ below $`260/129`$. The argument reduces the second-order condition to four scalar quadratics and replaces Haar averages by a finite distribution matching moments through degree four.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
