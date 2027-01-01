# MF-38 — Finite-precision near-optimality for a squared resolvent

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Lanczos approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A small backward perturbation can destroy the spectral relations that make a particular vector easy to approximate. A near-optimality bound would explain when Lanczos retains that advantage despite loss of orthogonality.

## Problem statement

Let $`A`$ be SPD with spectrum in $`[1,2]`$. Compute $`k\ge2`$ steps of textbook three-term Lanczos in binary round-to-nearest with unit roundoff $`u`$ and no reorthogonalization, assuming representable data, sequential sums, no breakdown and unbounded exponents. For the stored $`\widehat Q_k,\widehat T_k`$, can $`\|A^{-2}b-\|b\|_2\widehat Q_k\widehat T_k^{-2}e_1\|_2`$ be bounded by $`C\min_{y\in\mathcal K_{k-1}(A,b)}\|A^{-2}b-y\|_2+u\mathop{\mathrm{poly}}\nolimits(n,k)\|b\|_2`$ for absolute $`C`$ and a fixed polynomial, whenever $`u\mathop{\mathrm{poly}}\nolimits(n,k)\le 1/10`$? Evaluate the final projected expression exactly.

## Relevance

The comparison asks whether rapid approximation from spectral clusters survives errors in the Lanczos basis itself.

## References and status check

Amsel et al. (2024 revision), Thm. 4 and §5, finite precision paragraph. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

**Editorial formulation.** Exact arithmetic gives $`C=8`$ here. Finite-precision interval approximation bounds in [arXiv 1708.07788](https://arxiv.org/abs/1708.07788) permit much larger errors than the best vector on the actual Krylov space. This is a well-conditioned double-pole test case.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Solution claim — 1 January 2027

Nima Sahraneshinsamani’s [MF-38 manuscript, v2](https://github.com/snima/OpenProblemsInNLA/blob/f05edee64c14411ddcb0023cf07cad06344f8fae/research/standalone-v2/MF-38/MF-38.pdf) builds on the MF-38 note by magna2645 in [issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). For $`p=2`$, Theorem 1 proposes a factor of $`32/5`$ against the best approximation in $`\mathcal K_k(A,b)`$, with additive error $`B_2u(n+k+2)^7\|b\|_2`$ under the theorem’s smallness condition. Since $`\mathcal K_{k-1}\subseteq\mathcal K_k`$, this would imply the requested comparison.

The catalog checked the last-column transfer against the tridiagonal
recurrence and the cofactor comparison for inverse powers. The
finite-precision error estimates await a full independent audit. [Submission #569](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/569).
