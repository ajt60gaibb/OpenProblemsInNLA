# AC-08 — Knuth–Stolarsky lower bound for addition chains

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to specialist  
**Rating rationale:** Extreme because this universal binary-weight lower bound is a longstanding barrier in optimal addition-chain analysis; specialist importance is its role in proving and pruning minimum-multiplication powering algorithms.  
**Topic:** lower bounds for multiplication-only powering  
**Last checked:** 2026-12-29  
**Status:** Lean verified  

## Lean proof and verification evidence — 2026-12-29

**Affirmative resolution.** Neill Clift proves the unrestricted
Knuth–Stolarsky lower bound. The declaration
`KS.knuth_stolarsky_lower_bound` bounds every sequence starting at one
and ending at a positive integer $`n`$ whose entries are sums of two
earlier entries, including repeated use of the same entry. Its
`Nat.log 2 n`, `Nat.clog 2` and binary digit sum give the floor,
ceiling and population count in the catalog. In particular it applies
to every strictly increasing chain, so taking the minimum gives the
stated bound, including $`n=1`$.
[Clift's theorem and proof](https://additionchains.com/KnuthStolarsky.html) ·
[Pinned statement and proof](https://github.com/NeillClift/knuth-stolarsky/blob/6105e61bb209d718387195177f11185db9c9fabc/Solution.lean).

The 16 December CI run checked commit
`6105e61bb209d718387195177f11185db9c9fabc` with Lean 4.36.0 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The build completed
and the final declaration uses only `propext`, `Classical.choice` and
`Quot.sound`. The catalog inspected the CI log. From the pinned checkout
run `lake exe cache get`, `lake build` and `lake env lean Audit.lean`.
The latter prints the transitive axiom check for the final declaration.
[CI verification](https://github.com/NeillClift/knuth-stolarsky/actions/runs/49683785582/job/153039730417) ·
[Audit source](https://github.com/NeillClift/knuth-stolarsky/blob/6105e61bb209d718387195177f11185db9c9fabc/Audit.lean) · [Reproduction](https://github.com/NeillClift/knuth-stolarsky/blob/6105e61bb209d718387195177f11185db9c9fabc/README.md).

## Context and notation

An addition chain for a positive integer $`n`$ is a sequence
$`1=a_0< a_1<\cdots< a_r=n`$ in which every $`a_i`$ with $`i>0`$ is a sum of two earlier
terms, which may coincide. Let $`\ell(n)`$ be its minimum possible length $`r`$.

The case $`n=1`$ uses $`\ell(1)=0`$.

## Problem statement

Let $`\nu(n)`$ be the number of
ones in the binary expansion of a positive integer $`n`$. Is

```math
\ell(n)\ge \lfloor\log_2 n\rfloor+
 \lceil\log_2\nu(n)\rceil\qquad(n\ge1)?
```

These rounding conventions are part of the statement. This would constrain
multiplication chains for $`A^n`$ and complements the upper bound in [AC-07](../AC-07/README.md).

## References and status

E. G. Thurber,
[*The Scholz–Brauer problem on addition chains*](https://msp.org/pjm/1973/49-1/pjm-v49-n1-p25-s.pdf),
Pacific Journal of Mathematics 49 (1973), p. 229, states the equivalent
small-step conjecture and treats a restricted case. H. Altman,
[*Internal structure of addition chains: Well-ordering*](https://www.sciencedirect.com/science/article/am/pii/S0304397517308666)
(2018), Conjecture 1.7 and §4, distinguishes proved cases from the general claim.
Bläser's Research Problem 2.10 is a discovery lead; this entry uses the explicit
floor/ceiling formulation in the specialized sources.

## Status check — 2026-09-10

Rechecked [Altman’s formulation and small-step results, thesis §4.4](https://hjaltman.github.io/thesis-FIXED.pdf), alongside the indexed 2018 journal text, and searched for later Knuth–Stolarsky resolutions. The conjecture is proved for small-step count at most three; the full inequality is not settled by those cases. No general proof or counterexample was located. The floor/ceiling convention is unchanged, and the later-status evidence is a bounded search without a new peer-reviewed general-status statement.
