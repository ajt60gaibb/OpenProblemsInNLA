# AC-07 — Scholz–Brauer inequality for multiplication chains

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to specialist  
**Rating rationale:** Extreme because the unrestricted inequality is a longstanding frontier of addition-chain theory despite many proved structured cases; specialist importance reflects the multiplication-only powering model.  
**Topic:** multiplication counts for matrix powers  
**Last checked:** 2026-12-24
**Status:** Lean verified

## Problem statement

An addition chain for a positive integer $`n`$ is a sequence
$`1=a_0< a_1<\cdots< a_r=n`$ in which every $`a_i`$ with $`i>0`$ is a sum of two earlier
terms, which may coincide. Let $`\ell(n)`$ be its minimum possible length $`r`$.
Is

```math
\ell(2^n-1)\le n+\ell(n)-1\qquad(n\ge1)?
```

The case $`n=1`$ uses $`\ell(1)=0`$. A chain implements a computation of $`A^n`$ by
matrix multiplications; the question is about this multiplication-only model,
not every possible matrix-function algorithm.

## References and status

Bläser, [2013](https://theoryofcomputing.org/articles/gs005/gs005.pdf),
Research Problem 2.9. N. Clift, [*A Short Note on Exact Equality for the
Scholz–Brauer Conjecture*](https://www.additionchains.com/ExactScholzBrauer.pdf)
(2024), distinguishes this inequality from the stronger equality and gives a
counterexample to equality. T. Agama,
[*A Progress on the Scholz Conjecture on Addition Chains*](https://www.researchgate.net/publication/397490267_A_PROGRESS_ON_THE_SCHOLZ_CONJECTURE_ON_ADDITION_CHAINS),
manuscript dated 10 May 2026, §1, still states the general inequality as open;
its result imposes additional conditions on an optimal addition chain.
At the September 2026 check, searches and inspection of these sources
found no proof or disproof of the unrestricted inequality.

## Status check — 2026-09-10

Added [Wallner, The Decompressed Tree Size of k-Ary Chains, §7](https://doi.org/10.1007/s00026-026-00816-y), published April 2026, which still identifies Scholz–Brauer as an open conjecture. Searches for full proofs found structured-chain and almost-all-integer claims, not the universal result; [Agama’s 2024 introduction](https://eprint.iacr.org/2024/1199.pdf) recalls Brauer’s proved star-optimal subclass. Clift’s counterexample concerns equality, not this upper bound. The [2016 “First Conjecture” paper](https://doi.org/10.4236/am.2016.71006) concerns elementary binary-length bounds, a different statement.

## Negative resolution — 2026-12-24

Qiyuan (Alex) Gu's [preprint, Theorem 1.2](https://hexagonmath.org/2612.02444v1)
gives a positive integer with

```math
\ell(2^n-1)>n+\ell(n)-1.
```

This counterexample resolves the universal bound in the original problem.
Gu's formalization accompanies the preprint and discloses AI assistance.
The catalog independently replayed it on 24 December 2026.

## Lean proof and verification evidence

The [pinned proof sources](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/scholz-conjecture/lean)
use Lean 4.35.0-rc4 and [mathlib at `1f414401`](https://github.com/leanprover-community/mathlib4/commit/1f414401f69059aa7eead47b53ee40bd38455eeb).
The [lockfile](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/f12e980c1fd85628549db6f8c2ff60e0f7a36424/scholz-conjecture/lean/lake-manifest.json)
pins the remaining dependencies. [The solution module](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/f12e980c1fd85628549db6f8c2ff60e0f7a36424/scholz-conjecture/lean/Solution.lean#L21)
proves `ScholzConjecture.not_scholz_conjecture` and
`ScholzConjecture.exists_counterexample`.

The independent [statement check](verification/VerifyAC07.lean) proves
equivalence with the catalog's addition-chain definition. Its lists start
at 1 and are strictly increasing. Positivity forces both summands to be
smaller than their sum, so both occur earlier in the list. Length is the
number of steps, the list size minus one. The check derives the strict
reverse inequality using the catalog's expression $`n+\ell(n)-1`$ and
assumption $`n\ge1`$.

From the pinned source's `scholz-conjecture/lean` directory with its Lean
toolchain, run these commands. Replace the path in the third command with
the path to the linked statement-check file.

```
lake exe cache get Mathlib
lake build +Solution
lake env lean /path/to/VerifyAC07.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Solution
```

The [replay log](verification/replay.log.gz) records the fresh build of the
proof modules on Apple silicon, the statement check, and a separate replay of
the compiled solution module with `leanchecker`. Mathlib dependencies used the published cache.
The transitive axiom checks for both author theorems and both catalog theorems
reported only `propext`, `Classical.choice` and `Quot.sound`.
