# MF-19 — Decidability of zero hitting by rational matrix powers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Lean verified  
**Last checked:** 2026-12-29

**Rating rationale:** Unconditional decidability in unrestricted dimension is an extreme longstanding barrier; reachability, recurrences and exact linear dynamics give broad significance.

## Lean proof and verification evidence — 2026-12-29

**Affirmative resolution.** The Alpöge–Anonymous–Claude proof decides
the discrete Skolem problem in every finite order. The first conjunct
of `SkolemProblemProof.theoremProved` is `SkolemDecidable`, a computable
zero-hitting predicate for lists of integer recurrence coefficients and
initial values. It quantifies over all natural indices and imposes no
root or order restriction. This is the recurrence formulation in the
catalog statement.
[Pinned theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/03-effective-mordell-skolem-ridout/src/Statements/SkolemProblemProved.lean) ·
[Checked statement](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/logs/SkolemProblem.lean).

For rational $`A,u,v`$, choose a common positive denominator $`D`$ and
write $`B=DA`$, $`a=Du`$, and $`b=Dv`$. Then

```math
a^T B^k b = D^{k+2}u^T A^k v .
```

Cayley–Hamilton gives an integer recurrence for $`a^T B^k b`$ with
coefficients from the monic integral characteristic polynomial of
$`B`$. Its initial terms are computable exactly, and its zero set is
the same as the catalog sequence, including at $`k=0`$. This is the
catalog's correspondence argument for the verified recurrence theorem.

Andrew Sutherland's independent report, updated 16 December, records
a whole-closure replay and five successful kernel checks of the Skolem
export. The axiom log lists only `propext`, `Classical.choice` and
`Quot.sound` for the target. The catalog reviewed that public evidence.
The source build uses Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. In the pinned project
directory run `lake exe cache get`, `lake build +Statements.SkolemProblemProved`
and `lake env leanchecker --fresh Statements.SkolemProblemProved`.
The verification report includes the exported challenge and proof and
the commands for the additional checkers.
[Independent replay](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#SkolemProblemProved) ·
[Axiom log](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/logs/axioms.log) ·
[Source hashes](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/logs/src.sha256).

## Problem statement

Does there exist a single algorithm which, given a positive integer $`d`$, a matrix $`A\in\mathbb Q^{d\times d}`$, and vectors $`u,v\in\mathbb Q^d`$, always halts and correctly decides whether

```math
u^{T}A^kv=0\qquad\text{for some integer }k\ge0?
```

All rational inputs are represented exactly, for example by binary integers for numerators and nonzero denominators. There is no a priori bound on $`d`$, on the entries, or on the hitting time $`k`$. The output sought is a yes/no answer; numerical near-zero detection does not suffice.

This is the Skolem problem in its matrix-power form. Equivalently, one is given rational coefficients and initial values for a finite-order scalar linear recurrence and asks whether one of its terms vanishes. These equivalent formulations form one catalog entry.

The matrix formulation asks whether a discrete linear system reaches a specified hyperplane. It is directly relevant to exact observability, reachability, and verification of linear dynamics, and exposes a fundamental limit of computations with powers of matrices.

## References

1. P. Bacik, T. Karimov, F. Luca, J. Nieuwveld, J. Ouaknine, D. Purser and J. Worrell, *A survey of the Skolem and Positivity Problems for linear recurrence sequences*, submitted (2026), §1, Problem 2, and the discussion of linear dynamical systems; §5. [Author-hosted PDF](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
2. F. Luca, J. Ouaknine and J. Worrell, *Conjectural Decidability of the Skolem Problem*, arXiv:2607.15510v1 (2026), §1. [Full preprint](https://arxiv.org/pdf/2607.15510).

Status check (2026-09-10): the 2026 survey still poses the general problem. The July 16 preprint proves conditional decidability under a strengthened prime-gap conjecture and an unconditional density-one universal Skolem-set result; it does not supply an unconditional algorithm on all inputs. Its current arXiv record is v1. Searches for “Skolem Problem decidability solution 2026”, including September developments, found special-family and positive-characteristic results but no general rational-input resolution. This is a dated, bounded status check.

## Audit — 2026-09-10

Independently rechecked [Luca–Ouaknine–Worrell, §1](https://arxiv.org/pdf/2607.15510), its current v1 record, and the [2026 survey's author abstract](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26abs.html). The order-at-most-four decidability result gives a substantive exact subclass (in particular, $`d\le4`$ here), justifying Partially resolved; conditional decidability and density-one sets do not settle unrestricted inputs. Later Skolem-decidability searches found no unconditional general resolution. Both ratings are retained.

## Literature update — 2026-11-26

Piotr Bacik gives examples in which testing for a $`p`$-adic zero at each
prime fails to distinguish an integer zero from twisted rational zeros.
His Theorem 4 yields a conditional decision procedure for simultaneous
integer zeros of two coprime, non-weakly-degenerate recurrence sequences
under the $`p`$-adic Schanuel conjecture. The unrestricted rational
matrix-power problem still requires an unconditional decision procedure
or an undecidability proof.
[Preprint, Theorem 4 and Examples 24–25](https://arxiv.org/html/2609.16392v1).
