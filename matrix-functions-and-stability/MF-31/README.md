# MF-31 — Do positive principal minors of both A and its square imply stability?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix stability  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2027-01-01

**Rating rationale:** Positivity of the principal minors of a square imposes many coupled inequalities on the original matrix. A general implication would give a striking algebraic stability criterion for nonsymmetric systems.

## Problem statement

If every principal minor of a real square matrix $`A`$ and of $`A^2`$ is positive, must every eigenvalue of $`A`$ have strictly positive real part?

## Relevance

It would give a spectral stability criterion using just two finite sets of determinants.

**Possible first step.** Search for a pair of eigenvalues crossing the imaginary axis while tracking all principal minors of both powers.

## References and status check

Hershkowitz & Keller (2003), Question 6.2, discussed by Kushel (2014), pp. 2–3. [arXiv 1403.5099](https://arxiv.org/abs/1403.5099).

Kushel proves sufficiency with a nested chain of additional conditions. The 2026 EACA proceedings, p. 151, still identify the question as open. See [paper](https://www.ugr.es/~eaca2026/EACA2026_proceedings.pdf#page=151).

## Lean-verified cases through order six — 1 January 2027

Ashhad Khan's [*Positive stability of P²-matrices through order six*](https://github.com/akhan343/Mathematics/blob/4d5ca7966e746489dc612896b53505b64eb3de76/positive-stability/stability.pdf)
proves that the two strict principal-minor conditions imply positive
stability in every order through six. The unrestricted question remains
open from order seven. The [direct Lean statement](https://github.com/akhan343/Mathematics/blob/4d5ca7966e746489dc612896b53505b64eb3de76/positive-stability/Direct.lean)
`direct_through_six` takes the full matrix square before restricting
its principal minors and tests each complex eigenvector for positive
real part.

The paper also shows that deleting any one principal index preserves
the number of eigenvalues in the closed left half-plane, counted with
multiplicity. It gives sharp sector bounds for rank-two perturbations
of a scalar matrix. A separate result, `MF31.stable_seven_cubic`,
covers order seven under a cubic matrix identity.

The catalog checked the scope of the pinned declarations and reviewed
the [axiom audit](https://github.com/akhan343/Mathematics/blob/4d5ca7966e746489dc612896b53505b64eb3de76/positive-stability/logs/axioms.txt)
and [fresh kernel replay](https://github.com/akhan343/Mathematics/blob/4d5ca7966e746489dc612896b53505b64eb3de76/positive-stability/logs/kernel.txt)
with Lean 4.37.0-rc1 and Mathlib `31ce06ea`. The submission discloses
AI assistance. [Submission #568](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/568).
