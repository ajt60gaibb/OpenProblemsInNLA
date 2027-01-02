# PF-09 — Five squares with separate permutation symmetry

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** SOS factorizations  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-30

**Rating rationale:** Averaging a Gram matrix over permutations can raise its rank. Controlling rank as well as symmetry is decisive for short certificates in this class of forms.

## Resolution (Lean-verified, negative) — 30 December 2026

Susie Lu's [pinned Lean proof](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample) shows that the answer is no. It gives a counterexample:

```math
f(x,y)=9\,\|x\|^2\|y\|^2-(x_1+x_2+x_3)^2\,(y_1+y_2+y_3)^2,\qquad x,y\in\mathbb R^3.
```

It is nonnegative and invariant under independent permutations of the $`x`$ and $`y`$ coordinates, and it is a sum of six squares $`(x^TB_j y)^2`$ but not of five. This disproves Conjecture 4.7 of Xu, Cui, and Qi.

The counterexample and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3, and are verified in Lean.

### Lean proof and verification evidence

**Lean proof.** Folder [`pf09-counterexample/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample) of [`Susie-Lu/proofs-of-matrix-conjectures-in-lean`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean) at commit `8367506`, with Lean 4.34.1 and Mathlib `d13f23b7` (all dependencies pinned in `lake-manifest.json`).

- **Theorems:** `pf09_witness` is the result above. It implies `pf09_fiveSquares_false : ¬ FiveSquares`, where `FiveSquares` is this page's question stated in Lean. Both are in `PF09Proof/Final.lean` and take no hypotheses.
- **Statement correspondence:** [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample/LEAN_VERIFICATION.md) compares the Lean definitions with this page.
- **Reproduction:** run `./pf09-counterexample/verify.sh`. [`VERIFICATION.log`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8367506d3a60af4399320d2a3f34ed1c30e4ac14/pf09-counterexample/VERIFICATION.log) records a successful run on 30 December 2026. The catalog did not rerun these checks.
- **Axioms:** `#print axioms` only reports `propext`, `Classical.choice`, and `Quot.sound` for both theorems. There is no `sorry` or `native_decide`.

## Problem statement

Is every real biquadratic form in $`x,y\in\mathbb R^3`$ that is nonnegative everywhere and invariant under independent permutations of the $`x`$ and $`y`$ coordinates a sum of at most five squares $`(x^TB_j y)^2`$?

## Relevance

This asks how much rank the symmetry saves in a positive Gram representation.

## References and status check

Xu, Cui and Qi (2025), Definition 4.1 and Conjecture 4.7. [*Sum of Squares Decompositions for Structured Biquadratic Forms*](https://arxiv.org/abs/2512.02734).

The paper proves existence of a sum of squares in this class. The length bound is stronger. Larger examples without the permutation symmetry do not rule it out.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## An open set of six-square examples

Susie Lu's [counterexample](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/517) lies on the boundary of the nonnegative cone. The note proposes a strictly positive extension for nonzero $`x,y`$, separate from the Lean result above. Write $`x=(a,u)`$, $`y=(b,v)`$ in orthonormal coordinates along $`\mathbf1/\sqrt3`$ and its orthogonal complement. For $`0< p<1`$ the following is a sum of six squares.

```math
\begin{aligned}
F_p&=p^2a^2b^2+a^2\|v\|^2+b^2\|u\|^2+\|u\|^2\|v\|^2\\
&=(pab-u^\top v)^2+(u_1v_2-u_2v_1)^2
+\|av+pbu\|^2+(1-p^2)b^2\|u\|^2.
\end{aligned}
```

Suppose five squares suffice. Write their coefficient vectors for $`bu_i,av_j,u_iv_j,ab`$ as $`U_i,V_j,W_{ij},pE`$. Each of the first two pairs is orthonormal and orthogonal to the unit vector $`E`$. The cross Gram matrix is $`-p[\langle E,W_{ij}\rangle]`$, of norm at most $`p`$ since $`\|\sum u_iv_j W_{ij}\|=\|u\|\|v\|`$. Rotate the two coordinate planes so this Gram matrix is diagonal with entries $`0\le c_i\le p`$. Then $`U_1,V_1,U_2,V_2,E`$ form a basis. Vanishing mixed terms force the inner products of $`W_{11},W_{12},W_{21},W_{22}`$ with its first four members to be

```math
\begin{pmatrix}
0&0&s&t\\0&-t&z&0\\-s&0&0&w\\-z&-w&0&0
\end{pmatrix}.
```

Using the inverse Gram blocks, orthogonality of each row and column of $`W`$ gives $`(s-c_2t)z=(t-c_2s)w=(w-c_1z)t=(z-c_1w)s=0`$. If $`s,t`$ are both nonzero this forces $`z=w=0`$, permitting a swap of indices. Exactly one nonzero would force a zero $`W_{ij}`$. Hence take $`s=t=0`$. Unit lengths now give $`z^2=w^2=1-c_2^2`$ and $`1=\|W_{22}\|^2\ge c_2^2/p^2+2(1-c_2^2)/(1+p)>1`$, a contradiction. Rescaling gives the same conclusion for positive coefficients $`\alpha,\beta,\gamma,\delta`$ in the first line with $`\alpha\delta<\beta\gamma`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [PF-09 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The existing Lean verification does not cover this supplementary argument.
