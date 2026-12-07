# TR-29 Lean proof checkpoint

[`Target.lean`](NLA/TR29/Target.lean) expresses the complete [original
problem](../README.md#problem-statement). A coordinate indexes every ordered
mode of every fixed block. A product of powers uses the same binary vector
throughout each block. The product of W states has coefficient one exactly
when each block contains one occurrence of the second basis vector. The
rank proposition asks for a decomposition with the claimed term count and a
matching lower bound for every decomposition.

The [proof exports](Solution.lean) establish three universal statements.

- `NLA.TR29.upper_checkpoint` gives an exact unweighted decomposition with
  the claimed number of terms. The proof formalizes Zhu and Nie's lattice
  and character construction from Section 8. The exponent quotient has the
  exact order required by the bound. Complex roots absorb the character
  weights into one symmetric block.
- `NLA.TR29.affine_checkpoint` takes any exact decomposition to moments for
  every exponent tuple in the full degree box. The coordinate change is
  proved directly on the ordered tensor coefficients. Weights may vanish,
  and nodes may repeat or have zero coordinates.
- `NLA.TR29.lower_checkpoint` obtains the lower bound $`2^k`$ from the
  nonsingular basic Gram block. The remaining lower-bound work is to certify
  the additional blocks and their simultaneous nondegeneracy, which add
  $`2^{k-1}\sum_i(d_i-2)`$ terms in the written proof.

The inputs and proof use complex numbers and all fixed blocks.
[Zhu and Nie, pinned written proof and separate Lean core](https://github.com/erenup/w-tensor-product-rank/tree/b60a62dd7fc4595fa82dafdd56649e462440b38f) · [Canino, Casarotti and Santarsiero, Theorem 1.1](https://arxiv.org/html/2512.05828v1).

## Reproduction

From this directory, use Lean 4.33.1 and the pinned mathlib dependency.

```sh
lake exe cache get
lake build Solution
```

A local serial replay on 7 December 2026 compiled the seven proof modules and
`Solution.lean` with the pinned Lean compiler and mathlib cache. Each export
passed a separate LeanCert kernel-trust assertion. The three theorem types report precisely `propext`, `Classical.choice` and
`Quot.sound`. `Challenge.lean` declares these three checkpoints for a future
isolated Comparator run. The original catalog entry retains `Solved` status.
