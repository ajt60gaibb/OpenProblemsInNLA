# TR-38 — The dimension of long cycles of bond dimension two

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`d\ge5`$, $`n_i\ge2`$, does the affine complex Zariski closure of tensors with entries $`\mathop{\mathrm{tr}}\nolimits(A_{1,j_1}\cdots A_{d,j_d})`$, $`A_{i,j}\in\mathbb C^{2\times2}`$, have dimension $`\min\{\prod n_i,4(\sum n_i-d)+1\}`$?

**Source.** Bernardi, De Lazzari and Gesmundo (2021), Conjecture 5.4, long cycles. [*Dimension of Tensor Network varieties*](https://arxiv.org/abs/2101.03148).

## Proposed solution

Yes. The Jacobian of the trace parametrization has generic rank $`4\sum_i(n_i-1)+1`$. In characteristic zero this is the dimension of the affine image closure. We give a single base point and extend it to all lengths and dimensions in the question.

Index symbols at each site starting at zero. The variations

```math
\dot A_{i,j}=X_{i-1}A_{i,j}-A_{i,j}X_i,\qquad X_0=X_d,
```

vanish under the differential by telescoping and cyclicity. Their span has dimension $`4d-1`$ generically. Indeed common scalar matrices always give zero variation. At the point below, $`A_{i,0}=I`$ forces all $`X_i`$ to agree, and commuting with both $`E_{12}`$ and $`E_{21}`$ forces a scalar. This proves the upper bound.

**Five binary sites.** Put $`A_{i,0}=I`$ and take

```math
(A_{1,1},A_{2,1},A_{3,1},A_{4,1},A_{5,1})=(E_{11},E_{12},E_{21},E_{12},E_{21}).
```

The following gives a small integer certificate. Number rows by the binary word with the first site most significant. Column $`8(i-1)+4j+2(a-1)+b-1`$ refers to the entry $`ab`$ of $`A_{i,j}`$, with $`a,b\in\{1,2\}`$. Its value is zero when the word's symbol at $`i`$ differs from $`j`$. Otherwise take the trace of the product replacing just that factor by $`E_{ab}`$. The submatrix with the following rows and columns has determinant $`2`$ by integer elimination.

```math
\begin{aligned}
R&=(0,1,\ldots,14,16,17,18,19,21,26),\\
C&=(0,1,\ldots,8,10,12,14,17,19,21,23,24,26,30,33,37).
\end{aligned}
```

Products in cyclic order span $`M_2`$ even after removing any one site. We can obtain $`I,E_{12},E_{21}`$ separately and either $`E_{11}`$ or $`E_{22}`$ by using both off-diagonal units in the available order.

**Extension.** Keep these five pairs. Set the zeroth symbol at every further site to $`I`$ and all remaining symbols at all sites to zero. Words without extra symbols retain the displayed minor. For any one extra symbol use the words containing just that extra symbol and otherwise only the original or identity symbols. All derivatives outside its four columns vanish because the zero factor survives. In its own columns the differential evaluates a matrix $`Z`$ by $`\mathop{\mathrm{tr}}\nolimits(ZB)`$ with $`B`$ ranging over the cyclic products of the other sites. These span $`M_2`$, giving rank four by nondegeneracy of trace pairing. The row sets for distinct extra symbols are disjoint. Thus the rank is at least

```math
21+4\left(\sum_{i=1}^5(n_i-2)+\sum_{i=6}^d(n_i-1)\right)
=4\sum_{i=1}^d(n_i-1)+1 .
```

The rank calculation also shows that this number does not exceed the ambient dimension.
