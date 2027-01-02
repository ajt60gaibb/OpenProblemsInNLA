# RA-54 — A one-way bipartite lift for singular-value sparsification

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`A`$ be an $`n`$-vertex unweighted digraph adjacency matrix, $`D_r,D_c`$ its row and column degree diagonals, and $`P=D_r-AD_c^\dagger A^\top`$, $`Q=D_c-A^\top D_r^\dagger A`$. Is there a nonnegative reweighting $`B`$ of $`O(n/\varepsilon^2)`$ arcs preserving degrees and satisfying

```math
|x^\top(A-B)y|\le\varepsilon\sqrt{x^\top Px\,y^\top Qy}
```

for all real $`x,y`$ and $`0<\varepsilon<1`$?

**Source.** Anand (2026), Prop. 2.3 and conclusion. [arXiv 2611.14342](https://arxiv.org/abs/2611.14342).

## Proposed solution

Yes. The relevant result is the **one-step** lemma of [Peng, Sachdeva, Zhang and Zhao](https://arxiv.org/abs/2612.03239v1), Proposition 4.3 and Lemma 5.10. The first line of their Algorithm 5.1 accepts a simple directed graph with a nested effective-resistance partition of its support. The change of weights must be a circulation. The initial weights need not be one.

Lift each entry to a single arc from its row vertex to its column vertex, on $`N=2n`$ vertices. Write $`H,T`$ for the edge-by-vertex selectors of the row and column endpoints and $`C=H-T`$. For weights $`w`$ let

```math
L=C^\top\mathop{\mathrm{diag}}\nolimits(w)C=
\begin{pmatrix}D_r&-A\\-A^\top&D_c\end{pmatrix}.
```

With $`m`$ positive weights and $`m\ge C_0N`$ for a large absolute constant, Proposition 4.3 provides the partition with parameter $`O(N/m)`$. Lemma 5.10 gives a choice $`w'`$ with $`C^\top(w'-w)=0`$, at most $`(1-c)m`$ positive weights for a fixed $`c>0`$, and

```math
\|(L^\dagger)^{1/2} M(L^\dagger)^{1/2}\|\le\eta=C_1\sqrt{N/m},
 \qquad M=C^\top\mathop{\mathrm{diag}}\nolimits(w'-w)H.
```

Here $`C_0`$ absorbs the linear support floor of that lemma. The update multiplies existing weights by factors in $`[0,2]`$. The circulation condition preserves both sets of degrees because every vertex has only one orientation. Thus for $`\Delta=A'-A`$,

```math
M=\begin{pmatrix}0&0\\-\Delta^\top&0\end{pmatrix},
 \qquad L'-L=M+M^\top.
```

Both $`M,M^\top`$ kill vectors constant on every component. Consequently $`|u^\top Mv|\le\eta\sqrt{u^\top Lu\,v^\top Lv}`$ for all vectors, and $`L'\preceq(1+2\eta)L`$.

Iterate on the current support while $`m>K N/\varepsilon^2`$. Reading the support sizes backwards gives $`\sum_j\eta_j\le C_1\varepsilon/(\sqrt K(1-\sqrt{1-c}))`$. Choose $`K\ge C_0`$ to make this at most $`\varepsilon/4`$. Every intermediate Laplacian is bounded by $`e^{\varepsilon/2}L_0`$, so summing the bilinear estimates costs at most $`\varepsilon\sqrt{u^\top L_0u\,v^\top L_0v}`$.

For the final matrix $`B`$ take $`u=(a,y),v=(x,b)`$. The left side is $`|x^\top(A-B)y|`$, independent of $`a,b`$. Minimize the energies separately by taking $`a=D_r^\dagger Ay`$ and $`b=D_c^\dagger A^\top x`$. This gives $`y^\top Qy`$ and $`x^\top Px`$, respectively, including isolated vertices. The stopping threshold gives the claimed support.
