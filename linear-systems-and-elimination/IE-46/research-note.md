# IE-46 — Selective replacement in block QR

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For Stewart’s block classical Gram–Schmidt with selective replacement and reorthogonalization (Algorithm 5 of the source), prove or refute an $`O(u)`$ bound on $`\|I-\widehat Q^T\widehat Q\|_2`$ upon successful return, even for rank-deficient real input, with dimension factors and dependence on the replacement tolerance made explicit. Here $`u`$ denotes the unit roundoff.

**Source.** Carson et al. (2022), §4.3, Table 3. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

## Proposed solution

For [Carson et al., Algorithm 5 with Appendix B](https://arxiv.org/pdf/2010.12058#page=42), the bound holds at fixed dimensions uniformly in the replacement tolerance. No polynomial dimension factor suffices in general.

Take an $`m\times n`$ real input, $`m\ge n`$, $`d=m+n+1`$, $`g=100d^3u`$ and $`L=2^{24}`$. Assume standard working-precision operations, $`\mathrm{eps}=2u`$, no underflow or overflow, and finite termination with all normalizations defined. We show

```math
gL^{2n}\le10^{-3}\quad\Longrightarrow\quad
\|I-\widehat Q^\top\widehat Q\|_2\le gL^{2n}.
```

**Local estimates.** Use Euclidean norms and write $`\Delta(V)=\|I-V^\top V\|`$, zero for an empty basis. Computed norms have relative error at most $`g`$, and normalization differs from the unit direction by at most $`4g`$. For $`\|V\|\le2`$, one computed projection satisfies

```math
z=\mathrm{fl}(w-V\,\mathrm{fl}(V^\top w))
=(I-VV^\top)w+e,\qquad \|e\|\le100g\|w\|.
```

Indeed, the dot-product error bound $`du/(1-du)`$ times the absolute product sum and $`\|\,|V|\,\|\le\sqrt d\|V\|`$ bound both multiplication errors, with $`\|\mathrm{fl}(V^\top w)\|\le3\|w\|`$. These apply columnwise.

**Scalar routine.** Suppose $`\Delta(V)\le1/4`$. At each trial $`\|w\|\le2\nu_1`$, where $`\nu_1`$ is the comparison scale. This follows from initial normalization, using the computed norm on a retry, or scaling a new random direction to $`\nu_1`$. Acceptance requires the computed norm of $`z`$ to exceed $`\nu_1/2`$, so $`\|w\|\le5\|z\|`$. Since $`\|V^\top z\|\le(2\Delta(V)+200g)\|w\|`$, the returned normalized column $`y`$ satisfies

```math
\|V^\top y\|\le 2^{12}(\Delta(V)+g),\qquad
|1-\|y\|^2|\le10g.
```

These also hold for direct normalization with an empty basis. Only the last accepted trial matters.

**Earlier blocks.** Let $`P`$ contain the completed blocks and $`V`$ the preceding columns of the current block. Suppose $`\delta=\Delta([P,V])\le1/4`$. The input $`w`$ is projected against $`P`$, producing $`x`$, before the scalar call against $`V`$. Let $`N>0`$ be the reference norm, the computed input norm on the first pass and 1 on the second. Then $`\|w\|\le2N`$, $`\|x\|\le4N`$ and $`\|P^\top x\|\le(4\delta+400g)N`$.

Suppose the scalar routine returns diagonal coefficient $`\rho\ge N/2`$. Its input is nonzero since zero input gives $`\rho=0`$. Write $`b`$ for the computed norm of $`x`$. With nonempty $`V`$, the initial comparison scale is $`\nu_0\le2\max(1,N/b)\le10N/b`$. Without replacement, a retry at most halves the scale. A replacement resets it to the original scale multiplied by $`\mathrm{eps}`$ once per replacement, with rounding. Thus after any replacement the scale is at most $`3u\nu_0`$. At acceptance $`\rho\le4\nu_1 b`$ by the projection estimate and $`\|I-VV^\top\|\le1`$. A replacement would imply $`\rho\le120uN< N/2`$.

With no replacement the sum of all trial input norms is at most $`4\nu_0\le40N/b`$. Initially the norm after applying $`P^\top`$ to the rounded $`x/b`$ is at most $`500(\delta+g)N/b`$. Since $`\|P^\top V\|\le\delta`$, each trial changes that projected vector by at most $`(2\delta+200g)`$ times its input norm. Consequently $`\|P^\top z\|\le8500(\delta+g)N/b`$ at acceptance. The returned coefficient gives $`\|z\|\ge N/(3b)`$. Including normalization error yields

```math
\|P^\top y\|\le 2^{16}(\delta+g).
```

For empty $`V`$ this follows directly from $`b=\rho\ge N/2`$.

**Induction.** For the first pass internal to each block, the scalar estimate alone controls the defect against the preceding columns of that block. This suffices when $`P`$ is empty. Otherwise, skipping the second pass requires $`\rho>N/2`$ for every column, excluding zero input and allowing both estimates. If the block is reorthogonalized, the first pass supplies normalized columns. On the second pass use both estimates for $`\rho\ge1/2`$. Below that threshold the fault check recomputes the column against $`[P,V]`$, so the scalar estimate alone applies regardless of the optional scale argument.

Appending one column increases the defect by at most twice the cross norm plus $`10g`$, so the defect plus $`g`$ grows by at most a factor $`L`$ per column. The block-internal and full-basis inductions each take at most $`n`$ columns. The hypothesis justifies the assumed defect bounds and gives the result. This does not bound retries or the factorization residual.

**Dimension dependence.** Use width one, $`m=n+1`$, $`n\ge2`$, binary rounding to nearest with even precision $`p`$, $`u=2^{-p}`$, $`h=2^{-p/2-1}`$ and $`b=3/4`$. Take

```math
x_1=e_1+he_2,\quad x_2=e_1+be_3,\quad
x_j=e_j+be_{j+1}\quad(3\le j\le n).
```

For fixed $`n`$ let $`p`$ increase. Compute norms by ordinary dot products followed by a square root. The first norm rounds to one since $`h^2=u/4`$, so $`q_1=x_1`$. The second projected input is exactly $`-he_2+be_3`$. Its norm ratio tends to $`3/5>1/2`$, hence there is no second pass. Inductively $`q_j`$ for $`j\ge2`$ is supported in coordinates 2 through $`j+1`$, tends to $`e_{j+1}`$, and

```math
(q_j)_2/h\longrightarrow(-1/b)^{j-1}.
```

Indeed only the immediately preceding column has nonzero dot product with $`x_j`$, tending to one. The projected norm tends to $`b`$, the ratio again tends to $`3/5`$, and the second coordinate is obtained by multiplying the previous one by the negative dot product without cancellation, then normalizing. All branches hold simultaneously for large enough $`p`$. Thus $`|q_1^\top q_n|/u\to(4/3)^{n-1}/4`$. This lower bound needs neither rank deficiency nor replacement.
