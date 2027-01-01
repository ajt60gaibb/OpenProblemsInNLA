# RA-23 — Dropping one column improves generalized Nyström

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`A\in\mathbb R^{m\times n}`$ of rank $`r`$, given both sketches $`A\Omega,\Psi^\top A`$ and independent Haar frames of widths $`\ell,k`$ with $`q+1<\ell< k-1`$ and $`k< r`$, is there a nonempty range of $`(m,n,r,q,\ell,k)`$ in which a rank-at-most-$`\ell`$ decoder can strictly lower the worst ratio $`\sup_A\mathbb E\|A-\hat A\|_F^2/\|A-A_q\|_F^2`$ attained by $`A\Omega(\Psi^\top A\Omega)^\dagger\Psi^\top A`$? Here $`A_q`$ is a best rank-$`q`$ approximation.

**Source.** Epperly & Webber (2026), Thm. 4.2 and §7. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

## Proposed solution

Yes. It suffices to compare two instances of [Epperly and Webber, Theorem 4.2(a,b)](https://arxiv.org/pdf/2605.19096#page=10). Take $`m=r=8`$, $`q=1`$, $`\ell=5`$, $`k=7`$ and any $`n\ge8`$.

For $`b=4,5`$ use just the first $`b`$ columns $`\Omega_b`$ of $`\Omega`$ and output

```math
A\Omega_b(\Psi^\top A\Omega_b)^\dagger\Psi^\top A.
```

This has rank at most $`b`$ and needs no new products. The truncated frame is Haar and remains independent of $`\Psi`$. Since $`q+1< b< k-1`$, the matching upper and lower bounds of that theorem give the exact worst ratio

```math
\frac{r-b}{r-q}\left(1+\frac{q}{b-q-1}\right)
\left(1+\frac{(m-k)b}{(m-b)(k-b-1)}\right).
```

At $`b=5`$ this is $`\tfrac47\cdot\tfrac83=\tfrac{32}{21}`$. At $`b=4`$ it is $`\tfrac67\cdot\tfrac32=\tfrac97`$. Ignoring one column thus reduces the worst ratio by a factor of $`27/32`$ throughout this range.
