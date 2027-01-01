# IE-53 — Spectral support of a four-step restarted cycle

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Lean verified  
**Last checked:** 2026-12-30

**Rating rationale:** Candidate eigenvalues must satisfy a quartic constraint and nonlinear consistency conditions on the starting spectral weights. These conditions determine the possible periodic modes of a restarted solver.

## Resolution (Lean-verified) — 1 January 2027

Susie Lu proves in Lean that the answer is yes for both three and four components, and characterizes the attainable $`\lambda`$. For example, $`A=\mathrm{diag}(1/6,3,6)`$ and $`v=(2,1,1)`$ give $`F(F(v))=\tfrac{50}{77}v`$, and $`A=\mathrm{diag}(-11,-8,10,13)`$ and $`v=(8,7,4,4/3)`$ give $`F(F(v))=\tfrac{729}{14}v`$. For every set $`S`$ of eigenvalues of $`A`$ and every $`\lambda\ne0`$, a cycle with components in exactly the eigenspaces of $`S`$ exists if and only if there are real $`\alpha,\beta`$ with $`(1-a)^2(1-\alpha a)(1-\beta a)=\lambda`$ for all $`a\in S`$ and $`a(1-\alpha a)`$ takes both signs on $`S`$. Such a cycle has at most four components and none at the eigenvalue $`1`$. With $`e_k`$ the elementary symmetric functions of $`S`$, three components force

```math
\lambda=\frac{(1-e_1+e_2-e_3)^2}{(1-e_1+e_2)^2-(e_1-2)e_3},
```

and four components force $`2e_2-3e_1-e_3+4=0`$ and $`\lambda=1-e_4/(e_2-2e_1+3)`$, with nonzero denominators. So each set of three or four eigenvalues carries at most one attainable $`\lambda`$, and the condition above decides whether it is attained.

The result and its proof were obtained through interaction between the author and Claude Opus 5.5 and GPT-6.3, and are verified in Lean.

The [IE-53 note](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) gives a complementary construction. As the spectrum varies, it proposes exactly $`(0,\infty)`$ for three components and $`(0,\infty)\setminus\{1\}`$ for four. For $`\lambda=h^2`$, $`h>0`$, choose $`0< a<1`$ with $`(1-a)^2>4ah`$. The levels $`\pm h`$ of $`(1-x)(1-ax)`$ supply the eigenvalues. At $`h=1`$ one root is zero, which nonsingularity excludes. The contributor credits ChatGPT 6.3 Astra with the research. This additional range argument is separate from Susie Lu’s Lean verification.

### Lean proof and verification evidence

Folder [`ie53-restarted-cycles/`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/tree/8a3cc4f6aa0dde8d35e2314529e3c8056e9aba9a/ie53-restarted-cycles) of `Susie-Lu/proofs-of-matrix-conjectures-in-lean` at commit `8a3cc4f` (Lean 4.34.1, Mathlib `d13f23b7`, all dependencies pinned). Its theorem `ie53_answer` states this page's question in Lean, including the characterization and the formulas above, and proves it with no hypotheses. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`. The folder's [`LEAN_VERIFICATION.md`](https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean/blob/8a3cc4f6aa0dde8d35e2314529e3c8056e9aba9a/ie53-restarted-cycles/LEAN_VERIFICATION.md) compares the Lean statement with this page and gives the reproduction steps and the dated log from a successful run on 31 December 2026. The catalog did not rerun these checks.

## Problem statement

For a nonsingular real symmetric $`A`$, set $`F(v)=(I-A)(I-\alpha(v)A)v`$, $`\alpha(v)=v^\top Av/\|Av\|_2^2`$. Can $`F(F(v))=\lambda v`$ with $`v\ne0`$, $`\lambda\ne0`$ occur when $`v`$ has components in three or four distinct eigenspaces of $`A`$? Characterize the attainable $`\lambda`$ for a given spectrum in those cases.

## Relevance

Such cycles determine which modes can survive successive restarts of memory-one Anderson acceleration.

## References and status check

He (2025), §2.3 following Thm. 2.19 in the preprint, four-step eigenproblem (2.23). [*The worst-case root-convergence factor of GMRES(1)*](https://arxiv.org/abs/2501.10248).

The quartic constraint permits at most four spectral components. Two-component eigenpairs are characterized. This question concerns periodic directions, distinct from the one-cycle norm in [IE-18](../../linear-systems-and-elimination/IE-18/README.md). Later versions renumber the result as Thm. 2.32.

The literature check through 30 December 2026 found no complete resolution of the stated target.
