# TR-06 — Finite mean angular condition number for identifiable tensor decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Rating rationale:** Challenging because generic uniqueness does not supply the integrability estimates needed near degenerate decompositions; specialist importance reflects the particular angular condition number and volume-based input model.  
**Status:** Lean verified  
**Last checked:** 2026-12-01  

## Lean proof and verification evidence

[`NLA.TR06.target`](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/ba78bccb76fe219b7686cab9bca61b845636ad7a/tensor-computations/TR-06/lean/Solution.lean) proves the unchanged `NLA.Statements.TR06.Target` for every $`d\ge3`$, all $`n_j\ge2`$, and every $`r\ge3`$ under the original generic complex identifiability assumption.

`NLA.TR06.finite_angular_mean_source` gives a positive finite normalizer, a probability measure, and a finite integral for the local inverse derivative after individual summand normalization. The correspondence theorems identify the induced Frobenius volume, Gaussian input law and intrinsic angular derivative on a regular set of full volume. Comparator checks both results and nine further declarations. [Exact statement correspondence and all declarations](../../docs/lean/proofs/TR-06/INTEGRATION_2026-12-01.md).

The successful [Linux verification on 24 October 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/40050555644/job/120742137176) checked the default kernel, Comparator, LeanCert kernel trust, and the negative and sandbox controls. Every selected theorem uses only `propext`, `Classical.choice` and `Quot.sound`. This integration checked the public job and ZIP digest, independently replayed the retained receipt, and matched all 153 package inputs, including 144 Lean files. [Immutable acceptance and transitive axiom checks](../../docs/lean/proofs/TR-06/ACCEPTANCE_2026-10-25.md).

With Lean 4.33.1, Mathlib `0df444a3` and LeanCert `621a43d7`, run `lake build` from the [proof package](lean/README.md). For the isolated Linux check, run `python3 tools/lean/harness.py bootstrap /tmp/nla-lean-tools` and `python3 tools/lean/harness.py verify tensor-computations/TR-06/lean /tmp/nla-lean-tools` from the repository root. [Full dependency pins and receipt replay commands](../../docs/lean/proofs/TR-06/INTEGRATION_2026-12-01.md#reproduction).

Matthew J. Colbrook retains mathematical credit and George Stepaniants retains credit for the 58 original Lean sources. OpenAI Codex agents completed, packaged and independently reviewed the formal proof. The earlier [informal resolution](#resolution--2026-09-11) and [original problem archives](../../docs/lean/proofs/TR-06/originals-c4c7be59/manifest.json) document the mathematical history.

<!-- colbrook-unclaimed -->
## Resolution — 2026-09-11

**Affirmative resolution.** Matthew J. Colbrook's [complete manuscript, theorem in §1 and proof in §§2–4](../../references/colbrook-unclaimed-2026-09-11/manuscripts/TR-06.md) proves finite mean angular condition number for every admissible format and every $`r\ge3`$ under the original generic complex identifiability assumption. The proof uses the exact volume-Gaussian input distribution and the derivative of the individually normalized summands. A bounded semialgebraic graph controls the angular derivative on the unit link; homogeneity then gives a finite radial integral. It does not assert a format-uniform bound or finite mean for the ordinary condition number.

The complete source passed [independent Codex-agent proof review](../../references/colbrook-unclaimed-2026-09-11/verification/reviews/TR-06-review.md). [Authorship, AI assistance and verification record](../../references/colbrook-unclaimed-2026-09-11/README.md). No external human peer review or formal verification is asserted. The original target below is retained verbatim; the difficulty, importance and rating rationale above are historical. This entry no longer contributes to the open count.

[Manuscript PDF](../../references/colbrook-unclaimed-2026-09-11/manuscripts/TR-06.pdf). [Second independent review](../../references/colbrook-unclaimed-2026-09-11/verification/reviews/TR-06-second-review.md). 
<!-- /colbrook-unclaimed -->

## Context and notation

Fix $`d\ge3`$, $`n_j\ge2`$, and $`r\ge2`$. Assume generic complex identifiability: outside a proper algebraic exceptional set, a complex tensor of rank $`r`$ in this format has a unique unordered collection of $`r`$ rank-one summands. Let $`M_r`$ be the smooth identifiable locus of real rank-$`r`$ tensors, with induced Euclidean volume $`dV`$. The random input has density

```math
d\mu(A)=Z^{-1}e^{-\|A\|_F^2/2}\,dV(A).
```

For the addition map $`\Phi(a_1,\ldots,a_r)=\sum_i a_i`$ on rank-one tensors, let $`\Psi`$ be a local inverse at $`A`$. Use Frobenius norms and their product norm. Define

```math
\kappa(A)=\|D\Psi(A)\|_2,\qquad
\kappa_{\rm ang}(A)=\|D(p^{\times r}\circ\Psi)(A)\|_2,
\quad p(a)=a/\|a\|_F.
```

Values on measure-zero exceptional sets do not affect the expectations. This samples tensors by volume, not independent Gaussian summands.

## Problem statement

Under this probability model, prove or disprove

```math
\mathbb E_\mu\kappa_{\rm ang}(A)<\infty
```

for every admissible format and $`r\ge3`$. The rank-two case is a theorem. Normalizing each recovered summand inside the derivative is part of the definition; simply dividing the regular condition number by a scalar does not give this problem.

## Reference

Beltrán, Breiding, and Vannieuwenhoven, [*The Average Condition Number of Most Tensor Rank Decomposition Problems Is Infinite*](https://doi.org/10.1007/s10208-022-09551-1), *Foundations of Computational Mathematics* 23 (2023), 433–491: equation (6), Theorem 3, and Conjecture 2. The [author preprint](https://arxiv.org/pdf/1903.05527) labels the conjecture 1.10.

## Status check — 2026-09-10

Rechecked the [journal version, equation (6), Theorem 3 and Conjecture 2](https://doi.org/10.1007/s10208-022-09551-1), and searched for higher-rank angular-condition-number proofs. The theorem covers rank two, which the displayed target already excludes; no result proving finite mean for all admissible ranks at least three was located. The 2023 conjecture is the latest explicit statement checked, and a later unlocated result cannot be ruled out.

## Angular sensitivity and mixed moments at rank two

For the separate rank-two case covered by [Beltrán, Breiding and Vannieuwenhoven, Theorem 1.9](https://arxiv.org/abs/1903.05527), let $`M`$ be the larger summand norm. The proposed refinement is

```math
\mathbb E[\kappa^a\kappa_{\rm ang}^b M^c]<\infty
\quad\Longleftrightarrow\quad 3a+b+c<2,\qquad a,b,c\ge0.
```

The note also proposes tails asymptotic to positive multiples of $`x^{-2}`$ for both $`M`$ and $`\kappa_{\rm ang}`$. These claims concern a different rank from Matthew J. Colbrook’s higher-rank result above.

Write the terms as $`\lambda U,\mu V`$ with unit products, $`\lambda>0`$, and ordered mode angles $`t\beta_i`$ with $`1=\beta_1\ge\cdots\ge\beta_d>0`$. Put $`u=t\lambda`$, $`z=\lambda+\mu`$, $`v=|tz-u|`$ and $`B=\beta_2\beta_3`$. In the tangent frames from the TR-05 note, normalization removes the radial coordinates and divides the angular ones by the corresponding summand norms. At fixed interior ratios and $`u>0`$, the proposed limits are

```math
tM\to u,\qquad t\kappa_{\rm ang}\to
\frac{\sqrt2\|\beta\|}{u(\sum_{i< j< l}\beta_i^2\beta_j^2\beta_l^2)^{1/2}}.
```

The ordinary condition number grows like $`t^{-3}`$ while the volume density contributes $`t\,dt`$. This explains divergence at and above the threshold. For convergence, the note uses $`t\kappa_{\rm ang}\le C/(B\min(u,v))`$. With $`m=\sum(n_i-1)`$, the corresponding density bound contains $`B^2u^mv^m`$ times Gaussian decay in $`u,z`$, absorbing both small summand norms and small angle ratios below the threshold. The conclusions depend on the uniform change-of-variables estimates in the rank-two calculation.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-06 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The existing Lean verification does not cover this supplementary argument.
