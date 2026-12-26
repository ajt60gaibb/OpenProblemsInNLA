# SP-01 — The sharp generic threshold for spectral-subspace rotation

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2026-12-20

**Rating rationale:** Challenging reflects a sharp perturbation threshold without geometric separation assumptions beyond a spectral gap; community impact is the stability of spectral subspaces.

Let $`A`$ be a self-adjoint, possibly unbounded operator on a separable complex Hilbert space. Suppose $`\sigma(A)=\sigma\cup\Sigma`$, where the two nonempty closed sets satisfy $`d=\mathop{\mathrm{dist}}\nolimits(\sigma,\Sigma)>0`$. For a bounded self-adjoint perturbation $`V`$, set

```math
P=E_A(\sigma),\qquad Q=E_{A+V}(O_{d/2}(\sigma)),\qquad
O_r(S)=\{x\in\mathbb R:\mathop{\mathrm{dist}}\nolimits(x,S)< r\},
```

where $`E_B`$ denotes the spectral projection measure of $`B`$.

Does $`\|V\|< d/2`$ always imply $`\|P-Q\|<1`$? All norms are operator norms. Equivalently, is the optimal universal constant $`c_{\mathrm{opt}}=1/2`$ for guaranteeing that the maximal angle $`\arcsin\|P-Q\|`$ is strictly below $`\pi/2`$?

The two spectral sets may interlace: no ordering or disjoint-convex-hull hypothesis is imposed. The source's operator formulation is retained; Hermitian matrix invariant-subspace perturbation is its finite-dimensional setting. This problem concerns subspace orientation after perturbation, beyond preservation of a spectral gap.

## Resolution — 15 December 2026

**Lean verified, affirmative.** Ezzeri Esa, [*The half-gap theorem for spectral subspaces*](../../references/esa-sp01-2026-12-15/paper.pdf),
Theorem 1.2 (p. 1; operator proof in Section 3, pp. 6–12), answers yes: for every self-adjoint, possibly
unbounded $`A`$ and every bounded self-adjoint $`V`$ as above,

```math
\|V\|<\frac d2\quad\Longrightarrow\quad\|P-Q\|<1.
```

The two spectral sets may interlace, and no rank restriction is imposed. Example 1.3 (p. 1) shows that the
constant cannot be increased: for $`A=\mathop{\mathrm{diag}}\nolimits(0,d)`$ and
$`V=\mathop{\mathrm{diag}}\nolimits(d/2,-d/2)`$, $`\|V\|=d/2`$ and $`\|P-Q\|=1`$. Hence
$`c_{\mathrm{opt}}=1/2`$. This settles the full question; the rank-two result below is a special case.

The written argument passed informal AI audits: a referee read the first draft, the agent that assembled the
merged revision checked every derivation, and two independent reader tests of the final text passed with
zero marks. There has been no external human peer review. The ratings shown are historical.
[Paper, audit table, source files and AI disclosure](../../references/esa-sp01-2026-12-15/README.md).

## Related work

On 12 December 2026, Cinna Davis publicly posted a separate proposed proof of
the same unrestricted half-gap theorem using weighted estimates on spectral
intervals and a continuation argument. The write-up also proposes the sharp
$`\sqrt{3}/2`$ off-diagonal threshold for [SP-02](../SP-02/README.md).
[Davis's write-up](https://itsdavis.com/solved-conjectures/results/kmm-subspace-perturbation/) ·
[Dated proof snapshot](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/kmm-subspace-perturbation/proof.md).

### Claimed sharp rotation curve — 20 December 2026

[Issue #468](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/468) links [*A Sharp Nonlinear Bohr–Favard Inequality and the Exact Spectral Subspace Perturbation Bound*](https://github.com/budleigh/qmath/tree/001-nonlinear-bohr-favard/v1.0.0/papers/001-nonlinear-bohr-favard), Theorem 1.4 and Proposition 3.4, which claim the sharp universal bound $`\|P-Q\|\le\sin(\pi c/2)`$ at $`c=\|V\|/d<1/2`$. This is a quantitative follow-up to the half-gap theorem and addresses Open Question 1 of Esa's paper. The submission, attributed to the autonomous research agent Gemini Neon, reports that its Lean upper bound covers finite-dimensional complex self-adjoint operators. The unbounded-operator extension and operator sharpness are manuscript results, not formalized there. This related-work note does not change the verification status of the original SP-01 target.

## Lean proof and verification evidence

Added 15 December 2026. The public Lean repository is
[`savarin/NLA-SP-01-subspace-rotation-threshold`, revision `a793523`](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/tree/a793523df5c8f0a5e0f06b72fea90dc36701a83b),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/lake-manifest.json). Its spectral-theorem and Stone
library under `lean/Spectral/` is a port of `savarin/lean-spectral-theory` (commit `d19e279`), Apache-2.0.

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/lean/Challenge.lean), which imports only mathlib.
The result declarations, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/lean/Solution.lean), are

- `NLA.SP01.operator_half_gap_threshold`
- `NLA.SP01.operator_half_gap_threshold_sharp`
- `NLA.SP01.half_gap_threshold` and `NLA.SP01.half_gap_threshold_sharp` (the Hermitian-matrix versions)

Their correspondence with the original target:

- **Space.** Every complex Hilbert space. Separability is not assumed, so the statement is stronger.
- **Operators.** $`A`$ is a linear map defined on a domain submodule and self-adjoint in mathlib's sense
  (equal to its densely defined adjoint); $`V`$ is a bounded self-adjoint operator with its operator norm;
  $`A+V`$ has exactly the domain of $`A`$.
- **Spectrum and gap.** The real spectrum is the set of real $`\lambda`$ for which $`A-\lambda`$ has no
  bounded two-sided inverse into the domain. It is the union of closed nonempty $`\sigma,\Sigma`$ whose
  points are at distance at least $`d>0`$; taking $`d`$ equal to the distance recovers the original.
- **Spectral measures.** $`E_A`$ and $`E_{A+V}`$ are strongly countably additive projection-valued
  measures representing the operators. The theorem proves that both exist, and that every representing
  pair satisfies $`\|E_A(\sigma)-E_{A+V}(O_{d/2}(\sigma))\|<1`$.
- **Sharpness.** For every $`d>0`$, the example above on $`\mathbb C^2`$, with $`\|V\|=d/2`$ and $`\|P-Q\|=1`$
  for every representing pair.

No assumption beyond the original target's is added. Claude Opus 5.5 reviewed these definitions and
quantifiers; at the author's request the conclusion covers every representing pair
([notes/operator-statement.md](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/notes/operator-statement.md)).

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `python3 scripts/check_boundary.py comparator.json`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels)
- `python3 scripts/operator_negative_control.py check` (must reject $`\|V\|< d`$ in place of
  $`\|V\|< d/2`$, and an existential in place of the universal quantifier over representing pairs)

The public verification record is GitHub Actions run
[49585866958](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/actions/runs/49585866958) on revision `a793523`, 15 December 2026,
16:11–16:13 UTC: the build completed (6,617 jobs), the boundary check passed all five checks, and the
transitive axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for all four
declarations. The negative control and Comparator, with both kernels, ran locally on macOS on
14 December 2026 on the same Lean files ([block 2](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/notes/verification-2.md),
[block 3](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523df5c8f0a5e0f06b72fea90dc36701a83b/notes/verification-3.md)).
No `sorry`, custom axiom or native execution supports the theorems. This update relies on those
records; the catalog did not rerun the checks. The repository will be submitted to the Palomar
registry as soon as RA-01's registration there is complete. [AI disclosure](../../references/esa-sp01-2026-12-15/README.md#ai-disclosure).

## Sharp threshold for rank-two perturbations — 2026-11-28

**Partial result (AI-derived).** The half-gap guarantee holds for every
self-adjoint perturbation of rank at most two, including indefinite
perturbations and unbounded $`A`$. More generally, under $`\|V\|< d/2`$
it holds whenever

```math
\|V\|_{\mathrm{HS}}<\sqrt{2}\,(d-\|V\|),
```

where $`\|\cdot\|_{\mathrm{HS}}`$ is the Hilbert–Schmidt norm. No
placement condition on the spectral sets is required. The unrestricted
threshold was open at the time. The earlier rank-one result for bounded $`A`$
uses a determinant identity. [Gebert, Theorem 2.10](https://arxiv.org/abs/1705.02796).

**Hilbert–Schmidt projection estimate.** Suppose self-adjoint $`S,T`$
differ by a bounded Hilbert–Schmidt operator $`W=T-S`$. Let $`E,F`$
be their respective spectral projections onto selected components.
Assume each selected component has distance at least $`g>0`$ from
the other operator's complementary component. Then

```math
\|E-F\|_{\mathrm{HS}}^2
=\|E(I-F)\|_{\mathrm{HS}}^2+\|(I-E)F\|_{\mathrm{HS}}^2
\le \frac{\|W\|_{\mathrm{HS}}^2}{g^2}.
```

Indeed, $`E(I-F)`$, regarded as an operator from $`\mathop{\mathrm{ran}}\nolimits(I-F)`$
to $`\mathop{\mathrm{ran}}\nolimits E`$, solves the weak Sylvester equation with
left operator $`S|_{\mathop{\mathrm{ran}}\nolimits E}`$, right operator
$`T|_{\mathop{\mathrm{ran}}\nolimits(I-F)}`$, and forcing $`-EW(I-F)`$.
The analogous forcing for $`(I-E)F`$ is $`-(I-E)WF`$. On the Hilbert
space of Hilbert–Schmidt operators the joint spectral calculus for
left and right multiplication solves each equation by applying the
multiplier $`(s-t)^{-1}`$ to its forcing. The joint spectral projections
on rectangles act by compression with the left and right spectral
projections. The multiplier is bounded by $`1/g`$ and the resulting
operator satisfies the weak equation by testing on the two domains.
A bounded homogeneous weak solution intertwines both resolvents and
therefore both spectral measures. Disjoint left and right spectra force
that solution to vanish. This identifies the Hilbert–Schmidt solutions
with the displayed projection products. The two forcing blocks have
orthogonal left and right supports, so their squared norms sum to at
most $`\|W\|_{\mathrm{HS}}^2`$.

**First possible right angle.** Write $`v=\|V\|`$ and use the path
$`Q_t=E_{A+tV}(O_{d/2}(\sigma))`$ for $`0\le t\le1`$. The usual
spectral inclusion for bounded self-adjoint perturbations places the
two components within distance $`tv`$ of $`\sigma,\Sigma`$,
respectively. Thus the cross distances for times $`s,t`$ are at least
$`d-(s+t)v\ge d-2v`$. The estimate applied to $`(t-s)V`$ shows that
$`t\mapsto Q_t`$ is continuous in Hilbert–Schmidt differences. Applied
from time zero it gives $`\|P-Q_t\|_{\mathrm{HS}}\le t\|V\|_{\mathrm{HS}}/(d-tv)<\sqrt2`$.

Whenever $`\|P-Q_t\|<1`$, the two directed gaps
$`\|P(I-Q_t)\|`$ and $`\|(I-P)Q_t\|`$ coincide. In fact,
$`P|_{\mathop{\mathrm{ran}}\nolimits Q_t}`$ is invertible onto $`\mathop{\mathrm{ran}}\nolimits P`$
because both it and its adjoint are bounded below. Its polar
decomposition identifies the two squared gap operators. Consequently,
at a first time with $`\|P-Q_t\|=1`$, continuity would make both
directed gaps equal to one. Their squared Hilbert–Schmidt norms would
sum to at least two, a contradiction.

For rank at most two, $`\|V\|_{\mathrm{HS}}\le\sqrt2\,v`$ verifies
the sufficient condition whenever $`v< d/2`$. Sharpness in this class
follows from $`A=\mathop{\mathrm{diag}}\nolimits(0,d)`$, $`\sigma=\{0\}`$ and
$`V=\mathop{\mathrm{diag}}\nolimits(d/2,-d/2)`$. At equality the open interval
$`O_{d/2}(\sigma)`$ excludes the eigenvalue $`d/2`$ of $`A+V`$ and
$`\|P-Q\|=1`$.

## References

 A. Seelmann, *Notes on the subspace perturbation problem for off-diagonal perturbations*, Proceedings AMS 144 (2016), 3825–3832, introduction p.3826, the paragraph on general perturbations ([primary manuscript](https://arxiv.org/pdf/1412.6294); [journal](https://doi.org/10.1090/proc/13118)). Seelmann, *On an estimate in the subspace perturbation problem*, Journal d'Analyse Mathématique 135 (2018), 313–343 ([primary manuscript](https://arxiv.org/abs/1310.4360)). Seelmann, *Unifying the treatment of indefinite and semidefinite perturbations in the subspace perturbation problem*, Operators and Matrices 15 (2021), 1181–1188, Theorems 1.1–1.2 ([primary paper](https://files.ele-math.com/articles/oam-15-74.pdf)).

## Status check — 2026-09-08

 The 2021 generic theorem retains the sufficient constant $`c_{\mathrm{crit}}=0.4548399\ldots`$; its sharp theorem at a larger threshold assumes extra spectral separation. The 2018 paper's solved optimization problem determines an upper angle bound, not the conjectured threshold. Searches for “subspace perturbation”, “optimal constant”, “1/2”, “Seelmann”, “conjecture”, and 2024–2026 found no resolution. No recent explicit reaffirmation of the exact endpoint conjecture was located; the status evidence is bounded.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

## Audit update — 2026-09-10

Rechecked [Seelmann's primary account](https://arxiv.org/pdf/1412.6294) and the [2021 perturbation paper](https://files.ele-math.com/articles/oam-15-74.pdf). The generic sharp threshold remains distinct from the established sufficient constants and stronger results under extra geometry. Searches for subsequent optimal generic subspace-rotation thresholds found no solution; these nonsharp estimates do not complete the displayed optimum.
