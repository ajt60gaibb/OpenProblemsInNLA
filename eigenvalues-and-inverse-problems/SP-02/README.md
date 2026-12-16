# SP-02 — The sharp off-diagonal threshold for spectral-subspace rotation

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2026-12-16

**Rating rationale:** Challenging reflects an optimal off-diagonal perturbation bound for arbitrary separated spectral sets; community impact is a sharp guarantee for invariant-subspace stability.

Let $`A`$ be a self-adjoint, possibly unbounded operator on a separable complex Hilbert space, with $`\sigma(A)=\sigma\cup\Sigma`$ for nonempty closed sets satisfying $`d=\mathop{\mathrm{dist}}\nolimits(\sigma,\Sigma)>0`$. Let $`P=E_A(\sigma)`$. Suppose a bounded self-adjoint perturbation $`V`$ is off-diagonal relative to this decomposition:

```math
PVP=0,\qquad (I-P)V(I-P)=0.
```

Writing $`O_r(S)=\{x\in\mathbb R:\mathop{\mathrm{dist}}\nolimits(x,S)< r\}`$ and $`Q=E_{A+V}(O_{d/2}(\sigma))`$, does

```math
\|V\|<\frac{\sqrt3}{2}d\quad\Longrightarrow\quad\|P-Q\|<1
```

hold universally? Here $`E_B`$ is the spectral projection measure of $`B`$, and norms are operator norms. No ordering of the two spectral sets is assumed.

The source retains the full operator setting, encompassing Hermitian block matrices in invariant-subspace computations. The threshold $`\sqrt3/2`$ already guaranteed separation of the perturbed spectral components. The question asked whether their maximal subspace angle stayed below $`\pi/2`$. The general-perturbation threshold is $`1/2`$.

## Resolution — 15 December 2026

**Lean verified, affirmative.** Ezzeri Esa, [*A uniform angle bound at the off-diagonal perturbation threshold*](../../references/esa-sp02-2026-12-15/paper.pdf),
Theorem 1.1 (p. 1; matrices in Sections 2–6, pp. 3–17; operators in Section 7, pp. 17–20), answers yes, with one
constant for all cases: there is an absolute $`\theta<1`$ such that, for every self-adjoint, possibly unbounded
$`A`$ and every bounded self-adjoint off-diagonal $`V`$ as above,

```math
\|V\|<\frac{\sqrt3}{2}d\quad\Longrightarrow\quad\|P-Q\|\le\theta<1.
```

The two spectral sets may interlace, no rank restriction is imposed, and $`\theta`$ does not depend on $`A`$,
$`V`$, $`d`$ or the Hilbert space. The constant cannot be increased: for $`A=\mathop{\mathrm{diag}}\nolimits(0,d)`$
with both off-diagonal entries of $`V`$ equal to $`\sqrt3 d/2`$, the eigenvalues of $`A+V`$ are $`-d/2`$ and
$`3d/2`$, so $`Q=0`$ and $`\|P-Q\|=1`$ (p. 1). Hence $`c_{\mathrm{opt-off}}=\sqrt3/2`$, the value Seelmann
conjectured. This settles the full question; the rank-one result below is a special case. Theorem 8.1 (p. 20),
on a limiting projection at equality, is proved in the paper only and is not needed for the answer.

The written argument passed informal AI audits: five reader tests of successive matrix revisions, reviews of the
operator Lean statement and of the operator proof's assembly, and a reader test of the final 23-page paper, which
found no gap. There has been no external human peer review. The ratings shown are historical.
[Paper, audit table, source files and AI disclosure](../../references/esa-sp02-2026-12-15/README.md).

## Lean proof and verification evidence

Added 15 December 2026. The public Lean repository is
[`savarin/NLA-SP-02-off-diagonal-rotation-threshold`, revision `7972a19`](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/tree/7972a197d4d9aab0d19fbc9789a4655f9c46e21e),
with toolchain `leanprover/lean4:v4.37.0-rc1` ([lean-toolchain](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/lean-toolchain)) and mathlib commit
`31ce06ea`, pinned in full in [lake-manifest.json](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/lake-manifest.json). Its spectral-theorem and Stone
library under `lean/Spectral/` is a port of `savarin/lean-spectral-theory` (commit `d19e279`) through the SP-01
repository (`a793523`), Apache-2.0.

The trusted statement is [`lean/Challenge.lean`](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/lean/Challenge.lean), which imports only mathlib.
The result declarations, proved in [`lean/Solution.lean`](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/lean/Solution.lean), are the operator theorems

- `NLA.SP02.operator_off_diagonal_threshold`
- `NLA.SP02.operator_off_diagonal_threshold_uniform`
- `NLA.SP02.operator_off_diagonal_threshold_sharp`

and their Hermitian-matrix versions

- `NLA.SP02.off_diagonal_threshold`
- `NLA.SP02.off_diagonal_threshold_uniform`
- `NLA.SP02.off_diagonal_threshold_sharp`

Their correspondence with the original target:

- **Space.** Every complex Hilbert space. Separability is not assumed, so the statement is stronger.
- **Operators.** $`A`$ is a linear map defined on a domain submodule and self-adjoint in mathlib's sense
  (equal to its densely defined adjoint); $`V`$ is a bounded self-adjoint operator with its operator norm;
  $`A+V`$ has exactly the domain of $`A`$.
- **Spectrum and gap.** The real spectrum is the set of real $`\lambda`$ for which $`A-\lambda`$ has no
  bounded, everywhere-defined two-sided inverse into the domain. It is the union of closed nonempty
  $`\sigma,\Sigma`$ whose points are at distance at least $`d>0`$; taking $`d`$ equal to the distance recovers
  the original.
- **Spectral measures and off-diagonality.** $`E_A`$ and $`E_{A+V}`$ are strongly countably additive
  projection-valued measures representing the operators. The theorem proves that both exist, and that every
  representing pair for which $`P=E_A(\sigma)`$ satisfies $`PVP=0`$ and $`(I-P)V(I-P)=0`$ has
  $`\|P-E_{A+V}(O_{d/2}(\sigma))\|<1`$.
- **Uniform constant.** The `_uniform` theorem chooses one $`\theta<1`$ before the Hilbert space and all the
  data, and bounds the same distance by $`\theta`$. This is stronger than the question.
- **Sharpness.** For every $`d>0`$, the example above on $`\mathbb C^2`$, with $`\|V\|=\sqrt3 d/2`$, both
  diagonal blocks of $`V`$ zero, $`Q=0`$ and $`\|P-Q\|=1`$ for every representing pair.

No assumption beyond the original target's is added. Claude Opus 5.5 reviewed these definitions and quantifiers,
and a separate GPT 6.1 Sol reviewer found the operator statements a faithful extension of the question
([statement review](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/reviews/2026-12-15-operator-statement-review.md),
[notes/operator-statement.md](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/notes/operator-statement.md)).

Reproduction, from the repository root:

- `lake exe cache get && lake build`
- `python3 scripts/check_boundary.py comparator.json`
- `bash scripts/run_comparator.sh` (Comparator with the NanoDa and Lean kernels; `LOCAL=1` outside Linux)
- `bash scripts/negative_control.sh` (must reject $`\|V\|<\sqrt3\,d`$ in place of $`\|V\|<\sqrt3 d/2`$)

The public verification record is GitHub Actions run
[49627059695](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/actions/runs/49627059695) on revision `7972a19`, 15 December 2026,
19:25–19:32 UTC: the build completed (8,071 jobs), the boundary check passed all five checks, and the
transitive axiom check reports only `propext`, `Classical.choice` and `Quot.sound` for all six declarations.
The negative control and Comparator, with both kernels, ran locally on macOS on 15 December 2026 on the same Lean
files ([final receipt](https://github.com/savarin/NLA-SP-02-off-diagonal-rotation-threshold/blob/7972a197d4d9aab0d19fbc9789a4655f9c46e21e/notes/final-check.json)). No `sorry`, custom axiom or native execution supports the
theorems. This update relies on those records; the catalog did not rerun the checks. The repository is queued
for submission to the Palomar registry. [AI disclosure](../../references/esa-sp02-2026-12-15/README.md#ai-disclosure).

## Sharp threshold for a rank-one off-diagonal block — 2026-11-28

**Partial result (AI-derived).** The conjectured guarantee holds if
$`PV(I-P)`$ has rank at most one, with no placement restriction on the
two spectral sets and with $`A`$ possibly unbounded. This includes all
off-diagonal perturbations of rank at most two. The unrestricted case
was open at the time.

Let $`v=\|V\|<\sqrt3 d/2`$ and $`Q_t=E_{A+tV}(O_{d/2}(\sigma))`$.
The off-diagonal spectral inclusion places the two perturbed components
within distance $`(\sqrt{d^2+4t^2v^2}-d)/2`$ of $`\sigma,\Sigma`$,
respectively. For $`0\le t\le1`$ these radii are bounded strictly below
$`d/2`$. [Seelmann, Sections 1–2](https://arxiv.org/pdf/1412.6294).
The [Hilbert–Schmidt projection estimate](../SP-01/README.md#sharp-threshold-for-rank-two-perturbations--2026-11-28)
applies between any two times because their cross-component distances
are bounded below by a common positive constant. Thus $`Q_t-P`$ is
compact and $`Q_t`$ is norm continuous.

Suppose $`t>0`$ is the first time with $`\|P-Q_t\|=1`$ and write
$`B=A+tV`$, $`Q=Q_t`$. Both directed gaps reach one by continuity
and their equality before this time. Compactness gives nonzero
finite-dimensional defect spaces

```math
X=\mathop{\mathrm{ran}}\nolimits P\cap\ker Q,\qquad
Y=\ker P\cap\mathop{\mathrm{ran}}\nolimits Q.
```

Indeed, $`P(I-Q)P`$ and $`(I-P)Q(I-P)`$ are compact positive
operators of norm one, and their eigenvalue-one spaces are
$`X`$ and $`Y`$, respectively.

Both spaces lie in $`\mathop{\mathrm{Dom}}\nolimits A`$. To check this for an
unbounded $`A`$, $`P,Q`$ preserve $`\mathop{\mathrm{Dom}}\nolimits A`$ and
$`[A,Q]=-t[V,Q]`$ is bounded. Then $`K=(P-Q)^2`$ preserves the
domain and has bounded commutator with $`A`$. Differentiation on
$`\mathop{\mathrm{Dom}}\nolimits A`$ shows that conjugating $`K`$ by
$`e^{isA}`$ changes it in norm by $`O(|s|)`$. The contour formula
for the spectral projection $`R`$ onto the isolated eigenvalue one
of $`K`$ and the resolvent identity give the same estimate for $`R`$.
For $`f\in\mathop{\mathrm{Dom}}\nolimits A`$,
$`\|(e^{isA}-I)Rf\|=O(|s|)`$ as a consequence. The spectral theorem
then gives $`Rf\in\mathop{\mathrm{Dom}}\nolimits A`$ by Fatou's lemma applied
to the squared difference quotients. The range of $`R`$ is finite
dimensional, so density implies that the whole range lies in the
domain. In particular it contains $`X`$ and $`Y`$.

For every $`x\in X`$ and $`y\in Y`$, $`\langle x,Vy\rangle=0`$,
because $`By\in\mathop{\mathrm{ran}}\nolimits Q`$ and
$`Ay\in\ker P`$. Write the nonzero off-diagonal block as
$`PV(I-P)=u w^*`$, with $`u\in\mathop{\mathrm{ran}}\nolimits P`$ and
$`w\in\ker P`$. Either every $`x\in X`$ is orthogonal to $`u`$ or
every $`y\in Y`$ is orthogonal to $`w`$. Thus the off-diagonal
perturbation vanishes on $`X`$ or on $`Y`$. On that nonzero defect
space the operators $`A`$ and $`B`$ agree and both leave it invariant.
A common eigenvector there has its eigenvalue in an original
spectral component and in the opposite perturbed component, which
are disjoint by the inclusion above. This contradiction proves
$`\|P-Q_1\|<1`$.

For sharpness take $`A=\mathop{\mathrm{diag}}\nolimits(0,d)`$ and $`\sigma=\{0\}`$,
with the two off-diagonal entries of $`V`$ equal to $`\sqrt3 d/2`$.
Then $`A+V`$ has eigenvalues $`-d/2,3d/2`$. The prescribed open
neighborhood gives $`Q=0`$ and the projection difference has norm one.

## References

 A. Seelmann, *Notes on the subspace perturbation problem for off-diagonal perturbations*, Proceedings AMS 144 (2016), 3825–3832, §1, (1.1)–(1.4), and Theorem 2.5 ([primary manuscript](https://arxiv.org/pdf/1412.6294); [journal](https://doi.org/10.1090/proc/13118)). A. Seelmann, *Unifying the treatment of indefinite and semidefinite perturbations in the subspace perturbation problem*, Operators and Matrices 15 (2021), 1181–1188 ([primary paper](https://files.ele-math.com/articles/oam-15-74.pdf)), treats a different extension of the perturbation hypotheses. Cinna Davis posted [a separate proposed proof](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/kmm-subspace-perturbation/proof.md) on 12 December 2026.

## Status check — 2026-09-08

 The 2016 paper explicitly conjectures $`c_{\mathrm{opt-off}}=\sqrt3/2`$ and proves $`c_{\mathrm{opt-off}}>0.6940725`$. The 2021 extension does not attain this off-diagonal endpoint. Searches for “off-diagonal subspace perturbation”, “0.6940725”, “sqrt 3”, “optimal constant”, “conjecture”, and 2024–2026 found no resolution. This is a historical-source entry with a bounded later-literature check, not a certified claim of present openness.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

## Audit update — 2026-09-10

Rechecked [Seelmann's account](https://arxiv.org/pdf/1412.6294) and the [2021 follow-up](https://files.ele-math.com/articles/oam-15-74.pdf). The proved sufficient constant above 0.694 remains below the conjectured threshold $`\sqrt3/2`$. Searches for subsequent off-diagonal optimal-threshold results found no general proof or counterexample. A smaller sufficient constant is progress but not a proved subfamily of the optimal-constant determination.
