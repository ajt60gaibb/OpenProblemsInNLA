# Passage classifications

Locations below are exact line numbers in the frozen `paper.tex`; “correct” concerns the written mathematics.
All reconstructed steps, including correct ones, continue in details 2–5. No passage is classified “error.”

- **C1 correct**, 50–83: zero/identity gives distance one, repetition gives the weak inequality, and existence is distinguished from the named family. Actual Lean content was not inspected.
- **C2 unclear**, 85–98: the attributions and earlier-result descriptions require the external sources, excluded from this review. They do not enter the mathematical deductions. The packet clearly identifies the dependencies.
- **C3 correct**, 219–233: the positive minimum is restricted to $m\ge1$; the zero-dimensional distance is zero and its classification is vacuous.
- **C4 correct**, 255–316: the similarity changes adjoints, not physical norms; the tensor-basis argument gives the full matrix identity $\Phi\mathcal L=0$, and the displayed vector test proves positivity.
- **C5 correct**, 338–359: the complementary block tends to $gF>0$, so its inverse exists; the stated actual Schur remainder has the claimed order.
- **C6 correct**, 378–428: all sixteen Gram entries check exactly. The ordered coefficients have the correct indices/adjoints; trace cyclicity permits the symmetrization and the Hermitian completed square is nonnegative.
- **C7 correct**, 471–496: the explicit test contributes minus one and plus two copies of the Schur quadratic term; every other omitted product is cubic before a rate is known.
- **C8 correct**, 500–519: strict positivity of the weight on the face turns the upper order bound into a norm bound; Hermitian block parts recover entire coefficient matrices with the displayed real inverse.
- **C9 correct**, 521–536: these are exact jets, not truncated expansions. Their partial traces and zero scalar cubic trace follow from the displayed perturbation traces and combined spectral trace zero.
- **C10 correct**, 539–594: transverse control precedes the energy estimate; all mixed quadratic terms are included. The $r^3$ and $t^2r$ terms are absorbed only after $r\to0$, yielding the quadratic rate.
- **C11 correct**, 597–636: the correction stays in the Hermitian-coefficient slice; positivity forces a negative semidefinite zero-trace limiting sum, hence zero; normalized $T$ and the orbit variables have a common subsequence.
- **C12 correct**, 639–663: the actual bound is $O(t^5)$, the remainder is $O(t^6)$, exact homogeneity gives the fourth coefficient, and no limiting matrices are assumed to commute.
- **C13 correct**, 665–689: compactness, rigidity and the rate-free slice produce the required competitor sequence; the traced obstruction then forces commutation and contradicts matching.
- **C14 correct**, 691–696: a positive constant dominating the upper constant allows strict comparison on a common neighborhood; square roots preserve it.
- **C15 correct**, 706–759: after the packet extension, both the exact finite certificate and its algebraic reduction check. Provenance assertions at 707–713 remain reported, not independently established.
- **C16 correct**, 698–704, 761–765, 957–961: the logical dependency and paper-only status of the supplement are clearly separated. Assertions about what Lean checked remain outside this review.

No rate is smuggled into the compactness/slice step, no matrix words are commuted inside the Gram calculation,
and no infinite-length conclusion is inferred from the finite-range supplement.
