# Review of paper/paper.tex, 12 December 2026

1. **Verdict:** correct; no mathematical gap. Seven presentation fixes, all applied the same day.
2. **What was read:** `paper/paper.tex` before the fixes, 338 lines, SHA-256
   `1ef08418fa1113c3ad0960d01ea134b3298684741acde1ed0dc1d9048181ad98`, and its PDF
   (SHA-256 `13841b97…`).
3. **Who:** an AI referee (a Claude subagent with no prior context), asked to find an error.
   It took no part in writing the proof. No human expert has reviewed the paper yet.
4. **What was checked**
   - By hand: every displayed identity and inequality; both integrations by parts, including the
     boundary terms; the Fourier transform of K, its 2π normalization and its value at ξ = ±1;
     the eigenvector expansion; the directions of the distance bounds where Lemma 2.1 is used;
     the orthogonality argument for ‖P − Q‖; the boundary example.
   - Numerically: ‖K‖₁ = 3.872142 and the bound 0.914 in the remark; the kernel's Fourier
     transform at four points; 400 random Hermitian examples (dimension 2–8, interlaced spectra,
     ‖V‖/d up to 0.4999) and an adversarial search at ‖V‖/d = 0.2, 0.4, 0.49, with no violation
     of any lemma or of the theorem. The smallest score found was about π(1 − c²), so the
     positive-score lemma looks loose by a factor of about 2.
5. **What was not checked:** the Lean files; the literature claims (the citations were checked
   separately against public records the same day).

## Fixes applied

| Issue | Fix |
|---|---|
| The unbounded-operator remark was a sketch | Written out: the domain of B, the factorization on dom A, the derivative for every vector, and the cell approximation in the blind spot |
| A figure typo, "‖Qx‖ ≥ R/‖K‖₁ = γ" | The figure was redrawn; it now reads ‖Qx‖ ≥ γ |
| The small-V comparison named Davis–Kahan, which does not apply to interlacing | Replaced by estimates of the form δ‖EF‖ ≤ c‖E(A − B)F‖ (Bhatia, Davis and McIntosh, 1983) |
| The boundary example relied on the window being open | Now V = diag(d/2, −d/2), so B = (d/2)I and ‖P − Q‖ = 1 for any window |
| The inner-product convention was implicit | Stated: conjugate-linear in the first argument |
| "No unit vector is perpendicular" undersold ‖P − Q‖ < 1 in infinite dimensions | Now "the two ranges stay uniformly less than a right angle apart" |
| Two small steps were implicit | The per-piece bound in the final step and "for every unit vector" in Lemma 2.3 |
