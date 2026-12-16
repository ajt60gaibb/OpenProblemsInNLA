# Exact and analytical checks

All checks concern the frozen revision pinned in the [review](2026-12-15-reader-2.md).
No floating-point numerical optimization is used as proof evidence in this review.

## F: Explicit finite computations independently recomputed

- All nine manifest hashes; all twelve allowed matching edges and the two matchings' sum multiplicities.
- Weighted adjoint, R², the displayed E, E²=E, rank E=2, E containing v, and the reference spectral decomposition.
- Trace-one rho and its two positive eigenvalues on E: 5/28 and 23/28.
- All nine skew-basis tests for the linear trace; all three perturbation traces and eta cancellations.
- The flat kernel direction, transverse real inverse table, and its nonzero determinant.
- All sixteen Gram entries, independently expanded ordered coefficients and their symmetrization.
- The Schur reduction from G to K and all off-diagonal identities `K_ij b_i b_j = kappa`.
- Exact certificate congruences, 109 zero cyclic trace groups, and the full 52-dimensional relation kernel.
- Independence of the stated nine model words; both localizer kernels have dimension 26 and vanish exactly.
- The integer distinguished polynomial q_num belongs to its localizer kernel and has normalized trace 96844800.
- The supplied checker agrees with a separately written integer-matrix/cyclic-word replay.
- Independent row margins are respectively 116473600585422790351371072000,
  1287793287847172936666217600 and 1286028833066255336632560000, all strictly positive.
- Independent arithmetic replay rejects a changed constant Gram coefficient and a changed kernel entry.
- The base-P coefficient expansion, scalar zero-sum quartic identity, and sixteen cyclic fourth-power classes.

For the last trace computation, write c31=tr(A³B), c13=tr(AB³), c22=tr(A²B²), c1212=tr(ABAB).
With Y3=-A-B, the sum over pairs tr(Yi²Yj²) is tr(A⁴)+tr(B⁴)+2c31+2c13+3c22.
The sum of tr(Yj⁴) is 2tr(A⁴)+2tr(B⁴)+4c31+4c13+4c22+2c1212.
Twice the first minus the second is 2c22-2c1212, also tr([A,B]^*[A,B]).
The scalar version vanishes because the two words agree for scalars.

## V: Explicit arguments checked

The tensor basis and positive partial trace justify full matrix inversion and one-sided control.
The positive complementary gap justifies the actual Schur expansion, including its lambda-dependent error.
The test-matrix expansion gives the necessary inequality before any rate. Transverse inversion yields
`s=O(t²+r²)`; the actual energy gives `r² <= C(t⁴+t²r+r³)`, and the two absorptions yield `r=O(t²)`.
The cubic correction, forced zero sum, simultaneous compact limits and exact quadratic normalization follow.
The nonnegative fourth-order commutator and square force the forbidden commuting spectral matching.
Moment positivity plus the full relation kernel gives a unital star representation and the optimizer classification.
For Section 8 I checked arbitrary fixed multiplicity, divisibility matching, finite neighborhood intersection,
the quantifier formula, coordinate count, polynomial degree/norm bounds, projection recurrence, root continuity,
fiberwise quantifier induction, the endpoint root-free interval, and Gaussian rounding error versus the t⁵ gap.
The rounded real residues are distinct because `0 <= j < 18k < 32k`; the two squared-distance errors fit the gap.

Helpers `reader-2-check.py` and `reader-2-certificate.py`, and their raw `.txt` output, are retained only
in ignored local build storage. They import no Lean code and consult no earlier review or proof note.
