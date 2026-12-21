# MI-02 independent referee report

Reviewed line by line on 2026-12-14 by Codex (`outside_read_mi02`), using only the two files below for mathematics.

- [MI-02.tex](MI-02.tex) SHA-256 `059646ea0dc7808fc5bb19aaf78d6e4e79a33c15b5539a4d1dc6068044ebcbca`
- [question.txt](question.txt) SHA-256 `059fe50c234d37d0f736e32bce5a5b4190be857d505aff1f40c9370fe770a448`

**Verdict — proved by the written argument.** The answer to the supplied question is yes.
I found no mathematical error, unsupported step requiring repair, or mismatch of scope.

For every integer $n\ge1$, complex positive definite $n\times n$ matrices $A,B$, real $t\in[0,1]$,
and every two-sided unitarily invariant norm, the result is
$\|A^t B^{1-t}+B^t A^{1-t}\|\le\|A+B\|$.
I also checked both weak majorizations in lines 30–43, including the intermediate bound by the eigenvalues
of $((A^q+B^q)/2)^{1/q}$ for the half-sum, with $q=\max(t,1-t)$. The second bound holds in matrix order.
Both comparisons extend to positive semidefinite inputs when $0<t<1$.

## Main checks

- Lines 55–114 give the product and trace inequalities by exterior powers. The trace step applies to
  the fractional powers in the series at lines 228–246, including singular inputs.
- Lines 118–179 preserve the order of the crossed products. In the dilation both sides of $X$ are
  supported on the range of $D$, so compression loses only zeros.
- Lines 183–224 give the correct sign. The double commutator contributes a nonnegative trace.
  The polar symmetry negates the endpoint trace, including for discontinuous odd monotone weights.
- Lines 248–306 handle both orientations of the scalar integral. The chord estimate and both ranges
  of the bound for $v$ check algebraically.
- Lines 310–361 retain complete pairs of opposite eigenvalues. The coefficient of the logarithm
  is exactly the odd weight in the trace lemma.
- Lines 363–389 require only separate eigenvalue comparisons with $W_\theta$. The threshold at
  the $k$th eigenvalue of $T$ attains the minimum for the right list.
- Lines 391–413 use scalar supporting lines, then weighted partial sums. The weights match the
  eigenvalues of $H$ in the order of $W_0$. No simultaneous diagonalization of $W$ and $H$ is needed.
- Lines 127–145 cover the midpoint by continuity, the upper half by adjoints, and both endpoints by equality.

An optional clarification at line 389 would be to state $\theta=\lambda_k(T)$ explicitly.
The existing cutoff argument suffices. See [review-details.txt](review-details.txt) for the derivations.
