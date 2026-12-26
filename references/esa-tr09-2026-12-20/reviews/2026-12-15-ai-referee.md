Reviewer: GPT 6.1 Sol

Verdict: **error, localized to the arithmetic and invariant in Section 6.1.**

The answer to “is every claim proved?” is no: the proposed witness gives
\(R_0=A(2I-ee^\top)\), whereas line 398 says \(R_0=A\). For every \(r\ge2\), its columns
2 through \(r\) also contradict the invariant asserted at lines 408–409. An exact failing instance
appears below. This is an error in the written witness, **not a counterexample to the almost-sure
recovery theorem**. I found no other substantive error in the conditional recovery argument or in
the match to the catalog's algorithmic model. In particular, the final interpolation and the
uniqueness of the joint solves check out under the explicitly listed rank assumptions.

The discrepancy appears local: it does not make the displayed \(R_0\) singular. I am not claiming
that it obstructs the construction. Per the brief, this report identifies the error without
supplying a replacement witness or rewriting its induction.

Reviewed source: `../tr09-check/unique-als.md`, 452 lines, SHA-256
`7c5b5be319e08cf593a3182bbf95b2623a2d4299bac989df87deded1cd5875c2`.
Catalog: local `OpenProblemsInNLA`, commit `a80a92e75fe1cc51c038c1cc9e572ef7860f09eb`,
`tensor-computations/TR-09/README.md`. No network was used. This verdict was written before opening
the author's `answer.md`, `work.md`, or `check.py`; the author's check program was not used.

Evidence terminology: conditional arguments below are checked derivations under their stated
assumptions. The witness equality is refuted by an exact instance, checked independently by this
reviewer and the attached rational program. Finite examples do not prove the universal theorem.

## Claim and Section 1: algorithm, constants, initialization, and schedule

**Checked, subject to the genericity issue identified in Section 6.1.**

The initialization uses only dimensions, fixed rational constants, and independent signs. There
are \(r+4\) sign bits for \(r\ge2\): \(r\) columns of \(F\), \(f\), and \(g,h,u\). Although slots
share directions and all first factors start at zero, the catalog does not require independent
entries or a continuous initialization law. This is a specified random distribution independent
of both the tensor and its hidden factors.

The slot count is
\[
r+r+1+6r+(3r-1)=11r.
\]
The selected block always consists of all coordinates of the stated columns in exactly one mode.
No equations or constraints are imposed on those coordinates beyond ordinary least squares.
The singular-design and strict-decrease guards, early success, terminal failure, and absence of
restarts are explicit. Nonselected slots remain in the objective at their current values.

For the constants,
\[
\kappa_4(b)=\frac{4(1-b/2)}{5(1+b^2)},\qquad
\alpha(1)=\frac1{50},\qquad
\kappa_1(1)=\frac{1225}{2501},\qquad
\tau(1)=\frac{49}{5002}.
\]
For \(0<b\le1\), \(0<\kappa_4(b)\le4/5\), hence
\(0<\alpha(b)\le2b/25<b\). Also \(49/5002<1/50\). These give the stated ordering of
the positive preparation slopes. Every \(\kappa_i\) is positive and their product is less than one.

Preparation ends with an \(X\) block. Counting the eleven alternating visits in each cycle gives
the four principal modes \(Y,X,X,Y\) in the first cycle and \(X,Y,Y,X\) in the second, as claimed.
All intervening visits alternate modes; there are no two consecutive same-mode blocks. Each
pair ends in \(X\), and the terminal block is in \(Z\). The exceptional extra-slot rules are
unambiguous. A fresh \(L_j\) is selected in \(X\) once, then in \(Y\) once if \(j>r\), then in
the final \(Z\) block. This establishes the asserted freezing of its first and second factors.

Strict residual decrease, uniqueness, and the exact solve count require the successful-event
argument below; they do not follow merely from the definition of the guards.

## Section 2: first solves and auxiliary projections

**Checked under the stated rank and invertibility assumptions.**

For \(r=1\), the initial second and third vectors have norm one. With
\(s=b_1^\top y_0\), \(t=c_1^\top z_0\), the three normal equations give, successively,
\[
x=st a_1,\qquad y=b_1/s,\qquad z=c_1/t.
\]
The smoothing makes all denominators nonzero almost surely. The first block changes a nonzero
projection; the second changes it unless \(b_1\) lies on the first coordinate axis; the third
changes it unless \(c_1\) lies on that axis. Those exceptional events are null for \(n\ge2\).
Each scalar design is nonzero, so all three minimizers are unique, and the last tensor is exact.

For \(r\ge2\), \(Q^\top=S^{-1}B^\top\). Therefore
\[
PQ^\top=ADB^\top=T(g),\quad
P\widehat\Lambda Q^\top=AEB^\top=T(h),\quad
T(v)FQ^\top=T(v).
\]
The assertion \(f\notin\mathcal B\) follows directly: \(f=Bv\) would imply
\(0=F^\top Bv=S^\top v\), hence \(v=0\), a contradiction.

In the first \(X\) solve, the invertible linear change of unknowns is
\[
(X_G,X_U,x_V)\longmapsto(X_G,X_U+X_Gee^\top,x_V).
\]
Orthogonality of \(g,u\) and of \([F,f]\) then gives exactly line 167, including the definition
\(R_0=T(u)F-Pee^\top\). This proves uniqueness as well as the formula. The nonzero \(g\)
projection gives strict decrease.

In the first \(Y\) solve, full rank of \(P\) forces \(Y_G=Q\) if the \(g\) slice is fitted.
Since \(R_0\) is a basis of \(\mathcal A\), \(a\) solving \(R_0a=v_0\) is unique. Substitution gives
\[
Pee^\top Q^\top+R_0Q^\top-R_0af^\top+v_0f^\top=T(u).
\]
Thus the lower bounds zero for both slices are simultaneously attained, uniquely. The preceding
\(g\) fit was \(T(g)FF^\top\), different from \(T(g)\) because its row space is \(\mathcal B\ne
\operatorname{col}F\). This also proves strict decrease. The \(h\) slice has not changed.

For the projection formula, the third-mode inner products are
\[
\langle h-dg,g+ah\rangle=a-d,\qquad\|g+ah\|^2=1+a^2.
\]
Consequently the unrestricted optimum increment is
\(\theta(a-d)T(h)/(1+a^2)\). Subtracting its tensor product with \(g+ah\) leaves
\[
\theta\frac{1+ad}{1+a^2}T(h)\otimes(h-ag).
\]
The decrease is exactly the quantity in line 195. This derives (1), including its normalization.

At the first auxiliary visit, the desired new matrix \(M\) is nonzero and has rank \(r\).
The \(X\) solve projects it onto the rows of \(F^\top\), giving \(MF\). The ensuing \(Y\)
solve attains the unrestricted matrix optimum because \(MFQ^\top=M\). Since \(MF\) has full
column rank, that solution is unique. Both improvements are strict: \(MF\ne0\), and
\(MFF^\top\ne M\) by the row-space condition.

For later visits I checked every type of transition in the preparation and cycle lists.
Positive slopes are entered from smaller slopes, negative slopes from larger slopes, and
\(H_0\) is entered from \(-1\). Every adjacent pair has \(1+ad>0\) and distinct slopes.
Increments to each fixed group therefore have the same nonzero scalar sign. Its accumulated
matrix never vanishes; rescaling the selected factor realizes the next optimum, and the frozen
factor retains rank \(r\). Thus its block design is injective. Preparation leaves a positive
constant \(\theta_1\) multiplying \(T(h)\otimes h\), and preserves the fitted \(u\) slice.

## Section 3: principal plane trajectory

**Checked.**

After list \(i\), returning to slope zero adds
\(-a_i'\theta\prod_{\ell\le i}\kappa_\ell\,T(h)\); the return transition has factor one.
The identity \(\alpha=b\kappa_4/10\), together with \(\kappa_2\kappa_3=1/10\), gives
\(d_1=-b\tau\). Directly, \(d_2=-\kappa_1/10\), \(d_3=\kappa_1/10\), and \(d_4=b\tau\).
Hence the cumulative coefficients are \(t,wt,t,0\), with
\(w=1+d_2/d_1>1\).

All conjugated diagonal matrices commute. Since \(W\widehat H=\widehat J\), multiplication
of each of the eight pairs in the table gives the products with multipliers \(H,J,H,I\).
Each row changes precisely the scheduled factor. Full column rank of the frozen factor gives
uniqueness for the unconstrained plane fit. Both principal factors reset to \((P,Q)\).

The second cycle starts with residual multiplier \(\tau(b_\star)\theta_j\), so its parameter is
\(-\tau(1)\tau(b_\star)\theta_j\), identical to that of the first cycle. If
\(\eta=\tau(b_\star)\tau(1)\), then \(0<\eta<1\) and \(t_j=t_1\eta^{j-1}\). The nodes are
therefore distinct and nonzero, without any assumption on the tensor.

Finally,
\[
JH^{-1}-I=(w-1)t\Lambda(I+t\Lambda)^{-1},
\]
and
\(P\widehat R=ADRS\), \(Q\widehat R^\top=BR S^{-\top}\) for diagonal \(R\).
Applying these to the first column yields exactly both sums in (3). The transpose convention
in the second factor is correct for a nonorthogonal \(S\).

## Section 4: simultaneous plane and third-slice fits

**Checked conditional on precisely the listed bases and nonzero coefficients.**

The tensor objective splits orthogonally into the \(g,h\) plane, the \(u\) slice, and a frozen
orthogonal complement. At a principal visit, only \(G\) can change the plane, so the plane
minimum from Section 3 is a lower bound for the joint solve. The \(u\)-slice lower bound is zero.
The following increments attain both lower bounds, which justifies solving them separately.

For an \(X\) visit, write \(y=Y_Uc+\gamma f\) in the indicated independent basis. Then
\[
\Delta x\,y^\top+(-\Delta x c^\top)Y_U^\top+(-\gamma\Delta x)f^\top=0.
\]
For a default \(Y\) visit, \(x=X_Uc\) gives
\[
x\Delta y^\top+X_U(-\Delta y c^\top)^\top=0.
\]
For the exceptional visit, \(x=X_{U_{2:r}}c+\nu_jx_{L_j}\) gives
\[
x\Delta y_j^\top+X_{U_{2:r}}(-\Delta y_jc^\top)^\top
+x_{L_j}(-\nu_j\Delta y_j)^\top=0.
\]
These are identities in the actual current columns, so frozen earlier compensations cause no
unaccounted residual. They preserve the asserted column-space containments. A full-rank
\(X_U\) consequently spans \(\mathcal A\); a full-rank \([Y_U,f]\) spans
\(\mathcal B+\mathbb Rf\); the replacement basis spans \(\mathcal A\).

For uniqueness, a kernel perturbation must have zero plane contribution. Injectivity of the
frozen principal factor forces its principal unknowns to be zero. Independence of the extra
slice basis then forces every extra unknown to be zero. Thus the entire block design, including
all freely varying coordinates, is injective. Positive plane decrease proves strict decrease of
the full objective. This excludes a hidden tie or a prescribed extra update outside least squares.

Freshness and the selection schedule give (4): the \(X\) increment is installed into a zero
first factor, the first \(r\) second factors stay \(f\), and every later one changes once by
\(-\nu_j\Delta y_j\). No algebraic interpolation is executed here.

## Section 5: final block, interpolation, and uniqueness

**Checked under the stated nonvanishing and distinctness assumptions.**

At \(s_i=-1/\lambda_i\), \(\ell_i(s_i)\ne0\) and \(\ell_m(s_i)=0\) for \(m\ne i\).
Thus the \(\ell_i\) are a basis of \(\mathbb R[t]_{\le r-1}\). Evaluation at any \(r\) distinct
nodes is invertible on this space. Full rank of \(A\) and nonzero \(p_i\lambda_i\) therefore
prove independence of the first \(r\) vectors \(X(t_j)\).

Because \(d(t_j)\ne0\), (3) expresses \(\Delta x_j,\Delta y_j\) as the stated nonzero
scalar multiples of \(X(t_j),Y(t_j)\). The first \(r\) selected products consequently span
\(\mathcal F=\mathcal A\otimes\mathbb Rf\). If a matrix belongs both to this space and to
\(\mathcal M=\mathcal A\otimes\mathcal B\), its row space lies in
\(\mathbb Rf\cap\mathcal B=\{0\}\); hence the intersection is zero.

For \(j>r\), expansion of (4) gives
\[
x_{L_j}y_{L_j}^\top=-\gamma_j\Delta x_j f^\top
+\gamma_j\nu_j\Delta x_j\Delta y_j^\top.
\]
Modulo \(\mathcal F\), this is a nonzero multiple of \(M(t_j)\).

The coordinate polynomials of \(M\) in the independent basis \(a_i b_s^\top\) are
\(p_iq'_s\lambda_i\lambda_s\ell_i\ell_s\), all with nonzero constant multipliers.
Since the \(\ell_i\) span degrees at most \(r-1\), their pairwise products span degrees at
most \(2r-2\): every monomial of that degree range is a product of two monomials of degree
at most \(r-1\). If a linear combination of the last \(2r-1\) matrix evaluations vanishes,
it annihilates evaluation of every polynomial in this space. Applying the Lagrange basis at
those distinct nodes makes each coefficient zero. The evaluations are therefore independent.

Entrywise interpolation expresses every \(M(t)\) in their span. At \(s_i\),
\[
M(s_i)=p_iq'_i\lambda_i^2\ell_i(s_i)^2a_i b_i^\top,
\]
whose scalar is nonzero. Thus the selected product space contains every diagonal component
matrix \(a_i b_i^\top\), and its dimension is exactly \(r+(2r-1)=3r-1\).

At the final block, each residual slice is in their span: the remaining plane residual is a
multiple of \(T(h)\otimes h\), the \(u\) slice is zero, and in every orthogonal direction the
residual is the corresponding input slice. All these matrices are linear combinations of
\(a_i b_i^\top\). The selected third-factor increments can therefore fit every residual slice
exactly. Their product matrices are independent, so the entire \(Z\) design is injective and
the least-squares solution is unique. It decreases the residual strictly because the preceding
plane multiplier is positive and \(T(h)\ne0\). The proof concerns the residual after all frozen
slots have been included, as required.

## Section 6: genericity, including the changing-basis witness

**The algebraic genericity framework is valid; the witness text contains the localized error.**

For fixed signs, the smoothed factors have full joint density for arbitrary deterministic means.
The basic rank and nonvanishing conditions are complements of polynomial zero sets. In
particular, writing \(d_i=D_{ii}\), \(e_i=E_{ii}\), the ratio conditions reduce to
\[
d_i\ne0,\quad e_i\ne0,\quad e_id_s-e_sd_i\ne0\ (i\ne s),\quad
d_i+t_je_i\ne0,\quad d_i+w t_je_i\ne0.
\]
These are nonzero polynomials since the contractions along \(g,h\) are independently freely
variable. Entries of \(Se\) and the relevant inverse cofactors are individually nonzero
polynomials in a freely variable square matrix. The row-space condition also has a nonzero
polynomial test, for example \(\|(I-FF^\top)B\|_F^2\ne0\).

The remaining recursions use only rational operations. For any of their full-column-rank
coordinate matrices \(N\), \((N^\top N)^{-1}N^\top\) is a valid rational coordinate solve.
The containments from Section 4 ensure that the vectors being represented lie in the requisite
spaces. A valid common witness for these tests would therefore show that their cleared
denominators, Gram determinants, and selected coefficients are not identically zero.

The witness need not have distinct ratios or nonzero entries of both \(p,q'\). Those additional
conditions have separate nonzero polynomial tests. A finite product of nonzero real
polynomials is nonzero, even if different factors were tested at different witness points.
Thus repeated ratios at this witness are not a flaw in the genericity strategy.

### Concrete error in Section 6.1

The source chooses \(S=D=I\), \(P=A\), and \(C^\top u=2\mathbf1\). Its own definition
at line 167 therefore gives
\[
R_0=T(u)F-Pee^\top=2AB^\top F-Aee^\top=A(2I-ee^\top),
\]
which is not \(A\) for any \(r\ge2\). In particular take \(r=2,n=3\), all signs positive,
\(\delta=1/1000\), and
\[
A=F=\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix},\quad f=u=e_3,\quad g=e_1,\quad h=e_2,
\]
\[
B=\begin{pmatrix}1&0\\0&1\\1&0\end{pmatrix},\qquad
C=\begin{pmatrix}1&1\\1/1000&1/1000\\2&2\end{pmatrix}.
\]
These are exactly the prescribed witness inputs. The unique first block solve returns
\[
X_U=R_0=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix}.
\]
Its second column is \(2a_2\), contradicting both line 398 and the claimed initial invariant
at lines 408–415. The same discrepancy affects the literal description of the replacement basis
at line 424. Evidence: `witness-r2-output.txt`, printed directly by `independent_check.py`.

The actual \(R_0\) in this instance still has full rank; \(v_0=2Ae\) and
\(Y_U=B-2fe^\top\) are correct. The program also verifies all 127 pre-final blocks at this
witness, with injective designs and strict decreases. The failure above is consequently a
counterexample to the displayed equality and invariant, not to generic recovery. The final
block is deliberately not tested at this repeated-ratio witness, since it does not satisfy
Section 5's distinctness assumptions.

The first-coordinate scalar calculations in lines 417–427 are internally consistent:
the coefficients of \(t'Be\) are \(t'/\zeta,2t'/\zeta\), the default coefficient is
\(s/\xi\), and the replacement coefficient is \(s/\ell\). The large replacement coefficient
does not feed back into later first/second-factor updates of that slot. The finite-step
small-\(\delta\) strategy therefore has no further apparent singularity problem. Nevertheless,
the text's asserted full invariant has a false base case; this review does not replace it.

Once the witness argument is made error-free, the remaining measure-theoretic conclusion has
the right quantifiers: there are finitely many rational tests for each \(r,n\), and finitely many
sign choices. Their exceptional sets have a null union for every choice of base means. Since
success of the specified algorithm depends only on \(T\) and the signs, the statement transfers
to the induced tensor law. No resmoothing or trajectory-dependent base-factor restriction is
hidden in that implication.

## Section 7: solve count, arithmetic cost, and scope

**Checked.**

The preparation uses \(2+12+3\) solves, each of \(3r-1\) pairs uses 22, and the final block uses
one. Hence the count is \(2+12+3+22(3r-1)+1=66r-4\). Under the successful-event assumptions,
the plane residual remains nonzero before the final block, so early success does not alter this
count. The separate \(r=1\) algorithm uses three solves.

Each block has at most \(n^3\) scalar observation rows and \(nk\) unknown coordinates. Forming
normal equations, elimination, residual evaluation, and exact comparison guards take polynomially
many real arithmetic operations. There are only \(O(r)\) blocks. All slope constants use fixed
rational operations, and only finitely many random bits are drawn. The proof does not claim
polynomial bit sizes or numerical stability; their absence is compatible with the catalog's
exact real arithmetic model.

Every update is the unique minimizer over the declared unconstrained slot coordinates on the
successful event. Moore–Penrose least squares consequently gives that same minimizer, with no
choice at a flat block. The hidden factors, diagonal ratios, interpolating vector polynomials,
and the witness are analysis tools, not substituted recovery steps in the algorithm.

## Catalog clauses

This comparison uses the catalog statement at the commit identified above, not an additional
requirement that blocks contain a whole mode or that initialization have independent entries.

| Catalog clause | Review |
| --- | --- |
| Arbitrary deterministic base factors, specified Gaussian variance | Preserved; full density holds for every mean and every \(\rho>0\). The witness error is the local proof qualification above. |
| \(k(r)=o(r^2)\) | \(k=11r\) for \(r\ge2\), and \(k(1)=1\), satisfy this. |
| A polynomial dimension threshold | \(n_0(r)=r+1\) suffices for all declared coordinate directions. |
| Every \(0<\varepsilon<1\) | Exact zero residual would satisfy every required relative accuracy. |
| Explicit random initialization independent of input and hidden factors | Specified finite sign distribution, with all constants fixed from dimensions. No normalization or factor access is used. |
| Explicit update and restart rules | Fully specified column subsets and modes; guarded ordinary least squares; no restarts. |
| Alternating block least squares on the squared residual | Yes. All coordinates of each selected column are free; every other slot is included and frozen. Joint slice compensation is forced by the unique minimizer. |
| No substituted algebraic tensor recovery | Yes. The only output-changing computations are the specified least-squares solves. Interpolation is used solely to prove the final block is exact. |
| Probability \(1-o_r(1)\) over once-smoothed input | The intended polynomial-zero-set argument gives probability one, with the Section 6.1 text error to be resolved. |
| At least inverse-polynomial conditional initialization success | The intended finite-union argument gives success for every sign choice, hence conditional probability one on the common event. |
| Polynomial operations in \(n,r,\log(1/\varepsilon)\) | The solve count and dense arithmetic bound suffice, independently of \(\varepsilon\). |
| Base-factor quantifier not replaced by trajectory assumptions | The rational-test strategy would establish the trajectory conditions for every base mean; it does not assume them as a new input subclass. |

Thus I find no separate mismatch with the catalog's permitted algorithmic model. The localized
witness error is the reason this particular unedited text receives an “error” verdict.

## Independent exact computations

`independent_check.py` implements the literal selected-column schedule and solves the actual
normal equations. It does not implement (3), copy principal columns, impose slice compensation,
or assemble an interpolant. At every block it independently recomputes the full tensor residual,
checks the normal equations, verifies nonsingularity, and tests nonzero improvement. Rational
runs additionally verify positive Gram pivots and strictly positive exact improvement. At cycle
pair boundaries it checks the principal reset; after the relevant blocks it checks the zero
\(u\) residual. All exact inputs and settings are printed in the saved outputs.

| Output file | Arithmetic and case | Result |
| --- | --- | --- |
| `rational-r1-output.txt` | Rational, \(r=1,n=2\), positive signs | Three unique strictly decreasing solves; zero final residual. |
| `rational-r2-output.txt` | Rational, \(r=2,n=3\), positive signs | All 128 unique strictly decreasing solves; zero final residual; final product rank 5. |
| `rational-r3-output.txt` | Rational, \(r=3,n=4\), positive signs | All 194 unique strictly decreasing solves; zero final residual; final product rank 8. |
| `rational-r2-n4-sign63-output.txt` | Rational, \(r=2,n=4\), all six signs negative | All 128 solves pass; zero final residual, including directions outside \(g,h,u\). |
| `witness-r2-output.txt` | Rational, exact witness above | Refutes \(R_0=A\); all 127 pre-final blocks pass. |
| `modular-r2-output.txt` | Prime field, \(r=2,n=3\), positive signs | 128 nonsingular solves, nonzero algebraic improvements, zero final residue. |
| `sign-sweep-output.txt` | Prime field, all 64 sign masks for \(r=2,n=3\) | Every mask passes the same 128 checks. |

Modular outputs are exact finite-field diagnostics, not claims about real residual norms or a
proof of real recovery. Rational outputs are exact real examples, not a proof for all ranks or
all smoothed inputs. The \(r=3\) run reached 219681-bit fractions, illustrating why floating-point
testing would be unreliable here. No floating-point residual threshold was used.

Reproduction commands are in `commands.txt`. Timing fields may vary between runs. This review
uses none of the author's sanity-check code.

## Post-verdict context and file checks

After saving the verdict and the section-by-section report, I read `../tr09-check/answer.md`
and `../tr09-check/work.md`, as permitted by the brief. They describe the earlier weighted
construction and the development of this variant. They do not change the witness inputs or
resolve the arithmetic discrepancy above. The verdict is unchanged. Their additional claims
about the earlier construction are outside this review and are not independently endorsed here.

The proof hash was checked again after the report was written and is unchanged. The repository
checker exited 1 for existing findings elsewhere in the repository; its complete output is
`repo-check-output.txt`. It reported no finding in `tr09-review/`. All newly written files are
inside this folder, and no `.log` files were created. This review used no network or other agents.

Review began 2026-12-15 at 16:46 PST; the independent verdict was first saved at 16:55 PST,
well within the 90-minute limit. `hashes.txt` records the final review artifacts.

## Addendum — 2026-12-15, v2 re-check

Verdict: **correct for `unique-als-v2.md`; the Section 6.1 error is resolved.**

I re-checked the changed passages and the induction, basis tests, genericity, recovery, and
catalog conclusions that depend on them. No remaining gap or error was found. This verdict
supersedes the original error verdict for v2; the original review above continues to describe
the unchanged first version.

### Source identity and complete diff

The original still has SHA-256
`7c5b5be319e08cf593a3182bbf95b2623a2d4299bac989df87deded1cd5875c2`.
The revised source, 461 lines, has SHA-256
`26b1d935302d1bb19c509f22afa0d2aa5c9692c73e5a9dd4d1eb10685ccf6c69`.

The complete diff confirms exactly these changes:

- Five lines are inserted near the top for the change note and spacing.
- Original line 393, now v2 line 398, replaces \(C^\top u=2\mathbf1\) with
  \(C^\top u=\mathbf1+e\).
- Original lines 398–399 become v2 lines 403–408, deriving the initial helper factors and
  explicitly checking the induction base.

All other 449 original lines are preserved byte for byte. In particular, the algorithm,
initialization, schedules, Sections 2–5, scalar induction steps, and final genericity and cost
arguments have no other edits. This was verified against the pinned original hash, not against
a presumed copy. Evidence: `v2_diff_check.py` and `v2-diff-output.txt`, which includes the full diff.

### Corrected initial solves

For every fixed \(r\ge2\), \(n\ge r+1\), and sign choice, the revised witness is realizable:
\(g,h,u\) are orthonormal, so their three prescribed contractions of \(C\) are compatible.
With \(B=F+fe^\top\), orthogonality gives
\[
B^\top F=I,\qquad B^\top f=e,\qquad D=I,\qquad
P=A,\quad Q=B,\quad\Lambda=\delta I.
\]
Because \(e=e_1\), the new contraction has diagonal matrix \(I+ee^\top\). Thus
\[
T(u)=A(I+ee^\top)B^\top,
\]
\[
R_0=T(u)F-Pee^\top=A(I+ee^\top)-Aee^\top=A,\qquad v_0=T(u)f=2Ae.
\]
Consequently \(a=2e\) in the second solve, and
\[
X_U=A,\qquad Y_U=B-2fe^\top.
\]
Their first columns have \(\xi=\zeta=1\), and their other columns are exactly those of
\(A,B\). This establishes the previously false base case. The witness still has
\(T(h)=\delta AB^\top\) of rank \(r\), with row space different from \(\operatorname{col}F\),
so the auxiliary initialization argument is unaffected.

### Full scalar induction and changing bases

At this witness the Section 3 table continues to give principal factors \((sA,t'B)\), with
\(s,t'=1+O(\delta)\). Its finitely many denominators \(1+t_j\delta\) and
\(1+w t_j\delta\) are nonzero for sufficiently small positive \(\delta\). The initial
\(\xi=\zeta=1\) now agrees with the unchanged scalar recursion:
\[
\xi_{\mathrm{new}}=\xi-\frac{\Delta s\,t'}{\zeta}
\quad\text{at an }X\text{ visit},\qquad
\zeta_{\mathrm{new}}=\zeta-\frac{s\,\Delta t'}{\xi}
\quad\text{at a default }Y\text{ visit}.
\]
All coefficients on helper columns 2 through \(r\) are zero in these solves. Those columns
therefore remain exactly \(A_{2:r},B_{2:r}\), as the text asserts. Each displayed increment
is \(O(\delta)\). At an exceptional \(Y\) visit neither \(\xi\) nor \(\zeta\) changes:
\(U_1\) is excluded and the coefficients on \(A_{2:r}\) are zero.

For the finite schedule at each fixed rank, induction near \(\delta=0\) therefore keeps
\(\xi,\zeta=1+O(\delta)\), both nonzero. In the independent basis consisting of the columns
of \(B\) and \(f\), the helper matrix \([Y_U,f]\) has determinant factor \(\zeta\).
The basis \(X_U\) has determinant factor \(\xi\) relative to \(A\). Thus both required
default bases retain full rank at every use.

At the recording \(X\) visit,
\[
\gamma_j=2t'/\zeta\ne0,\qquad
\Delta s=\frac{(w_\star-1)t_j\delta}{1+t_j\delta}\ne0,
\qquad x_{L_j}=\ell Ae,\quad\ell=-\gamma_j\Delta s\ne0.
\]
Here \(t_j\ne0\) and \(w_\star>1\) were already checked. Hence the replacement basis
\([A_{2:r},\ell Ae]\) is independent. At its exceptional \(Y\) visit,
\(\nu_j=s/\ell\ne0\). The possibly large coefficient changes only the fresh slot's second
factor; that slot is subsequently frozen in the first two modes. It cannot spoil the later
scalar induction. These checks cover the entire trajectory, including the return visits and
all pairs after the first stored product. No bound uniform in \(r\) on the witness's allowed
\(\delta\) is needed to establish nonzero polynomial tests at each rank.

### Dependent genericity and recovery conclusions

The corrected witness now verifies every additional rank and nonvanishing test required by
Sections 2–4: the rank of \(R_0\), all changing helper and replacement bases, and every
\(\gamma_j,\nu_j\) used in (4). Clearing the finite rational recursion's denominators therefore
produces nonzero polynomial tests. Repeated ratios \(\lambda_i=\delta\) at this witness are
permitted: the distinct-ratio and interpolation conditions of Section 5 were separately shown
to have nonzero polynomial tests. A product of these nonzero polynomials is nonzero, so there
is no need for this witness itself to satisfy the interpolation assumptions.

For each sign choice their exceptional zero sets are null under every translated Gaussian
factor law. The finite union over signs is still null. Thus the arbitrary-base quantifier and
the probability-one event for every allowed initialization both follow. The input tensor law
inherits the statement because the algorithm depends only on that tensor and the signs.

On this event, Section 4's simultaneous plane and \(u\)-slice fits are unique and force the
recorded columns. Their nonzero coefficients supply exactly the hypotheses of Section 5:
the first \(r\) products span \(\mathcal F\), the remaining \(2r-1\) products are independent
modulo it, and their total span contains every \(a_i b_i^\top\). Hence the terminal block
annihilates the actual full residual and is unique. Strict decrease, width \(11r\), the
\(66r-4\) solve count, and polynomial exact arithmetic cost follow as previously reviewed.
The \(r=1\) case is unchanged. The catalog comparison's former qualifications about the
unresolved witness are therefore discharged. The correction changes only an analysis witness;
it introduces no assumption on the arbitrary base factors and no change to the algorithm.

### Independent exact replay of the revised witness

The existing independent normal-equation implementation was extended with a separate
`witness-v2` input option. The original `witness` option and generic test inputs are retained.
With \(\delta=1/1000\), exact rational runs give:

| Output | Case | Verified results |
| --- | --- | --- |
| `v2-witness-r2-output.txt` | \(r=2,n=3\), all positive signs | \(R_0=A\); 127 unique strictly decreasing pre-final blocks; 126 full invariant checks; 5 nonzero captures and 3 nonzero replacements. |
| `v2-witness-r3-sign127-output.txt` | \(r=3,n=4\), all seven signs negative | \(R_0=A\); 193 unique strictly decreasing pre-final blocks; 192 full invariant checks; 8 nonzero captures and 5 nonzero replacements. |

The added assertions check the actual unchanged helper columns, nonzero \(\xi,\zeta\), and
the forced capture and replacement formulas against the unconstrained least-squares solves.
The full residual and normal equations are still recomputed independently. These repeated-ratio
witnesses intentionally stop before the final block; they test genericity's witness, not the
separate interpolation assumptions. The earlier exact generic recovery runs remain applicable
because the algorithm is byte-for-byte unchanged. Finite examples support this re-check; the
all-rank justification is the checked induction above.

Status: **proved by checked argument**, under the same hypotheses and exact real arithmetic
model as the source; checked by the reviewer named at the top of this report. This is an
informal independent proof review, not a Lean verification. Reproduction commands and final
artifact hashes are in `commands.txt` and `hashes.txt`.
