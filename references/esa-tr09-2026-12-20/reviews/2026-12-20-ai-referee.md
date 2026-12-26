Proof of Theorem 1: correct.
Theorem 1 against `main_theorem`, clause by clause: correct.
Claim that the result meets every condition of the catalog question: correct.

# Independent review of the frozen TR-09 paper

Reviewer: Codex, GPT-6 (the model family identified by this session's instructions).
I took no part in writing the paper. I did this review alone, locally, without network access or outside contact.
These verdicts were written before opening the author's `changes.md`; I have read no other review.
They concern the frozen paper and the exact catalog question, with the specified discrete initialization,
selected-column blocks and exact real arithmetic model.

## Inputs and scope

All paths below are relative to `tasks/nla-submissions/`, except for the explicitly identified Lean repository.
I read every line of `tr09-paper/paper/paper.tex` (1-1054), `refs.bib`, and `style.sty`;
inspected the 17 rendered PDF pages; and read the catalog question in `tr09-paper/sources/catalog-TR09.md`.
I read every line of the live Lean repository's `lean/Challenge.lean` (1-360), including all algorithm definitions.
The Lean repository is `~/Development/lean/NLA-TR-09-smoothed-tensor-decomposition`.

SHA-256 of the exact inputs read:

| File | SHA-256 |
| --- | --- |
| `tr09-paper/paper/paper.tex` | `9bc69c88f29da58686a1fd82ea819bcd800ae60552c808fe8941f47aa577e331` |
| `tr09-paper/paper/paper.pdf` | `b280582722f97c03c12532cc49dac41d033c75638bb6338110e15dc472c8d092` |
| `tr09-paper/paper/refs.bib` | `da4d7431f5336913d12d9dcd54c57d9a1784f5f912527376edeccff7bdd0b6e7` |
| `tr09-paper/paper/style.sty` | `cdea35ff739a687fdfbcbbffb9661db802d74fa2476059273d7509edd94dfe2f` |
| Live `lean/Challenge.lean` | `82aa08bd3abd8b8ec4f244ced3f353f17b0219b155f604aa37a2cdffde973b0c` |
| `tr09-paper/sources/catalog-TR09.md` | `6c193a288f0e19caee03d6d37f8ef102227ec4caeb4f642a8df19d8f66e31095` |
| `tr09-paper/changes.md`, opened after filing the three verdicts | `492257319f25d9e56a4b37fb57ad419d2859966ca240c085304b434c39f1c04e` |

The two paper hashes and the full Challenge hash match the review brief.
This is an independent informal check of the written proof and the statement correspondence.
It is not a Lean kernel, axiom, build, boundary or independent-checker audit.

## Issues

No error, missing proof dependency or mathematical gap found in the frozen paper.
No required local fixes or additional exposition issues identified, including after checking the author's changes list.
Consequently there are no error/gap/exposition findings requiring file:line correction entries.

## Audit of the written proof

The following records the hand checks, including the potentially delicate steps.
References in this section are to `tr09-paper/paper/paper.tex`.

| Lines | What I checked |
| --- | --- |
| 38-73, 78-140 | The theorem's quantifiers, scope and small example; the distinction between the catalog's permitted blocks and whole-factor ALS from a dense start. The historical citations do not enter the proof. |
| 144-179 | The three rank-one normal equations give `st a`, `b/s`, `c/t`. The factors frozen at each subsequent solve are nonzero. The second and third displacements are nonzero under the stated off-axis assumptions. All exceptional conditions are nonzero-polynomial conditions for `n >= 2`. |
| 183-285 | Slot count is `r+r+1+6r+(3r-1)=11r`; all sets are disjoint. The nine preparation transitions, eleven visits per cycle, continuous mode alternation and both replacement exceptions are specified. At `r=2`, only `L_3,L_4,L_5` have the exceptional Y visit. |
| 195-216 | Recomputed `kappa_4(1)=1/5`, `alpha(1)=1/50`, `kappa_1(1)=1225/2501`, `b_star=49/5002` and the strict ordering. Both tau values lie in `(0,1)`. |
| 287-322 | Increment coordinates represent every unrestricted block candidate. The full residual includes frozen slots. The normal-equation Pythagorean identity proves uniqueness for injective designs. Pivot scanning, rejection and both early and terminal zero tests match the stated runner. |
| 326-350 | `PQ^T=ADB^T`, `P hat(Lambda) Q^T=AEB^T`, and `FQ^T=FS^{-1}B^T` acts as the identity after any contraction `T(v)`. Invertibility of `S` implies `f` is outside `col B`. |
| 354-372 | The opening X map is triangular in `(X_G,X_U,x_V)` on orthogonal g/u slices. Orthonormal `[F,f]` gives the displayed coefficients. Injectivity concerns arbitrary selected entries, not only columns in `col A`. |
| 375-399 | Full rank of `R_0` makes it a basis of `col A`, so `R_0 a=v_0` has exactly one solution. The proposed Y update attains both zero slice losses, and the two slices successively force both selected groups. The old g slice cannot be exact because its row space lies in `col F != col B`. |
| 403-425 | Directly projected `h-dg` onto `g+ah`, checked both coordinates of the residual identity and the exact squared decrease. Orthogonal third-mode directions make the calculation valid for the plane component of the full objective. |
| 428-468 | At a fresh H group, the first X fit is `MF`, then the Y fit attains the unrestricted matrix target M. Their strict decreases use respectively rank of `AES` and the row-space mismatch. At later visits the desired matrix is a same-sign nonzero rescaling of the old one, realizable by the selected full-rank factor. Every entrance slope has the stated sign, every adjacent slope differs, and each transition factor is positive. |
| 472-535 | Recomputed the four principal increments and both cancellations. The displayed factor table gives the four target products and changes only the scheduled factor. H and J invertibility gives full rank of every frozen factor; the diagonal matrices commute through conjugation. Returning the matrix product also returns the individual factors by the displayed table. |
| 537-562 | `b_star=tau(1)` makes the two recording nodes equal. Their common geometric ratio is strictly between zero and one, so all nodes are distinct and nonzero. Expanding `JH^{-1}-I` gives both first-column change formulas, with the correct transposes and potentially different w values. |
| 566-623 | The plane/u/remainder decomposition is orthogonal. The helper corrections cancel exactly `Delta x y^T` or `x Delta y^T`. The relevant basis ensures existence and uniqueness for unrestricted selected entries. A zero design perturbation vanishes first on the plane, then on u. The nonzero return-slope change proves strict decrease. |
| 625-635 | The recording X block excludes V; the recording Y block excludes `U_1`. Thus the same solve forces the displayed recorded factors. Previously recorded first and second factors are never selected again. |
| 639-692 | The ell polynomials are a basis by evaluation at their distinct poles. Distinct ordinary nodes then give a basis of X values. Independence of the `a_i b_s^T` coordinates reduces independence of matrix evaluations to scalar interpolation. Products of degree-at-most-`r-1` polynomials span all degrees through `2r-2`. At each pole, exactly the desired nonzero diagonal component remains. |
| 701-725 | `A-space tensor f` intersects `A-space tensor B-space` only at zero because `f` is outside `col B`. The first r products span the nuisance space. Subtracting their contributions from each later product leaves a nonzero multiple of the corresponding M evaluation. The remaining `2r-1` values are independent and span every hidden diagonal product. |
| 728-748 | The final residual, rather than merely the input or the plane component, has every slice in the hidden diagonal-product space: u and g residuals vanish, h is a multiple of `T(h)`, and the orthogonal complement was never changed. Adding uniquely determined third-vector increments therefore gives zero full loss and an injective final design. |
| 752-801 | The polynomial zero-set argument uses induction and Fubini; Gaussian absolute continuity holds for arbitrary means and every positive rho. All fixed tests are nonzero polynomials after clearing denominators. Surjectivity of `B -> B^T F` verifies the required first-column and inverse-entry tests; independent g/h/u contractions verify the ratio and pole tests. |
| 803-840 | Rank tests can be written as nonvanishing Gram determinants, and coordinate solves are rational. At the witness, the corrected u contraction gives exactly `R_0=A`, `v_0=2Ae`, `a=2e`, `X_U=A`, `Y_U=B-2fe^T`. This works for every sign choice and all allowed dimensions. |
| 842-887 | Verified the witness induction in all three visit types. Non-first helper columns stay fixed. Default updates change xi/zeta by `O(delta)` with denominators tending to one. The recording X scalar is nonzero for small positive delta. At the exceptional Y visit, `nu=s/ell` may diverge, but neither it nor the changed recorded Y vector re-enters any later helper basis. Thus the finite induction remains valid. All helper and replacement bases are explicitly independent. |
| 889-917 | Different witnesses for different nonzero polynomials are sufficient; their product is nonzero. Genericity is applied to a fixed finite rational recursion, before appealing to the guarded implementation's uniqueness. There is no circular success assumption. Finite union over sign strings gives a common measurable null set. All earlier residuals are positive, including between the two fresh auxiliary solves, so no guard stops the successful trajectory early. |
| 921-986 | Recounted errors, squared residuals, design entries, normal equations, pivot tests, all row operations and increment installation. The per-block expression is correct. `d <= 3nr`, `k <= 11r`, at most `66r` attempts, initializer and final precheck yield the displayed bound. Every data-dependent branch only shortens a bounded loop; the bound covers arbitrary tensors and failures. |
| 992-1049 | Checked every catalog condition below. The limitations accurately distinguish exact arithmetic, all output slots, conditioning and the discrete initialization from stronger unproved guarantees. |

No nonstandard external mathematical fact is needed without a proof in the paper.
The unproved tools used are standard finite-dimensional linear algebra (Gram matrices, orthogonal projection,
left inverses and least squares), elementary polynomial interpolation and root bounds, Fubini's theorem,
Gaussian absolute continuity and finite unions of null sets.

## Clause-by-clause correspondence with `main_theorem`

The Lean line references here refer to the live `lean/Challenge.lean` whose hash is above.

| Clause or definition | Paper | Lean | Assessment |
| --- | --- | --- | --- |
| Positive integer rank, dimension threshold | 39 | 345-346 | Same `r >= 1`, `n >= r+1`. The paper's positive real rho and Lean's positive nonnegative-real rho have the same range. |
| Arbitrary deterministic bases, independent Gaussian variance `rho^2/n` | 39-41 | 333-339, 345-349 | Same factor-draw space and resulting tensor; the entry ordering identifies the three paper matrices with the three formal modes. |
| Width and exact solve count | 44-46, 928-932 | 36-37, 350-352 | Same rank-one branch and same `11r`, `66r-4` branch. |
| Objective and unrestricted selected-column domain | 78-86, 290-313 | 39-64, 237-275 | Same full squared Frobenius residual, admissibility and global uniqueness over every selected scalar entry. |
| Random signs and initializer | 144-147, 187-240 | 144-174, 277-303 | Same signed axes and zero X factors. Formally there are `r+4` bits even at rank one; only bits 0 and `r+1` are used there. The paper samples precisely these two relevant fair signs. The unused bits do not change any state or cost. |
| Fixed preparation and paired cycles | 243-269 | 176-188, 198-213 | Same ordering after translating one-based paper indices to zero-based formal indices. |
| Replacement blocks | 271-285 | 190-195 | `j > r` in the paper is `r <= j` formally. The X exception replaces V, and the Y exception replaces `U_1`; neither adds an extra block. |
| Scalar implementation and ordering | 287-306 | 92-123, 215-275 | Same lexicographic observations, output-coordinate-first free coordinates, first-nonzero row pivot rule, whole augmented-row operations and increment installation. |
| Guards, failures, output and no restarts | 315-320 | 305-328 | Same current-state zero precheck, strict-decrease acceptance, terminal zero check and failure conditions. All slots are retained, including zero or redundant ones. |
| Every-input cost, including failures | 49-51, 921-986 | 66-80, 330-331, 347 | Same counted primitives and exactly the same polynomial. This is universal in T and signs, outside the probabilistic clause. |
| Common measurable null set before quantifying signs | 43-44, 896-917 | 348-349 | Same order of quantifiers. The null set is on factor draws, not independently resampled inputs. |
| Actual trajectory, start and final loss | 42-49, 896-911 | 350-353 | The paper proves the guarded runner follows all m solves from the specified initializer, so its actual output list has m+1 states and terminal zero residual. |
| Per-step design injectivity, unique minimization and strict decrease | 48-49 | 354-357 | Exactly the three formal predicates, established for the scheduled block before every accepted transition. |

The Challenge file is the frozen specification and ends its theorem with `sorry`; I did not mistake that for
an audit of the separate Solution proof. Nothing in my proof verdict depends on running or trusting Solution.

## Catalog conditions

This compares the actual local catalog problem statement, including its initialization and optimization restrictions,
with `paper.tex:992-1019`. It does not substitute a whole-factor or absolutely continuous-start formulation.

| Catalog requirement | Check |
| --- | --- |
| `k(r)=o(r^2)` and polynomial lower threshold | `k=11r` for `r>=2`, with the harmless special case `k(1)=1`; `n_0=r+1`. |
| Every dimension above threshold and arbitrary deterministic bases | The witness and nonzero-polynomial tests work for each allowed n,r and do not restrict the bases. Gaussian means never enter the genericity argument. |
| Once-drawn smoothing, `rho=r^{-q}`, any fixed `q>0` | The proof uses only positive variance; the same input is retained through all blocks. |
| Input-independent random initial factors | The finite signed-axis initializer depends only on n,r and independent fair bits. Zero first factors and a discrete law are permitted by this catalog text; no absolute continuity or dense random start is required. |
| Specified ALS/gradient optimization steps, no algebraic-recovery substitution | Every installed move is the unique minimizer of the full squared residual over an explicitly selected single-mode block. All ratios, hidden factors, interpolation and the witness occur only in the analysis. The implementation forms normal equations from T and current factors. |
| Specified updates, restarts and stopping | The schedule, pivot rule, current zero test, rejection guard, terminal test and absence of restarts are explicit. |
| Smoothing probability `1-o_r(1)` and inverse-polynomial conditional initialization success | Probability one over smoothing, followed by success for every sign string, implies both required lower bounds. |
| Every relative accuracy, all k returned summands | Zero full loss satisfies every `0<epsilon<1`, with the same fixed run and all k slots. |
| Polynomial exact real operation count in n,r,`log(1/epsilon)` | The universal `10^7(n+1)^5(r+1)^4` bound is independent of epsilon and rho and counts all implemented scalar work. |

## Independent computations

`checks.py` and its complete raw `checks-output.txt` are beside this report.
The script reads neither the author's implementation nor a review. It records versions, seeds, precision,
all exact rational input matrices and signs, and reported numbers to 18 significant digits.

Exact Fraction/SymPy checks cover the constants and ordering, all nine preparation projection identities,
both principal-increment cancellations, schedule validity and size for ranks 1 through 100, all four relevant
sign choices in the first-page rank-one example, and interpolation ranks and diagonal pole values at ranks 2,3,4.
These are checks of explicit finite instances and identities; the written argument above supplies generality.

The numerical runner takes only T and the prescribed initialization. It forms the actual full residual,
uses ordinary normal equations for each selected-column block, and installs simultaneous scalar increments.
It checks positive Cholesky pivots of every slice Gram, strict decrease after every solve, full-error normal
equations, the recording formulas and return of both principal factors after each cycle pair.
Separation by free output coordinate reduces the Gram solve without changing the mathematical least-squares problem.
This does not replay the Lean runner's full scalar elimination loops or count their operations.

| Case | Precision | Accepted solves | Final relative squared residual |
| --- | --- | --- | --- |
| `n=2,r=1`, seed 61009 | 100 decimal digits | 3/3 | `1.85101123140013595e-202` |
| `n=3,r=2`, seed 61020, positive signs | 220 decimal digits | 128/128 | `2.13496582790519968e-370` |
| Same tensor, mixed signs | 220 decimal digits | 128/128 | `8.12611223864930529e-371` |
| `n=4,r=3`, seed 61021, mixed signs | 400 decimal digits | 194/194 | `2.28042304624065776e-482` |
| Repeated-ratio witness, `n=4,r=3`, `delta=1/1000` | 240 decimal digits | 193/194 | Final block intentionally omitted |

The witness experiment intentionally checks only the helper trajectory: repeated ratios do not meet the final
interpolation hypotheses. It must not be reported as a full recovery counterexample or success experiment.
All approximate experiments are numerical evidence. Small nonzero terminal numerical residuals do not prove exact zero.
The very small Gram pivots confirm why ordinary machine precision would be unsuitable for these checks.

To remove the numerical uncertainty for one nontrivial instance, I also wrote `exact-runner.py`, with complete
output in `exact-runner-output.txt`. It uses Fraction arithmetic throughout, a specified rational rank-two
input at `n=3`, all positive signs, and direct block normal equations from the actual full residual.
Every one of its 128 solves has positive exact Gram pivots, zero exact normal-equation residual and a strictly
positive exact loss decrease. It returns all 22 slots with exactly zero final residual. The largest stored factor
numerator or denominator has 16067 bits. This is a checked finite example, not a generality or probability argument.
The script uses only this review's schedule/constants; it neither reads nor calls the author's implementation.

## What I did not check

I did not compile Lean, inspect the Solution proof files, run an axiom or independent-kernel audit, or verify
the claimed status of that formal proof. I did not use any existing review to reach these verdicts.
I did not fetch or independently verify the original COLT, VALG, Holden or Tan-Wang publications or their historical
claims; those claims are cited background and are not inputs to this proof. I did compare the provided catalog text.
I did not test finite-precision stability, bit complexity, hidden-factor recovery, dense random initialization,
whole-factor ALS, all possible numerical inputs, or floating-point implementations of the guarded exact-real runner.
None of those stronger properties is needed for the three verdicts.

## Author's changes checklist

I opened `tr09-paper/changes.md` only after the report's three independent verdicts had been written.
It did not change any verdict or reveal an unchecked mathematical expansion.
I did not follow its links to the earlier manuscript review or to `tr09-paper/reviews/`.

| Item | Independent check and result |
| --- | --- |
| C01 | Positive-rho extension uses only absolute continuity; quantifier order and failure-inclusive cost match Challenge. Correct. |
| C02 | Rank-one normal equations and exclusions checked by hand; all four relevant signs in the numerical example checked exactly. Correct. |
| C03 | Full design, coordinate order, pivot scan, increments and all guards compared with Challenge. The initialization loss test is exactly the first precheck. Correct. |
| C04 | Rational constants, ordering, cancellations and rank-two counts checked exactly in `checks.py`. Correct. |
| C05 | Opening triangular map, simultaneous exact slice fits, f separation and full design injectivity checked by hand. Correct. |
| C06 | Projection identity, separate first/second auxiliary losses, slope signs and positivity of all nine preparation transitions checked. Correct. |
| C07 | Both nonorthogonal conjugation products, transposes, four targets, node equality and recording formulas rederived. Numerical runner also checks both recording changes and pair resets. Correct. |
| C08 | All three full-block compensation formulas and the basis-based injectivity argument checked for unrestricted perturbations. Exact normal-equation experiment checks a complete instance. Correct. |
| C09 | Every interpolation step checked by hand; exact coordinate-polynomial sample ranks and pole values checked at ranks 2,3,4. Correct. |
| C10 | Direct-sum argument, nuisance subtraction and membership of the actual final residual checked, including cancellation of all u/f terms. Exact runner ends with zero full residual. Correct. |
| C11 | Fubini induction, surjectivity, cofactor tests, fixed rank tests, ratio polynomials, pole exclusions and the use of different witnesses checked. Correct. |
| C12 | Corrected u contraction and every witness recurrence checked. The potentially divergent nu coefficient never re-enters a later helper coordinate solve. Repeated-ratio numerical witness verifies all 193 preterminal solves in a rank-three instance. Correct. |
| C13 | Positive residual after each completed projection and the lower bound during a fresh pair rule out earlier zero tests; finite sign union is in the required order. Correct. |
| C14 | Every explicit scalar cost and guard checked against the frozen definitions and the displayed polynomial inequalities. No successful-trajectory assumption is used for cost. Correct. |
| C15 | All catalog conditions checked above. The logical distinction from an almost-everywhere whole-factor assertion is sound; the external historical assertion itself was not verified. Correct within the stated scope. |

## File integrity and repository checks

The paper tree and Lean repository were left untouched. Final digests were checked against the input digests.
The requested `python3 tools/check_repo.py` global check failed on file-rule violations outside this review
directory; its output contained 2315540 error lines and four warning lines. No finding names this review directory.
`repo-check-output.txt` retains the command, exit status, counts and sample original findings rather than millions
of repeated lines. I did not change those unrelated files. The review README satisfies the live-page size limits.
