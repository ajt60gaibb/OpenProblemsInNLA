# MI-25 — Independent review of the endpoint manuscript

**Result: PASS for the stated partial result (independent AI mathematical review, 28 December 2026).** Gemini reviewed the original paper, the expanded edition with Appendices A–E, and subsequently Appendix F (pp. 24–26). The reviews found no substantive mathematical defect in the argument, including the improved constant of 5,700. ChatGPT prepared this English summary from Gemini's review records. It is not external human peer review or a Lean certificate.

**Reading guide.** In the [current PDF](endpoint.pdf), Theorem 1 gives the baseline bound. The guide on page 8 links to the detailed estimates. Appendix F gives the improved bound on the same interval. The present editorial revision was prepared after review.

## Scope

For a triple of same-size finite complex rectangular matrices, let $N_p$ be the sum of the three Schatten norms minus the norm of their sum. Let $D_p$ be the sum of the three analogous pair deficits. Write $C_p$ for the least nonnegative constant satisfying $N_p\le C_pD_p$ in every dimension. With $p=1+\varepsilon$ and $z=\varepsilon\log(1/\varepsilon)$, the manuscript proves

$$
zN_p\le 5\,700D_p\qquad(0<\varepsilon\le 1/4096).
$$

Together with the lower example this gives $2/3\le\liminf zC_p\le\limsup zC_p\le5\,700$ as $\varepsilon\downarrow0$. The review does not establish a sharp leading coefficient, a complete determination of the optimal constants or historical priority.

## Checks recorded by Gemini

Gemini rated each of the following steps A under the project's informal mathematical review rubric.

- **Section 1, Theorem 1.** A zero input gives $N_p=D_p$. Otherwise homogeneity permits a common normalization. The statement imposes no bound on rank or dimension.
- **Section 2, Lemma 2.** The positive lift has nonnegative norm loss by eigenvalue comparison. The Hessian argument uses positive definite matrices before taking limits. The Jensen weights obey $w(a+c)-a=bc\ge0$.
- **Section 3, Lemma 3 and (3).** The lower comparison uses threshold projections and weighted Cauchy. At $p=1$ the proof evaluates the hinge bound at zero. The augmented Gram matrix and summation by parts give the upper factor $8p$. The two orientations and the monotone comparison kernel give $Q\le32pE$.
- **Section 4, Lemma 4.** A single shift controls all prefixes. The kernel inclusion handles zero levels. The three contributions to the rounding estimate sum to $16+16\log4+128<192$, including the repeated-spectrum case.
- **Section 5, Proposition 5.** Original spectral labels are retained after rotation. The proof uses invariance of the unweighted squared sum on each pair of blocks, without assuming orthogonality of the rotated columns. Weight variation costs at most four. The strict lower prefix avoids duplicate charges. The within-cell comparison controls small singular values by the Frobenius error. Together the estimates give $576WQ+120000\,pH/(\varepsilon\log W)$.
- **Section 5, upper bound.** With $D_p=H+E$ and both terms nonnegative, the estimate $zN_p\le4\,320\,002H+331\,776E$ suffices. No division by a possibly vanishing deficit is needed.
- **Section 6, lower bound.** At $t=\varepsilon$ the mixed-pair trace error is $O(t^2)=o(\varepsilon t\log(1/t))$. The numerator is $4t$ and the denominator is asymptotic to $6\varepsilon t\log(1/t)$, giving the lower coefficient $2/3$.
- **Appendix F, improved bound.** Gemini separately checked the choice of shift, the joint estimate for leakage and off-collar costs, the treatment of different cells, the one-cell projection and the final constant. Its review covers the same finite rectangular inputs and parameter interval as Theorem 1.

## Formal status and version record

Full Lean verification remains outstanding. The checksums below identify the files before and after the layout update. The revised edition adds navigation and clarifies wording and notation. The earlier files are archived locally.

| File | SHA-256 |
|---|---|
| Current [endpoint.pdf](endpoint.pdf) | `d9139008ccc0a049a76312ff9dca396fce4de21e5cf45f4cdf4ca985d8e7f00e` |
| Before layout update, endpoint.pdf | `07dfbd0d406c49b5c60f8d3fcd848ec330b1838a26f31f1763c638f642431a34` |
| 23-page endpoint.pdf | `f290585484bb42c807da7276557dbef5b0a807be60b497901557810d525abfb5` |
| Credited endpoint.pdf | `78117ab37c1bf29f1982f705025248e11b48a36ed800c8017c195ddb52c0903e` |
| Reviewed endpoint.pdf | `e7ad5f1e059b8f543148fd741545e787c7ba1408118c8dacd9132f2e3be91536` |
| Current [endpoint.tex](endpoint.tex) | `aabd6d8b2380f7e2cc9d87abae0e0247de43fb1cb2c0a94e86173ca3fcdf4254` |
| Before layout update, endpoint.tex | `4d82760896fb85749b46197f4ae6eb966f471b5ed6dd491b8c7dfc87f70a2911` |
| 23-page endpoint.tex | `83885266934e4f891ddb75688a620b065a0ddf9947022cb1144801bc1446bcfd` |
| Credited endpoint.tex | `2063afdd6d0fb34495005281cbf04d36831ab9e9dc24643e8ee8eaf8f4e07dc2` |
| Reviewed endpoint.tex | `902c5374cbbee9d26d29a2d603228bebc96b2bf3db5461cb5df69d37b7684a3b` |
| Audit register at seven-page review | `79505a0c20a4b67625b6d722331bf5abf886123c95398bce2a32d8c21ff1c758` |

## Catalog review — 28 December 2026

OpenAI Codex reviewed the submitted PDF and TeX at
`dff55674042b5b6c00ae11226110acb57c1805ed` and confirmed both current
checksums in the table.

- The positive lift works for rectangular complex inputs. Its flipped
  difference has positive eigenvalues equal to the singular values of
  the original sum. The Jensen bound and the spectral-overlap estimates
  therefore apply in the catalog's model for every finite size.
- The rounding uses one shift for all cuts. The old labels control the
  rotated columns through the Frobenius norm on each whole rotation block.
  In Appendix F the strict lower prefix counts each interaction between
  different cells once per orientation, and the one-cell bound follows
  from the sum of the small squared singular values and the projection
  inequality.
- For the improved constant, the two off-collar cases together with
  leakage cost at most $`12d/e`$ per pair, and the remaining replacement
  term costs at most $`2\log(4)d/e`$. The final coefficients satisfy
  $`38(1.002)(30)(1.001)<1144`$,
  $`64(0.132)(32)(1.001)<271`$, and
  $`0.003+4.01(1144+271)=5674.153<5700`$.
  The inequalities give $`N_p=0`$ when $`D_p=0`$.
- The lower example has $`N_p=4t`$ and each pair deficit is asymptotic
  to $`2\varepsilon t\log(1/t)`$ when $`t=\varepsilon`$. The trace
  deficit of either mixed pair is of order $`t^2`$, so it is smaller
  than this leading term. This yields the scaled lower coefficient
  $`2/3`$.

This is an independent mathematical review of the endpoint order. The
least constants for general matrices and existence of a sharp endpoint
limit remain open. Lean verification of this submission is pending.
